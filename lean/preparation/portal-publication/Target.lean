import Mathlib

open scoped BigOperators

universe u v

/-- Leaf markers specify the chosen ground set. Internal vertices have ordered
children, and the edge to each child carries a score as a function of the count. -/
inductive PhylogeneticFieldTree (Γ : Type u) where
  | leaf (selected : Bool)
  | node (d : ℕ) (child : Fin d → PhylogeneticFieldTree Γ) (edgeScore : Fin d → ℕ → Γ)

structure PhylogeneticFieldData (Γ : Type u) where
  size : ℕ
  score : Finset (Fin size) → Γ
  concave : Prop

/-- Combine the child leaf blocks in depth-first order. Only counts in the
original finite domain of each edge score enter this construction. -/
noncomputable def PhylogeneticFieldData.graft {Γ : Type u} {d : ℕ}
    [AddCommGroup Γ] [LinearOrder Γ] (child : Fin d → PhylogeneticFieldData Γ)
    (edgeScore : Fin d → ℕ → Γ) : PhylogeneticFieldData Γ where
  size := ∑ i, (child i).size
  score := fun s => ∑ i,
    let localSet := (Finset.univ : Finset (Fin (child i).size)).filter
      (fun j => finSigmaFinEquiv ⟨i, j⟩ ∈ s)
    (child i).score localSet + edgeScore i localSet.card
  concave := ∀ i, (child i).concave ∧
    Monotone (fun j : Fin (child i).size => edgeScore i j.val - edgeScore i (j.val + 1))

noncomputable def PhylogeneticFieldTree.data {Γ : Type u} [AddCommGroup Γ]
    [LinearOrder Γ] : PhylogeneticFieldTree Γ → PhylogeneticFieldData Γ
  | .leaf selected => ⟨if selected then 1 else 0, fun _ => 0, True⟩
  | .node _ child edgeScore => PhylogeneticFieldData.graft (fun i => data (child i)) edgeScore

def PhylogeneticFieldData.HasRepresentation {Γ : Type u} [LE Γ]
    (model : PhylogeneticFieldData Γ) (F : Type v) [Field F] : Prop :=
  ∃ A : Matrix (Fin model.size) (Fin model.size) F,
    ∀ s : Finset (Fin model.size),
      let hsize : s.card ≤ model.size := by simpa using s.card_le_univ
      (A.submatrix (Fin.castLE hsize) (fun j => (s.orderIsoOfFin rfl j).val)).det ≠ 0 ↔
        ∀ a : Finset (Fin model.size), a.card = s.card → model.score a ≤ model.score s

/-- A uniform field-size bound in the sense of Grinberg and Liber's Question 6.2. -/
def wishpool_target_prop : Prop :=
  ∃ bound : ℕ → ℕ,
    ∀ (Γ : Type u) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
      (F : Type v) [Field F] (t : PhylogeneticFieldTree Γ),
      let model := t.data
      model.concave → (bound model.size : ℕ∞) ≤ ENat.card F → model.HasRepresentation F
