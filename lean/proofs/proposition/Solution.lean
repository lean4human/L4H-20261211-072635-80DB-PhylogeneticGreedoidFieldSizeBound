-- trureturing-ref: e9f306d23b3c52f8cd5108ce0dcfc77de5d68c38
import Target
import D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Representation

/- The representation theorem is pinned to TrureTuring commit
   e9f306d23b3c52f8cd5108ce0dcfc77de5d68c38. -/

universe u v

private def toUpstream {Γ : Type u} :
    PhylogeneticFieldTree Γ → D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Tree Γ
  | .leaf selected => .leaf selected
  | .node d child edgeScore => .node d (fun i => toUpstream (child i)) edgeScore

private noncomputable def upstreamData {Γ : Type u} [AddCommGroup Γ] [LinearOrder Γ]
    (t : D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Tree Γ) : PhylogeneticFieldData Γ :=
  ⟨t.size, t.score, t.Concave⟩

private theorem toUpstream_data {Γ : Type u} [AddCommGroup Γ] [LinearOrder Γ]
    (t : PhylogeneticFieldTree Γ) : upstreamData (toUpstream t) = t.data := by
  induction t with
  | leaf selected => rfl
  | node d child edgeScore ih =>
      change upstreamData (.node d (fun i => toUpstream (child i)) edgeScore) =
        PhylogeneticFieldData.graft (fun i => (child i).data) edgeScore
      calc
        _ = PhylogeneticFieldData.graft
              (fun i => upstreamData (toUpstream (child i))) edgeScore := rfl
        _ = _ := congrArg (fun models => PhylogeneticFieldData.graft models edgeScore) (funext ih)

private theorem upstreamRepresentable {Γ : Type u} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] {F : Type v} [Field F]
    (t : D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Tree Γ)
    (hc : (upstreamData t).concave)
    (hF : ((2 ^ (upstreamData t).size : ℕ) : ℕ∞) ≤ ENat.card F) :
    (upstreamData t).HasRepresentation F := by
  obtain ⟨A, hA⟩ :=
    D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.result (F := F) t hc hF
  refine ⟨A, ?_⟩
  intro s
  change D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.rootMinor A s ≠ 0 ↔
    ∀ a : Finset (Fin t.size), a.card = s.card → t.score a ≤ t.score s
  exact hA s

theorem wishpool_solution : wishpool_target_prop.{u,v} := by
  refine ⟨fun n => 2 ^ n, ?_⟩
  intro Γ instGroup instOrder instOrdered F instField t
  change (t.data).concave → ((2 ^ (t.data).size : ℕ) : ℕ∞) ≤ ENat.card F →
    (t.data).HasRepresentation F
  rw [← toUpstream_data t]
  exact upstreamRepresentable (toUpstream t)
