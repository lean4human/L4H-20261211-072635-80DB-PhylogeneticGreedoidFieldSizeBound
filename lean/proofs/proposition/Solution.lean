-- trureturing-ref: 5899f80e361159176a2db212fc67c6bbe82c8514
import Target
import D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Representation

private abbrev FieldSize.SourceTree (Γ : Type*) :=
  D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Tree Γ

private def FieldSize.toTree {Γ : Type*} : PhylogeneticFieldTree Γ → SourceTree Γ
  | .leaf selected => .leaf selected
  | .node d children scores => .node d (fun i => toTree (children i)) scores

private noncomputable def FieldSize.model {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    (tree : SourceTree Γ) : PhylogeneticFieldData Γ :=
  ⟨tree.size, tree.score, tree.Concave⟩

private theorem FieldSize.model_toTree {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    (tree : PhylogeneticFieldTree Γ) : model (toTree tree) = tree.data := by
  induction tree with
  | leaf selected => rfl
  | node d children scores inductionHypothesis =>
      change PhylogeneticFieldData.graft (fun i => model (toTree (children i))) scores =
        PhylogeneticFieldData.graft (fun i => (children i).data) scores
      rw [funext inductionHypothesis]

private theorem FieldSize.representation {Γ F : Type*}
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field F]
    (tree : SourceTree Γ) (concave : (model tree).concave)
    (cardinality : ((2 ^ (model tree).size : ℕ) : ℕ∞) ≤ ENat.card F) :
    (model tree).HasRepresentation F := by
  exact D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.result tree concave cardinality

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨fun n => 2 ^ n, ?_⟩
  intro Γ instGroup instOrder instOrdered F instField tree
  rw [← FieldSize.model_toTree tree]
  exact FieldSize.representation (FieldSize.toTree tree)
