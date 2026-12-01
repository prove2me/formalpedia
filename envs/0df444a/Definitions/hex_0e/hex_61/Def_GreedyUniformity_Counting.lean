-- Prove2me | Definitions.hex_0e.hex_61.Def_GreedyUniformity_Counting
-- name    : GreedyUniformity_Counting
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T18:52:15.894739+00:00
-- url     : https://prove2.me/theorems/0e614682-5936-59f0-bc29-90449389439f
-- title:
--   Counting
-- statement:
--   Definitions and structural lemmas for Counting, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/Counting.lean

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff


set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
noncomputable def maximalIndependentSetsOn (G : SimpleGraph V) (S : Finset V) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.filter (IsMaximalIndependentOn G S)
@[simp] theorem mem_maximalIndependentSetsOn_iff (G : SimpleGraph V)
    {S I : Finset V} :
    I ∈ maximalIndependentSetsOn G S ↔ IsMaximalIndependentOn G S I := by
  classical
  simp [maximalIndependentSetsOn]
theorem exists_maximalIndependentOn_superset (G : SimpleGraph V)
    {S J : Finset V} (hJS : J ⊆ S) (hJ : IsIndependent G J) :
    ∃ K : Finset V, IsMaximalIndependentOn G S K ∧ J ⊆ K := by
  classical
  let C : Finset (Finset V) := S.powerset.filter (IsIndependent G)
  have hJmem : J ∈ C := by
    simp [C, hJS, hJ]
  obtain ⟨K, hJK, hKmax⟩ := C.exists_le_maximal hJmem
  have hKmem : K ∈ C := hKmax.1
  have hKS : K ⊆ S := by
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp hKmem).1
  have hKind : IsIndependent G K :=
    (Finset.mem_filter.mp hKmem).2
  refine ⟨K, ⟨hKS, hKind, ?_⟩, hJK⟩
  intro w hwS hwK
  by_contra hno
  push_neg at hno
  have hInsInd : IsIndependent G (insert w K) := by
    intro a ha b hb hab
    simp only [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · exact G.irrefl hab
      · exact hno b hb (G.adj_symm hab)
    · rcases hb with rfl | hb
      · exact hno a ha hab
      · exact hKind ha hb hab
  have hInsC : insert w K ∈ C := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_, hInsInd⟩
    intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hwS
    · exact hKS hx
  have hback : insert w K ⊆ K :=
    hKmax.2 hInsC (Finset.subset_insert w K)
  exact hwK (hback (Finset.mem_insert_self w K))
noncomputable def maximalIndependentExtension (G : SimpleGraph V)
    (S J : Finset V) : Finset V := by
  classical
  if h : J ⊆ S ∧ IsIndependent G J then
    exact (exists_maximalIndependentOn_superset G h.1 h.2).choose
  else
    exact ∅
noncomputable def nonneighborsIn (G : SimpleGraph V) (S : Finset V) (z : V) :
    Finset V := by
  classical
  exact S.filter fun w => ¬ G.Adj z w
end GreedyUniformity


