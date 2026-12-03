-- Prove2me | solution 1 for ExpanderBIS.HardCore.sparse_card_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:16:15.596831+00:00
-- url     : https://prove2.me/submissions/004e2c4d-7902-410b-bb30-e77214b60864

import Definitions.hex_7b.hex_c2.Def_ExpanderBIS_HardCore_Setting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option maxHeartbeats 2000000

open Finset ExpanderBIS.HardCore

namespace SparseBoundaryProof

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma boundary_witness (G : SimpleGraph V) (S : Finset V) {x : V}
    (hx : x ∈ vertexBoundary G S) : ∃ u ∈ S, G.Adj u x := by
  classical
  exact (Finset.mem_filter.mp hx).2

private lemma component_subset (G : SimpleGraph V) (A : Finset V) (v : V) :
    comp2 G A v ⊆ A := by
  classical
  intro x hx
  exact (Finset.mem_filter.mp hx).1

private lemma mem_own_component (G : SimpleGraph V) (A : Finset V) {v : V}
    (hv : v ∈ A) : v ∈ comp2 G A v := by
  classical
  exact Finset.mem_filter.mpr ⟨hv, hv, hv, SimpleGraph.Reachable.rfl⟩

private lemma component_eq_of_mem (G : SimpleGraph V) (A : Finset V) {u v : V}
    (hu : u ∈ comp2 G A v) : comp2 G A u = comp2 G A v := by
  classical
  rcases (Finset.mem_filter.mp hu).2 with ⟨hvA, huA, hvu⟩
  ext w
  constructor
  · intro hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨_, hwA, huw⟩
    exact Finset.mem_filter.mpr ⟨hwA, hvA, hwA, hvu.trans huw⟩
  · intro hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨_, hwA, hvw⟩
    exact Finset.mem_filter.mpr ⟨hwA, huA, hwA, hvu.symm.trans hvw⟩

private lemma components_disjoint (G : SimpleGraph V) (A : Finset V) :
    (A.image (comp2 G A) : Set (Finset V)).PairwiseDisjoint id := by
  classical
  intro C hC D hD hne
  rcases Finset.mem_image.mp hC with ⟨u, huA, rfl⟩
  rcases Finset.mem_image.mp hD with ⟨v, hvA, rfl⟩
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hne ((component_eq_of_mem G A hx).symm.trans (component_eq_of_mem G A hy))

private lemma component_boundaries_disjoint (G : SimpleGraph V) (A : Finset V) :
    (A.image (comp2 G A) : Set (Finset V)).PairwiseDisjoint (vertexBoundary G) := by
  classical
  intro C hC D hD hne
  rcases Finset.mem_image.mp hC with ⟨u, huA, rfl⟩
  rcases Finset.mem_image.mp hD with ⟨v, hvA, rfl⟩
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases (Finset.mem_filter.mp hx).2 with ⟨a, ha, hax⟩
  rcases (Finset.mem_filter.mp hy).2 with ⟨b, hb, hbx⟩
  have hane : a ≠ b := by
    intro hab
    subst b
    exact hne ((component_eq_of_mem G A ha).symm.trans (component_eq_of_mem G A hb))
  have habdist : G.edist a b ≤ 2 := by
    have hwalk := (SimpleGraph.Walk.cons hax (.cons hbx.symm .nil)).edist_le
    simpa using hwalk
  have haA := component_subset G A u ha
  have hbA := component_subset G A v hb
  have habadj : ((distLE G 2).induce (A : Set V)).Adj ⟨a, haA⟩ ⟨b, hbA⟩ :=
    ⟨hane, habdist⟩
  have hbcomp : b ∈ comp2 G A a :=
    Finset.mem_filter.mpr ⟨hbA, haA, hbA, habadj.reachable⟩
  apply hne
  exact (component_eq_of_mem G A ha).symm.trans
    ((component_eq_of_mem G A hbcomp).symm.trans (component_eq_of_mem G A hb))

private lemma sparse_boundary_expansion (G : SimpleGraph V) (side A : Finset V)
    (α : ℝ)
    (hexp : ∀ S ⊆ side, 2 * #S ≤ #side →
      (1 + α) * (#S : ℝ) ≤ (#(vertexBoundary G S) : ℝ))
    (hA : IsIndep G A) (hsparse : IsSparse G side A) :
    (1 + α) * (#A : ℝ) ≤ (#(vertexBoundary G A) : ℝ) := by
  classical
  let C := A.image (comp2 G A)
  have hcover : C.biUnion id = A := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_biUnion.mp hv with ⟨S, hS, hvS⟩
      rcases Finset.mem_image.mp hS with ⟨u, huA, rfl⟩
      exact component_subset G A u hvS
    · intro hv
      exact Finset.mem_biUnion.mpr
        ⟨comp2 G A v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, mem_own_component G A hv⟩
  have hbcover : C.biUnion (vertexBoundary G) = vertexBoundary G A := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_biUnion.mp hx with ⟨S, hS, hxS⟩
      rcases Finset.mem_image.mp hS with ⟨v, hvA, rfl⟩
      rcases (Finset.mem_filter.mp hxS).2 with ⟨u, huC, hux⟩
      have huA := component_subset G A v huC
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩,
        u, huA, hux⟩
      intro hxA
      exact hA u huA x hxA hux
    · intro hx
      rcases Finset.mem_filter.mp hx with ⟨hxA, u, huA, hux⟩
      refine Finset.mem_biUnion.mpr
        ⟨comp2 G A u, Finset.mem_image.mpr ⟨u, huA, rfl⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩,
        u, mem_own_component G A huA, hux⟩
      intro hxC
      exact (Finset.mem_sdiff.mp hxA).2 (component_subset G A u hxC)
  have hcard : #A = ∑ S ∈ C, #S := by
    calc
      #A = #(C.biUnion id) := congrArg Finset.card hcover.symm
      _ = ∑ S ∈ C, #S := Finset.card_biUnion (components_disjoint G A)
  have hbcard : #(vertexBoundary G A) = ∑ S ∈ C, #(vertexBoundary G S) := by
    calc
      #(vertexBoundary G A) = #(C.biUnion (vertexBoundary G)) :=
        congrArg Finset.card hbcover.symm
      _ = ∑ S ∈ C, #(vertexBoundary G S) :=
        Finset.card_biUnion (component_boundaries_disjoint G A)
  have hcardR : (#A : ℝ) = ∑ S ∈ C, (#S : ℝ) := by exact_mod_cast hcard
  have hbcardR : (#(vertexBoundary G A) : ℝ) =
      ∑ S ∈ C, (#(vertexBoundary G S) : ℝ) := by exact_mod_cast hbcard
  calc
    (1 + α) * (#A : ℝ) = ∑ S ∈ C, (1 + α) * (#S : ℝ) := by
      rw [hcardR, Finset.mul_sum]
    _ ≤ ∑ S ∈ C, (#(vertexBoundary G S) : ℝ) := by
      apply Finset.sum_le_sum
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨v, hvA, rfl⟩
      exact hexp _ ((component_subset G A v).trans hsparse.1) (hsparse.2 v hvA)
    _ = (#(vertexBoundary G A) : ℝ) := hbcardR.symm

end SparseBoundaryProof

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (O : Finset V) (α : ℝ)
    (hα : 0 < α) (hbip : IsBipartiteWrt G O) (hG : IsBipExpander G O α)
    (I : Finset V) (hI : IsIndep G I)
    (hO : IsSparse G O (I ∩ O)) (hE : IsSparse G (univ \ O) (I \ O)) :
    (2 + α) * (#I : ℝ) ≤ (Fintype.card V : ℝ) := by
  classical
  let NO := vertexBoundary G (I ∩ O)
  let NE := vertexBoundary G (I \ O)
  have hIO : IsIndep G (I ∩ O) := by
    intro u hu v hv
    exact hI u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1
  have hIE : IsIndep G (I \ O) := by
    intro u hu v hv
    exact hI u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1
  have heO : (1 + α) * (#(I ∩ O) : ℝ) ≤ (#NO : ℝ) :=
    SparseBoundaryProof.sparse_boundary_expansion G O (I ∩ O) α hG.1 hIO hO
  have heE : (1 + α) * (#(I \ O) : ℝ) ≤ (#NE : ℝ) :=
    SparseBoundaryProof.sparse_boundary_expansion G (univ \ O) (I \ O) α hG.2 hIE hE
  have hNO : ∀ x ∈ NO, x ∉ O ∧ x ∉ I := by
    intro x hx
    rcases SparseBoundaryProof.boundary_witness G (I ∩ O) hx with ⟨u, hu, hux⟩
    exact ⟨(hbip u x hux).mp (Finset.mem_inter.mp hu).2,
      fun hxI => hI u (Finset.mem_inter.mp hu).1 x hxI hux⟩
  have hNE : ∀ x ∈ NE, x ∈ O ∧ x ∉ I := by
    intro x hx
    rcases SparseBoundaryProof.boundary_witness G (I \ O) hx with ⟨u, hu, hux⟩
    refine ⟨?_, fun hxI => hI u (Finset.mem_sdiff.mp hu).1 x hxI hux⟩
    by_contra hxO
    exact (Finset.mem_sdiff.mp hu).2 ((hbip u x hux).mpr hxO)
  have hdisj : Disjoint NO NE := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (hNO x hx).1 (hNE x hy).1
  have hIdisj : Disjoint I (NO ∪ NE) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact (hNO x hy).2 hx
    · exact (hNE x hy).2 hx
  have hcardN : #I + (#NO + #NE) ≤ Fintype.card V := by
    have h := Finset.card_le_card (Finset.subset_univ (I ∪ (NO ∪ NE)))
    simpa only [Finset.card_union_of_disjoint hIdisj,
      Finset.card_union_of_disjoint hdisj, Finset.card_univ] using h
  have hcardR : (#I : ℝ) + ((#NO : ℝ) + (#NE : ℝ)) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast hcardN
  have hparts : (#(I ∩ O) : ℝ) + (#(I \ O) : ℝ) = (#I : ℝ) := by
    exact_mod_cast Finset.card_inter_add_card_sdiff I O
  rw [← hparts] at hcardR ⊢
  nlinarith [heO, heE]
