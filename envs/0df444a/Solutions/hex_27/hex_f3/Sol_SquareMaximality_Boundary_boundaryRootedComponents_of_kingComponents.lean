-- Prove2me | solution 1 for SquareMaximality.Boundary.boundaryRootedComponents_of_kingComponents
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:27:28.975349+00:00
-- url     : https://prove2.me/submissions/f903bd2c-0b6c-47a6-b753-91f5932a07a8

import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_80.hex_50.Def_SquareMaximality_Boundary_SlidingInjection
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
import Theorems.hex_f1.hex_b9.Thm_SquareMaximality_Boundary_card_encodedVacancies
import Theorems.hex_72.hex_90.Thm_SquareMaximality_Boundary_column_subset_line
import Theorems.hex_c5.hex_ee.Thm_SquareMaximality_Boundary_mem_column
import Theorems.hex_2d.hex_76.Thm_SquareMaximality_Boundary_mem_encodedVacancies
import Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
import Theorems.hex_91.hex_0a.Thm_SquareMaximality_Boundary_mem_horizontalSection
import Theorems.hex_a5.hex_78.Thm_SquareMaximality_Boundary_mem_rectangleWindow
import Theorems.hex_81.hex_a8.Thm_SquareMaximality_Boundary_mem_row
import Theorems.hex_94.hex_6d.Thm_SquareMaximality_Boundary_mem_runStarts
import Theorems.hex_5b.hex_c9.Thm_SquareMaximality_Boundary_ofNatPoint_fst
import Theorems.hex_5c.hex_e2.Thm_SquareMaximality_Boundary_ofNatPoint_mem_standardRectangle
import Theorems.hex_2e.hex_a6.Thm_SquareMaximality_Boundary_ofNatPoint_snd
import Theorems.hex_66.hex_93.Thm_SquareMaximality_Windows_mem_internalRunStarts
import Theorems.hex_5f.hex_c0.Thm_SquareMaximality_Windows_mem_intervalComponent
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
import Theorems.hex_7a.hex_82.Thm_SquareMaximality_Windows_mem_meetingWindowStarts
import Theorems.hex_fc.hex_17.Thm_SquareMaximality_Windows_mem_rightBoundaryRun
import Theorems.hex_80.hex_b6.Thm_SquareMaximality_Windows_mem_validWindowStarts
import Theorems.hex_a3.hex_bf.Thm_SquareMaximality_Windows_mem_window
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.Boundary.card_encodedVacancies
attribute [local simp] SquareMaximality.Boundary.mem_column
attribute [local simp] SquareMaximality.Boundary.mem_encodedVacancies
attribute [local simp] SquareMaximality.Boundary.mem_grid
attribute [local simp] SquareMaximality.Boundary.mem_horizontalSection
attribute [local simp] SquareMaximality.Boundary.mem_rectangleWindow
attribute [local simp] SquareMaximality.Boundary.mem_row
attribute [local simp] SquareMaximality.Boundary.mem_runStarts
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_fst
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_mem_standardRectangle
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_snd
attribute [local simp] SquareMaximality.Windows.mem_internalRunStarts
attribute [local simp] SquareMaximality.Windows.mem_intervalComponent
attribute [local simp] SquareMaximality.Windows.mem_line
attribute [local simp] SquareMaximality.Windows.mem_meetingWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_rightBoundaryRun
attribute [local simp] SquareMaximality.Windows.mem_validWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_window
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin


section
set_option autoImplicit false
namespace SquareMaximality
namespace Boundary
open Windows
private theorem point_mem_pointRunStart_component {L y : ℕ} {B : Finset ℕ}
    (hB : B ⊆ line L) (hy : y ∈ B) :
    y ∈ intervalComponent L B (pointRunStart B y) := by
  rw [mem_intervalComponent]
  exact ⟨pointRunStart_le hy, mem_line.mp (hB hy), pointRunStart_segment hy⟩
private theorem pointRunStart_eq_of_dist_le_one {B : Finset ℕ} {y z : ℕ}
    (hy : y ∈ B) (hz : z ∈ B) (hnear : Nat.dist y z ≤ 1) :
    pointRunStart B y = pointRunStart B z := by
  classical
  suffices horiented : ∀ {u v : ℕ}, u ∈ B → v ∈ B → u ≤ v →
      Nat.dist u v ≤ 1 → pointRunStart B u = pointRunStart B v by
    rcases le_total y z with hyz | hzy
    · exact horiented hy hz hyz hnear
    · exact (horiented hz hy hzy (by simpa [Nat.dist_comm] using hnear)).symm
  intro u v hu hv huv hdist
  have hv_le : v ≤ u + 1 := by
    rw [Nat.dist_eq_sub_of_le huv] at hdist
    omega
  have hstartU_candidate_v : pointRunStart B u ∈ runStartCandidates B v := by
    simp only [runStartCandidates, Finset.mem_filter, mem_line]
    refine ⟨(pointRunStart_le hu).trans huv, ?_⟩
    intro t ht
    simp only [Finset.mem_Icc] at ht
    by_cases htu : t ≤ u
    · exact pointRunStart_segment hu (by
        simp only [Finset.mem_Icc]
        exact ⟨ht.1, htu⟩)
    · have htv : t = v := by omega
      simpa [htv] using hv
  have hVU : pointRunStart B v ≤ pointRunStart B u := by
    simpa only [pointRunStart, dif_pos hv] using
      (Finset.min'_le (runStartCandidates B v) _ hstartU_candidate_v)
  have hstartV_candidate_u : pointRunStart B v ∈ runStartCandidates B u := by
    simp only [runStartCandidates, Finset.mem_filter, mem_line]
    refine ⟨hVU.trans (pointRunStart_le hu), ?_⟩
    intro t ht
    apply pointRunStart_segment hv
    simp only [Finset.mem_Icc] at ht ⊢
    exact ⟨ht.1, ht.2.trans huv⟩
  have hUV : pointRunStart B u ≤ pointRunStart B v := by
    simpa only [pointRunStart, dif_pos hu] using
      (Finset.min'_le (runStartCandidates B u) _ hstartV_candidate_u)
  exact Nat.le_antisymm hUV hVU
private theorem pointRunStart_eq_of_mem_runStarts {L a : ℕ} {B : Finset ℕ}
    (ha : a ∈ runStarts L B) : pointRunStart B a = a := by
  classical
  have hs := mem_runStarts.mp ha
  have haCandidate : a ∈ runStartCandidates B a := by
    simp only [runStartCandidates, Finset.mem_filter, mem_line]
    exact ⟨le_rfl, by simpa using hs.2.1⟩
  have hle : pointRunStart B a ≤ a := by
    simpa only [pointRunStart, dif_pos hs.2.1] using
      (Finset.min'_le (runStartCandidates B a) _ haCandidate)
  have hge : a ≤ pointRunStart B a := by
    rcases hs.2.2 with hzero | hpred
    · simp [hzero]
    · by_contra h
      have hsegment := pointRunStart_segment hs.2.1
      exact hpred (hsegment (by
        simp only [Finset.mem_Icc]
        omega))
  exact Nat.le_antisymm hle hge
@[simp] private theorem runVertexOfPoint_column {R S : ℕ} {V : Finset LatticePoint}
    (hV : V ⊆ grid R S) (p : {z // z ∈ V}) :
    (runVertexOfPoint hV p).1.1 = p.1.1 := rfl
private theorem point_mem_runVertexOfPoint_component
    {R S : ℕ} {V : Finset LatticePoint}
    (hV : V ⊆ grid R S) (p : {z // z ∈ V}) :
    p.1.2 ∈ intervalComponent S (column S V p.1.1)
      (runVertexOfPoint hV p).1.2 := by
  exact point_mem_pointRunStart_component (column_subset_line S V p.1.1)
    (point_mem_column_of_mem_grid hV p)
private theorem runVertexOfPoint_eq_of_same_column
    {R S : ℕ} {V : Finset LatticePoint}
    (hV : V ⊆ grid R S) {p q : {z // z ∈ V}}
    (hx : p.1.1 = q.1.1) (hy : Nat.dist p.1.2 q.1.2 ≤ 1) :
    runVertexOfPoint hV p = runVertexOfPoint hV q := by
  apply Subtype.ext
  change (⟨p.1.1, pointRunStart (column S V p.1.1) p.1.2⟩ : Σ _ : ℕ, ℕ) =
    ⟨q.1.1, pointRunStart (column S V q.1.1) q.1.2⟩
  rw [Sigma.mk.inj_iff, heq_iff_eq]
  refine ⟨hx, ?_⟩
  have hqColumn : q.1.2 ∈ column S V p.1.1 := by
    simpa only [hx] using point_mem_column_of_mem_grid hV q
  simpa only [hx] using pointRunStart_eq_of_dist_le_one
    (point_mem_column_of_mem_grid hV p) hqColumn hy
private theorem runVertexOfPoint_reachable_of_kingAdjacent
    {R S : ℕ} {V : Finset LatticePoint}
    (hV : V ⊆ grid R S) {p q : {z // z ∈ V}}
    (hpq : KingAdjacent p.1 q.1) :
    (fullVerticalRunGraph R S V).Reachable
      (runVertexOfPoint hV p) (runVertexOfPoint hV q) := by
  by_cases hx : p.1.1 = q.1.1
  · rw [runVertexOfPoint_eq_of_same_column hV hx hpq.2.2]
  · have hxdist : Nat.dist p.1.1 q.1.1 = 1 := by
      have hpos : 0 < Nat.dist p.1.1 q.1.1 := by
        exact Nat.pos_of_ne_zero (fun hzero => hx (Nat.eq_of_dist_eq_zero hzero))
      have hle := hpq.2.1
      omega
    have hrel : verticalRunRelation R S V
        (runVertexOfPoint hV p) (runVertexOfPoint hV q) := by
      refine ⟨hxdist, p.1.2, point_mem_runVertexOfPoint_component hV p,
        q.1.2, point_mem_runVertexOfPoint_component hV q, hpq.2.2⟩
    have hne : runVertexOfPoint hV p ≠ runVertexOfPoint hV q := by
      intro h
      exact hx (congrArg (fun z : RunVertex R S V => z.1.1) h)
    have hadj : (fullVerticalRunGraph R S V).Adj
        (runVertexOfPoint hV p) (runVertexOfPoint hV q) := by
      simp only [fullVerticalRunGraph, SimpleGraph.fromRel_adj]
      exact ⟨hne, Or.inl hrel⟩
    exact hadj.reachable
private theorem runVertexOfPoint_reachable_of_walk
    {R S : ℕ} {V : Finset LatticePoint}
    (hV : V ⊆ grid R S) {p q : {z // z ∈ V}}
    (w : (kingGraph V).Walk p q) :
    (fullVerticalRunGraph R S V).Reachable
      (runVertexOfPoint hV p) (runVertexOfPoint hV q) := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h w ih =>
      exact (runVertexOfPoint_reachable_of_kingAdjacent hV
        ((kingGraph_adj_iff _ _).mp h)).trans ih
private theorem runVertexOfPoint_reachable_of_kingReachable
    {R S : ℕ} {V : Finset LatticePoint}
    (hV : V ⊆ grid R S) {p q : {z // z ∈ V}}
    (hpq : (kingGraph V).Reachable p q) :
    (fullVerticalRunGraph R S V).Reachable
      (runVertexOfPoint hV p) (runVertexOfPoint hV q) := by
  rcases hpq with ⟨w⟩
  exact runVertexOfPoint_reachable_of_walk hV w
private theorem runVertexOfPoint_isBoundaryRoot_of_perimeter
    {R S : ℕ} {V : Finset LatticePoint}
    (hV : V ⊆ grid R S) (q : {z // z ∈ V})
    (hq : IsPerimeter R S q.1) : IsBoundaryRoot (runVertexOfPoint hV q) := by
  rcases hq with hx0 | hxR | hy0 | hyS
  · exact Or.inr (Or.inl (by simpa using hx0))
  · exact Or.inr (Or.inr (by simpa using hxR))
  · left
    left
    have hle := pointRunStart_le (point_mem_column_of_mem_grid hV q)
    change pointRunStart (column S V q.1.1) q.1.2 = 0
    omega
  · left
    right
    have hmem := point_mem_runVertexOfPoint_component hV q
    simpa [hyS] using hmem
end Boundary
end SquareMaximality
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution
    {R S : ℕ} {V : Finset LatticePoint}
    (hV : V ⊆ grid R S)
    (hperimeter : ∀ p : {z // z ∈ V}, ∃ q : {z // z ∈ V},
      IsPerimeter R S q.1 ∧ (kingGraph V).Reachable p q) :
    BoundaryRootedComponents R S V := by
  intro v
  rcases v with ⟨⟨x, a⟩, hva⟩
  have hva' := Finset.mem_sigma.mp hva
  have haRun : a ∈ runStarts S (column S V x) := hva'.2
  have haV : (x, a) ∈ V :=
    (mem_column.mp (mem_runStarts.mp haRun).2.1).2
  let p : {z // z ∈ V} := ⟨(x, a), haV⟩
  have hpRun : runVertexOfPoint hV p = ⟨⟨x, a⟩, hva⟩ := by
    apply Subtype.ext
    change (⟨x, pointRunStart (column S V x) a⟩ : Σ _ : ℕ, ℕ) = ⟨x, a⟩
    rw [Sigma.mk.inj_iff, heq_iff_eq]
    exact ⟨rfl, pointRunStart_eq_of_mem_runStarts haRun⟩
  rcases hperimeter p with ⟨q, hqPerim, hpq⟩
  refine ⟨runVertexOfPoint hV q, ?_,
    runVertexOfPoint_isBoundaryRoot_of_perimeter hV q hqPerim⟩
  rw [← hpRun]
  exact runVertexOfPoint_reachable_of_kingReachable hV hpq
end SquareMaximality.Boundary
