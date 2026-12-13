-- Prove2me | solution 1 for KLP2012.Bridges.compactSmoothJetBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:49:54.225888+00:00
-- url     : https://prove2.me/submissions/c842fef2-3ea8-48b7-aea4-aeb7bd260ae5

import Mathlib
open Set
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

private theorem global_compact_bound (f : ℝ → ℝ) (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ B≥(0:ℝ),∀ y,‖f y‖≤B := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro y
  by_cases h : y∈tsupport f
  · exact (hM y h).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport h,norm_zero]
    exact le_max_left _ _

theorem solution (f : ℝ → ℝ) (hC : ContDiff ℝ 2 f) (hSupport : HasCompactSupport f)
    (R : ℝ) :
    ∃ M L R' : ℝ,
      0≤M ∧ 0≤L ∧ max 0 R < R' ∧ (∀ x,‖deriv f x‖≤M) ∧
      (∀ y z : ℝ,‖deriv f y-deriv f z‖≤L*‖y-z‖) ∧
      (∀ y≥R',f y=0) := by
  have hD : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n:=1)).1 hC |>.2.2
  have hD2 : Continuous (deriv (deriv f)) := (contDiff_one_iff_deriv.1 hD).2
  obtain ⟨M,hM,hM'⟩ := global_compact_bound (deriv f) hD.continuous hSupport.deriv
  obtain ⟨L,hL,hL'⟩ := global_compact_bound (deriv (deriv f)) hD2 hSupport.deriv.deriv
  obtain ⟨a,ha⟩ := hSupport.bddAbove
  let R' := max (max 0 R) a+1
  refine ⟨M,L,R',hM,hL,by dsimp [R']; linarith [le_max_left (max 0 R) a],hM',?_,?_⟩
  · intro y z
    apply Convex.norm_image_sub_le_of_norm_deriv_le
      (s:=univ) (fun z _=>(hD.differentiable one_ne_zero).differentiableAt)
      (fun r _=>hL' r) convex_univ (mem_univ _) (mem_univ _)
  · intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    have h := ha hx
    dsimp [R'] at hy
    linarith [le_max_right (max 0 R) a]
