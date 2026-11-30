-- Prove2me | solution 1 for bezdek_annulus_of_overlapTheorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:27:13.56166+00:00
-- url     : https://prove2.me/submissions/5ff05fde-accb-4ef1-9fe6-1d21b513e1de

module
public import Mathlib
public import Definitions.hex_11.hex_2c.Def_PlanksLean_Overlap_Main
public import Definitions.hex_75.hex_e2.Def_PlanksLean_Solution
public import Theorems.hex_30.hex_3b.Thm_Annulus_Plank_width_nonneg
public import Theorems.hex_47.hex_79.Thm_Annulus_bezdek_annulus_of_overlap


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators InnerProductSpace
theorem _root_.solution {c : ℝ} (hc : 0 < c)
    (hov : Annulus.OverlapTheoremWith c) :
    ∃ r : ℝ,
      0 < r ∧
      ∀ {n : ℕ}
        (u : Fin n → Plane)
        (a w : Fin n → ℝ),
        (∀ i, ‖u i‖ = 1) →
        (∀ i, 0 ≤ w i) →
        (∀ x : Plane,
          r ≤ ‖x‖ →
          ‖x‖ ≤ 1 →
          ∃ i,
            |⟪x, u i⟫_ℝ - a i| ≤ w i / 2) →
        2 ≤ ∑ i, w i := by
  classical
  obtain ⟨r, hr, hmain⟩ := Annulus.bezdek_annulus_of_overlap hc hov
  refine ⟨r, hr, fun {n} u a w hu hw hcov => ?_⟩
  let pl : Fin n → Annulus.Plank := fun i =>
    ⟨u i, hu i, a i - w i / 2, a i + w i / 2, by linarith [hw i]⟩
  have hwidth : ∀ i, (pl i).width = w i := fun i => by
    simp only [Annulus.Plank.width, pl]; ring
  have h2 := hmain (Finset.univ.image pl) (by
    intro x hx
    obtain ⟨hxD, hxr⟩ := hx
    simp only [Annulus.unitDisk, Metric.mem_closedBall, dist_zero_right, not_le] at hxD hxr
    obtain ⟨i, hi⟩ := hcov x hxr.le hxD
    simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨pl i, ⟨i, rfl⟩, ?_⟩
    simp only [Annulus.Plank.carrier, Set.mem_ofPred_eq, pl]
    constructor <;> linarith [(abs_le.1 hi).1, (abs_le.1 hi).2])
  calc (2 : ℝ) ≤ ∑ P ∈ Finset.univ.image pl, P.width := h2
    _ ≤ ∑ i, (pl i).width :=
        Finset.sum_image_le_of_nonneg (fun P _ => P.width_nonneg)
    _ = ∑ i, w i := Finset.sum_congr rfl (fun i _ => hwidth i)
