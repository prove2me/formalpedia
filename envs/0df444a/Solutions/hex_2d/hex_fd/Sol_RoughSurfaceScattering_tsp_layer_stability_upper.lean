-- Prove2me | solution 1 for RoughSurfaceScattering.tsp_layer_stability_upper
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:44:29.978168+00:00
-- url     : https://prove2.me/submissions/6a9a9518-8512-4e8e-ae71-d9c9345bf4f0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_f1.hex_76.Thm_RoughSurfaceScattering_mop_bounded_inverse
import Theorems.hex_20.hex_6c.Thm_RoughSurfaceScattering_layer_potential_local_bound
import Theorems.hex_ab.hex_96.Thm_RoughSurfaceScattering_layer_ansatz_tsp_limits

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (x0 : R2) (hx0 : x0 ∈ Dplus f) :
    ∃ r > (0 : ℝ), Metric.closedBall x0 r ⊆ Dplus f ∧ ∃ C : ℝ,
    ∀ (d1 d2 : ℝ → ℂ), IsBC1AlphaGam f α d1 → IsBC0AlphaGam f α d2 →
      ∃ up um : R2 → ℂ, IsTSPSolution f kp km μ d1 d2 up um ∧
      ∀ x ∈ Metric.closedBall x0 r,
        ‖up x‖ ≤ C * (holderNorm1 f α d1 + holderNorm0 f α d2) ∧
        ‖fderiv ℝ up x‖ ≤ C * (holderNorm1 f α d1 + holderNorm0 f α d2) := by
  set hm := finf f - 1
  set hp := fsup f + 1
  have hhm : hm < finf f := by simp [hm]
  have hhp : fsup f < hp := by simp [hp]
  obtain ⟨r, hr, hball, CB, hB⟩ :=
    layer_potential_local_bound f hf kp hpar.1 α hα0 hα1 hm hhm x0 hx0
  obtain ⟨CA, hA⟩ := mop_bounded_inverse f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp
  have hopen : IsOpen (Dplus f) := by
    have hc : Continuous fun x : R2 => x 0 := by fun_prop
    have hc1 : Continuous fun x : R2 => x 1 := by fun_prop
    exact isOpen_lt (hf.1.continuous.comp hc) hc1
  refine ⟨r, hr, hball, max CB 0 * max CA 0, fun d1 d2 hd1 hd2 => ?_⟩
  obtain ⟨φ, ψ, hφ, hψ, hM, hbd⟩ := hA d1 d2 hd1 hd2
  set P : R2 → ℂ := fun y => doubleLayer f kp hm 1 φ y + singleLayer f kp hm 1 ψ y with hP
  refine ⟨_, _, layer_ansatz_tsp_limits f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp d1 d2 φ ψ hφ hψ hM,
    fun x hx => ?_⟩
  have hsφ : 0 ≤ supNormGam φ := Real.iSup_nonneg fun _ => norm_nonneg _
  have hsψ : 0 ≤ supNormGam ψ := Real.iSup_nonneg fun _ => norm_nonneg _
  have hH : 0 ≤ holderNorm1 f α d1 + holderNorm0 f α d2 := by
    have h0 : ∀ {E : Type} [NormedAddCommGroup E] (g : ℝ → E), 0 ≤ holderNorm0 f α g := by
      intro E _ g
      exact add_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)
        (Real.iSup_nonneg fun _ => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
    exact add_nonneg (add_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _) (h0 _)) (h0 _)
  have hS : supNormGam φ + supNormGam ψ ≤ max CA 0 * (holderNorm1 f α d1 + holderNorm0 f α d2) :=
    le_trans hbd (mul_le_mul_of_nonneg_right (le_max_left _ _) hH)
  have key : ∀ v : ℝ, 0 ≤ v → v ≤ CB * (supNormGam φ + supNormGam ψ) →
      v ≤ max CB 0 * max CA 0 * (holderNorm1 f α d1 + holderNorm0 f α d2) := by
    intro v hv0 hv
    calc v ≤ CB * (supNormGam φ + supNormGam ψ) := hv
      _ ≤ max CB 0 * (supNormGam φ + supNormGam ψ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hsφ hsψ)
      _ ≤ max CB 0 * (max CA 0 * (holderNorm1 f α d1 + holderNorm0 f α d2)) :=
          mul_le_mul_of_nonneg_left hS (le_max_right _ _)
      _ = _ := by ring
  have hxD : x ∈ Dplus f := hball hx
  have hx' : f (x 0) < x 1 := hxD
  have heq : (fun y : R2 => doubleLayer f kp hm 1 φ y + singleLayer f kp hm 1 ψ y +
      (if f (y 0) < y 1 then 0 else φ (y 0) / 2)) =ᶠ[𝓝 x] P := by
    filter_upwards [hopen.mem_nhds hxD] with y hy
    have hy' : f (y 0) < y 1 := hy
    simp [P, hy']
  obtain ⟨b1, b2⟩ := hB φ ψ hφ hψ x hx
  constructor
  · rw [heq.eq_of_nhds]; exact key _ (norm_nonneg _) b1
  · rw [heq.fderiv_eq]; exact key _ (norm_nonneg _) b2
