-- Prove2me | solution 1 for RoughSurfaceScattering.tsp_layer_stability_lower
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:47:43.437354+00:00
-- url     : https://prove2.me/submissions/c29397bc-ea60-4af5-88fb-ccd695e42726
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_dc.hex_cd.Thm_RoughSurfaceScattering_mop_bounded_inverse_holder
import Theorems.hex_e5.hex_55.Thm_RoughSurfaceScattering_layer_potential_h1_bound_lower
import Theorems.hex_ab.hex_96.Thm_RoughSurfaceScattering_layer_ansatz_tsp_limits

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (D0 : Set R2)
    (hD0 : IsOpen D0) (hb : Bornology.IsBounded D0) (hsub : D0 ⊆ Dminus f) :
    ∃ C : ℝ, ∀ (d1 d2 : ℝ → ℂ), IsBC1AlphaGam f α d1 → IsBC0AlphaGam f α d2 →
      ∃ up um : R2 → ℂ, IsTSPSolution f kp km μ d1 d2 up um ∧
      h1Norm D0 um ≤ ENNReal.ofReal (C * (holderNorm1 f α d1 + holderNorm0 f α d2)) := by
  set hm := finf f - 1
  set hp := fsup f + 1
  have hhm : hm < finf f := by simp [hm]
  have hhp : fsup f < hp := by simp [hp]
  obtain ⟨CB, hB⟩ := layer_potential_h1_bound_lower f hf km μ hpar.2.1 hpar.2.2.1 α hα0 hα1 hp hhp
    D0 hD0 hb hsub
  obtain ⟨CA, hA⟩ := mop_bounded_inverse_holder f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp
  have hopen : IsOpen (Dminus f) := by
    have hc : Continuous fun x : R2 => x 0 := by fun_prop
    have hc1 : Continuous fun x : R2 => x 1 := by fun_prop
    exact isOpen_lt hc1 (hf.1.continuous.comp hc)
  have h0 : ∀ {E : Type} [NormedAddCommGroup E] (g : ℝ → E), 0 ≤ holderNorm0 f α g := by
    intro E _ g
    exact add_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)
      (Real.iSup_nonneg fun _ => div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  have h1 : ∀ g : ℝ → ℂ, 0 ≤ holderNorm1 f α g := fun g =>
    add_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _) (h0 _)
  refine ⟨max CB 0 * max CA 0, fun d1 d2 hd1 hd2 => ?_⟩
  obtain ⟨φ, ψ, hφ, hψ, hM, hbd⟩ := hA d1 d2 hd1 hd2
  refine ⟨_, _, layer_ansatz_tsp_limits f hf kp km μ hpar α hα0 hα1 hm hp hhm hhp d1 d2 φ ψ hφ hψ hM,
    ?_⟩
  set P : R2 → ℂ := fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x)
  have hcong : h1Norm D0 (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x +
      singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2)))) = h1Norm D0 P := by
    unfold h1Norm
    congr 1
    refine setLIntegral_congr_fun hD0.measurableSet (fun x hx => ?_)
    have hxD : x ∈ Dminus f := hsub hx
    have heq : (fun y : R2 => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ y +
        singleLayer f km hp (-1) ψ y + (if y 1 < f (y 0) then 0 else -(φ (y 0) / 2)))) =ᶠ[𝓝 x] P := by
      filter_upwards [hopen.mem_nhds hxD] with y hy
      have hy' : y 1 < f (y 0) := hy
      simp [P, hy']
    rw [heq.fderiv_eq]
    have hv := heq.eq_of_nhds
    simp only at hv ⊢
    rw [hv]
  rw [hcong]
  refine le_trans (hB φ ψ hφ hψ) (ENNReal.ofReal_le_ofReal ?_)
  have hHφ : 0 ≤ holderNorm1 f α φ + holderNorm0 f α ψ := add_nonneg (h1 _) (h0 _)
  have hHd : 0 ≤ holderNorm1 f α d1 + holderNorm0 f α d2 := add_nonneg (h1 _) (h0 _)
  calc CB * (holderNorm1 f α φ + holderNorm0 f α ψ)
      ≤ max CB 0 * (holderNorm1 f α φ + holderNorm0 f α ψ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hHφ
    _ ≤ max CB 0 * (max CA 0 * (holderNorm1 f α d1 + holderNorm0 f α d2)) :=
        mul_le_mul_of_nonneg_left (le_trans hbd (mul_le_mul_of_nonneg_right (le_max_left _ _) hHd))
          (le_max_right _ _)
    _ = _ := by ring
