-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_integral_zonalKernel_mul_eval_a1a48df599e9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:36:45.203847+00:00
-- url     : https://prove2.me/submissions/4cf19dbe-54ba-4865-bf56-bc62f4a14302

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_24.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_ZonalPairingCalculus
import Theorems.hex_e7.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_zonalKernel_of_le_17fd7e6d2d40
import Theorems.hex_aa.hex_05.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_zonalKernel_of_ge_f295ee52c56f
import Theorems.hex_54.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_continuousOn_zonalKernel_mul_eval_42fd5ba0c5d2
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open Polynomial MeasureTheory Set
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution (H w ρ σ : ℝ[X]) (e : ℝ)
    (hw : derivative ((X ^ 2 - C 1) * w) = H - C e)
    (hρ : derivative ρ = -((X + C 1) * w)) (hσ : derivative σ = (C 1 - X) * w)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ∫ y in (-1 : ℝ)..1, zonalKernel x y * H.eval y =
      -e + (1 / 2) * (ρ.eval x - ρ.eval (-1) - σ.eval x + σ.eval 1) := by
  obtain ⟨hx1, hx2⟩ := hx
  have hcont := continuousOn_zonalKernel_mul_eval ⟨hx1, hx2⟩ H
  have hint1 : IntervalIntegrable (fun y => zonalKernel x y * H.eval y) volume (-1) x :=
    (hcont.mono (by rw [uIcc_of_le hx1.le]; exact Icc_subset_Icc le_rfl hx2.le)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun y => zonalKernel x y * H.eval y) volume x 1 :=
    (hcont.mono (by rw [uIcc_of_le hx2.le]; exact Icc_subset_Icc hx1.le le_rfl)).intervalIntegrable
  set Γ : ℝ[X] := (X ^ 2 - C 1) * w with hΓ
  have hΓe : ∀ y, Γ.eval y = (y ^ 2 - 1) * w.eval y := fun y => by simp [hΓ]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h1 : ∫ y in (-1 : ℝ)..x, zonalKernel x y * H.eval y =
      (((1 / 2) * Real.log (1 + x) - Real.log 2 + (1 / 2) * Real.log (1 - x)) *
          (Γ.eval x + e * (1 + x)) + (1 / 2) * (ρ.eval x - e * x - 2 * e * Real.log (1 - x))) -
      (((1 / 2) * Real.log (1 + x) - Real.log 2 + (1 / 2) * Real.log (1 - -1)) *
          (Γ.eval (-1) + e * (1 + -1)) +
        (1 / 2) * (ρ.eval (-1) - e * (-1) - 2 * e * Real.log (1 - -1))) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y =>
      ((1 / 2) * Real.log (1 + x) - Real.log 2 + (1 / 2) * Real.log (1 - y)) *
          (Γ.eval y + e * (1 + y)) + (1 / 2) * (ρ.eval y - e * y - 2 * e * Real.log (1 - y)))
      ?_ hint1
    intro y hy
    rw [uIcc_of_le hx1.le] at hy
    obtain ⟨hy1, hy2⟩ := hy
    have hy3 : 0 < 1 - y := by linarith
    have hL : HasDerivAt (fun y => Real.log (1 - y)) (-1 / (1 - y)) y := by
      exact ((hasDerivAt_id y).const_sub 1).log hy3.ne'
    have hk : HasDerivAt (fun y => (1 / 2) * Real.log (1 + x) - Real.log 2 +
        (1 / 2) * Real.log (1 - y)) ((1 / 2) * (-1 / (1 - y))) y :=
      (hL.const_mul (1 / 2)).const_add _
    have hP : HasDerivAt (fun y => Γ.eval y + e * (1 + y)) (Γ.derivative.eval y + e * 1) y :=
      (Γ.hasDerivAt y).add (((hasDerivAt_id y).const_add 1).const_mul e)
    have hQ : HasDerivAt (fun y => (1 / 2) * (ρ.eval y - e * y - 2 * e * Real.log (1 - y)))
        ((1 / 2) * (ρ.derivative.eval y - e * 1 - 2 * e * (-1 / (1 - y)))) y :=
      (((ρ.hasDerivAt y).sub ((hasDerivAt_id y).const_mul e)).sub (hL.const_mul (2 * e))).const_mul
        (1 / 2)
    refine ((hk.mul hP).add hQ).congr_deriv ?_
    rw [zonalKernel_of_le hx1 (by linarith) hy2, hw, hρ]
    simp only [eval_sub, eval_neg, eval_mul, eval_add, eval_C, eval_X, hΓe]
    field_simp
    ring
  have h2 : ∫ y in x..1, zonalKernel x y * H.eval y =
      (-(((1 / 2) * Real.log (1 - x) - Real.log 2 + (1 / 2) * Real.log (1 + 1)) *
          (-Γ.eval 1 + e * (1 - 1))) +
        (1 / 2) * (σ.eval 1 + 2 * e * Real.log (1 + 1) - e * 1)) -
      (-(((1 / 2) * Real.log (1 - x) - Real.log 2 + (1 / 2) * Real.log (1 + x)) *
          (-Γ.eval x + e * (1 - x))) +
        (1 / 2) * (σ.eval x + 2 * e * Real.log (1 + x) - e * x)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y =>
      -(((1 / 2) * Real.log (1 - x) - Real.log 2 + (1 / 2) * Real.log (1 + y)) *
          (-Γ.eval y + e * (1 - y))) + (1 / 2) * (σ.eval y + 2 * e * Real.log (1 + y) - e * y))
      ?_ hint2
    intro y hy
    rw [uIcc_of_le hx2.le] at hy
    obtain ⟨hy1, hy2⟩ := hy
    have hy3 : 0 < 1 + y := by linarith
    have hL : HasDerivAt (fun y => Real.log (1 + y)) (1 / (1 + y)) y := by
      exact ((hasDerivAt_id y).const_add 1).log hy3.ne'
    have hk : HasDerivAt (fun y => (1 / 2) * Real.log (1 - x) - Real.log 2 +
        (1 / 2) * Real.log (1 + y)) ((1 / 2) * (1 / (1 + y))) y :=
      (hL.const_mul (1 / 2)).const_add _
    have hP : HasDerivAt (fun y => -Γ.eval y + e * (1 - y)) (-Γ.derivative.eval y + e * (-1)) y :=
      (Γ.hasDerivAt y).neg.add (((hasDerivAt_id y).const_sub 1).const_mul e)
    have hQ : HasDerivAt (fun y => (1 / 2) * (σ.eval y + 2 * e * Real.log (1 + y) - e * y))
        ((1 / 2) * (σ.derivative.eval y + 2 * e * (1 / (1 + y)) - e * 1)) y :=
      (((σ.hasDerivAt y).add (hL.const_mul (2 * e))).sub ((hasDerivAt_id y).const_mul e)).const_mul
        (1 / 2)
    refine ((hk.mul hP).neg.add hQ).congr_deriv ?_
    rw [zonalKernel_of_ge hx2 (by linarith) hy1, hw, hσ]
    simp only [eval_sub, eval_mul, eval_C, eval_X, hΓe]
    field_simp
    ring
  rw [h1, h2]
  simp only [hΓe]
  norm_num
  ring
end GroundTheory.Heights₂.Heights.FlagBundles
