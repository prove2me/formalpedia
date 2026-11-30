-- Prove2me | solution 1 for Formalism.MainNotions.S.eF_nonneg_and_le_exp_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:46:40.055322+00:00
-- url     : https://prove2.me/submissions/4a7efac0-b39f-40df-8aed-98e69687b5d7

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Theorems.hex_e7.hex_c2.Thm_Formalism_MainNotions_S_five_le_k
import Theorems.hex_36.hex_98.Thm_Formalism_MainNotions_S_one_le_log_of_five_le
import Theorems.hex_1f.hex_fa.Thm_Formalism_MainNotions_S_one_le_f
import Theorems.hex_77.hex_71.Thm_Formalism_MainNotions_S_k_le_r
import Theorems.hex_9e.hex_44.Thm_Formalism_MainNotions_S_gamOf_eq
import Theorems.hex_be.hex_f3.Thm_Formalism_MainNotions_S_logGam_ge
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_64.hex_73.Thm_Formalism_MainNotions_five_le_k


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.S
theorem _root_.solution (C0 C' Cl Cg cb Cu cT CT c7 y : ℝ) (h1 : 1 ≤ C0) (hc7 : 0 < c7)
    (hh : AdmissibleBoundsFromSource.hyp D L C0 C' Cl Cg cb Cu cT CT) (hy1 : 1 ≤ y) (hy : L.sc.L = y ^ 8)
    (hA : (2 * C0 + 2) * Real.exp (-(L.CGam * y ^ 8)) ≤ Real.exp (-(2 * y)))
    (hB : y ≤ c7 * (8 * (L.CGam * y ^ 8))) :
    0 ≤ FrobeniusProjectedBounds.eF D C0 ∧ L.sc.b ^ (-(6 : ℝ)) ≤ Real.exp (-y) ∧
    Real.exp (-(c7 * (D.R.r : ℝ) * (D.R.f : ℝ) * Real.log (D.R.r : ℝ))) ≤ Real.exp (-y) ∧
    Real.sqrt (FrobeniusProjectedBounds.eF D C0) ≤ Real.exp (-y) := by
  have hG : FrobeniusProjectedBounds.Gam D = Real.exp (L.CGam * (D.R.m : ℝ) ^ 5 * D.R.f * L.sc.L) := (gamOf_eq L D.u₀).symm
  set Λ : ℝ := L.CGam * (D.R.m : ℝ) ^ 5 * D.R.f * L.sc.L with hΛ
  have hΛ1 : L.CGam * y ^ 8 ≤ Λ := by rw [← hy]; exact logGam_ge L
  have hy0 : 0 ≤ y := by linarith
  have hc0 : 0 ≤ L.CGam * y ^ 8 := mul_nonneg L.CGam_pos.le (by positivity)
  have h8 : 8 * L.CGam ≤ C' := hh.2.1.1
  have hk : C' * (D.R.m : ℝ) ^ 5 * D.R.f * L.sc.L ≤ D.R.k := hh.2.1.2.1
  have hmfL : 0 ≤ (D.R.m : ℝ) ^ 5 * D.R.f * L.sc.L := by rw [hy]; positivity
  have hk8 : 8 * Λ ≤ D.R.k := by
    have : 8 * L.CGam * ((D.R.m : ℝ) ^ 5 * D.R.f * L.sc.L) ≤ C' * ((D.R.m : ℝ) ^ 5 * D.R.f * L.sc.L) :=
      mul_le_mul_of_nonneg_right h8 hmfL
    rw [hΛ]; linarith
  have hk5 := five_le_k (D := D)
  have hf1 := one_le_f (D := D)
  have hkr := k_le_r (D := D)
  have hlk : 1 ≤ Real.log (D.R.k : ℝ) := one_le_log_of_five_le hk5
  have hlr : 1 ≤ Real.log (D.R.r : ℝ) := one_le_log_of_five_le (le_trans hk5 hkr)
  have hkfl : (D.R.k : ℝ) ≤ (D.R.k : ℝ) * D.R.f * Real.log (D.R.k : ℝ) := by
    have : (D.R.k : ℝ) ≤ (D.R.k : ℝ) * D.R.f := le_mul_of_one_le_right (by linarith) hf1
    exact le_trans this (le_mul_of_one_le_right (by nlinarith) hlk)
  have hrfl : (D.R.k : ℝ) ≤ (D.R.r : ℝ) * D.R.f * Real.log (D.R.r : ℝ) := by
    have : (D.R.r : ℝ) ≤ (D.R.r : ℝ) * D.R.f := le_mul_of_one_le_right (by linarith) hf1
    exact le_trans hkr (le_trans this (le_mul_of_one_le_right (by nlinarith) hlr))
  have he : FrobeniusProjectedBounds.eF D C0 ≤ Real.exp (-(2 * y)) := by
    unfold FrobeniusProjectedBounds.eF FrobeniusProjectedBounds.kR FrobeniusProjectedBounds.fR
    rw [hG]
    have e1 : 2 * C0 / Real.exp Λ = 2 * C0 * Real.exp (-Λ) := by rw [Real.exp_neg]; rfl
    have e2 : Real.exp (-Λ) ≤ Real.exp (-(L.CGam * y ^ 8)) := Real.exp_le_exp.2 (by linarith)
    have e3 : Real.exp (-((D.R.k : ℝ) * D.R.f * Real.log (D.R.k : ℝ))) ≤ Real.exp (-(L.CGam * y ^ 8)) :=
      Real.exp_le_exp.2 (by linarith)
    rw [e1]
    have e4 : 2 * C0 * Real.exp (-Λ) ≤ 2 * C0 * Real.exp (-(L.CGam * y ^ 8)) :=
      mul_le_mul_of_nonneg_left e2 (by linarith)
    linarith
  have he0 : 0 ≤ FrobeniusProjectedBounds.eF D C0 := by
    unfold FrobeniusProjectedBounds.eF
    rw [hG]
    positivity
  refine ⟨he0, ?_, ?_, ?_⟩
  · have : L.sc.b ^ (-(6 : ℝ)) = Real.exp (L.sc.L * (-(6 : ℝ))) := by
      unfold Scale.b; rw [← Real.exp_mul]
    rw [this]
    apply Real.exp_le_exp.2
    rw [hy]
    have : y ≤ y ^ 8 := by
      calc y = y ^ 1 := (pow_one y).symm
        _ ≤ y ^ 8 := pow_le_pow_right₀ hy1 (by norm_num)
    nlinarith
  · apply Real.exp_le_exp.2
    have : c7 * (8 * (L.CGam * y ^ 8)) ≤ c7 * ((D.R.r : ℝ) * D.R.f * Real.log (D.R.r : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hc7.le
    nlinarith
  · have h2 : Real.exp (-(2 * y)) = Real.exp (-y) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc Real.sqrt (FrobeniusProjectedBounds.eF D C0) ≤ Real.sqrt (Real.exp (-y) ^ 2) := Real.sqrt_le_sqrt (by rw [← h2]; exact he)
      _ = Real.exp (-y) := Real.sqrt_sq (Real.exp_pos _).le
end Formalism.MainNotions.S
