-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUInt.Outer.rpow_bound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T15:15:53.562254+00:00
-- url     : https://prove2.me/submissions/aced1e18-2f70-47a6-a626-4bc636e2d200

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_a9.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
import Definitions.hex_d0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePhi
import Definitions.hex_77.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableRadialCutoffWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUInt GlobalTheory.CompanionTheory.PerUInt.Outer
theorem solution (σ a b : ℝ) (hσ : 0 < σ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a ^ 2 + b ^ 2) ^ (-1 - σ / 2) * ((a ^ 2 + b ^ 2) / max |a| |b|) ≤
      |a| ^ (-((1 + σ) / 2)) * |b| ^ (-((1 + σ) / 2)) := by
  have ha' : 0 < |a| := abs_pos.mpr ha
  have hb' : 0 < |b| := abs_pos.mpr hb
  have hS : 0 < a ^ 2 + b ^ 2 := by positivity
  have hM : 0 < max |a| |b| := lt_max_of_lt_left ha'
  have hp : 0 < |a| * |b| := mul_pos ha' hb'
  have hpS : |a| * |b| ≤ a ^ 2 + b ^ 2 := by
    nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]
  have hpM : |a| * |b| ≤ (max |a| |b|) ^ 2 := by
    have h1 := le_max_left |a| |b|
    have h2 := le_max_right |a| |b|
    nlinarith
  have lhs : (a ^ 2 + b ^ 2) ^ (-1 - σ / 2) * ((a ^ 2 + b ^ 2) / max |a| |b|)
      = (a ^ 2 + b ^ 2) ^ (-σ / 2) * (max |a| |b|)⁻¹ := by
    rw [show (-1 - σ / 2) = (-σ / 2) + (-1) by ring, Real.rpow_add hS, Real.rpow_neg_one]
    field_simp
  have rhs : |a| ^ (-((1 + σ) / 2)) * |b| ^ (-((1 + σ) / 2))
      = (|a| * |b|) ^ (-σ / 2) * (|a| * |b|) ^ (-(1:ℝ) / 2) := by
    rw [← Real.mul_rpow ha'.le hb'.le, ← Real.rpow_add hp]
    congr 1; ring
  rw [lhs, rhs]
  have hM2 : (max |a| |b|)⁻¹ = ((max |a| |b|) ^ 2) ^ (-(1:ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]
    norm_num
    exact (Real.rpow_neg_one _).symm
  refine mul_le_mul (Real.rpow_le_rpow_of_nonpos hp hpS (by linarith)) ?_ (by positivity) (by positivity)
  rw [hM2]
  exact Real.rpow_le_rpow_of_nonpos hp hpM (by norm_num)
