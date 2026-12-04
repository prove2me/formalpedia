-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.Sup.final_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:53:24.380343+00:00
-- url     : https://prove2.me/submissions/d7b7944f-c304-4f19-87f8-622ce9652c2d

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_70.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_CoordWeak
import Definitions.hex_ba.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaFunctionArchimedeanFrameStatement
import Definitions.hex_d7.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ThetaMultiplierQuadraticCharacterStatement
import Definitions.hex_be.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueUniqueBaseChangeStatement
import Definitions.hex_34.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFullTorsionNumberFieldStatement
import Definitions.hex_bc.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueIntegralStatement
import Definitions.hex_74.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNormStatement
import Definitions.hex_2c.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionEvenBoundStatement
import Definitions.hex_11.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsThetaSupBoundLogMean
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Sup
namespace GlobalTheory.CompanionTheory.Ar.Sl.Sup
theorem _root_.solution (C₀ C : ℝ) (hC₀ : 0 ≤ C₀) (hC : 0 < C) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (g : ℕ) (Φ : ℝ), 1 ≤ g → 0 ≤ Φ →
    (g : ℝ) * (Real.log 2 + 1 / 2 * Real.log (1 + C * (Φ + (g : ℝ) ^ 2 * Real.log (2 * g)))) +
      C₀ * g * Real.log (2 * g) + 1 ≤ C' * g * Real.log (2 + g + Φ) := by
  have hB : 0 ≤ Real.log (1 + 3 * C) := Real.log_nonneg (by linarith)
  refine ⟨1 + 1 / 2 * (Real.log (1 + 3 * C) + 3) + 2 * C₀ + 1, by positivity, ?_⟩
  intro g Φ hg hΦ
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  set x : ℝ := 2 + g + Φ with hx
  have hx3 : 3 ≤ x := by rw [hx]; linarith
  have hx0 : 0 < x := by linarith
  set Λ : ℝ := Real.log x with hΛ
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ, Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9
    linarith
  have h2 : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) (by linarith)
  have h2g0 : 0 ≤ Real.log (2 * g) := Real.log_nonneg (by linarith)
  have h2g : Real.log (2 * g) ≤ 2 * Λ := by
    have : Real.log (2 * g) ≤ Real.log (x ^ 2) := Real.log_le_log (by linarith) (by
      have : (g : ℝ) ≤ x := by rw [hx]; linarith
      nlinarith)
    rwa [Real.log_pow] at this
  have h2g' : Real.log (2 * g) ≤ 2 * x := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * g by linarith)
    have h : (g : ℝ) ≤ x := by rw [hx]; linarith
    linarith
  have hgx : (g : ℝ) ≤ x := by rw [hx]; linarith
  have hΦx : Φ ≤ x := by rw [hx]; linarith
  have hx1 : x ≤ x ^ 3 := by nlinarith [mul_self_nonneg (x - 1), sq_nonneg x]
  have hx3' : 1 ≤ x ^ 3 := by linarith
  have hgg : (g : ℝ) ^ 2 * Real.log (2 * g) ≤ 2 * x ^ 3 := by
    have h1 : (g : ℝ) ^ 2 ≤ x ^ 2 := by gcongr
    calc (g : ℝ) ^ 2 * Real.log (2 * g) ≤ x ^ 2 * (2 * x) := by gcongr
      _ = 2 * x ^ 3 := by ring
  have hin : 1 + C * (Φ + (g : ℝ) ^ 2 * Real.log (2 * g)) ≤ (1 + 3 * C) * x ^ 3 := by
    have : C * (Φ + (g : ℝ) ^ 2 * Real.log (2 * g)) ≤ C * (3 * x ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      linarith
    nlinarith
  have hpos : 0 < 1 + C * (Φ + (g : ℝ) ^ 2 * Real.log (2 * g)) := by positivity
  have hlog : Real.log (1 + C * (Φ + (g : ℝ) ^ 2 * Real.log (2 * g))) ≤ (Real.log (1 + 3 * C) + 3) * Λ := by
    have h1 := Real.log_le_log hpos hin
    have e : Real.log ((1 + 3 * C) * x ^ 3) = Real.log (1 + 3 * C) + 3 * Λ := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      rfl
    rw [e] at h1
    nlinarith
  have hgΛ : 1 ≤ (g : ℝ) * Λ := by nlinarith
  have e1 : (g : ℝ) * (Real.log 2 + 1 / 2 * Real.log (1 + C * (Φ + (g : ℝ) ^ 2 * Real.log (2 * g)))) ≤
      (g : ℝ) * (Λ + 1 / 2 * ((Real.log (1 + 3 * C) + 3) * Λ)) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith
  have e2 : C₀ * g * Real.log (2 * g) ≤ C₀ * g * (2 * Λ) := by
    apply mul_le_mul_of_nonneg_left h2g (by positivity)
  have : (1 + 1 / 2 * (Real.log (1 + 3 * C) + 3) + 2 * C₀ + 1) * g * Λ =
      (g : ℝ) * (Λ + 1 / 2 * ((Real.log (1 + 3 * C) + 3) * Λ)) + C₀ * g * (2 * Λ) + (g : ℝ) * Λ := by ring
  rw [this]
  linarith
end GlobalTheory.CompanionTheory.Ar.Sl.Sup
