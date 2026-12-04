-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.Sup.Ef_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:52:05.000486+00:00
-- url     : https://prove2.me/submissions/69452ae4-11e2-49e8-86a8-61e26d21b593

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
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
theorem _root_.solution {g : ℕ} (C₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Ef g C₀ ρ ≤ (Real.pi / 96 * (ρ ^ 2)⁻¹ - Ef g C₀ ρ) +
      (2 * (C₀ * g * Real.log (2 * g)) + 96 / Real.pi * (g : ℝ) ^ 2) := by
  have hpi := Real.pi_pos
  set t : ℝ := 1 / ρ with ht
  have ht0 : 0 < t := by positivity
  have hl : Real.log (1 + t) ≤ t := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith)
    linarith
  have hsq : (ρ ^ 2)⁻¹ = t ^ 2 := by rw [ht]; field_simp
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have key : 2 * (g : ℝ) * t ≤ Real.pi / 96 * t ^ 2 + 96 / Real.pi * (g : ℝ) ^ 2 := by
    have h : 0 ≤ (Real.pi / 96 * t - g) ^ 2 * (96 / Real.pi) := by positivity
    have e : (Real.pi / 96 * t - g) ^ 2 * (96 / Real.pi) =
        Real.pi / 96 * t ^ 2 + 96 / Real.pi * (g : ℝ) ^ 2 - 2 * g * t := by
      field_simp
      ring
    linarith
  have h2 : 2 * (g : ℝ) * Real.log (1 + t) ≤ 2 * g * t := by
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  rw [hsq]
  unfold Ef
  rw [← ht]
  linarith
end GlobalTheory.CompanionTheory.Ar.Sl.Sup
