-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.NForm.hermForm_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:29:00.595552+00:00
-- url     : https://prove2.me/submissions/5f4f5e2c-a927-4e31-b744-46be1f4290f0

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_5b.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_KernelsMatrix
import Definitions.hex_8e.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_AssemblyAnalytic
import Definitions.hex_84.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Assembly
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFundamentalDomainMeanNormSqThetaChar
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_1e.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_CoordSiegel
import Definitions.hex_74.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsSymplecticBasisPrincipalPolarizationStatement
import Definitions.hex_c9.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HermitianFormPeriodMatrixNormalFormStatement
import Definitions.hex_c6.hex_94.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealPartGramInSymplecticGroupStatement
import Definitions.hex_49.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SemicharacterThetaCharacteristicStatement
import Definitions.hex_d1.hex_da.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionCanonicalMultiplierStatement
import Definitions.hex_90.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionCanonicalFormStatement
import Definitions.hex_a8.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaNormInPeriodCoordinatesStatement
import Definitions.hex_93.hex_35.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaZeroDivisorJetBoundStatement
import Definitions.hex_e3.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionEvenBound
import Theorems.hex_90.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_NForm_hermForm_zsmul_left
import Theorems.hex_5b.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_NForm_hermForm_zsmul_right
import Theorems.hex_a7.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_NForm_hermForm_sum_left
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_NForm_hermForm_sum_right
import Theorems.hex_7c.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_NformRed_hermForm_sum_left
import Theorems.hex_d3.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_NformRed_hermForm_sum_right
import Theorems.hex_ae.hex_c8.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_hermForm_sum_left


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.NForm
namespace GlobalTheory.CompanionTheory.Ar.NForm
theorem _root_.solution {g : ℕ} {J : Type} [Fintype J] (Hm : Matrix (Fin g) (Fin g) ℂ) (v : J → Fin g → ℂ)
    (m n : J → ℤ) :
    hermForm Hm (∑ α, m α • v α) (∑ β, n β • v β) =
      ∑ α, ∑ β, ((m α * n β : ℤ) : ℂ) * hermForm Hm (v α) (v β) := by
  rw [hermForm_sum_left]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [hermForm_sum_right]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [hermForm_zsmul_left, hermForm_zsmul_right]
  push_cast
  ring
end GlobalTheory.CompanionTheory.Ar.NForm
