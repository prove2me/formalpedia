-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFTempered.rpow_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:54:29.023481+00:00
-- url     : https://prove2.me/submissions/f98e64c9-9e50-48a8-94bf-f2b1d2ec5e22

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Definitions.hex_98.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegion
import Definitions.hex_55.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaRegionMeasureBound
import Definitions.hex_d8.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeometricSumBelowThreshold
import Definitions.hex_98.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalTorusIntegralIdentity
import Definitions.hex_be.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFourierTransformIdentity
import Definitions.hex_5a.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionTranslation
import Definitions.hex_dc.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalWhittakerCharacter
import Definitions.hex_7c.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalWhittakerCentral
import Definitions.hex_20.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalWhittakerSmooth
import Definitions.hex_6f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionSupport
import Definitions.hex_b3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerIwasawaGrowthBound
import Definitions.hex_27.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDoubleIntegralIdentity
import Definitions.hex_6e.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalTorusReduction
import Definitions.hex_39.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL3LiftedWhittaker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFTempered
namespace GlobalTheory.CompanionTheory.LFTempered
theorem _root_.solution (e : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a * b) ^ (1 / 2 : ℝ) * (a ^ e * b ^ (-(1 / 2) : ℝ)) = a ^ (1 / 2 + e) := by
  rw [Real.mul_rpow ha.le hb.le, Real.rpow_neg hb.le, Real.rpow_add ha]
  have hb' : b ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  field_simp
end GlobalTheory.CompanionTheory.LFTempered
