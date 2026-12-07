-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSFT.Assemble.sup_apply_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:36:54.020059+00:00
-- url     : https://prove2.me/submissions/c659dfcf-d681-4be2-aba2-c7a00af173b6

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_74.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneDim
import Definitions.hex_8f.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMixedToEuclideanConjSqRat
import Definitions.hex_f5.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoeAbsNormUnitsPrimeIdealUnit
import Definitions.hex_18.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFourierCosetIndValBall
import Definitions.hex_25.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SymplecticFourierGaussian
import Theorems.hex_67.hex_8e.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_of_ne
import Theorems.hex_6d.hex_78.Thm_GroundTheory_LocalField_IsUnramified_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 vecAt awayIntegral awayBox)
open GroundTheory.Automorphic.GJMatrix (cosetInd localTensor localFourierPi localMeasurePi)
open Ad3 Ad3.R GlobalTheory.CompanionTheory.RSFT
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap nonZeroDivisors Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSFT GlobalTheory.CompanionTheory.RSFT.Assemble
namespace GlobalTheory.CompanionTheory.RSFT.Assemble
theorem _root_.solution (S : Finset Pl) (a : ∀ v : S, Qv v.1) {w : Pl} (hw : w ∉ S) : (sup S a) w = 0 := by
  have : (sup S a) w = ∑ u : S, (finiteAdeleSingleAdd u.1 (a u)) w := by
    rw [sup]
    exact map_sum (adeleAt w) _ _
  rw [this]
  refine Finset.sum_eq_zero fun u _ => finiteAdeleSingleAdd_apply_of_ne (fun h => hw (by rw [h]; exact u.2)) _
end GlobalTheory.CompanionTheory.RSFT.Assemble
