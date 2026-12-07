-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSPlane.integrable_mul_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:21.476308+00:00
-- url     : https://prove2.me/submissions/43cc0b5a-0d6c-4236-937f-59cedc463988

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_29.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerPureTensorFormula
import Definitions.hex_c5.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLocalTateIntegral
import Definitions.hex_71.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergSeventhOfSecond
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_27.hex_d2.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_right
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R Ad3.SchwartzSpaceL2
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RSPlane
theorem _root_.solution {ψ : AddChar F Circle} (hψ : Continuous ψ) {g : F → ℂ}
    (hg : g ∈ schwartzBruhat F) (y : F) :
    Integrable (fun x => g x * (ψ (x * y) : ℂ)) (selfDualMeasure ψ) := by
  refine Continuous.integrable_of_hasCompactSupport
    (hg.1.continuous.mul ?_) hg.2.mul_right
  exact continuous_induced_dom.comp (hψ.comp (continuous_id.mul continuous_const))
end GlobalTheory.CompanionTheory.RSPlane
