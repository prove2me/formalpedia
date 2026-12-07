-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwaHaar.measurable_Hf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:24:05.100582+00:00
-- url     : https://prove2.me/submissions/30975221-115a-4159-864e-9a0e004ac200

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Theorems.hex_61.hex_f1.Thm_GlobalTheory_CompanionTheory_IwaHaar_measurable_integrand
import Theorems.hex_be.hex_20.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_secondCountable_GL2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaHaar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
attribute [local instance] secondCountable_units GlobalTheory.CompanionTheory.LocalTestVectors.secondCountable_GL2
namespace GlobalTheory.CompanionTheory.IwaHaar
theorem _root_.solution (ψ : AddChar F Circle) {f : GL (Fin 2) F → ENNReal} (hf : Measurable f) :
    Measurable (Hf ψ f) :=
  (measurable_integrand hf).lintegral_prod_right'
end GlobalTheory.CompanionTheory.IwaHaar
