-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwaHaar.measurable_Phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:19:40.083677+00:00
-- url     : https://prove2.me/submissions/d602393a-ea8a-4ee2-a215-f7c1a14f38ac

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_30.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHolds
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Theorems.hex_b6.hex_e1.Thm_GlobalTheory_CompanionTheory_IwaHaar_continuous_unipotentGL2
import Theorems.hex_37.hex_32.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_continuous_iwPt
import Theorems.hex_be.hex_20.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_secondCountable_GL2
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
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaHaar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
attribute [local instance] secondCountable_units GlobalTheory.CompanionTheory.LocalTestVectors.secondCountable_GL2
namespace GlobalTheory.CompanionTheory.IwaHaar
theorem _root_.solution :
    Measurable (fun q : (Fˣ × Fˣ × GL (Fin 2) F) × F => uni2 q.2 * hI q.1) :=
  ((continuous_unipotentGL2.comp continuous_snd).mul
    ((GlobalTheory.CompanionTheory.LocalTestVectors.continuous_iwPt (F := F)).comp continuous_fst)).measurable
end GlobalTheory.CompanionTheory.IwaHaar
