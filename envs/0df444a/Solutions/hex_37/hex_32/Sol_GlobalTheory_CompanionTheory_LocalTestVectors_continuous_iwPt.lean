-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocalTestVectors.continuous_iwPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:26.533734+00:00
-- url     : https://prove2.me/submissions/0c0ff6da-6510-418a-b8f2-1e8853c01d1e

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_14.hex_8f.Def_GroundTheory_LocalFields_LocalZetaShell
import Definitions.hex_ea.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestVectorNonvanishingLocal
import Theorems.hex_f7.hex_17.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_continuous_diagGL2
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
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalTestVectors
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.LocalTestVectors
theorem _root_.solution : Continuous (iwPt (F := F)) := by
  unfold iwPt
  have h := (continuous_diagGL2 (F := F)).comp
    (((continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_fst.comp continuous_snd)) :
      Continuous fun p : Fˣ × Fˣ × GL (Fin 2) F => (p.1 * p.2.1, p.2.1))
  exact h.mul (continuous_snd.comp continuous_snd)
end GlobalTheory.CompanionTheory.LocalTestVectors
