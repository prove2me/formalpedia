-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DualHol.Coord.em_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:41:33.508408+00:00
-- url     : https://prove2.me/submissions/a11d66e0-8528-4b30-8f12-6ed894b3c28d

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_97.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWhittakerIwasawaCoordinates
import Theorems.hex_07.hex_a5.Thm_GlobalTheory_CompanionTheory_DualHol_Coord_em_mul
import Theorems.hex_f6.hex_f1.Thm_GlobalTheory_CompanionTheory_DualHol_Coord_em_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualHol GlobalTheory.CompanionTheory.DualHol.Coord
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.DualHol.Coord
theorem _root_.solution (g : GL (Fin 2) F) : (GL2LocalData.em g)⁻¹ = GL2LocalData.em g⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← em_mul, mul_inv_cancel, em_one]
end GlobalTheory.CompanionTheory.DualHol.Coord
