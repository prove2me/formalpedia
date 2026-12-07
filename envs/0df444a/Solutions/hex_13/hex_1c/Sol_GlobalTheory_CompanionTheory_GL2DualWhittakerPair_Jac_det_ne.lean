-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac.det_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:44:42.075568+00:00
-- url     : https://prove2.me/submissions/29c7bf3b-c623-4a02-b42d-4cf031dccf59

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
import Definitions.hex_f2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierWeylTransposeInverse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac
open scoped NNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac
theorem _root_.solution (h : GL (Fin 2) F) : (h.val).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 h.isUnit).ne_zero
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac
