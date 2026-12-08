-- Prove2me | solution 2 for GlobalTheory.LipschitzTR.continuous_toMixedTR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:28:57.060431+00:00
-- url     : https://prove2.me/submissions/bfbda8ae-8b83-4251-944d-4fc446a7b1fb

import Definitions.hex_05.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RembApply
import Definitions.hex_07.hex_46.Def_Formalism_LatticeTheta_Statement
import Definitions.hex_9a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteTopologyFractionalIdealRealLatticeImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField nonZeroDivisors MeasureTheory GlobalTheory.LipschitzTR GlobalTheory.IndefiniteRowSideFullHecke.TraceDualDifferent
open scoped FourierTransform RealInnerProductSpace
open GlobalTheory GlobalTheory.LipschitzTR
theorem solution (F : Type) [Field F] [NumberField F] :
    Continuous (toMixedTR F) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold toMixedTR; first | fun_prop | continuity | measurability | simp_all | aesop)
