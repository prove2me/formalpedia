-- Prove2me | solution 1 for GlobalTheory.FlagPoly.TestClass.lamA_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:46:33.510803+00:00
-- url     : https://prove2.me/submissions/a906bf85-22f7-4549-8509-b552733ff34f

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_8b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalPowerSumStatement
import Definitions.hex_a8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveClassDegreeComputations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.TestClass
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.TestClass
theorem _root_.solution (j : ℕ) : (lamA ι N j).IsHomogeneous 1 := by
  unfold lamA pHigh pLow
  refine IsHomogeneous.sum _ _ _ fun τ _ => IsHomogeneous.sub ?_ ?_ <;>
  exact IsHomogeneous.sum _ _ _ fun i _ => by simpa using isHomogeneous_X ℝ (τ, i)
end GlobalTheory.FlagPoly.TestClass
