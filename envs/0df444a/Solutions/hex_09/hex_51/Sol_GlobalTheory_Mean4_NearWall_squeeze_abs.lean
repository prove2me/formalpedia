-- Prove2me | solution 1 for GlobalTheory.Mean4.NearWall.squeeze_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:40:31.583686+00:00
-- url     : https://prove2.me/submissions/ed99e253-5076-49d9-a7b2-7f7854224b25

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_27.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqDiscriminantMultipleStatement
import Definitions.hex_3b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSmallnessOfDegrees

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4 GlobalTheory.Mean4.NearWall
variable {D : D7} (Y : ShimX D.what₂.Tau)
namespace GlobalTheory.Mean4.NearWall
theorem _root_.solution (d C L L' g G x : ℝ) (hd : 0 ≤ d) (hL : 0 ≤ L) (hL' : 0 ≤ L') (hLL : L' ≤ 3 * L)
    (hg : 0 ≤ g) (hG : g ≤ G) (h1 : d * (-(C * L')) * g ≤ x) (h2 : x ≤ d * (C * L) * g) :
    |x| ≤ d * (3 * |C| * L) * G := by
  have hC := abs_nonneg C
  have e1 : C * L' ≤ 3 * |C| * L := by
    have := mul_le_mul (le_abs_self C) hLL hL' hC
    linarith
  have e2 : C * L ≤ 3 * |C| * L := by
    have := mul_le_mul_of_nonneg_right (le_abs_self C) hL
    have := mul_nonneg hC hL
    linarith
  have e0 : 0 ≤ d * (3 * |C| * L) := by positivity
  have e3 : d * (3 * |C| * L) * g ≤ d * (3 * |C| * L) * G := mul_le_mul_of_nonneg_left hG e0
  have e4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hd) hg
  have e5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hd) hg
  rw [abs_le]; constructor <;> linarith
end GlobalTheory.Mean4.NearWall
