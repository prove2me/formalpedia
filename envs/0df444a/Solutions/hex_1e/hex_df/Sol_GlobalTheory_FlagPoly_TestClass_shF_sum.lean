-- Prove2me | solution 1 for GlobalTheory.FlagPoly.TestClass.shF_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:46:06.364852+00:00
-- url     : https://prove2.me/submissions/dcf05f75-a8d3-4add-9479-4dd0bae0290c

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_8b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalPowerSumStatement
import Definitions.hex_a8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveClassDegreeComputations
import Theorems.hex_68.hex_51.Thm_Formalism_DegreeFormula_PPowSum_degFl_sum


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
theorem _root_.solution (j : ℕ) (σ : ι) (F : ι → Pol ι N) :
    shF j σ (∑ τ, F τ) = ∑ τ, shF j σ (F τ) := by
  unfold shF
  simp only [map_sum]
  rw [Finset.sum_comm, PPowSum.degFl_sum]
end GlobalTheory.FlagPoly.TestClass
