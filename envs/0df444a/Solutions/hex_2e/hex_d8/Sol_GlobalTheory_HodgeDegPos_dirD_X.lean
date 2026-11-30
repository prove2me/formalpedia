-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.dirD_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:08:25.276898+00:00
-- url     : https://prove2.me/submissions/9a5224fc-23e6-486d-a57c-bafd666250e2

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
import Theorems.hex_71.hex_1d.Thm_GlobalTheory_HodgeDegPos_dirD_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.HodgeDegPos
variable {S : Type} [Fintype S] [DecidableEq S]
namespace GlobalTheory.HodgeDegPos
theorem _root_.solution (c : S → ℝ) (s : S) : dirD c (X s) = C (c s) := by
  rw [dirD_apply, Finset.sum_eq_single s]
  · simp [smul_eq_C_mul]
  · intro t _ ht; simp [pderiv_X_of_ne (Ne.symm ht)]
  · simp
end GlobalTheory.HodgeDegPos
