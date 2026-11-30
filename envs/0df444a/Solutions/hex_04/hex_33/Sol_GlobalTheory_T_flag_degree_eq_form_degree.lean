-- Prove2me | solution 1 for GlobalTheory.T.flag_degree_eq_form_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:23:59.133176+00:00
-- url     : https://prove2.me/submissions/2973f08e-dda6-49c7-8da7-a4a5e0f797df

import Mathlib
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_fb.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegreeStatement
import Theorems.hex_33.hex_c3.Thm_GlobalTheory_FlagFormDeg_degFl_eq_formDeg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (P : Pol ι N), degFl ι N P = formDeg (toForm P) := by
  first | exact @GlobalTheory.FlagFormDeg.degFl_eq_formDeg | exact GlobalTheory.FlagFormDeg.degFl_eq_formDeg | (intros; apply GlobalTheory.FlagFormDeg.degFl_eq_formDeg <;> assumption)
end _root_.GlobalTheory.T
