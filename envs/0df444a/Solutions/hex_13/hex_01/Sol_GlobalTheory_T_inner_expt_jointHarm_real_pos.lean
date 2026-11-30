-- Prove2me | solution 1 for GlobalTheory.T.inner_expt_jointHarm_real_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:59:24.273114+00:00
-- url     : https://prove2.me/submissions/4bec117f-0051-4f17-bd1b-a3470e006765

import Mathlib
import Definitions.hex_14.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerExpJointHarmPos
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_d6.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerExpJointHarmPosStatement
import Theorems.hex_00.hex_37.Thm_GlobalTheory_HarmCoeff_inner_exp_jointHarm_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q r s : ℕ) (T0 : GrpData (p * r + q * s) (p * s + q * r)) (T1 : GrpData p q) (T2 : GrpData r s) (F : FockData T0 T1 T2), ∀ Y ∈ pR p q, ∀ P ∈ jointHarm p q r s, P ≠ 0 → (inner ℂ (F.ι P) (F.π (T1.expt Y, 1) (F.ι P))).im = 0 ∧ 0 < (inner ℂ (F.ι P) (F.π (T1.expt Y, 1) (F.ι P))).re := by
  first | exact @GlobalTheory.HarmCoeff.inner_exp_jointHarm_pos | exact GlobalTheory.HarmCoeff.inner_exp_jointHarm_pos | (intros; apply GlobalTheory.HarmCoeff.inner_exp_jointHarm_pos <;> assumption)
end _root_.GlobalTheory.T
