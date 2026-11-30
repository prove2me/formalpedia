-- Prove2me | solution 1 for P2M_GlobalTheory_T_valuation_natCast_eq_one_of_coprime__e5a53e5a0a07
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:53:08.983447+00:00
-- url     : https://prove2.me/submissions/899653aa-ac3f-4820-9393-58f9a2a605f0

import Mathlib
import Definitions.hex_55.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastEqOneOfCoprime
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_84.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastEqOneOfCoprimeStatement
import Theorems.hex_21.hex_c7.Thm_GlobalTheory_AlmostEt_natCast_eq_one_of_coprime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p l : ℕ), v (p : L) < 1 → Nat.Coprime l p → v (l : L) = 1 := by
  first | exact @GlobalTheory.AlmostEt.natCast_eq_one_of_coprime | exact GlobalTheory.AlmostEt.natCast_eq_one_of_coprime | (intros; apply GlobalTheory.AlmostEt.natCast_eq_one_of_coprime <;> assumption)
end _root_.GlobalTheory.T
