-- Prove2me | solution 1 for GlobalTheory.T.one_sub_goodIdempotent_eq_badTupleSums
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:05:18.755172+00:00
-- url     : https://prove2.me/submissions/6d741b9c-2f39-4864-b2c8-a4342d0bff83

import Mathlib
import Definitions.hex_f6.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneSubGoodIdempotentEqBadTupleSums
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_27.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneSubGoodIdempotentEqBadTupleSumsStatement
import Theorems.hex_77.hex_d8.Thm_GlobalTheory_BadCount_one_sub_goodTypeIdempotent_eq_badTupleSums


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7), ∃ S : ∀ k : Fin 2, Finset (Tup D k), (∀ k, ∀ t ∈ S k, ¬ goodAt D k t) ∧ 1 - D.ntypes.e0 = badElt D 0 (S 0) + badElt D 1 (S 1) - badElt D 0 (S 0) * badElt D 1 (S 1) := by
  first | exact @GlobalTheory.BadCount.one_sub_goodTypeIdempotent_eq_badTupleSums | exact GlobalTheory.BadCount.one_sub_goodTypeIdempotent_eq_badTupleSums | (intros; apply GlobalTheory.BadCount.one_sub_goodTypeIdempotent_eq_badTupleSums <;> assumption)
end _root_.GlobalTheory.T
