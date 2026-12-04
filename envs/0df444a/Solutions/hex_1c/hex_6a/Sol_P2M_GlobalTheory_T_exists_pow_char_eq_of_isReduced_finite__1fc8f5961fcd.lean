-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_pow_char_eq_of_isReduced_finite__1fc8f5961fcd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:48:18.553263+00:00
-- url     : https://prove2.me/submissions/7ecef50e-89dc-430f-b5b6-ff23e11c8bdd

import Mathlib
import Definitions.hex_29.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowCharEqOfIsReducedFinite
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowCharEqOfIsReducedFiniteStatement
import Theorems.hex_5b.hex_05.Thm_GlobalTheory_exists_pow_char_eq_of_isReduced_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (A : Type) [CommRing A] [Algebra k A] [Module.Finite k A] [IsReduced A], ∀ a : A, ∃ b : A, a = b ^ p := by
  first | exact @GlobalTheory.exists_pow_char_eq_of_isReduced_finite | exact GlobalTheory.exists_pow_char_eq_of_isReduced_finite | (intros; apply GlobalTheory.exists_pow_char_eq_of_isReduced_finite <;> assumption)
end _root_.GlobalTheory.T
