-- Prove2me | solution 1 for GlobalTheory.T.harishChandraInductionGL_isCharacter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:34:03.686512+00:00
-- url     : https://prove2.me/submissions/e7060671-cf76-4b32-b9e9-eac2486bc65d

import Mathlib
import Definitions.hex_e3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLIsCharacter
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLIsCharacterStatement
import Theorems.hex_80.hex_df.Thm_GlobalTheory_Shin_HCChar_hc_isChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [Finite F], ∀ (a b n : ℕ), n = a + b → ∀ (α : GL (Fin a) F → ℂ) (β : GL (Fin b) F → ℂ), IsChar ℂ ℂ α → IsChar ℂ ℂ β → IsChar ℂ ℂ (hc a b α β n) := by
  first | (exact @GlobalTheory.Shin.HCChar.hc_isChar) | (exact GlobalTheory.Shin.HCChar.hc_isChar) | (intros; apply GlobalTheory.Shin.HCChar.hc_isChar  <;> assumption)
end _root_.GlobalTheory.T
