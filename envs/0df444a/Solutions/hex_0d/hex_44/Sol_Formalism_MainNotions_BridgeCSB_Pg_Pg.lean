-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.Pg_Pg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:29:49.389158+00:00
-- url     : https://prove2.me/submissions/28cb46ab-31e9-4c26-b4de-f6895c2e4451

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution (p q : ℕ) (M : Mat k r) : Pg q (Pg p M) = if p = q then Pg p M else 0 := by
  by_cases h : p = q
  · subst h
    rw [if_pos rfl]
    ext i j
    rw [Pg_apply, Pg_apply]
    split_ifs <;> rfl
  · rw [if_neg h]
    ext i j
    rw [Pg_apply, Pg_apply, Matrix.zero_apply]
    split_ifs <;> first | rfl | omega
end Formalism.MainNotions.BridgeCSB
