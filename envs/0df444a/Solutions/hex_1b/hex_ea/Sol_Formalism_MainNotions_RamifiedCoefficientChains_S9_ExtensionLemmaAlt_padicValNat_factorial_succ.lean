-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.padicValNat_factorial_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:48:20.105459+00:00
-- url     : https://prove2.me/submissions/d0d26d82-71ff-49dd-b8be-46a516411ba0

import Mathlib
import Definitions.hex_b5.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_PadicValNatFactorialSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
theorem _root_.solution (p : ℕ) [Fact p.Prime] (M : ℕ) :
    padicValNat p (M + 1).factorial = padicValNat p M.factorial + padicValNat p (M + 1) := by
  rw [Nat.factorial_succ, padicValNat.mul (Nat.add_one_ne_zero M) (Nat.factorial_ne_zero M)]
  omega
end Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
