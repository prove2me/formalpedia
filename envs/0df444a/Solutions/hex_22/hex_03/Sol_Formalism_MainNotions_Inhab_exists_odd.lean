-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.exists_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:54:27.910937+00:00
-- url     : https://prove2.me/submissions/67477365-d4c2-4d74-aa22-f5e8644a813f

import Definitions.hex_d5.hex_7d.Def_Formalism_SharpRestriction_InertJacobiLevels_RayPrimes
import Definitions.hex_1a.hex_c9.Def_Formalism_SharpRestriction_InertJacobiLevels_SizeDataAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (L : ℝ) (hL : 20 < L) : ∃ s : ℕ, L ≤ ((2 * s + 15 : ℕ) : ℝ) ∧ ((2 * s + 15 : ℕ) : ℝ) < L + 2 := by
  refine ⟨⌈(L - 15) / 2⌉₊, ?_, ?_⟩
  · have h := Nat.le_ceil ((L - 15) / 2)
    push_cast
    linarith
  · have h := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (L - 15) / 2)
    push_cast
    linarith
end Formalism.MainNotions.Inhab
