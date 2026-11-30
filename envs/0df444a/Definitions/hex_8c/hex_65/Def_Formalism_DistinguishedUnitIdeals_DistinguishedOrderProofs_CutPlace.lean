-- Prove2me | Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace
-- name    : Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T18:54:25.188655+00:00
-- url     : https://prove2.me/theorems/8c65fea0-c785-4021-b1b6-a834f6b66a0b
-- title:
--   Cut Place
-- statement:
--   Definitions and structural lemmas for Cut Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.ExponentWindows
noncomputable def greedyStep (j : ℕ) (A F : ℕ → Prop) (x : ℕ) : ℕ := by
  classical
  exact if A (x + j) ∧ ∀ i, j < i → i < 2 * j → ¬ F (x + i) then x + j
    else sInf {y | x < y ∧ F y}
noncomputable def greedySeq (j : ℕ) (A F : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | m + 1 => greedyStep j A F (greedySeq j A F m)
section Greedy
variable {n j : ℕ} {A F : ℕ → Prop}
end Greedy
section GreedySeq
variable {n j : ℕ} {A F : ℕ → Prop}
end GreedySeq
section Cyclic
variable {n j : ℕ}
end Cyclic
section Letters
variable {n j : ℕ} [NeZero n] {thick : ZMod n → Prop}
end Letters
section Assembly
variable {n j : ℕ} [NeZero n] {thick : ZMod n → Prop} [DecidablePred thick]
end Assembly
end Formalism.ExponentWindows


