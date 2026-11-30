-- Prove2me | Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
-- name    : GroundTheory_PAdicHodge_RobbaMittagLeffler
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T13:13:06.397886+00:00
-- url     : https://prove2.me/theorems/b71a52e5-c049-54e7-8fc3-e70425397e1c
-- title:
--   Robba Mittag Leffler
-- statement:
--   Definitions and structural lemmas for Robba Mittag Leffler, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaMittagLeffler.lean

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
namespace Laurent
variable {a : ℤ → K}
end Laurent
namespace Laurent
section MittagLeffler
open Classical in

def tailM (c : ℤ → K) (ρ₁ ρ₂ ε : ℝ) : ℕ :=
  if h : ∃ M : ℕ, ∀ n : ℤ, (M : ℤ) < |n| → ‖c n‖ * ρ₁ ^ n ≤ ε ∧ ‖c n‖ * ρ₂ ^ n ≤ ε
  then h.choose else 0
variable {r : ℝ} {s : ℕ → ℝ} {f g : ℤ → K}
end MittagLeffler
end Laurent
end GroundTheory.PAdicHodge


