-- Prove2me | Definitions.hex_32.hex_c3.Def_Sublemma_Defs_oeis_a047239
-- name    : Sublemma_Defs_oeis_a047239
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:22.028855+00:00
-- url     : https://prove2.me/theorems/32c31fc5-eb7d-5947-b2cf-f198d9cd8dde
-- title:
--   Definitions for A greedy sequence avoiding sums of three terms
-- statement:
--   Supporting definitions for A greedy sequence avoiding sums of three terms.
-- source:
--   https://oeis.org/A047239

import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false

namespace Sublemma.Defs.oeis_a047239
def a (n : ℕ) : ℕ := if n % 2 = 1 then 3 * n - 2 else 3 * n - 4

def Cand (n m : ℕ) : Prop :=
  0 < m ∧ a (n - 1) < m ∧ ∀ i j k, 1 ≤ i → i ≤ j → j ≤ k → k ≤ n → m ≠ a i + a j + a k
end Sublemma.Defs.oeis_a047239


