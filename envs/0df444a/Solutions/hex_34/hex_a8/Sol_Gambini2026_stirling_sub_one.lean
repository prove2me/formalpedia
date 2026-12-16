-- Prove2me | solution 1 for Gambini2026.stirling_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T03:03:43.128568+00:00
-- url     : https://prove2.me/submissions/a18db526-9968-4312-aad9-f7482e859951

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Gambini2026

/-- `eS j r` is the `r`-th elementary symmetric value of `0, 1, …, j - 1`
(the coefficient of `t^r` in `∏_{i<j} (1 + i t)`). -/
theorem stirling_sub_one_arch (N : ℕ) (hN : 1 ≤ N) :
    Nat.stirlingFirst N (N - 1) = N.choose 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.stirlingFirst_succ_self_left]

end Gambini2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Gambini2026 in
theorem solution (N : ℕ) (hN : 1 ≤ N) :
    Nat.stirlingFirst N (N - 1) = N.choose 2 := by
  apply Gambini2026.stirling_sub_one_arch <;> assumption
