-- Prove2me | solution 1 for Han2026Stern.sternLike_hankel_table
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:15:22.383574+00:00
-- url     : https://prove2.me/submissions/ee3cbec6-8c71-4a2e-ae3d-d487285eefcb

import Mathlib
import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
set_option autoImplicit false

set_option autoImplicit false

open Han2026Stern Polynomial

namespace Han2026Stern

theorem sternLike_hankel_table_arch :
    hankel sternLike 1 = 1 ∧ hankel sternLike 2 = -1 ∧ hankel sternLike 3 = -2 ∧
      hankel sternLike 4 = 8 ∧ hankel sternLike 5 = -16 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

end Han2026Stern

open Polynomial

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Han2026Stern in
theorem solution :
    hankel sternLike 1 = 1 ∧ hankel sternLike 2 = -1 ∧ hankel sternLike 3 = -2 ∧
      hankel sternLike 4 = 8 ∧ hankel sternLike 5 = -16 := by
  apply Han2026Stern.sternLike_hankel_table_arch <;> assumption
