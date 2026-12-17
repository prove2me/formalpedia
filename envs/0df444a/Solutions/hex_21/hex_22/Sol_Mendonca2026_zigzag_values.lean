-- Prove2me | solution 1 for Mendonca2026.zigzag_values
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:54:26.637533+00:00
-- url     : https://prove2.me/submissions/2cf38505-241f-4a2c-9b5f-20a444892fd9

import Mathlib
import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs
set_option autoImplicit false

set_option autoImplicit false

open Mendonca2026

namespace Mendonca2026

theorem zigzag_values_arch :
    zigzag 0 = 1 ∧ zigzag 1 = 1 ∧ zigzag 2 = 1 ∧ zigzag 3 = 2 ∧ zigzag 4 = 5 ∧ zigzag 5 = 16 ∧
      zigzag 6 = 61 := by
  decide

end Mendonca2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Mendonca2026 in
theorem solution :
    zigzag 0 = 1 ∧ zigzag 1 = 1 ∧ zigzag 2 = 1 ∧ zigzag 3 = 2 ∧ zigzag 4 = 5 ∧ zigzag 5 = 16 ∧
      zigzag 6 = 61 := by
  apply Mendonca2026.zigzag_values_arch <;> assumption
