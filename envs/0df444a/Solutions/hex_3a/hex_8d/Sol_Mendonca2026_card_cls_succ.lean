-- Prove2me | solution 1 for Mendonca2026.card_cls_succ
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:49:22.751021+00:00
-- url     : https://prove2.me/submissions/fb61128a-68d0-4e7a-87fd-67bbb6033a2e

import Mathlib
import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs
set_option autoImplicit false

set_option autoImplicit false

open Mendonca2026

namespace Mendonca2026

theorem card_cls_succ_arch (q N : ℕ) :
    Fintype.card (Cls q (N + 1)) = 2 * (Fintype.card (Cls q N)).multichoose q := by
  let _ := instDecEqCls q N
  rw [show Fintype.card (Cls q (N + 1)) = Fintype.card Op * Fintype.card (Sym (Cls q N) q) from
    Fintype.card_prod _ _, Sym.card_sym_eq_multichoose]
  rfl

end Mendonca2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Mendonca2026 in
theorem solution (q N : ℕ) :
    Fintype.card (Cls q (N + 1)) = 2 * (Fintype.card (Cls q N)).multichoose q := by
  apply Mendonca2026.card_cls_succ_arch <;> assumption
