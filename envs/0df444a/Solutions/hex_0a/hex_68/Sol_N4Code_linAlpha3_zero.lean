-- Prove2me | solution 1 for N4Code.linAlpha3_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:39:52.205054+00:00
-- url     : https://prove2.me/submissions/738ae598-28e1-432b-ac18-60ba6c905d8c

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_e5.hex_30.Thm_N4Code_lin_y_rel_3

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (t : Fin n) (hcol : C t = col3)
    (hcol' : C' t = col5) (hsame : ∀ u : Fin n, u ≠ t → C' u = C u) :
    linAlpha3 C t 0 = 0 := by
  rw [linAlpha3, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro y hy
  have h3 : linY3 C t y := (Finset.mem_filter.mp hy).2.1
  have hd0 : dCode C y = 0 := (Finset.mem_filter.mp hy).2.2
  have h := (lin_y_rel_3 C C' t hcol hcol' hsame h3).2
  omega
end N4Code
