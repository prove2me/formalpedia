-- Prove2me | solution 1 for N4Code.c0form_replaced_not_equiv_c0form
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:43.251735+00:00
-- url     : https://prove2.me/submissions/7adfd4dc-4c64-46ab-9854-d2bff1b9d9cf

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_b8.hex_28.Thm_N4Code_weight04Count_equiv
import Theorems.hex_02.hex_cf.Thm_N4Code_weight04Count_c0form
import Theorems.hex_f2.hex_6a.Thm_N4Code_weight04Count_replaced

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h : C0form C) (t : Fin n)
    (ht : C t = col0) (h2 : 2 ≤ count C 0) :
    ¬ ∃ C0 : Code n, Equivalent (replaceColumn C t col3) C0 ∧ C0form C0 := by
  rintro ⟨C0, hEq, hC0⟩
  have hw := weight04Count_equiv hEq
  have hw1' := weight04Count_replaced C t ht
  rw [weight04Count_c0form C h] at hw1'
  have hw1 : weight04Count (replaceColumn C t col3) = count C 0 - 1 := hw1'
  have hw2 : weight04Count C0 = count C0 0 := weight04Count_c0form C0 hC0
  have hcnt : count C 0 + count C 5 + count C 6 = n := h.1
  have hcnt0 : count C0 0 + count C0 5 + count C0 6 = n := hC0.1
  have hparC : Even (count C 5 + count C 6) := by
    rcases h.2.1 with ⟨m, hm⟩
    rcases h.2.2 with ⟨m', hm'⟩
    refine ⟨m + m' + 1, by omega⟩
  have hparC0 : Even (count C0 5 + count C0 6) := by
    rcases hC0.2.1 with ⟨m, hm⟩
    rcases hC0.2.2 with ⟨m', hm'⟩
    refine ⟨m + m' + 1, by omega⟩
  have hsum : count C0 5 + count C0 6 = count C 5 + count C 6 + 1 := by omega
  rw [hsum] at hparC0
  rcases hparC0 with ⟨k, hk⟩
  rcases hparC with ⟨l, hl⟩
  omega
end N4Code
