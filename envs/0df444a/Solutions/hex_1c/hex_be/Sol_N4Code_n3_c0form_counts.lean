-- Prove2me | solution 1 for N4Code.n3_c0form_counts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:51.04295+00:00
-- url     : https://prove2.me/submissions/6eebf31b-10a2-45a7-8e0f-7534d8fbb254

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {C0 : Code 3} (h : C0form C0) :
    count C0 0 = 1 ∧ count C0 5 = 1 ∧ count C0 6 = 1 := by
  rcases h with ⟨hcnt, h5o, h6o⟩
  rcases h5o with ⟨a, ha⟩
  rcases h6o with ⟨b, hb⟩
  rw [ha, hb] at hcnt
  have h0 : count C0 0 = 1 := by omega
  have ha0 : a = 0 := by omega
  have hb0 : b = 0 := by omega
  have h5 : count C0 5 = 1 := by rw [ha, ha0]; norm_num
  have h6 : count C0 6 = 1 := by rw [hb, hb0]; norm_num
  exact ⟨h0, h5, h6⟩
end N4Code
