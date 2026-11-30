-- Prove2me | solution 1 for N4Code.linAlpha5_zero_of_lt_m
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:40:33.509469+00:00
-- url     : https://prove2.me/submissions/e837f165-68d5-4ac8-9f22-a17c5661f4a1

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_b6.hex_ff.Thm_N4Code_linAlpha5_eq_two_mul
import Theorems.hex_f1.hex_54.Thm_N4Code_linY5_false_implies_m_le_d

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 d m : ℕ} (hn3 : 0 < n3)
    (hm : n3 + n6 = 2 * m + 1) (hd : d < m) :
    linAlpha5 (linearCode n3 n5 n6) ⟨0, by omega⟩ d = 0 := by
  rw [linAlpha5_eq_two_mul d hn3]
  have hcol : linearCode n3 n5 n6 ⟨0, by omega⟩ = col3 := by
    simp [linearCode, hn3]
  have hempty : (Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
      linY5 (linearCode n3 n5 n6) ⟨0, by omega⟩ y ∧ dCode (linearCode n3 n5 n6) y = d ∧
        y ⟨0, by omega⟩ = false) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨hY, hdC, hyt⟩
    have hmle : m ≤ d := linY5_false_implies_m_le_d y ⟨0, by omega⟩ hcol hyt hm hY hdC
    omega
  simp [hempty]
end N4Code
