-- Prove2me | solution 1 for HodgeChi.no_proporcional_a_h_potencia_m
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:11:01.601775+00:00
-- url     : https://prove2.me/submissions/25c24c85-f33b-4181-bf87-922c000d6e73

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution (d : ℤ) (hd : 2 ≤ d) :
    ¬ ∃ c : ℚ, c * (d : ℚ) = 1 ∧ ∃ n : ℤ, c ^ 2 * (d : ℚ) = (n : ℚ) := by
  rintro ⟨c, hcd, n, hn⟩
  have hd0 : (d : ℚ) ≠ 0 := by
    have : (0 : ℤ) < d := by omega
    exact_mod_cast this.ne'
  have hc : c = 1 / d := by
    field_simp
    linarith [hcd]
  rw [hc] at hn
  have hn' : (n : ℚ) * d = 1 := by
    field_simp at hn
    linarith [hn]
  have hnd : n * d = 1 := by exact_mod_cast hn'
  have hddvd : d ∣ 1 := ⟨n, by linarith [hnd, mul_comm n d]⟩
  have := Int.le_of_dvd (by norm_num) hddvd
  omega
end HodgeChi
