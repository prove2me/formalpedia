-- Prove2me | solution 1 for FractionEqualities.cancel_common_factor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:10:34.584155+00:00
-- url     : https://prove2.me/submissions/c0a4f7c5-79d9-4702-9734-1573b349ff55

import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
attribute [local simp] Fraction.Fraction_coe
attribute [local simp] Fraction.ofPos_coe



set_option autoImplicit true
open FractionEqualities
namespace FractionEqualities
theorem _root_.solution {i n : ℕ} (i_pos : 0 < i) (hi_n : (i - 1).succ ≤ ((n+1) * i - 1).succ) :
    Fraction.ofPos (Nat.succ_pos n) = Fraction (Nat.succ_pos _) hi_n := by
  apply Subtype.ext
  simp only [Fraction.ofPos_coe, Fraction.Fraction_coe]
  have hi : (i : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt i_pos)
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hi_succ : (i - 1).succ = i := Nat.succ_pred_eq_of_pos i_pos
  have hn_succ : ((n + 1) * i - 1).succ = (n + 1) * i :=
    Nat.succ_pred_eq_of_pos (mul_pos (Nat.succ_pos n) i_pos)
  simp only [hi_succ, hn_succ, Nat.cast_succ, Nat.cast_mul]
  field_simp [hi, ne_of_gt hn]
  ring
end FractionEqualities
