-- Prove2me | solution 1 for N4Code.image_type_in_356
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:46:16.235123+00:00
-- url     : https://prove2.me/submissions/df854d22-5d09-4664-bd57-d797a6b64a92

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_6b.hex_5c.Thm_N4Code_two_bit_image_not_zero
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5
import Theorems.hex_5c.hex_6e.Thm_N4Code_colVal_eq_six_iff_col6
import Theorems.hex_12.hex_75.Thm_N4Code_colVal_eq_three_iff_col3


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} {C C' : Code n} (_hC : IsLinear C) (hC' : IsLinear C')
    {ρ : Equiv (Fin 4) (Fin 4)} {p : Equiv (Fin n) (Fin n)} {f : Fin n → Bool}
    (hh : ∀ t : Fin n, C' (p t) = rowPermute ρ (if f t then flipCol (C t) else C t))
    (t : Fin n) (hi : colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6) :
    colVal (rowPermute ρ (if f t then flipCol (C t) else C t)) = 3 ∨
      colVal (rowPermute ρ (if f t then flipCol (C t) else C t)) = 5 ∨
      colVal (rowPermute ρ (if f t then flipCol (C t) else C t)) = 6 := by
  have hcv := hC'.1 (p t)
  have heq : colVal (C' (p t)) = colVal (rowPermute ρ (if f t then flipCol (C t) else C t)) := by
    rw [hh t]
  rcases hcv with h0 | h3 | h5 | h6
  · exfalso
    have hcv' : colVal (rowPermute ρ (if f t then flipCol (C t) else C t)) = 0 := by
      rwa [heq] at h0
    rcases hi with h3 | h5 | h6
    · have hc : C t = col356 3 := by
        simpa [col356] using (colVal_eq_three_iff_col3 (C t)).mp h3
      have hnb : actType ρ (f t) 3 ≠ 0 := two_bit_image_not_zero ρ (f t) 3 (Or.inl rfl)
      exact hnb (by simpa [actType, hc] using hcv')
    · have hc : C t = col356 5 := by
        simpa [col356] using (colVal_eq_five_iff_col5 (C t)).mp h5
      have hnb : actType ρ (f t) 5 ≠ 0 := two_bit_image_not_zero ρ (f t) 5 (Or.inr (Or.inl rfl))
      exact hnb (by simpa [actType, hc] using hcv')
    · have hc : C t = col356 6 := by
        simpa [col356] using (colVal_eq_six_iff_col6 (C t)).mp h6
      have hnb : actType ρ (f t) 6 ≠ 0 := two_bit_image_not_zero ρ (f t) 6 (Or.inr (Or.inr rfl))
      exact hnb (by simpa [actType, hc] using hcv')
  · exact Or.inl (by simpa [heq] using h3)
  · exact Or.inr (Or.inl (by simpa [heq] using h5))
  · exact Or.inr (Or.inr (by simpa [heq] using h6))
end N4Code
