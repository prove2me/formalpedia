-- Prove2me | solution 1 for Nikodym.LowerBound.hilbert_gap_aux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:26:28.791872+00:00
-- url     : https://prove2.me/submissions/e3aa069e-0757-4692-8aa2-5b0fe013c080

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_ef.hex_31.Def_Nikodym_LowerBound_Arithmetic_BinomialGap
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_b0.hex_0b.Def_Nikodym_LowerBound_Hilbert_Gap
import Theorems.hex_0c.hex_cb.Thm_Nikodym_LowerBound_T_le_U
import Theorems.hex_6d.hex_81.Thm_Nikodym_LowerBound_hilbert_mul_choose_le
import Theorems.hex_3d.hex_cd.Thm_Nikodym_LowerBound_r_mul_choose_le


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) (hd : 2 ≤ d) {q r : ℕ} (hq : 2 ≤ q)
    (hr : 8 * d ^ 2 ≤ r) (hrq : r ≤ q) :
    r * hilbert I (q * (r - 1) + d * (q - 1)) ≤
      r * hilbert I (r * (q - 1) - 1) + 4 * d ^ 2 * hilbert I (r * (q - 1) - 1) := by
  have hTU : r * (q - 1) - 1 ≤ q * (r - 1) + d * (q - 1) := T_le_U hd hq hr
  have hc₀ : 0 < (r * (q - 1) - 1 + d).choose d := Nat.choose_pos (Nat.le_add_left d _)
  have hH03 := hilbert_mul_choose_le (I := I) hTU
  have hC02 := r_mul_choose_le hd hq hr hrq
  set T := r * (q - 1) - 1
  set U := q * (r - 1) + d * (q - 1)
  refine Nat.le_of_mul_le_mul_right ?_ hc₀
  calc r * hilbert I U * (T + d).choose d
      = r * (hilbert I U * (T + d).choose d) := by ring
    _ ≤ r * (hilbert I T * (U + d).choose d) := Nat.mul_le_mul_left _ hH03
    _ = hilbert I T * (r * (U + d).choose d) := by ring
    _ ≤ hilbert I T * ((r + 4 * d ^ 2) * (T + d).choose d) := Nat.mul_le_mul_left _ hC02
    _ = (r * hilbert I T + 4 * d ^ 2 * hilbert I T) * (T + d).choose d := by ring
end Nikodym.LowerBound
