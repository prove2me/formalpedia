-- Prove2me | solution 2 for N4Code.min3_eq_middle_of_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:45:50.472038+00:00
-- url     : https://prove2.me/submissions/e31bca28-6c5a-4fd6-93da-aa07fbc6ece3

import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
theorem solution {a b c : ℕ} (ha : b ≤ a) (hc : b ≤ c) :
    min a (min b c) = b := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
  | (try unfold min; first | omega | linarith | nlinarith | positivity | gcongr | simp_all | grind)
