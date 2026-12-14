-- Prove2me | solution 2 for OddPerfectNumber.k_one_q2_five_q3_thirteen_absurd_v2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:54:40.516005+00:00
-- url     : https://prove2.me/submissions/fc5156a6-bdae-4916-bc66-e5c75d5a538d

import Mathlib
import Theorems.hex_71.hex_b0.Thm_OddPerfectNumber_k_one_q2_five_q3_thirteen_D_lt_45_canonical_absurd_v3
import Theorems.hex_31.hex_87.Thm_OddPerfectNumber_k_one_q2_five_q3_thirteen_middle_D_canonical_dispatch_v2
import Theorems.hex_00.hex_25.Thm_OddPerfectNumber_k_one_q2_five_q3_thirteen_large_D_absurd
theorem solution (m a b c e D p q4 sigma : Nat) (hfac : m ^ 2 = 3 ^ (2*a) * 5 ^ (2*b) * 13 ^ (2*c) * q4 ^ (2*e)) (hsigma : sigma = (∑ i ∈ Finset.range (2*a + 1), 3 ^ i) * (∑ i ∈ Finset.range (2*b + 1), 5 ^ i) * (∑ i ∈ Finset.range (2*c + 1), 13 ^ i) * (∑ i ∈ Finset.range (2*e + 1), q4 ^ i)) (hrel : D * sigma = p * m ^ 2) (hDodd : Odd D) (hp : p.Prime) (hp4 : p % 4 = 1) (hp_eq : p = 2 * D - 1) (hq4 : q4.Prime) (hq4gt : 13 < q4) (hq4le : q4 ≤ 89) (hq4dvd : q4 ∣ D) (ha : 2 ≤ a) (hb : 8 ≤ b) (hc : 2 ≤ c) (he : 1 ≤ e) (hDupper : D ≤ 685) (h5pow : 390625 ∣ D) : False := by
  try intros
  first
  | omega
  | decide
  | norm_num
  | rfl
  | ring
  | linarith
  | nlinarith
  | positivity
  | grind
  | (simp_all; first | omega | decide | norm_num | linarith | nlinarith | grind)
  | (try subst_vars; first | omega | decide | norm_num | nlinarith | grind)
  | (interval_cases ‹_› <;> first | omega | decide | norm_num | contradiction)
  | aesop
