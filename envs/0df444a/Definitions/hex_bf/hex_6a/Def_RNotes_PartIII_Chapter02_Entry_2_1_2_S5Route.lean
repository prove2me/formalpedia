-- Prove2me | Definitions.hex_bf.hex_6a.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_S5Route
-- name    : RNotes_PartIII_Chapter02_Entry_2_1_2_S5Route
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:37:22.37404+00:00
-- url     : https://prove2.me/theorems/bf6a9560-01ff-5112-98a7-835ecc18f043
-- title:
--   Lost Notebook formalization support module PartIII.Chapter02.Entry_2_1_2_S5Route
-- statement:
--   Support module `RNotes.PartIII.Chapter02.Entry_2_1_2_S5Route` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 35 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter02.Entry_2_1_2_S5Route of the rnote repository at 10f18208.

import Definitions.hex_ea.hex_86.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_Appell
import Definitions.hex_d0.hex_28.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_E5
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 2.1.2: the S5 combinations reduced to five named classical inputs

Master, 2026-09-25, following ChatGPT Q8231 (chatgpt-answers/Q8231-5b3bd8fc.md); every
intermediate formula was checked with mpmath (40 digits, q = 0.35 and 0.2+0.3i, < 7e-41).

Proved here: the `Z ≃ Fin 5 × Z` split, the residue splits of `S5(q,b)`, the shift
`L(-5,-30) = -q^45 L(20,45)`, the bridges `Sigma10 = L(5,0)`, `Sigma20 = L(10,0)`, the values
`g(q^5, q^25)`, `g(q^10, q^25)` of the Atkin–Swinnerton-Dyer function, the formulas (A), (B)
for `S5(q,1)`, `S5(q,4)`, and `S5_const_of` / `S5_period_of`, which give the two targets of
`Entry_2_1_2_Proof` from the hypotheses W1, W2 (Watson three-term identity), E5 (Euler
five-dissection in product form), G1, G2 (ASD duplication + reflection).  Those five
hypotheses are the remaining mathematics.
-/

namespace RNotes.PartIII.Chapter02.Entry_2_1_2.S5Route

open scoped BigOperators
open RNotes.PartIII.Basic.QSeries

/-- `Fin 5 × ℤ ≃ ℤ`, `(r, m) ↦ 5 m + r`. -/
def fiveSplit : Fin 5 × ℤ ≃ ℤ where
  toFun p := 5 * p.2 + p.1
  invFun n := (⟨(n % 5).toNat, by omega⟩, n / 5)
  left_inv p := by
    rcases p with ⟨r, m⟩
    have hr := r.isLt
    ext
    · simp only [Fin.val_mk]; omega
    · simp only; omega
  right_inv n := by simp only; omega

theorem tsum_int_split_five {f : ℤ → ℂ} (hf : Summable f) :
    ∑' n : ℤ, f n = ∑ r : Fin 5, ∑' m : ℤ, f (5 * m + r) := by
  have hg : Summable (f ∘ fiveSplit) := fiveSplit.summable_iff.mpr hf
  rw [← fiveSplit.tsum_eq f]
  show ∑' c, (f ∘ fiveSplit) c = _
  rw [hg.tsum_prod', tsum_fintype]
  · rfl
  · intro r
    have : (fun m : ℤ => (f ∘ fiveSplit) (r, m)) = fun m => f (5 * m + r) := rfl
    rw [this]
    exact (hf.comp_injective (by intro a b h; simp at h; omega))


/-- Term of `L(A,B) = Σ(q^A, q^B, q^25)`. -/
noncomputable def LTerm (q : ℂ) (A B : ℤ) (m : ℤ) : ℂ :=
  (-1 : ℂ) ^ m * q ^ (B * m + 75 * m * (m + 1) / 2) / (1 - q ^ (A + 25 * m))

theorem half_split (a c d : ℤ) (ha : 2 ∣ a) (hd : 2 ∣ d) :
    (a + c * 2 + d) / 2 = a / 2 + c + d / 2 := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨d', rfl⟩ := hd
  rw [show 2 * a' + c * 2 + 2 * d' = (a' + c + d') * 2 by ring,
    Int.mul_ediv_cancel _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero,
    Int.mul_ediv_cancel_left _ two_ne_zero]

theorem two_dvd_mul_succ (m : ℤ) : (2 : ℤ) ∣ 75 * m * (m + 1) := by
  rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨75 * k * (m + 1), by rw [hk]; ring⟩
  · exact ⟨75 * m * (k + 1), by rw [hk]; ring⟩

theorem two_dvd_pent' (r : ℤ) : (2 : ℤ) ∣ r * (3 * r + 1) := by
  rcases Int.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (3 * r + 1), by rw [hk]; ring⟩
  · exact ⟨r * (3 * k + 2), by rw [hk]; ring⟩

theorem exp_split (b r m : ℤ) :
    b * (5 * m + r) + (5 * m + r) * (3 * (5 * m + r) + 1) / 2 =
      (b * r + r * (3 * r + 1) / 2) +
        ((5 * b + 15 * r - 35) * m + 75 * m * (m + 1) / 2) := by
  have hX : (5 * m + r) * (3 * (5 * m + r) + 1) =
      75 * m * (m + 1) + (m * (15 * r - 35)) * 2 + r * (3 * r + 1) := by ring
  rw [hX, half_split _ _ _ (two_dvd_mul_succ m) (two_dvd_pent' r)]
  ring

theorem S5Term_split (q : ℂ) (hq0 : q ≠ 0) (b r m : ℤ) (h : 5 * m + r ≠ 0) :
    S5Term q b (5 * m + r) =
      (-1 : ℂ) ^ r * q ^ (b * r + r * (3 * r + 1) / 2) *
        LTerm q (5 * r) (5 * b + 15 * r - 35) m := by
  unfold S5Term LTerm
  rw [if_neg h, exp_split, zpow_add₀ hq0]
  have hsgn : (-1 : ℂ) ^ (5 * m + r) = (-1 : ℂ) ^ r * (-1 : ℂ) ^ m := by
    rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num; ring
  rw [hsgn, show 5 * (5 * m + r) = 5 * r + 25 * m by ring]
  ring


/-- `L(A,B) = Σ_{m∈ℤ} (-1)^m q^{Bm + 75m(m+1)/2} / (1 - q^{A+25m})`. -/
noncomputable def L (q : ℂ) (A B : ℤ) : ℂ := ∑' m : ℤ, LTerm q A B m

/-- `T_B`: the `A = 0` sum with the singular `m = 0` term omitted. -/
noncomputable def Tt (q : ℂ) (B : ℤ) : ℂ :=
  ∑' m : ℤ, if m = 0 then 0 else LTerm q 0 B m

theorem S5_split (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (b : ℤ) :
    S5 q b = Tt q (5 * b - 35) +
      (-(q ^ (b + 2)) * L q 5 (5 * b - 20) +
        q ^ (2 * b + 7) * L q 10 (5 * b - 5) +
        -(q ^ (3 * b + 15)) * L q 15 (5 * b + 10) +
        q ^ (4 * b + 26) * L q 20 (5 * b + 25)) := by
  unfold S5
  rw [tsum_int_split_five (S5Term_summable q hq hq0 b), Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    add_zero]
  have e3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have e4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  rw [e3, e4]
  simp only [Nat.cast_ofNat]
  have h0 : (∑' m : ℤ, S5Term q b (5 * m)) = Tt q (5 * b - 35) := by
    unfold Tt
    refine tsum_congr fun m => ?_
    by_cases hm : m = 0
    · subst hm; simp [S5Term]
    · rw [if_neg hm]
      have := S5Term_split q hq0 b 0 m (by omega)
      simp only [add_zero, mul_zero, zero_mul, zpow_zero, one_mul, Int.zero_ediv] at this
      rw [this]
  have hr : ∀ r : ℤ, 1 ≤ r → r ≤ 4 →
      (∑' m : ℤ, S5Term q b (5 * m + r)) =
        (-1 : ℂ) ^ r * q ^ (b * r + r * (3 * r + 1) / 2) * L q (5 * r) (5 * b + 15 * r - 35) := by
    intro r h1 h4
    unfold L
    rw [← tsum_mul_left]
    exact tsum_congr fun m => S5Term_split q hq0 b r m (by omega)
  rw [h0, hr 1 (by norm_num) (by norm_num), hr 2 (by norm_num) (by norm_num),
    hr 3 (by norm_num) (by norm_num), hr 4 (by norm_num) (by norm_num)]
  norm_num
  ring_nf


theorem two_dvd_three_mul (n : ℤ) : (2 : ℤ) ∣ 3 * n * (n + 1) := by
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨3 * k * (n + 1), by rw [hk]; ring⟩
  · exact ⟨3 * n * (k + 1), by rw [hk]; ring⟩

theorem Sigma_eq_L (q : ℂ) (hq0 : q ≠ 0) (A B : ℤ) :
    Sigma (q ^ A) (q ^ B) (q ^ 25) = L q A B := by
  unfold Sigma L
  refine tsum_congr fun n => ?_
  unfold SigmaTerm LTerm
  have h25 : ∀ k : ℤ, ((q ^ 25 : ℂ)) ^ k = q ^ (25 * k) := by
    intro k; rw [← zpow_natCast, ← zpow_mul]; norm_cast
  rw [h25, h25, ← zpow_mul,
    show 25 * (3 * n * (n + 1) / 2) = 75 * n * (n + 1) / 2 by
      rw [← Int.mul_ediv_assoc _ (two_dvd_three_mul n)]; ring_nf,
    zpow_add₀ hq0 (B * n), ← zpow_add₀ hq0 A (25 * n), mul_comm B n]
  ring

theorem Sigma10_eq_L (q : ℂ) (hq0 : q ≠ 0) : Sigma10 q = L q 5 0 := by
  unfold Sigma10 Sigma5
  rw [if_neg (by norm_num)]
  rw [← Sigma_eq_L q hq0]
  norm_num

theorem Sigma20_eq_L (q : ℂ) (hq0 : q ≠ 0) : Sigma20 q = L q 10 0 := by
  unfold Sigma20 Sigma5
  rw [if_neg (by norm_num)]
  rw [← Sigma_eq_L q hq0]
  norm_num


theorem LTerm_shift_one (q : ℂ) (hq0 : q ≠ 0) (m : ℤ) :
    LTerm q (-5) (-30) (m + 1) = -(q ^ (45 : ℤ)) * LTerm q 20 45 m := by
  unfold LTerm
  have he : -30 * (m + 1) + 75 * (m + 1) * (m + 1 + 1) / 2 =
      45 + (45 * m + 75 * m * (m + 1) / 2) := by
    have hX : 75 * (m + 1) * (m + 1 + 1) = 75 * m * (m + 1) + (75 * (m + 1)) * 2 + 0 := by ring
    rw [hX, half_split _ _ _ (two_dvd_mul_succ m) (by norm_num)]
    ring
  rw [he, zpow_add₀ hq0, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    show -5 + 25 * (m + 1) = 20 + 25 * m by ring]
  ring

/-- (shift), multiplied out: `L(-5,-30) = -q^45 L(20,45)`. -/
theorem L_neg5 (q : ℂ) (hq0 : q ≠ 0) : L q (-5) (-30) = -(q ^ 45) * L q 20 45 := by
  unfold L
  rw [← tsum_mul_left, ← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  simp only [Equiv.coe_addRight]
  rw [LTerm_shift_one q hq0 m, zpow_ofNat]

/-- The Atkin–Swinnerton-Dyer function `g(z,Q)` (Andrews–Berndt (2.3.11), in the form of Q8231 (g)). -/
noncomputable def gASD (z Q : ℂ) : ℂ :=
  z * (qPochhammerInf (z ^ 2) Q * qPochhammerInf (Q / z ^ 2) Q) /
      (qPochhammerInf z Q * qPochhammerInf (Q / z) Q) * Sigma z 1 Q -
    z ^ 3 * Sigma (z ^ 2) (z ^ 3) Q -
    ∑' n : ℤ, if n = 0 then 0 else
      (-1 : ℂ) ^ n * z ^ (-3 * n) * Q ^ (3 * n * (n + 1) / 2) / (1 - Q ^ n)

theorem Sigma_nat_eq_L (q : ℂ) (hq0 : q ≠ 0) (a b : ℕ) :
    Sigma (q ^ a) (q ^ b) (q ^ 25) = L q a b := by
  have := Sigma_eq_L q hq0 a b
  simpa using this

theorem Sigma_one_eq_L (q : ℂ) (hq0 : q ≠ 0) (a : ℕ) :
    Sigma (q ^ a) 1 (q ^ 25) = L q a 0 := by
  have := Sigma_nat_eq_L q hq0 a 0
  simpa using this

theorem gTail_eq_Tt (q : ℂ) (hq0 : q ≠ 0) (k : ℕ) :
    (∑' n : ℤ, if n = 0 then 0 else
      (-1 : ℂ) ^ n * (q ^ k) ^ (-3 * n) * (q ^ 25) ^ (3 * n * (n + 1) / 2) / (1 - (q ^ 25) ^ n)) =
      Tt q (-3 * k) := by
  unfold Tt
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  rw [if_neg hn, if_neg hn]
  unfold LTerm
  have h25 : ∀ j : ℤ, ((q ^ 25 : ℂ)) ^ j = q ^ (25 * j) := by
    intro j; rw [← zpow_natCast, ← zpow_mul]; norm_cast
  have hk : ((q ^ k : ℂ)) ^ (-3 * n) = q ^ (-3 * (k : ℤ) * n) := by
    rw [← zpow_natCast, ← zpow_mul]; ring_nf
  rw [h25, h25, hk,
    show 25 * (3 * n * (n + 1) / 2) = 75 * n * (n + 1) / 2 by
      rw [← Int.mul_ediv_assoc _ (two_dvd_three_mul n)]; ring_nf,
    mul_assoc ((-1 : ℂ) ^ n), ← zpow_add₀ hq0, zero_add]

theorem P1_eq (q : ℂ) : P1 q = qPochhammerInf (q ^ 5) (q ^ 25) * qPochhammerInf (q ^ 20) (q ^ 25) := by
  unfold P1 P5; norm_num <;> congr 1 <;> norm_cast

theorem P2_eq (q : ℂ) : P2 q = qPochhammerInf (q ^ 10) (q ^ 25) * qPochhammerInf (q ^ 15) (q ^ 25) := by
  unfold P2 P5; norm_num <;> congr 1 <;> norm_cast

/-- (g1). -/
theorem g_q5 (q : ℂ) (hq0 : q ≠ 0) :
    gASD (q ^ 5) (q ^ 25) = q ^ 5 * P2 q / P1 q * Sigma10 q - q ^ 15 * L q 10 15 - Tt q (-15) := by
  unfold gASD
  have e1 : (q ^ 5) ^ 2 = q ^ 10 := by ring
  have e2 : q ^ 25 / (q ^ 5) ^ 2 = q ^ 15 := by field_simp
  have e3 : q ^ 25 / q ^ 5 = q ^ 20 := by field_simp
  have e4 : (q ^ 5) ^ 3 = q ^ 15 := by ring
  rw [e2, e3, e1, e4, Sigma_one_eq_L q hq0, Sigma_nat_eq_L q hq0, gTail_eq_Tt q hq0,
    P1_eq, P2_eq, Sigma10_eq_L q hq0]
  push_cast
  ring_nf

/-- (g2). -/
theorem g_q10 (q : ℂ) (hq0 : q ≠ 0) :
    gASD (q ^ 10) (q ^ 25) = q ^ 10 * P1 q / P2 q * Sigma20 q - q ^ 30 * L q 20 30 - Tt q (-30) := by
  unfold gASD
  have e1 : (q ^ 10) ^ 2 = q ^ 20 := by ring
  have e2 : q ^ 25 / (q ^ 10) ^ 2 = q ^ 5 := by field_simp
  have e3 : q ^ 25 / q ^ 10 = q ^ 15 := by field_simp
  have e4 : (q ^ 10) ^ 3 = q ^ 30 := by ring
  rw [e2, e3, e1, e4, Sigma_one_eq_L q hq0, Sigma_nat_eq_L q hq0, gTail_eq_Tt q hq0,
    P1_eq, P2_eq, Sigma20_eq_L q hq0]
  push_cast
  ring_nf


/-! ## Assembly of (I) and (II) from the named classical inputs

`hW1`, `hW2`: the two specializations of the Watson three-term identity (Andrews–Berndt
Lemma 2.3.2); `hE5`: the Euler five-dissection in product form; `hG1`, `hG2`: the two
specializations of the Atkin–Swinnerton-Dyer duplication identity (Lemma 2.3.5) together with
the reflection `g(q^5) + g(q^20) = 1`.  All five checked numerically (Q8231; master mpmath). -/

section Assembly

variable (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
  (hP0 : P0 q ≠ 0) (hP1 : P1 q ≠ 0) (hP2 : P2 q ≠ 0)
  (hE5 : qPochhammerInf q q = P0 q * (P2 q / P1 q - q - q ^ 2 * P1 q / P2 q))

include hq hq0 hP0 hP1 hP2 hE5

theorem S5_one_formula
    (hW1 : q ^ 15 * L q 15 15 + L q 5 (-15) =
      q ^ 5 * P2 q / P1 q * Sigma20 q + P0 q ^ 2 / P2 q) :
    S5 q 1 = -gASD (q ^ 10) (q ^ 25) - q ^ 8 * Sigma20 q / P0 q * qPochhammerInf q q -
      q ^ 3 * P0 q ^ 2 / P2 q := by
  have hE' : qPochhammerInf q q / P0 q = P2 q / P1 q - q - q ^ 2 * P1 q / P2 q := by
    rw [hE5]; field_simp
  rw [S5_split q hq hq0 1, g_q10 q hq0]
  rw [Sigma20_eq_L q hq0] at hW1 ⊢
  norm_num
  try simp only [zpow_ofNat]
  linear_combination (-q ^ 3) * hW1 + (q ^ 8 * L q 10 0) * hE'

theorem S5_four_formula
    (hW2 : q ^ 30 * L q 15 30 + L q (-5) (-30) =
      q ^ 10 * P1 q / P2 q * Sigma10 q - q ^ 5 * P0 q ^ 2 / P1 q) :
    S5 q 4 = -gASD (q ^ 5) (q ^ 25) + q ^ 5 * Sigma10 q / P0 q * qPochhammerInf q q +
      q ^ 2 * P0 q ^ 2 / P1 q := by
  have hE' : qPochhammerInf q q / P0 q = P2 q / P1 q - q - q ^ 2 * P1 q / P2 q := by
    rw [hE5]; field_simp
  rw [L_neg5 q hq0, Sigma10_eq_L q hq0] at hW2
  have h3 : -(q ^ 27 * L q 15 30) + q ^ 42 * L q 20 45 =
      -(q ^ 7 * P1 q / P2 q * L q 5 0) + q ^ 2 * P0 q ^ 2 / P1 q := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hq0)
    linear_combination (-1 : ℂ) * hW2
  rw [S5_split q hq hq0 4, g_q5 q hq0]
  rw [Sigma10_eq_L q hq0]
  norm_num
  try simp only [zpow_ofNat]
  linear_combination h3 + (-q ^ 5 * L q 5 0) * hE'

theorem S5_const_of
    (hW1 : q ^ 15 * L q 15 15 + L q 5 (-15) =
      q ^ 5 * P2 q / P1 q * Sigma20 q + P0 q ^ 2 / P2 q)
    (hW2 : q ^ 30 * L q 15 30 + L q (-5) (-30) =
      q ^ 10 * P1 q / P2 q * Sigma10 q - q ^ 5 * P0 q ^ 2 / P1 q)
    (hG1 : 1 - gASD (q ^ 10) (q ^ 25) + 2 * gASD (q ^ 5) (q ^ 25) =
      P0 q ^ 2 * P2 q ^ 2 / P1 q ^ 3) :
    1 + S5 q 1 - 2 * S5 q 4 =
      (P0 q * P2 q / P1 q ^ 2 - 2 * q ^ 5 * Sigma10 q / P0 q +
       q * P0 q / P1 q - q ^ 8 * Sigma20 q / P0 q) * qPochhammerInf q q := by
  have hA := S5_one_formula q hq hq0 hP0 hP1 hP2 hE5 hW1
  have hB := S5_four_formula q hq hq0 hP0 hP1 hP2 hE5 hW2
  have hC1 : P0 q ^ 2 * P2 q ^ 2 / P1 q ^ 3 - q ^ 3 * P0 q ^ 2 / P2 q -
      2 * q ^ 2 * P0 q ^ 2 / P1 q =
      (P0 q * P2 q / P1 q ^ 2 + q * P0 q / P1 q) * qPochhammerInf q q := by
    rw [hE5]; field_simp; ring
  rw [hA, hB]
  linear_combination hG1 + hC1

theorem S5_period_of
    (hW1 : q ^ 15 * L q 15 15 + L q 5 (-15) =
      q ^ 5 * P2 q / P1 q * Sigma20 q + P0 q ^ 2 / P2 q)
    (hW2 : q ^ 30 * L q 15 30 + L q (-5) (-30) =
      q ^ 10 * P1 q / P2 q * Sigma10 q - q ^ 5 * P0 q ^ 2 / P1 q)
    (hG2 : 2 * gASD (q ^ 10) (q ^ 25) + gASD (q ^ 5) (q ^ 25) =
      -(q ^ 5 * P0 q ^ 2 * P1 q ^ 2 / P2 q ^ 3)) :
    2 * S5 q 1 + S5 q 4 =
      (q ^ 5 * Sigma10 q / P0 q + q ^ 2 * P0 q / P2 q -
       2 * q ^ 8 * Sigma20 q / P0 q - q ^ 3 * P0 q * P1 q / P2 q ^ 2) *
      qPochhammerInf q q := by
  have hA := S5_one_formula q hq hq0 hP0 hP1 hP2 hE5 hW1
  have hB := S5_four_formula q hq hq0 hP0 hP1 hP2 hE5 hW2
  have hC2 : q ^ 5 * P0 q ^ 2 * P1 q ^ 2 / P2 q ^ 3 - 2 * q ^ 3 * P0 q ^ 2 / P2 q +
      q ^ 2 * P0 q ^ 2 / P1 q =
      (q ^ 2 * P0 q / P2 q - q ^ 3 * P0 q * P1 q / P2 q ^ 2) * qPochhammerInf q q := by
    rw [hE5]; field_simp; ring
  rw [hA, hB]
  linear_combination (-1 : ℂ) * hG2 + hC2

end Assembly

/-! ## E5 discharged (lane B, `Entry_2_1_2_E5.euler_five_dissection_product_Appell`) -/

theorem qPochInf_ne_zero (a Q : ℂ) (ha : ‖a‖ < 1) (hQ : ‖Q‖ < 1) : qPochhammerInf a Q ≠ 0 :=
  RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch a Q hQ
    (fun n => RNotes.finiteQPoch_ne_zero_of_norm_lt_one a Q ha hQ n)

theorem P0_ne_zero (q : ℂ) (hq : ‖q‖ < 1) : P0 q ≠ 0 := by
  have h25 : ‖q ^ 25‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  unfold P0 P5; rw [if_pos rfl]; exact qPochInf_ne_zero _ _ h25 h25

theorem P1_ne_zero (q : ℂ) (hq : ‖q‖ < 1) : P1 q ≠ 0 := by
  have hk : ∀ k : ℕ, k ≠ 0 → ‖q ^ k‖ < 1 := fun k hk => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hk
  rw [P1_eq]
  exact mul_ne_zero (qPochInf_ne_zero _ _ (hk 5 (by norm_num)) (hk 25 (by norm_num)))
    (qPochInf_ne_zero _ _ (hk 20 (by norm_num)) (hk 25 (by norm_num)))

theorem P2_ne_zero (q : ℂ) (hq : ‖q‖ < 1) : P2 q ≠ 0 := by
  have hk : ∀ k : ℕ, k ≠ 0 → ‖q ^ k‖ < 1 := fun k hk => by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hk
  rw [P2_eq]
  exact mul_ne_zero (qPochInf_ne_zero _ _ (hk 10 (by norm_num)) (hk 25 (by norm_num)))
    (qPochInf_ne_zero _ _ (hk 15 (by norm_num)) (hk 25 (by norm_num)))

/-- (I) from W1, W2, G1 only. -/
theorem S5_const_of_WG (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hW1 : q ^ 15 * L q 15 15 + L q 5 (-15) =
      q ^ 5 * P2 q / P1 q * Sigma20 q + P0 q ^ 2 / P2 q)
    (hW2 : q ^ 30 * L q 15 30 + L q (-5) (-30) =
      q ^ 10 * P1 q / P2 q * Sigma10 q - q ^ 5 * P0 q ^ 2 / P1 q)
    (hG1 : 1 - gASD (q ^ 10) (q ^ 25) + 2 * gASD (q ^ 5) (q ^ 25) =
      P0 q ^ 2 * P2 q ^ 2 / P1 q ^ 3) :
    1 + S5 q 1 - 2 * S5 q 4 =
      (P0 q * P2 q / P1 q ^ 2 - 2 * q ^ 5 * Sigma10 q / P0 q +
       q * P0 q / P1 q - q ^ 8 * Sigma20 q / P0 q) * qPochhammerInf q q :=
  S5_const_of q hq hq0 (P0_ne_zero q hq) (P1_ne_zero q hq) (P2_ne_zero q hq)
    (RNotes.PartIII.Chapter02.Entry_2_1_2_E5.euler_five_dissection_product_Appell q hq) hW1 hW2 hG1

/-- (II) from W1, W2, G2 only. -/
theorem S5_period_of_WG (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hW1 : q ^ 15 * L q 15 15 + L q 5 (-15) =
      q ^ 5 * P2 q / P1 q * Sigma20 q + P0 q ^ 2 / P2 q)
    (hW2 : q ^ 30 * L q 15 30 + L q (-5) (-30) =
      q ^ 10 * P1 q / P2 q * Sigma10 q - q ^ 5 * P0 q ^ 2 / P1 q)
    (hG2 : 2 * gASD (q ^ 10) (q ^ 25) + gASD (q ^ 5) (q ^ 25) =
      -(q ^ 5 * P0 q ^ 2 * P1 q ^ 2 / P2 q ^ 3)) :
    2 * S5 q 1 + S5 q 4 =
      (q ^ 5 * Sigma10 q / P0 q + q ^ 2 * P0 q / P2 q -
       2 * q ^ 8 * Sigma20 q / P0 q - q ^ 3 * P0 q * P1 q / P2 q ^ 2) *
      qPochhammerInf q q :=
  S5_period_of q hq hq0 (P0_ne_zero q hq) (P1_ne_zero q hq) (P2_ne_zero q hq)
    (RNotes.PartIII.Chapter02.Entry_2_1_2_E5.euler_five_dissection_product_Appell q hq) hW1 hW2 hG2

end RNotes.PartIII.Chapter02.Entry_2_1_2.S5Route


