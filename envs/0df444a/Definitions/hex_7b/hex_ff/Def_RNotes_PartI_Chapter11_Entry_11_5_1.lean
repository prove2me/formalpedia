-- Prove2me | Definitions.hex_7b.hex_ff.Def_RNotes_PartI_Chapter11_Entry_11_5_1
-- name    : RNotes_PartI_Chapter11_Entry_11_5_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:19:04.6809+00:00
-- url     : https://prove2.me/theorems/7bffeafa-1cc5-5b2e-b521-e1b7325c8092
-- title:
--   Lost Notebook formalization support module PartI.Chapter11.Entry_11_5_1
-- statement:
--   Support module `RNotes.PartI.Chapter11.Entry_11_5_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 72 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter11.Entry_11_5_1 of the rnote repository at 10f18208.

import Definitions.hex_7c.hex_13.Def_RNotes_PartI_Chapter11_Statements
import Definitions.hex_85.hex_8f.Def_RNotes_PartI_Chapter11_Entry_11_5_1_SignedBailey
import Definitions.hex_46.hex_68.Def_RNotes_Upstream_FiniteQBinomial
import Definitions.hex_17.hex_46.Def_RNotes_PartII_Chapter02_Entry_2_3_1
import Definitions.hex_cf.hex_e8.Def_RNotes_PartII_Chapter05_Entry_5_4_1_Finite

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 11.5.1

Andrews--Berndt, printed p. 257, one-based PDF p. 261 (lost notebook pp. 12,
12, 34).

Transcription, `|q| < 1`:

* (11.5.3)  `∑_{n≥0} (-1)^n (-q;q^2)_n q^{n(n+1)/2} / (q^{n+1};q)_{n+1}
              = ∑_{n≥0} (-1)^n q^{4n^2+n} (1 + q^{6n+3})`
* (11.5.4)  `∑_{n≥0} (-1)^n (-q;q^2)_n q^{n(n+3)/2} / (q^{n+1};q)_{n+1}
              = ∑_{n≥0} (-1)^n q^{4n^2+3n} (1 + q^{2n+1})`
* (11.5.5)  `∑_{n≥0} (-1)^n (q^{4n+6};q^4)_n q^{2n(n+1)} / (-q;q)_{4n+2}
              = ∑_{n≥0} q^{4n^2+3n} (1 - q^{2n+1})`

Lean propositions: `Entry_11_5_1.part01`, `part02`, `part03` of `Statements`.
The exponents `n(n+1)/2`, `n(n+3)/2` are natural-number divisions of even
numbers, hence exact.

Numerical check (mpmath, 40 digits, q = 0.31+0.22i, -0.45+0.1i, 0.5-0.3i):
residuals `< 6e-41`.  Verdict: TRUE (all three).  (Book proof: Slater's
Bailey-pair table; proofs left open.)
-/

namespace RNotes.PartI.Chapter11.Entry_11_5_1


open RNotes
open scoped BigOperators

private def alphaOne (q : ℂ) (k : ℕ) : ℂ :=
  if k % 2 = 0 then
    (-1 : ℂ) ^ (k / 2) * q ^ (2 * (k / 2) ^ 2)
  else
    (-1 : ℂ) ^ (k / 2 + 1) * q ^ (2 * (k / 2 + 1) ^ 2)

private noncomputable def betaOne (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) (q ^ 2) n /
    Upstream.finiteQPoch (q ^ 2) q (2 * n)

private def pairDenom (q : ℂ) (n k : ℕ) : ℂ :=
  Upstream.finiteQPoch q q (n - k) *
    Upstream.finiteQPoch (q ^ 2) q (n + k)

private noncomputable def leftTermOne (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * poch (-q) (q ^ 2) n *
    q ^ (n * (n + 1) / 2) /
      poch (q ^ (n + 1)) q (n + 1)

private lemma triangularEqHalf (n : ℕ) :
    RNotesQseries.triangular n = n * (n + 1) / 2 := by
  have h := RNotesQseries.two_mul_triangular n
  change 2 * RNotesQseries.triangular n = n * (n + 1) at h
  omega

private lemma triEven (n : ℕ) :
    RNotesQseries.triangular (2 * n) = n * (2 * n + 1) := by
  have h := RNotesQseries.two_mul_triangular (2 * n)
  change 2 * RNotesQseries.triangular (2 * n) =
    (2 * n) * (2 * n + 1) at h
  nlinarith

private lemma triOdd (n : ℕ) :
    RNotesQseries.triangular (2 * n + 1) =
      (2 * n + 1) * (n + 1) := by
  have h := RNotesQseries.two_mul_triangular (2 * n + 1)
  change 2 * RNotesQseries.triangular (2 * n + 1) =
    (2 * n + 1) * (2 * n + 2) at h
  nlinarith

private lemma negOnePowEven (n : ℕ) :
    (-1 : ℂ) ^ (2 * n) = 1 := by
  rw [pow_mul]
  norm_num

private lemma negOnePowOdd (n : ℕ) :
    (-1 : ℂ) ^ (2 * n + 1) = -1 := by
  rw [pow_add, negOnePowEven]
  norm_num

private lemma iPowEven (n : ℕ) :
    (Complex.I : ℂ) ^ (2 * n) = (-1 : ℂ) ^ n := by
  rw [pow_mul, Complex.I_sq]

private lemma negIPowEven (n : ℕ) :
    (-Complex.I : ℂ) ^ (2 * n) = (-1 : ℂ) ^ n := by
  rw [pow_mul, neg_sq, Complex.I_sq]

private lemma iPowOdd (n : ℕ) :
    (Complex.I : ℂ) ^ (2 * n + 1) = (-1 : ℂ) ^ n * Complex.I := by
  rw [pow_add, iPowEven]
  simp

private lemma negIPowOdd (n : ℕ) :
    (-Complex.I : ℂ) ^ (2 * n + 1) =
      (-1 : ℂ) ^ n * (-Complex.I) := by
  rw [pow_add, negIPowEven]
  simp

private lemma iPowEvenSucc (n : ℕ) :
    (Complex.I : ℂ) ^ (2 * n + 2) = (-1 : ℂ) ^ (n + 1) := by
  rw [show 2 * n + 2 = 2 * (n + 1) by omega, iPowEven]

private lemma negIPowEvenSucc (n : ℕ) :
    (-Complex.I : ℂ) ^ (2 * n + 2) = (-1 : ℂ) ^ (n + 1) := by
  rw [show 2 * n + 2 = 2 * (n + 1) by omega, negIPowEven]

private lemma qTriEqS (q s : ℂ) (hs : s ^ 2 = q) (k : ℕ) :
    q ^ RNotesQseries.triangular k =
      s ^ (k * (k + 1)) := by
  calc
    q ^ RNotesQseries.triangular k =
        (s ^ 2) ^ RNotesQseries.triangular k := by rw [hs]
    _ = s ^ (2 * RNotesQseries.triangular k) := by rw [pow_mul]
    _ = s ^ (k * (k + 1)) := by
      rw [RNotesQseries.two_mul_triangular]

private lemma invOfSqEqNeg (a q : ℂ) (ha : a ^ 2 = -q)
    (hq0 : q ≠ 0) : a⁻¹ = -a / q := by
  have ha0 : a ≠ 0 := by
    intro h
    apply hq0
    calc
      q = -a ^ 2 := by rw [ha]; ring
      _ = 0 := by simp [h]
  field_simp [ha0, hq0]
  rw [ha]
  ring

private lemma directWeight (c s q : ℂ) (hs : s ^ 2 = q) (k : ℕ) :
    (c * s) ^ (k + 1) * q ^ RNotesQseries.triangular k =
      c ^ (k + 1) * s ^ ((k + 1) ^ 2) := by
  rw [mul_pow, qTriEqS q s hs k, mul_assoc, ← pow_add]
  congr 2
  ring

private lemma inverseWeight (a q s : ℂ) (ha : a ^ 2 = -q)
    (hs : s ^ 2 = q) (hq0 : q ≠ 0) (k : ℕ) :
    (a⁻¹) ^ k * q ^ RNotesQseries.triangular k =
      (-a) ^ k * s ^ (k * (k - 1)) := by
  rw [invOfSqEqNeg a q ha hq0]
  apply (mul_left_cancel₀ (pow_ne_zero k hq0))
  calc
    q ^ k * ((-a / q) ^ k * q ^ RNotesQseries.triangular k) =
        (-a) ^ k * q ^ RNotesQseries.triangular k := by
      rw [div_pow]
      field_simp [pow_ne_zero k hq0] <;> ring
    _ = (-a) ^ k * s ^ (k * (k + 1)) := by
      rw [qTriEqS q s hs k]
    _ = q ^ k * ((-a) ^ k * s ^ (k * (k - 1))) := by
      have hqpow : q ^ k = s ^ (2 * k) := by
        rw [← hs, pow_mul]
      rw [hqpow]
      have hexp : k * (k + 1) = 2 * k + k * (k - 1) := by
        cases k with
        | zero => rfl
        | succ k => simp; ring
      calc
        (-a) ^ k * s ^ (k * (k + 1)) =
            (-a) ^ k * s ^ (2 * k + k * (k - 1)) := by rw [hexp]
        _ = (-a) ^ k * (s ^ (2 * k) * s ^ (k * (k - 1))) := by
          rw [pow_add]
        _ = s ^ (2 * k) * ((-a) ^ k * s ^ (k * (k - 1))) := by ring

private lemma sFourPow (q s : ℂ) (hs : s ^ 2 = q) (r : ℕ) :
    s ^ (4 * r) = q ^ (2 * r) := by
  calc
    s ^ (4 * r) = s ^ (2 * (2 * r)) := by congr 1; omega
    _ = (s ^ 2) ^ (2 * r) := by rw [← pow_mul]
    _ = q ^ (2 * r) := by rw [hs]

private lemma rawAlphaPlusFormula (q s : ℂ) (hs : s ^ 2 = q)
    (hq0 : q ≠ 0) (k : ℕ) :
    RNotes.PartII.Chapter05.Entry_5_4_1.rawAlpha (Complex.I * s) q k =
      Complex.I ^ (k + 1) * s ^ ((k + 1) ^ 2) +
        (-Complex.I) ^ k * s ^ (k ^ 2) := by
  have hsq : (Complex.I * s) ^ 2 = -q := by
    rw [mul_pow, Complex.I_sq, hs]
    ring
  have hd := directWeight Complex.I s q hs k
  have hi0 := inverseWeight (Complex.I * s) q s hsq hs hq0 k
  have hi :
      ((Complex.I * s)⁻¹) ^ k * q ^ RNotesQseries.triangular k =
        (-Complex.I) ^ k * s ^ (k ^ 2) := by
    have hexp : k + k * (k - 1) = k ^ 2 := by
      cases k with
      | zero => rfl
      | succ k => simp; ring
    calc
      _ = (-(Complex.I * s)) ^ k * s ^ (k * (k - 1)) := hi0
      _ = (-Complex.I) ^ k * s ^ (k ^ 2) := by
        rw [show -(Complex.I * s) = (-Complex.I) * s by ring,
          mul_pow, mul_assoc, ← pow_add, hexp]
  unfold RNotes.PartII.Chapter05.Entry_5_4_1.rawAlpha
  rw [add_mul, hd, hi]

private lemma rawAlphaMinusFormula (q s : ℂ) (hs : s ^ 2 = q)
    (hq0 : q ≠ 0) (k : ℕ) :
    RNotes.PartII.Chapter05.Entry_5_4_1.rawAlpha (-Complex.I * s) q k =
      (-Complex.I) ^ (k + 1) * s ^ ((k + 1) ^ 2) +
        Complex.I ^ k * s ^ (k ^ 2) := by
  have hsq : (-Complex.I * s) ^ 2 = -q := by
    calc
      (-Complex.I * s) ^ 2 = (-(Complex.I * s)) ^ 2 := by ring
      _ = (Complex.I * s) ^ 2 := by ring
      _ = -q := by rw [mul_pow, Complex.I_sq, hs]; ring
  have hd := directWeight (-Complex.I) s q hs k
  have hi0 := inverseWeight (-Complex.I * s) q s hsq hs hq0 k
  have hi :
      ((-Complex.I * s)⁻¹) ^ k * q ^ RNotesQseries.triangular k =
        Complex.I ^ k * s ^ (k ^ 2) := by
    have hexp : k + k * (k - 1) = k ^ 2 := by
      cases k with
      | zero => rfl
      | succ k => simp; ring
    calc
      _ = (-(-Complex.I * s)) ^ k * s ^ (k * (k - 1)) := hi0
      _ = Complex.I ^ k * s ^ (k ^ 2) := by
        rw [show -(-Complex.I * s) = Complex.I * s by ring,
          mul_pow, mul_assoc, ← pow_add, hexp]
  unfold RNotes.PartII.Chapter05.Entry_5_4_1.rawAlpha
  rw [add_mul, hd, hi]

private theorem rawAlphaAdd (q s : ℂ) (hs : s ^ 2 = q)
    (hq0 : q ≠ 0) (k : ℕ) :
    RNotes.PartII.Chapter05.Entry_5_4_1.rawAlpha (Complex.I * s) q k +
      RNotes.PartII.Chapter05.Entry_5_4_1.rawAlpha (-Complex.I * s) q k =
        2 * alphaOne q k := by
  rw [rawAlphaPlusFormula q s hs hq0 k,
    rawAlphaMinusFormula q s hs hq0 k]
  by_cases hk : k % 2 = 0
  · have hkEq : k = 2 * (k / 2) := by omega
    rw [hkEq]
    have hmod : (2 * (k / 2)) % 2 = 0 := by omega
    have hdiv : (2 * (k / 2)) / 2 = k / 2 := by omega
    calc
      _ = 2 * (-1 : ℂ) ^ (k / 2) * s ^ ((2 * (k / 2)) ^ 2) := by
        simp only [iPowOdd (k / 2), negIPowOdd (k / 2),
          negIPowEven (k / 2), iPowEven (k / 2)]
        ring
      _ = 2 * (-1 : ℂ) ^ (k / 2) * q ^ (2 * (k / 2) ^ 2) := by
        rw [show (2 * (k / 2)) ^ 2 = 4 * (k / 2) ^ 2 by ring,
          sFourPow q s hs ((k / 2) ^ 2)]
      _ = 2 * alphaOne q (2 * (k / 2)) := by
        simp [alphaOne, hmod, hdiv]
        ring
  · have hkEq : k = 2 * (k / 2) + 1 := by omega
    rw [hkEq]
    have hmod : (2 * (k / 2) + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * (k / 2) + 1) / 2 = k / 2 := by omega
    have hExp : 2 * (k / 2) + 1 + 1 = 2 * (k / 2) + 2 := by omega
    rw [hExp]
    calc
      _ = 2 * (-1 : ℂ) ^ (k / 2 + 1) * s ^ ((2 * (k / 2) + 2) ^ 2) := by
        simp only [iPowEvenSucc (k / 2), negIPowEvenSucc (k / 2),
          negIPowOdd (k / 2), iPowOdd (k / 2)]
        ring
      _ = 2 * (-1 : ℂ) ^ (k / 2 + 1) * q ^ (2 * (k / 2 + 1) ^ 2) := by
        rw [show (2 * (k / 2) + 2) ^ 2 = 4 * (k / 2 + 1) ^ 2 by ring,
          sFourPow q s hs ((k / 2 + 1) ^ 2)]
      _ = 2 * alphaOne q (2 * (k / 2) + 1) := by
        simp [alphaOne, hmod, hdiv]
        ring

private theorem oddRawProduct (q a : ℂ) (ha2 : a ^ 2 = -q)
    (ha : a ≠ 0) (n : ℕ) :
    (1 + a) * Upstream.finiteQPoch (-a * q) q n *
        Upstream.finiteQPoch (-q / a) q n =
      Upstream.finiteQPoch (-q) (q ^ 2) n * (1 + a * q ^ n) := by
  have hparam : -q / a = a := by
    apply (div_eq_iff ha).2
    calc
      -q = a ^ 2 := ha2.symm
      _ = a * a := by ring
  have hhead :
      Upstream.finiteQPoch (-a) q (n + 1) =
        (1 + a) * Upstream.finiteQPoch (-a * q) q n := by
    simpa only [sub_neg_eq_add] using
      (RNotes.finiteQPoch_succ_head (-a) q n)
  have htail :
      Upstream.finiteQPoch (-a) q (n + 1) =
        Upstream.finiteQPoch (-a) q n * (1 + a * q ^ n) := by
    simp only [Upstream.finiteQPoch_succ, neg_mul, sub_neg_eq_add]
  have hpair :=
    RNotes.PartII.Chapter02.Entry_2_3_1.finiteQPoch_mul_neg a q n
  calc
    (1 + a) * Upstream.finiteQPoch (-a * q) q n *
        Upstream.finiteQPoch (-q / a) q n =
      Upstream.finiteQPoch (-a) q (n + 1) *
        Upstream.finiteQPoch a q n := by
          rw [hparam, hhead]
    _ = Upstream.finiteQPoch (-a) q n *
        Upstream.finiteQPoch a q n * (1 + a * q ^ n) := by
          rw [htail]
          ring
    _ = Upstream.finiteQPoch (-q) (q ^ 2) n * (1 + a * q ^ n) := by
          rw [mul_comm (Upstream.finiteQPoch (-a) q n)
            (Upstream.finiteQPoch a q n), hpair, ha2]

private theorem rawBetaClosed (q a : ℂ) (ha2 : a ^ 2 = -q)
    (ha : a ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) :
    RNotes.PartII.Chapter05.Entry_5_4_1.rawBeta a q n =
      betaOne q n * (1 + a * q ^ n) := by
  have hprod := oddRawProduct q a ha2 ha n
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hden : Upstream.finiteQPoch (q ^ 2) q (2 * n) ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (q ^ 2) q hq2 hq (2 * n)
  have h1q : 1 - q ≠ 0 := by
    intro h
    have hq1 : q = 1 := by linear_combination -h
    rw [hq1, norm_one] at hq
    exact (lt_irrefl 1) hq
  have hshift :
      Upstream.finiteQPoch q q (2 * n + 1) =
        (1 - q) * Upstream.finiteQPoch (q ^ 2) q (2 * n) := by
    simpa only [show q * q = q ^ 2 by ring] using
      (RNotes.finiteQPoch_succ_head q q (2 * n))
  have hratio :
      (1 - q) / Upstream.finiteQPoch q q (2 * n + 1) =
        1 / Upstream.finiteQPoch (q ^ 2) q (2 * n) := by
    rw [hshift]
    field_simp [h1q, hden]
  unfold RNotes.PartII.Chapter05.Entry_5_4_1.rawBeta betaOne
  calc
    (1 + a) * (1 - q) *
        (Upstream.finiteQPoch (-a * q) q n *
          Upstream.finiteQPoch (-q / a) q n /
            Upstream.finiteQPoch q q (2 * n + 1)) =
      ((1 + a) * Upstream.finiteQPoch (-a * q) q n *
        Upstream.finiteQPoch (-q / a) q n) *
          ((1 - q) / Upstream.finiteQPoch q q (2 * n + 1)) := by ring
    _ = (Upstream.finiteQPoch (-q) (q ^ 2) n *
        (1 + a * q ^ n)) *
          ((1 - q) / Upstream.finiteQPoch q q (2 * n + 1)) := by
            rw [hprod]
    _ = Upstream.finiteQPoch (-q) (q ^ 2) n /
        Upstream.finiteQPoch (q ^ 2) q (2 * n) *
          (1 + a * q ^ n) := by
            rw [hratio]
            ring

private theorem finitePairOne (q : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) :
    ∀ n, (∑ k ∈ Finset.range (n + 1),
      alphaOne q k / pairDenom q n k) = betaOne q n := by
  let s := Complex.sqrt q
  have hs : s ^ 2 = q := by
    simpa [s, Complex.sqrt] using
      (Complex.cpow_nat_inv_pow q (n := 2) (by norm_num))
  have hs0 : s ≠ 0 := by
    intro h
    apply hq0
    calc
      q = s ^ 2 := hs.symm
      _ = 0 := by simp [h]
  let a : ℂ := Complex.I * s
  have ha2 : a ^ 2 = -q := by
    dsimp [a]
    rw [mul_pow, Complex.I_sq, hs]
    ring
  have ha0 : a ≠ 0 := by
    dsimp [a]
    exact mul_ne_zero Complex.I_ne_zero hs0
  have hmina2 : (-a) ^ 2 = -q := by
    rw [neg_sq, ha2]
  have hmina0 : -a ≠ 0 := neg_ne_zero.mpr ha0
  intro n
  have hplusRaw :
      RNotes.PartII.Chapter05.Entry_5_4_1.rawBeta a q n =
        RNotes.PartII.Chapter05.Entry_5_4_1.rawBaileySum a q n :=
    RNotes.PartII.Chapter05.Entry_5_4_1.rawBeta_eq_rawBaileySum_of_ne_zero
      a q ha0 hq hq0 n
  have hminusRaw :
      RNotes.PartII.Chapter05.Entry_5_4_1.rawBeta (-a) q n =
        RNotes.PartII.Chapter05.Entry_5_4_1.rawBaileySum (-a) q n :=
    RNotes.PartII.Chapter05.Entry_5_4_1.rawBeta_eq_rawBaileySum_of_ne_zero
      (-a) q hmina0 hq hq0 n
  have hplusClosed := rawBetaClosed q a ha2 ha0 hq n
  have hminusClosed := rawBetaClosed q (-a) hmina2 hmina0 hq n
  have hadd :
      2 * betaOne q n =
        2 * (∑ k ∈ Finset.range (n + 1),
          alphaOne q k / pairDenom q n k) := by
    calc
      2 * betaOne q n =
          RNotes.PartII.Chapter05.Entry_5_4_1.rawBeta a q n +
            RNotes.PartII.Chapter05.Entry_5_4_1.rawBeta (-a) q n := by
              rw [hplusClosed, hminusClosed]
              dsimp [a]
              ring
      _ = RNotes.PartII.Chapter05.Entry_5_4_1.rawBaileySum a q n +
            RNotes.PartII.Chapter05.Entry_5_4_1.rawBaileySum (-a) q n := by
              rw [hplusRaw, hminusRaw]
      _ = 2 * (∑ k ∈ Finset.range (n + 1),
          alphaOne q k / pairDenom q n k) := by
            unfold RNotes.PartII.Chapter05.Entry_5_4_1.rawBaileySum
            simp only [pairDenom]
            rw [← Finset.sum_add_distrib]
            calc
              _ = ∑ k ∈ Finset.range (n + 1),
                    (RNotes.PartII.Chapter05.Entry_5_4_1.rawAlpha a q k +
                      RNotes.PartII.Chapter05.Entry_5_4_1.rawAlpha (-a) q k) /
                      pairDenom q n k := by
                    apply Finset.sum_congr rfl
                    intro k hk
                    simp only [pairDenom]
                    rw [← add_div]
              _ = ∑ k ∈ Finset.range (n + 1),
                    (2 * alphaOne q k) / pairDenom q n k := by
                    apply Finset.sum_congr rfl
                    intro k hk
                    have hw :
                        RNotes.PartII.Chapter05.Entry_5_4_1.rawAlpha a q k +
                          RNotes.PartII.Chapter05.Entry_5_4_1.rawAlpha (-a) q k =
                            2 * alphaOne q k := by
                      simpa [a, neg_mul, pairDenom] using rawAlphaAdd q s hs hq0 k
                    rw [hw]
              _ = 2 * (∑ k ∈ Finset.range (n + 1),
                    alphaOne q k / pairDenom q n k) := by
                    symm
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro k hk
                    ring
  exact (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hadd).symm

private lemma alphaOneBound (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    ‖alphaOne q k‖ ≤ 2 := by
  unfold alphaOne
  split_ifs with h
  · calc
      ‖(-1 : ℂ) ^ (k / 2) * q ^ (2 * (k / 2) ^ 2)‖ =
          ‖q‖ ^ (2 * (k / 2) ^ 2) := by simp
      _ ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      _ ≤ 2 := by norm_num
  · calc
      ‖(-1 : ℂ) ^ (k / 2 + 1) *
          q ^ (2 * (k / 2 + 1) ^ 2)‖ =
          ‖q‖ ^ (2 * (k / 2 + 1) ^ 2) := by simp
      _ ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      _ ≤ 2 := by norm_num

private lemma summableNormPowTriangularLocal (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      ‖q ^ RNotesQseries.triangular n‖) := by
  have htheta := (summable_thetaNatTerm q q hq).norm
  apply htheta.congr
  intro n
  rw [thetaNatTerm, ← pow_add]
  congr 2
  rw [RNotesQseries.triangular, forward_triangular_eq_choose_add]
  omega

private lemma weightedAlphaSummable (q : ℂ) (hq : ‖q‖ < 1)
    (alpha : ℕ → ℂ) (halpha : ∀ k, ‖alpha k‖ ≤ 2) :
    Summable (fun k =>
      RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.weightedAlpha
        q alpha k) := by
  have htri := summableNormPowTriangularLocal q hq
  have hmajor : Summable (fun k : ℕ =>
      (2 : ℝ) * ‖q ^ RNotesQseries.triangular k‖) :=
    htri.mul_left 2
  apply hmajor.of_norm_bounded
  intro k
  have hsign : ‖(-1 : ℂ) ^ k‖ = 1 := by simp
  unfold RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.weightedAlpha
  rw [norm_mul, norm_mul, hsign]
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_right (halpha k)
      (norm_nonneg (q ^ RNotesQseries.triangular k)))

private lemma weightedAlphaOneEven (q : ℂ) (n : ℕ) :
    RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.weightedAlpha
      q (alphaOne q) (2 * n) =
        (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + n) := by
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  have hAlpha : alphaOne q (2 * n) =
      (-1 : ℂ) ^ n * q ^ (2 * n ^ 2) := by
    simp [alphaOne, hmod, hdiv]
  change alphaOne q (2 * n) * (-1 : ℂ) ^ (2 * n) *
    q ^ RNotesQseries.triangular (2 * n) =
      (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + n)
  rw [hAlpha, triEven, negOnePowEven]
  simp only [mul_one]
  rw [mul_assoc, ← pow_add]
  congr 2
  ring

private lemma weightedAlphaOneOdd (q : ℂ) (n : ℕ) :
    RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.weightedAlpha
      q (alphaOne q) (2 * n + 1) =
        (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + 7 * n + 3) := by
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hsign :
      (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (2 * n + 1) =
        (-1 : ℂ) ^ n := by
    rw [negOnePowOdd, pow_succ]
    ring
  calc
    RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.weightedAlpha
        q (alphaOne q) (2 * n + 1) =
      ((-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (2 * n + 1)) *
        (q ^ (2 * (n + 1) ^ 2) * q ^ ((2 * n + 1) * (n + 1))) := by
          simp [RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.weightedAlpha,
            alphaOne, hmod, hdiv, triOdd]
          ring
    _ = (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + 7 * n + 3) := by
      rw [hsign, ← pow_add]
      congr 2
      ring

private lemma weightedAlphaOneSeries (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' k, RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.weightedAlpha
        q (alphaOne q) k) =
      (∑' n, (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + n) *
        (1 + q ^ (6 * n + 3))) := by
  let f : ℕ → ℂ :=
    fun k => RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.weightedAlpha
      q (alphaOne q) k
  have hs : Summable f := by
    simpa [f] using
      (weightedAlphaSummable q hq (alphaOne q)
        (fun k => alphaOneBound q hq k))
  have he : Summable (fun n => f (2 * n)) :=
    hs.comp_injective (fun _ _ h => by omega)
  have ho : Summable (fun n => f (2 * n + 1)) :=
    hs.comp_injective (fun _ _ h => by omega)
  calc
    (∑' k, f k) =
        (∑' n, f (2 * n)) + (∑' n, f (2 * n + 1)) :=
      (tsum_even_add_odd he ho).symm
    _ = ∑' n, (f (2 * n) + f (2 * n + 1)) := (he.tsum_add ho).symm
    _ = ∑' n, (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + n) *
        (1 + q ^ (6 * n + 3)) := by
          apply tsum_congr
          intro n
          dsimp [f]
          rw [weightedAlphaOneEven q n, weightedAlphaOneOdd q n,
            show 4 * n ^ 2 + 7 * n + 3 =
              (4 * n ^ 2 + n) + (6 * n + 3) by ring,
            pow_add]
          ring

private lemma finiteRatio (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Upstream.finiteQPoch q q n /
        Upstream.finiteQPoch (q ^ 2) q (2 * n) =
      (1 - q) /
        Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hqp : ‖q ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hden1 :
      Upstream.finiteQPoch (q ^ 2) q (2 * n) ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (q ^ 2) q hq2 hq (2 * n)
  have hden2 :
      Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1) ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (q ^ (n + 1)) q hqp hq (n + 1)
  have hfull1 :
      Upstream.finiteQPoch q q (2 * n + 1) =
        Upstream.finiteQPoch q q n *
          Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1) := by
    rw [show 2 * n + 1 = n + (n + 1) by omega,
      RNotes.finiteQPoch_add,
      show q * q ^ n = q ^ (n + 1) by rw [pow_succ']]
  have hfull2 :
      Upstream.finiteQPoch q q (2 * n + 1) =
        (1 - q) * Upstream.finiteQPoch (q ^ 2) q (2 * n) := by
    simpa only [show q * q = q ^ 2 by ring] using
      (RNotes.finiteQPoch_succ_head q q (2 * n))
  apply (div_eq_iff hden1).2
  calc
    Upstream.finiteQPoch q q n =
        ((1 - q) /
          Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1)) *
          Upstream.finiteQPoch (q ^ 2) q (2 * n) := by
      field_simp [hden2]
      calc
        Upstream.finiteQPoch q q n *
            Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1) =
          Upstream.finiteQPoch q q (2 * n + 1) := hfull1.symm
        _ = (1 - q) * Upstream.finiteQPoch (q ^ 2) q (2 * n) :=
          hfull2

private lemma pochF (a q : ℂ) (n : ℕ) :
    poch a q n = Upstream.finiteQPoch a q n :=
  (RNotes.finiteQPoch_eq_prod_range a q n).symm

private lemma betaTermOneEq (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.betaTerm
        q (betaOne q) n =
      (1 - q) * leftTermOne q n := by
  have hratio := finiteRatio q hq n
  have htri := triangularEqHalf n
  unfold RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.betaTerm
    betaOne leftTermOne
  rw [pochF, pochF, htri]
  calc
    _ = (-1 : ℂ) ^ n * Upstream.finiteQPoch (-q) (q ^ 2) n *
        q ^ (n * (n + 1) / 2) *
          (Upstream.finiteQPoch q q n /
            Upstream.finiteQPoch (q ^ 2) q (2 * n)) := by ring
    _ = (-1 : ℂ) ^ n * Upstream.finiteQPoch (-q) (q ^ 2) n *
        q ^ (n * (n + 1) / 2) *
          ((1 - q) /
            Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1)) := by
              rw [hratio]
    _ = (1 - q) *
        ((-1 : ℂ) ^ n * Upstream.finiteQPoch (-q) (q ^ 2) n *
          q ^ (n * (n + 1) / 2) /
            Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1)) := by ring

private theorem part01Zero : part01 (0 : ℂ) := by
  intro _
  have hleft :
      (∑' n, (-1 : ℂ) ^ n * poch (-(0 : ℂ)) (0 ^ 2) n *
        0 ^ (n * (n + 1) / 2) /
          poch (0 ^ (n + 1)) 0 (n + 1)) = 1 := by
    rw [tsum_eq_single 0]
    · simp [poch]
    · intro n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
      have hsq := sq_nonneg ((n : ℝ) - 1)
      have hreal : (2 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by
        nlinarith
      have hprod : 2 ≤ n * (n + 1) := by exact_mod_cast hreal
      have hpow : n * (n + 1) / 2 ≠ 0 := by omega
      simp [poch, zero_pow hpow]
  have hright :
      (∑' n, (-1 : ℂ) ^ n * (0 : ℂ) ^ (4 * n ^ 2 + n) *
        (1 + 0 ^ (6 * n + 3))) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      have hpow : 4 * n ^ 2 + n ≠ 0 := by positivity
      simp [zero_pow hpow]
  exact hleft.trans hright.symm


/-- (11.5.3). -/
theorem entry_11_5_1_part01 (q : ℂ) : part01 q := by
  intro hq
  change ‖q‖ < 1 at hq
  by_cases hq0 : q = 0
  · subst q
    exact part01Zero hq
  · have hpair := finitePairOne q hq hq0
    have hlimit :=
      RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.limiting_identity
        q hq hq0 (alphaOne q) (betaOne q)
        (alphaOneBound q hq) hpair
    have hleft :
        (∑' n,
          RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.betaTerm
            q (betaOne q) n) =
          (1 - q) * (∑' n, leftTermOne q n) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      exact betaTermOneEq q hq n
    have hright :
        (∑' k,
          RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.weightedAlpha
            q (alphaOne q) k) =
          (∑' n, (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + n) *
            (1 + q ^ (6 * n + 3))) :=
      weightedAlphaOneSeries q hq
    rw [hleft, hright] at hlimit
    have h1q : 1 - q ≠ 0 := by
      intro h
      have hq1 : q = 1 := by linear_combination -h
      rw [hq1, norm_one] at hq
      exact (lt_irrefl 1) hq
    exact mul_left_cancel₀ h1q hlimit

private def alphaTwo (q : ℂ) (k : ℕ) : ℂ :=
  if k % 2 = 0 then
    (-1 : ℂ) ^ (k / 2) * q ^ (2 * (k / 2) * (k / 2 + 1))
  else
    (-1 : ℂ) ^ (k / 2 + 1) * q ^ (2 * (k / 2) * (k / 2 + 1))

private noncomputable def betaTwo (q : ℂ) (n : ℕ) : ℂ :=
  betaOne q n * q ^ n

private noncomputable def leftTermTwo (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * poch (-q) (q ^ 2) n *
    q ^ (n * (n + 3) / 2) /
      poch (q ^ (n + 1)) q (n + 1)

private lemma alphaTwoRootPower (q s : ℂ) (hs : s ^ 2 = q) (m : ℕ) :
    s ^ ((2 * m + 1) ^ 2) = s * q ^ (2 * m * (m + 1)) := by
  rw [show (2 * m + 1) ^ 2 = 2 * (2 * m * (m + 1)) + 1 by ring,
    pow_succ, pow_mul, hs]
  ring

private theorem rawAlphaSub (q s : ℂ) (hs : s ^ 2 = q)
    (hq0 : q ≠ 0) (k : ℕ) :
    RNotes.PartII.Chapter05.Entry_5_4_1.rawAlpha (Complex.I * s) q k -
      RNotes.PartII.Chapter05.Entry_5_4_1.rawAlpha (-Complex.I * s) q k =
        2 * Complex.I * s * alphaTwo q k := by
  rw [rawAlphaPlusFormula q s hs hq0 k,
    rawAlphaMinusFormula q s hs hq0 k]
  by_cases hk : k % 2 = 0
  · have hkEq : k = 2 * (k / 2) := by omega
    rw [hkEq]
    have hmod : (2 * (k / 2)) % 2 = 0 := by omega
    have hdiv : (2 * (k / 2)) / 2 = k / 2 := by omega
    calc
      _ = 2 * Complex.I * (-1 : ℂ) ^ (k / 2) *
          s ^ ((2 * (k / 2) + 1) ^ 2) := by
        simp only [iPowOdd (k / 2), negIPowOdd (k / 2),
          negIPowEven (k / 2), iPowEven (k / 2)]
        ring
      _ = 2 * Complex.I * s *
          ((-1 : ℂ) ^ (k / 2) *
            q ^ (2 * (k / 2) * (k / 2 + 1))) := by
        rw [alphaTwoRootPower q s hs (k / 2)]
        ring
      _ = 2 * Complex.I * s * alphaTwo q (2 * (k / 2)) := by
        simp [alphaTwo, hmod, hdiv]
  · have hkEq : k = 2 * (k / 2) + 1 := by omega
    rw [hkEq]
    have hmod : (2 * (k / 2) + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * (k / 2) + 1) / 2 = k / 2 := by omega
    have hExp : 2 * (k / 2) + 1 + 1 = 2 * (k / 2) + 2 := by omega
    rw [hExp]
    calc
      _ = -(2 * Complex.I * (-1 : ℂ) ^ (k / 2)) *
          s ^ ((2 * (k / 2) + 1) ^ 2) := by
        simp only [iPowEvenSucc (k / 2), negIPowEvenSucc (k / 2),
          negIPowOdd (k / 2), iPowOdd (k / 2)]
        ring
      _ = 2 * Complex.I * s *
          ((-1 : ℂ) ^ (k / 2 + 1) *
            q ^ (2 * (k / 2) * (k / 2 + 1))) := by
        rw [alphaTwoRootPower q s hs (k / 2), pow_succ]
        ring
      _ = 2 * Complex.I * s * alphaTwo q (2 * (k / 2) + 1) := by
        simp [alphaTwo, hmod, hdiv]

private theorem finitePairTwo (q : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) :
    ∀ n, (∑ k ∈ Finset.range (n + 1),
      alphaTwo q k / pairDenom q n k) = betaTwo q n := by
  let s := Complex.sqrt q
  have hs : s ^ 2 = q := by
    simpa [s, Complex.sqrt] using
      (Complex.cpow_nat_inv_pow q (n := 2) (by norm_num))
  have hs0 : s ≠ 0 := by
    intro h
    apply hq0
    calc
      q = s ^ 2 := hs.symm
      _ = 0 := by simp [h]
  let a : ℂ := Complex.I * s
  have ha2 : a ^ 2 = -q := by
    dsimp [a]
    rw [mul_pow, Complex.I_sq, hs]
    ring
  have ha0 : a ≠ 0 := by
    dsimp [a]
    exact mul_ne_zero Complex.I_ne_zero hs0
  have hmina2 : (-a) ^ 2 = -q := by
    rw [neg_sq, ha2]
  have hmina0 : -a ≠ 0 := neg_ne_zero.mpr ha0
  intro n
  have hplusRaw :
      RNotes.PartII.Chapter05.Entry_5_4_1.rawBeta a q n =
        RNotes.PartII.Chapter05.Entry_5_4_1.rawBaileySum a q n :=
    RNotes.PartII.Chapter05.Entry_5_4_1.rawBeta_eq_rawBaileySum_of_ne_zero
      a q ha0 hq hq0 n
  have hminusRaw :
      RNotes.PartII.Chapter05.Entry_5_4_1.rawBeta (-a) q n =
        RNotes.PartII.Chapter05.Entry_5_4_1.rawBaileySum (-a) q n :=
    RNotes.PartII.Chapter05.Entry_5_4_1.rawBeta_eq_rawBaileySum_of_ne_zero
      (-a) q hmina0 hq hq0 n
  have hplusClosed := rawBetaClosed q a ha2 ha0 hq n
  have hminusClosed := rawBetaClosed q (-a) hmina2 hmina0 hq n
  have hdiff :
      2 * a * betaTwo q n =
        2 * a * (∑ k ∈ Finset.range (n + 1),
          alphaTwo q k / pairDenom q n k) := by
    calc
      2 * a * betaTwo q n =
          RNotes.PartII.Chapter05.Entry_5_4_1.rawBeta a q n -
            RNotes.PartII.Chapter05.Entry_5_4_1.rawBeta (-a) q n := by
              rw [hplusClosed, hminusClosed]
              dsimp [betaTwo]
              ring
      _ = RNotes.PartII.Chapter05.Entry_5_4_1.rawBaileySum a q n -
            RNotes.PartII.Chapter05.Entry_5_4_1.rawBaileySum (-a) q n := by
              rw [hplusRaw, hminusRaw]
      _ = 2 * a * (∑ k ∈ Finset.range (n + 1),
            alphaTwo q k / pairDenom q n k) := by
          unfold RNotes.PartII.Chapter05.Entry_5_4_1.rawBaileySum
          simp only [pairDenom]
          rw [← Finset.sum_sub_distrib]
          calc
            _ = ∑ k ∈ Finset.range (n + 1),
                (RNotes.PartII.Chapter05.Entry_5_4_1.rawAlpha a q k -
                  RNotes.PartII.Chapter05.Entry_5_4_1.rawAlpha (-a) q k) /
                  (Upstream.finiteQPoch q q (n - k) *
                    Upstream.finiteQPoch (q ^ 2) q (n + k)) := by
                  apply Finset.sum_congr rfl
                  intro k hk
                  rw [← sub_div]
            _ = ∑ k ∈ Finset.range (n + 1),
                (2 * a * alphaTwo q k) /
                  (Upstream.finiteQPoch q q (n - k) *
                    Upstream.finiteQPoch (q ^ 2) q (n + k)) := by
                  apply Finset.sum_congr rfl
                  intro k hk
                  have hw :
                      RNotes.PartII.Chapter05.Entry_5_4_1.rawAlpha a q k -
                        RNotes.PartII.Chapter05.Entry_5_4_1.rawAlpha (-a) q k =
                          2 * a * alphaTwo q k := by
                    simpa [a, neg_mul, mul_assoc] using
                      rawAlphaSub q s hs hq0 k
                  rw [hw]
            _ = 2 * a * (∑ k ∈ Finset.range (n + 1),
                alphaTwo q k / pairDenom q n k) := by
                  symm
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro k hk
                  rw [pairDenom]
                  simp only [div_eq_mul_inv]
                  ring
  exact (mul_left_cancel₀
    (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) ha0) hdiff).symm

private lemma alphaTwoBound (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    ‖alphaTwo q k‖ ≤ 2 := by
  unfold alphaTwo
  split_ifs with h
  · calc
      ‖(-1 : ℂ) ^ (k / 2) *
          q ^ (2 * (k / 2) * (k / 2 + 1))‖ =
          ‖q‖ ^ (2 * (k / 2) * (k / 2 + 1)) := by simp
      _ ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      _ ≤ 2 := by norm_num
  · calc
      ‖(-1 : ℂ) ^ (k / 2 + 1) *
          q ^ (2 * (k / 2) * (k / 2 + 1))‖ =
          ‖q‖ ^ (2 * (k / 2) * (k / 2 + 1)) := by simp
      _ ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
      _ ≤ 2 := by norm_num

private lemma weightedAlphaTwoEven (q : ℂ) (n : ℕ) :
    RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.weightedAlpha
      q (alphaTwo q) (2 * n) =
        (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + 3 * n) := by
  have hmod : (2 * n) % 2 = 0 := by omega
  have hdiv : (2 * n) / 2 = n := by omega
  have hAlpha : alphaTwo q (2 * n) =
      (-1 : ℂ) ^ n * q ^ (2 * n * (n + 1)) := by
    simp [alphaTwo, hmod, hdiv]
  change alphaTwo q (2 * n) * (-1 : ℂ) ^ (2 * n) *
    q ^ RNotesQseries.triangular (2 * n) =
      (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + 3 * n)
  rw [hAlpha, triEven, negOnePowEven]
  simp only [mul_one]
  rw [mul_assoc, ← pow_add]
  congr 2
  ring

private lemma weightedAlphaTwoOdd (q : ℂ) (n : ℕ) :
    RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.weightedAlpha
      q (alphaTwo q) (2 * n + 1) =
        (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + 5 * n + 1) := by
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  have hsign :
      (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (2 * n + 1) =
        (-1 : ℂ) ^ n := by
    rw [negOnePowOdd, pow_succ]
    ring
  calc
    RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.weightedAlpha
        q (alphaTwo q) (2 * n + 1) =
      ((-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (2 * n + 1)) *
        (q ^ (2 * n * (n + 1)) * q ^ ((2 * n + 1) * (n + 1))) := by
          simp [RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.weightedAlpha,
            alphaTwo, hmod, hdiv, triOdd]
          ring
    _ = (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + 5 * n + 1) := by
      rw [hsign, ← pow_add]
      congr 2
      ring

private lemma weightedAlphaTwoSeries (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' k, RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.weightedAlpha
        q (alphaTwo q) k) =
      (∑' n, (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + 3 * n) *
        (1 + q ^ (2 * n + 1))) := by
  let f : ℕ → ℂ :=
    fun k => RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.weightedAlpha
      q (alphaTwo q) k
  have hs : Summable f := by
    simpa [f] using
      (weightedAlphaSummable q hq (alphaTwo q)
        (fun k => alphaTwoBound q hq k))
  have he : Summable (fun n => f (2 * n)) :=
    hs.comp_injective (fun _ _ h => by omega)
  have ho : Summable (fun n => f (2 * n + 1)) :=
    hs.comp_injective (fun _ _ h => by omega)
  calc
    (∑' k, f k) =
        (∑' n, f (2 * n)) + (∑' n, f (2 * n + 1)) :=
      (tsum_even_add_odd he ho).symm
    _ = ∑' n, (f (2 * n) + f (2 * n + 1)) := (he.tsum_add ho).symm
    _ = ∑' n, (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + 3 * n) *
        (1 + q ^ (2 * n + 1)) := by
          apply tsum_congr
          intro n
          dsimp [f]
          rw [weightedAlphaTwoEven q n, weightedAlphaTwoOdd q n,
            show 4 * n ^ 2 + 5 * n + 1 =
              (4 * n ^ 2 + 3 * n) + (2 * n + 1) by ring,
            pow_add]
          ring

private lemma exponentTwo (n : ℕ) :
    n * (n + 3) / 2 = n * (n + 1) / 2 + n := by
  have h := RNotesQseries.two_mul_triangular n
  change 2 * RNotesQseries.triangular n = n * (n + 1) at h
  have hprod :
      n * (n + 3) = 2 * (RNotesQseries.triangular n + n) := by
    calc
      n * (n + 3) = n * (n + 1) + 2 * n := by ring
      _ = 2 * RNotesQseries.triangular n + 2 * n := by
        rw [← h]
      _ = 2 * (RNotesQseries.triangular n + n) := by ring
  have hdiv :
      n * (n + 3) / 2 = RNotesQseries.triangular n + n := by omega
  rw [hdiv, triangularEqHalf]

private lemma betaTermTwoEq (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.betaTerm
        q (betaTwo q) n =
      (1 - q) * leftTermTwo q n := by
  have hexp := exponentTwo n
  calc
    RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.betaTerm
        q (betaTwo q) n =
      RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.betaTerm
        q (betaOne q) n * q ^ n := by
          simp only [RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.betaTerm,
            betaTwo]
          ring
    _ = (1 - q) * leftTermOne q n * q ^ n := by
      rw [betaTermOneEq q hq n]
    _ = (1 - q) * leftTermTwo q n := by
      unfold leftTermOne leftTermTwo
      rw [hexp]
      simp only [div_eq_mul_inv]
      calc
        _ = (1 - q) *
          ((-1 : ℂ) ^ n * poch (-q) (q ^ 2) n *
            (q ^ (n * (n + 1) / 2) * q ^ n) *
            (poch (q ^ (n + 1)) q (n + 1))⁻¹) := by ring
        _ = (1 - q) *
          ((-1 : ℂ) ^ n * poch (-q) (q ^ 2) n *
            q ^ (n * (n + 1) / 2 + n) *
            (poch (q ^ (n + 1)) q (n + 1))⁻¹) := by
              rw [← pow_add]
        _ = _ := by ring

private theorem part02Zero : part02 (0 : ℂ) := by
  intro _
  have hleft :
      (∑' n, (-1 : ℂ) ^ n * poch (-(0 : ℂ)) (0 ^ 2) n *
        (0 : ℂ) ^ (n * (n + 3) / 2) /
          poch (0 ^ (n + 1)) 0 (n + 1)) = 1 := by
    rw [tsum_eq_single 0]
    · simp [poch]
    · intro n hn
      have hnpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hmul : n * 2 ≤ n * (n + 3) :=
        Nat.mul_le_mul_left n (by omega)
      have hprod : 2 ≤ n * (n + 3) := by omega
      have hpow : n * (n + 3) / 2 ≠ 0 := by omega
      simp [poch, zero_pow hpow]
  have hright :
      (∑' n, (-1 : ℂ) ^ n * (0 : ℂ) ^ (4 * n ^ 2 + 3 * n) *
        (1 + (0 : ℂ) ^ (2 * n + 1))) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hpow : 4 * n ^ 2 + 3 * n ≠ 0 := by positivity
      simp [zero_pow hpow]
  exact hleft.trans hright.symm

/-- (11.5.4). -/
theorem entry_11_5_1_part02 (q : ℂ) : part02 q := by
  intro hq
  change ‖q‖ < 1 at hq
  by_cases hq0 : q = 0
  · subst q
    exact part02Zero hq
  · have hpair := finitePairTwo q hq hq0
    have hlimit :=
      RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.limiting_identity
        q hq hq0 (alphaTwo q) (betaTwo q)
        (alphaTwoBound q hq) hpair
    have hleft :
        (∑' n,
          RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.betaTerm
            q (betaTwo q) n) =
          (1 - q) * (∑' n, leftTermTwo q n) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      exact betaTermTwoEq q hq n
    have hright :
        (∑' k,
          RNotes.PartI.Chapter11.Entry_11_5_1_SignedBailey.weightedAlpha
            q (alphaTwo q) k) =
          (∑' n, (-1 : ℂ) ^ n * q ^ (4 * n ^ 2 + 3 * n) *
            (1 + q ^ (2 * n + 1))) :=
      weightedAlphaTwoSeries q hq
    rw [hleft, hright] at hlimit
    have h1q : 1 - q ≠ 0 := by
      intro h
      have hq1 : q = 1 := by linear_combination -h
      rw [hq1, norm_one] at hq
      exact (lt_irrefl 1) hq
    exact mul_left_cancel₀ h1q hlimit


open RNotes
open scoped BigOperators

private abbrev F := Upstream.finiteQPoch (R := ℂ)
private abbrev G := Upstream.gaussianBinomial (R := ℂ)
private abbrev tr := RNotesQseries.triangular

private lemma poch_F (a q : ℂ) (n : ℕ) : poch a q n = F a q n :=
  (finiteQPoch_eq_prod_range a q n).symm

private lemma euler_F (q : ℂ) (n : ℕ) : Upstream.finiteQPochhammer q n = F q q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change RNotesQseries.qPochhammer q (n+1) =
      Upstream.finiteQPoch q q (n+1)
    rw [RNotesQseries.qPochhammer_succ, Upstream.finiteQPoch_succ,
      show RNotesQseries.qPochhammer q n =
        Upstream.finiteQPoch q q n from ih, pow_succ']

private lemma fourth_shift (q : ℂ) (hq0 : q ≠ 0) (x : ℤ) (j : ℕ) :
    q^x*(q^4)^j = q^(x+4*(j : ℤ)) := by
  rw [← pow_mul,← zpow_natCast q (4*j),← zpow_add₀ hq0]
  congr 1

private noncomputable def cp (q : ℂ) (n : ℕ) : ℂ := -(q^((1 : ℤ)-4*(n : ℤ)))

-- The centred product identity has no analytic hypotheses.
private theorem centered (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    q^(n*(2*n+1)) * F (cp q n) (q^4) (2*n+1) =
      F (-q) (q^2) (2*n+1) := by
  induction n with
  | zero =>
    norm_num [cp,Upstream.finiteQPoch_succ,Upstream.finiteQPoch_zero]
  | succ n ih =>
    have hs : cp q (n+1)*(q^4) = cp q n := by
      unfold cp
      rw [neg_mul,show q^4=(q^4)^1 by rw [pow_one],fourth_shift q hq0]
      congr 2
      push_cast
      ring
    have hlast : cp q n*(q^4)^(2*n+1) = -(q^(4*n+5)) := by
      unfold cp
      rw [neg_mul,fourth_shift q hq0,← zpow_natCast q (4*n+5)]
      congr 2
      push_cast
      ring
    have hfirst : q^(4*n+3)*(1-cp q (n+1)) = 1+q^(4*n+3) := by
      unfold cp
      rw [sub_neg_eq_add,mul_add,mul_one,← zpow_natCast q (4*n+3),
        ← zpow_add₀ hq0]
      have he : ((4*n+3 : ℕ) : ℤ)+(1-4*((n+1 : ℕ) : ℤ))=0 := by
        push_cast
        ring
      rw [he,zpow_zero]
      ring
    have h1 : q*(q^2)^(2*n+1) = q^(4*n+3) := by
      rw [← pow_mul,← pow_succ']
      congr 1
      ring
    have h2 : q*(q^2)^(2*n+2) = q^(4*n+5) := by
      rw [← pow_mul,← pow_succ']
      congr 1
      ring
    change q^((n+1)*(2*(n+1)+1))*F (cp q (n+1)) (q^4) (2*(n+1)+1) =
      F (-q) (q^2) (2*(n+1)+1)
    dsimp only [F]
    rw [show (n+1)*(2*(n+1)+1)=n*(2*n+1)+(4*n+3) by ring,pow_add,
      show 2*(n+1)+1=(2*n+2)+1 by omega,
      finiteQPoch_succ_head (cp q (n+1)) (q^4) (2*n+2),hs,
      show 2*n+2=(2*n+1)+1 by omega,
      Upstream.finiteQPoch_succ (cp q n) (q^4) (2*n+1),hlast]
    calc
      _ = (q^(n*(2*n+1))*F (cp q n) (q^4) (2*n+1)) *
          (q^(4*n+3)*(1-cp q (n+1))) * (1+q^(4*n+5)) := by
        simp only [pow_add,sub_neg_eq_add]
        ring
      _ = F (-q) (q^2) (2*n+1)*(1+q^(4*n+3))*(1+q^(4*n+5)) := by rw [ih,hfirst]
      _ = _ := by
        rw [Upstream.finiteQPoch_succ (-q) (q^2) (2*n+1+1),Upstream.finiteQPoch_succ (-q) (q^2) (2*n+1)]
        simp only [neg_mul,sub_neg_eq_add]
        rw [show 2*n+1+1=2*n+2 by omega,h1,h2]

private lemma four_half (j : ℕ) :
    (4 : ℤ)*((j*(j-1)/2 : ℕ) : ℤ) = 2*(j : ℤ)*((j : ℤ)-1) := by
  cases j with
  | zero => norm_num
  | succ j =>
    have h := RNotesQseries.two_mul_triangular j
    change 2*(j*(j+1)/2)=j*(j+1) at h
    have h' : (2 : ℤ)*((j*(j+1)/2 : ℕ) : ℤ) = (j : ℤ)*((j : ℤ)+1) := by
      exact_mod_cast h
    rw [show j+1-1=j by omega,Nat.mul_comm (j+1) j]
    push_cast
    calc
      4 * ((j*(j+1)/2 : ℕ) : ℤ) =
          2 * (2 * ((j*(j+1)/2 : ℕ) : ℤ)) := by ring
      _ = 2 * ((j : ℤ) * ((j : ℤ)+1)) := by rw [h']
      _ = 2 * ((j : ℤ)+1) * ((j : ℤ)+1-1) := by
        rw [show (j : ℤ)+1-1=(j : ℤ) by omega]
        ring

private noncomputable def w (q : ℂ) (n j : ℕ) : ℂ :=
  q^(2*((j : ℤ)-(n : ℤ))^2-((j : ℤ)-(n : ℤ)))

private lemma centered_term (q : ℂ) (hq0 : q ≠ 0) (n j : ℕ) :
    q^(n*(2*n+1))*(q^4)^(j*(j-1)/2)*(-1 : ℂ)^j*(cp q n)^j = w q n j := by
  have hsign : (-1 : ℂ)^j*(cp q n)^j = (q^((1:ℤ)-4*(n:ℤ)))^j := by
    rw [← mul_pow,cp]
    simp
  rw [mul_assoc (q^(n*(2*n+1))*(q^4)^(j*(j-1)/2)),hsign]
  have hx : q^(n*(2*n+1))*(q^4)^(j*(j-1)/2)*
      (q^((1:ℤ)-4*(n:ℤ)))^j =
      q^(((n*(2*n+1):ℕ):ℤ)+4*((j*(j-1)/2:ℕ):ℤ)+
        (1-4*(n:ℤ))*(j:ℤ)) := by
    rw [zpow_add₀ hq0,zpow_add₀ hq0,zpow_mul q 4,
      zpow_mul q (1-4*(n:ℤ))]
    simp only [zpow_natCast,zpow_ofNat]
  rw [hx,w,four_half]
  congr 1
  push_cast
  ring

private def alpha (q : ℂ) (k : ℕ) : ℂ :=
  q^(2*k^2+k)*(1+q^(2*k+1))

private theorem certificate (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), G (q^4) (2*n+1) (n-k)*alpha q k) =
      F (-q) (q^2) (2*n+1) := by
  have hh := centered q hq0 n
  dsimp only [F] at hh
  rw [Upstream.finiteQPoch_qBinomialExpansion,Finset.mul_sum] at hh
  let f : ℕ → ℂ := fun j => G (q^4) (2*n+1) j * w q n j
  have hsum : (∑ j ∈ Finset.range (2*n+2), f j) = F (-q) (q^2) (2*n+1) := by
    calc
      _ = ∑ j ∈ Finset.range (2*n+1+1),
        q^(n*(2*n+1))*(G (q^4) (2*n+1) j*(q^4)^(j*(j-1)/2)*
          (-1:ℂ)^j*(cp q n)^j) := by
          apply Finset.sum_congr rfl
          intro j hj
          dsimp only [f]
          rw [← centered_term q hq0 n j]
          ring
      _ = _ := hh
  have hsplit : (∑ j ∈ Finset.range (2*n+2), f j) =
      ∑ k ∈ Finset.range (n+1), (f (n-k)+f (n+1+k)) := by
    rw [show 2*n+2=(n+1)+(n+1) by omega,Finset.sum_range_add,
      ← Finset.sum_range_reflect f (n+1),← Finset.sum_add_distrib]
    simp only [show n+1-1=n by omega]
  rw [hsplit] at hsum
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa using hk
  have hsym : G (q^4) (2*n+1) (n+1+k) = G (q^4) (2*n+1) (n-k) := by
    change Upstream.gaussianBinomial (q^4) (2*n+1) (n+1+k) =
      Upstream.gaussianBinomial (q^4) (2*n+1) (n-k)
    simpa only [show 2*n+1-(n+1+k)=n-k by omega] using
      (Upstream.gaussianBinomial_symm (q^4) (2*n+1) (n+1+k) (by omega))
  have hw1 : w q n (n-k) = q^(2*k^2+k) := by
    rw [w,← zpow_natCast q (2*k^2+k),Nat.cast_sub hkn]
    congr 1
    push_cast
    ring
  have hw2 : w q n (n+1+k) = q^(2*k^2+k)*q^(2*k+1) := by
    rw [w,← pow_add,← zpow_natCast]
    congr 1
    push_cast
    ring
  dsimp only [f,alpha]
  rw [hsym,hw1,hw2]
  ring

private noncomputable def beta (q : ℂ) (n : ℕ) : ℂ :=
  (1-q^4)/F (q^4) (q^4) (2*n+1)*F (-q) (q^2) (2*n+1)

private theorem finite_pair (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    ∀ n, (∑ k ∈ Finset.range (n+1),
      alpha q k / (F (q^4) (q^4) (n-k)*F ((q^4)^2) (q^4) (n+k))) = beta q n := by
  intro n
  let p : ℂ := q^4
  have hp : ‖p‖ < 1 := by
    dsimp [p]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hp2 : ‖p^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hp (by decide)
  change (∑ k ∈ Finset.range (n+1),
    alpha q k/(F p p (n-k)*F (p^2) p (n+k))) =
      (1-p)/F p p (2*n+1)*F (-q) (q^2) (2*n+1)
  rw [← certificate q hq0 n,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simpa using hk
  have hg := Upstream.gaussianBinomial_mul_finiteQPochhammer p (2*n+1) (n-k) (by omega)
  rw [euler_F,euler_F,euler_F,
    show 2*n+1-(n-k)=n+k+1 by omega] at hg
  dsimp only [F] at hg
  rw [finiteQPoch_succ_head p p (n+k),show p*p=p^2 by ring] at hg
  have h1 := finiteEulerPochhammer_ne_zero p hp (n-k)
  have h2 := finiteQPoch_ne_zero_of_norm_lt_one (p^2) p hp2 hp (n+k)
  have h3 := finiteEulerPochhammer_ne_zero p hp (2*n+1)
  change alpha q k/(F p p (n-k)*F (p^2) p (n+k)) =
    (1-p)/F p p (2*n+1)*(G p (2*n+1) (n-k)*alpha q k)
  field_simp [h1,h2,h3]
  linear_combination -(alpha q k)*hg

private lemma alpha_bound (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    ‖alpha q k‖ ≤ 2 := by
  unfold alpha
  rw [norm_mul,norm_pow]
  have h := norm_add_le (1 : ℂ) (q^(2*k+1))
  rw [norm_one,norm_pow] at h
  have hp : ‖q‖^(2*k+1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.le
  have h' : ‖1+q^(2*k+1)‖ ≤ 2 := by linarith
  calc
    _ ≤ (1 : ℝ)*2 := mul_le_mul (pow_le_one₀ (norm_nonneg _) hq.le) h'
      (norm_nonneg _) (by norm_num)
    _ = _ := by norm_num

-- Product cancellation for the LHS of (11.5.5).
private theorem third_ratio (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    F (q^4) (q^4) n * F q (q^2) (2*n+1) / F (q^4) (q^4) (2*n+1) =
      F (q^(4*n+6)) (q^4) n / F (-q) q (4*n+2) := by
  let p := q^4
  let Q := q^2
  have hp : ‖p‖ < 1 := by dsimp [p]; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hQ : ‖Q‖ < 1 := by dsimp [Q]; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hneg : ‖-q‖ < 1 := by simpa using hq
  have hd := finiteQPoch_ne_zero_of_norm_lt_one (-q) q hneg hq (4*n+2)
  have he := finiteEulerPochhammer_ne_zero p hp (2*n+1)
  have hsplit : F (-q) q (4*n+2) = F (-q) Q (2*n+1)*F (-Q) Q (2*n+1) := by
    dsimp only [F]
    rw [show 4*n+2=2*(2*n+1) by ring,finiteQPoch_even_odd]
    dsimp [Q]
    rw [show -q*q=-(q^2) by ring]
  have hs1 : F q Q (2*n+1)*F (-q) Q (2*n+1) = F Q p (2*n+1) := by
    simpa only [Q,p,show (q^2)^2=q^4 by ring] using finiteQPoch_mul_neg q Q (2*n+1)
  have hs2 : F Q Q (2*n+1)*F (-Q) Q (2*n+1) = F p p (2*n+1) := by
    simpa only [Q,p,show (q^2)^2=q^4 by ring] using finiteQPoch_mul_neg Q Q (2*n+1)
  have hs3 : F Q p (2*n+1) = F Q p (n+1)*F (q^(4*n+6)) p n := by
    dsimp only [F]
    rw [show 2*n+1=(n+1)+n by omega,finiteQPoch_add]
    congr 2
    dsimp [Q,p]
    rw [← pow_mul,← pow_add]
    congr 1
    ring
  have hs4 : F Q Q (2*n+1) = F Q p (n+1)*F p p n := by
    dsimp only [F]
    rw [Upstream.finiteQPoch_succ Q Q (2*n),finiteQPoch_even_odd,
      show Q^2=p by dsimp [Q,p]; ring,show Q*Q=p by dsimp [Q,p]; ring,
      Upstream.finiteQPoch_succ Q p n]
    have hh : Q^(2*n)=p^n := by dsimp [Q,p]; rw [← pow_mul,← pow_mul]; congr 1; ring
    rw [hh]
    ring
  change F p p n*F q Q (2*n+1)/F p p (2*n+1) =
      F (q^(4*n+6)) p n/F (-q) q (4*n+2)
  dsimp only [F] at hsplit hs1 hs2 hs3 hs4 ⊢
  apply (div_eq_div_iff he hd).2
  rw [hsplit]
  calc
    _ = F p p n*(F q Q (2*n+1)*F (-q) Q (2*n+1))*F (-Q) Q (2*n+1) := by ring
    _ = _ := by rw [hs1,hs3]; rw [hs4] at hs2; linear_combination (F (q^(4*n+6)) p n)*hs2

private lemma tri_four (n : ℕ) : 4*tr n = 2*n*(n+1) := by
  have h := RNotesQseries.two_mul_triangular n
  change 2*tr n=n*(n+1) at h
  linear_combination 2*h

private lemma negodd (q : ℂ) (k : ℕ) : (-q)^(2*k+1) = -(q^(2*k+1)) := by
  rw [pow_add,pow_add,pow_mul,pow_mul,neg_sq]
  ring

private lemma negquad (q : ℂ) (k : ℕ) :
    (-1 : ℂ)^k*(-q)^(2*k^2+k) = q^(2*k^2+k) := by
  rw [pow_add,pow_add,pow_mul (-q) 2,neg_sq]
  calc
    _ = (q^2)^(k^2)*((-1 : ℂ)^k*(-q)^k) := by ring
    _ = _ := by rw [← mul_pow]; simp [pow_mul]


/-- (11.5.5). -/
theorem entry_11_5_1_part03 (q : ℂ) : part03 q := by
  intro hq
  change ‖q‖ < 1 at hq
  by_cases hq0 : q = 0
  · subst q
    -- The two literal tsums are supported only at zero.
    have hL : (∑' n : ℕ, (-1 : ℂ)^n * poch ((0 : ℂ)^(4*n+6)) (0^4) n *        (0 : ℂ)^(2*n*(n+1)) / poch (-(0 : ℂ)) 0 (4*n+2)) = 1 := by
      rw [tsum_eq_single 0]
      · simp [poch]
      · intro n hn
        have h : 2*n*(n+1) ≠ 0 := by have : 0 < n := Nat.pos_of_ne_zero hn; positivity
        simp [zero_pow h]
    have hR : (∑' n : ℕ, (0 : ℂ)^(4*n^2+3*n)*(1-(0 : ℂ)^(2*n+1))) = 1 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        have h : 4*n^2+3*n ≠ 0 := by positivity
        simp [zero_pow h]
    exact hL.trans hR.symm
  · let p : ℂ := q^4
    have hp : ‖p‖ < 1 := by dsimp [p]; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
    have hp0 : p ≠ 0 := pow_ne_zero _ hq0
    have ht : ‖-q‖ < 1 := by simpa using hq
    have hp_eq : (-q)^4 = p := by dsimp [p]; ring
    have hpair := finite_pair (-q) (neg_ne_zero.mpr hq0) ht
    rw [hp_eq] at hpair
    have h := Entry_11_5_1_SignedBailey.limiting_identity p hp hp0
      (alpha (-q)) (beta (-q)) (alpha_bound (-q) ht) hpair
    have hne : 1-p ≠ 0 := by
      intro hz
      have hz' : p=1 := by linear_combination -hz
      rw [hz',norm_one] at hp
      exact (lt_irrefl (1 : ℝ)) hp
    have hL : (∑' n : ℕ, Entry_11_5_1_SignedBailey.betaTerm p (beta (-q)) n) =
      (1-p)*(∑' n : ℕ, (-1 : ℂ)^n*poch (q^(4*n+6)) (q^4) n *
        q^(2*n*(n+1))/poch (-q) q (4*n+2)) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      unfold Entry_11_5_1_SignedBailey.betaTerm beta
      rw [hp_eq,neg_neg,neg_sq,poch_F,poch_F]
      have hpow : p^tr n=q^(2*n*(n+1)) := by
        dsimp [p]
        rw [← pow_mul,tri_four]
      rw [hpow]
      have hr := third_ratio q hq n
      change F p p n*F q (q^2) (2*n+1)/F p p (2*n+1) =
        F (q^(4*n+6)) p n/F (-q) q (4*n+2) at hr
      calc
        _ = (1-p)*(-1 : ℂ)^n*q^(2*n*(n+1))*
          (F p p n*F q (q^2) (2*n+1)/F p p (2*n+1)) := by ring
        _ = _ := by rw [hr]; dsimp [p]; ring
    have hR : (∑' k : ℕ, Entry_11_5_1_SignedBailey.weightedAlpha p (alpha (-q)) k) =
      ∑' k : ℕ, q^(4*k^2+3*k)*(1-q^(2*k+1)) := by
      apply tsum_congr
      intro k
      unfold Entry_11_5_1_SignedBailey.weightedAlpha alpha
      rw [negodd]
      have hpow : p^tr k = q^(2*k*(k+1)) := by dsimp [p]; rw [← pow_mul,tri_four]
      rw [hpow]
      calc
        _ = ((-1 : ℂ)^k*(-q)^(2*k^2+k))*q^(2*k*(k+1))*(1-q^(2*k+1)) := by ring
        _ = _ := by rw [negquad,← pow_add,show 2*k^2+k+2*k*(k+1)=4*k^2+3*k by ring]
    rw [hL,hR] at h
    exact mul_left_cancel₀ hne h

end RNotes.PartI.Chapter11.Entry_11_5_1


