-- Prove2me | Definitions.hex_f9.hex_3c.Def_RNotes_PartII_Chapter04_Entry_4_3_5_Finite
-- name    : RNotes_PartII_Chapter04_Entry_4_3_5_Finite
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:12:10.699023+00:00
-- url     : https://prove2.me/theorems/f93c5318-13a6-5783-8d4f-36a6764449d9
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_5_Finite
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_5_Finite` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 28 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_5_Finite of the rnote repository at ff7e780a.

import Definitions.hex_6b.hex_fb.Def_RNotes_PartII_Chapter04_Entry_4_3_1_Finite
import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.3.5: homogeneous finite products

The printed identity contains the reciprocal block
`(a^2*q^2/b;q^2)_n*b^n`.  This file keeps that block as a polynomial
finite product.  The homogeneous form is the object used by the corrected
denominator-cleared theorem; the quotient presentation is recovered only
under `b ≠ 0`.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_5

open RNotes
open scoped BigOperators

noncomputable section

/-- Exponent produced by the reciprocal-parameter endpoint in Bailey's
terminating specialization. -/
def pairExponent (n : ℕ) : ℕ :=
  n ^ 2 + Nat.choose n 2

/-- The source-neutral alpha sequence for the finite Bailey pair used by
Entry 4.3.5.  The polynomial very-well-poised continuation keeps the value
at the apparent parameter singularity explicit. -/
noncomputable def entry435AlphaCore (x q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation x q n *
      x ^ n * q ^ pairExponent n /
    Upstream.finiteQPoch q q n

/-- The beta sequence for the same finite Bailey pair, relative to `x^2` in
base `q^2`. -/
noncomputable def entry435BetaCore (x q : ℂ) (n : ℕ) : ℂ :=
  1 /
    (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      Upstream.finiteQPoch (-x * q) q (2 * n))

/-- Denominator-free summand obtained after the reciprocal terminating
parameter has been sent to infinity. -/
noncomputable def entry435ClearedTerm
    (x q : ℂ) (N k : ℕ) : ℂ :=
  RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation x q k *
    Chapter01.Entry_1_3_2.scaledFinitePoch
      ((q ^ 2) ^ N) (-1) (q ^ 2) k *
    x ^ k * q ^ RNotesQseries.triangular k *
    Upstream.finiteQPoch (q ^ (k + 1)) q (N - k) *
    Upstream.finiteQPoch
      (x ^ 2 * (q ^ 2) ^ (N + k + 1))
      (q ^ 2) (N - k)

noncomputable def entry435ClearedSum
    (x q : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), entry435ClearedTerm x q N k

theorem scaledFinitePoch_plus_minus
    (t q : ℂ) (n : ℕ) :
    Chapter01.Entry_1_3_2.scaledFinitePoch t 1 q n *
        Chapter01.Entry_1_3_2.scaledFinitePoch t (-1) q n =
      Chapter01.Entry_1_3_2.scaledFinitePoch
        (t ^ 2) (-1) (q ^ 2) n := by
  induction n with
  | zero => simp [Chapter01.Entry_1_3_2.scaledFinitePoch]
  | succ n ih =>
      rw [Chapter01.Entry_1_3_2.scaledFinitePoch_succ,
        Chapter01.Entry_1_3_2.scaledFinitePoch_succ,
        Chapter01.Entry_1_3_2.scaledFinitePoch_succ]
      have hqpow : (q ^ 2) ^ n = (q ^ n) ^ 2 := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        simp [Nat.mul_comm]
      calc
        (Chapter01.Entry_1_3_2.scaledFinitePoch t 1 q n *
            (t + 1 * q ^ n)) *
            (Chapter01.Entry_1_3_2.scaledFinitePoch t (-1) q n *
              (t + -1 * q ^ n)) =
          (Chapter01.Entry_1_3_2.scaledFinitePoch t 1 q n *
            Chapter01.Entry_1_3_2.scaledFinitePoch t (-1) q n) *
            ((t + 1 * q ^ n) * (t + -1 * q ^ n)) := by ring
        _ = Chapter01.Entry_1_3_2.scaledFinitePoch (t ^ 2) (-1)
              (q ^ 2) n * ((t + 1 * q ^ n) * (t + -1 * q ^ n)) := by
          rw [ih]
        _ = Chapter01.Entry_1_3_2.scaledFinitePoch (t ^ 2) (-1)
              (q ^ 2) n * (t ^ 2 + -1 * (q ^ 2) ^ n) := by
          rw [hqpow]
          ring

theorem finiteQPoch_plus_minus
    (z q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch z q n *
        Upstream.finiteQPoch (-z) q n =
      Upstream.finiteQPoch (z ^ 2) (q ^ 2) n := by
  induction n with
  | zero => simp [Upstream.finiteQPoch]
  | succ n ih =>
      rw [Upstream.finiteQPoch_succ,
        Upstream.finiteQPoch_succ,
        Upstream.finiteQPoch_succ]
      have hqpow : (q ^ 2) ^ n = (q ^ n) ^ 2 := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        simp [Nat.mul_comm]
      calc
        (Upstream.finiteQPoch z q n * (1 - z * q ^ n)) *
            (Upstream.finiteQPoch (-z) q n * (1 - -z * q ^ n)) =
          (Upstream.finiteQPoch z q n *
            Upstream.finiteQPoch (-z) q n) *
            ((1 - z * q ^ n) * (1 - -z * q ^ n)) := by ring
        _ = Upstream.finiteQPoch (z ^ 2) (q ^ 2) n *
              ((1 - z * q ^ n) * (1 - -z * q ^ n)) := by
          rw [ih]
        _ = Upstream.finiteQPoch (z ^ 2) (q ^ 2) n *
              (1 - z ^ 2 * (q ^ 2) ^ n) := by
          rw [hqpow]
          ring

/-- Reversing the last `k` Euler factors converts them to the homogeneous
scaled block used by the finite certificate.  This identity is polynomial in
`q`; in particular it does not divide by the base. -/
theorem entry435EulerReverse_cleared
    (q : ℂ) (N k : ℕ) (hk : k ≤ N) :
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
        (-1 : ℂ) ^ k * q ^ pairExponent k =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k) *
        Chapter01.Entry_1_3_2.scaledFinitePoch
          ((q ^ 2) ^ N) (-1) (q ^ 2) k *
        q ^ RNotesQseries.triangular k := by
  induction k with
  | zero => simp [pairExponent]
  | succ k ih =>
      have hkN : k ≤ N := by omega
      have hsub : N - k = (N - (k + 1)) + 1 := by omega
      have hbasePow :
          (q ^ 2) * (q ^ 2) ^ (N - (k + 1)) =
            (q ^ 2) ^ (N - k) := by
        rw [← pow_succ']
        congr 1
        omega
      have hsplit :
          (q ^ 2) ^ N = (q ^ 2) ^ k * (q ^ 2) ^ (N - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkN]
      have hdiff :
          (q ^ 2) ^ N - (q ^ 2) ^ k =
            -(q ^ 2) ^ k * (1 - (q ^ 2) ^ (N - k)) := by
        rw [hsplit]
        ring
      have hchoose :
          Nat.choose (k + 1) 2 = Nat.choose k 2 + k := by
        rw [show 2 = Nat.succ 1 by rfl, Nat.choose_succ_succ]
        simp [Nat.choose_one_right, Nat.add_comm]
      have hpair : pairExponent (k + 1) = pairExponent k + (3 * k + 1) := by
        unfold pairExponent
        rw [hchoose]
        ring
      have hqpow : (q ^ 2) ^ k * q ^ (k + 1) = q ^ (3 * k + 1) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      have hdiff' :
          (q ^ 2) ^ N + (-1 : ℂ) * (q ^ 2) ^ k =
            -(q ^ 2) ^ k * (1 - (q ^ 2) ^ (N - k)) := by
        simpa only [one_mul, neg_mul, sub_eq_add_neg] using hdiff
      have hnegqpow :
          -((q ^ 2) ^ k) * q ^ (k + 1) = -q ^ (3 * k + 1) := by
        rw [show -((q ^ 2) ^ k) * q ^ (k + 1) =
            -((q ^ 2) ^ k * q ^ (k + 1)) by ring, hqpow]
      rw [Chapter01.Entry_1_3_2.scaledFinitePoch_succ,
        RNotesQseries.triangular_succ]
      symm
      calc
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - (k + 1)) *
              (Chapter01.Entry_1_3_2.scaledFinitePoch
                  ((q ^ 2) ^ N) (-1) (q ^ 2) k *
                ((q ^ 2) ^ N + (-1 : ℂ) * (q ^ 2) ^ k)) *
              q ^ (RNotesQseries.triangular k + (k + 1)) =
            (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k) *
                Chapter01.Entry_1_3_2.scaledFinitePoch
                  ((q ^ 2) ^ N) (-1) (q ^ 2) k *
                q ^ RNotesQseries.triangular k) *
              (-((q ^ 2) ^ k) * q ^ (k + 1)) := by
          rw [pow_add, hsub, Upstream.finiteQPoch_succ, hbasePow,
            hdiff']
          ring
        _ = (Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
                (-1 : ℂ) ^ k * q ^ pairExponent k) *
              (-((q ^ 2) ^ k) * q ^ (k + 1)) := by
          rw [← ih hkN]
        _ = Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
              (-1 : ℂ) ^ (k + 1) * q ^ pairExponent (k + 1) := by
          rw [hnegqpow, hpair, pow_add, pow_succ]
          ring

/-- The reciprocal finite prefix becomes a polynomial scaled product after
multiplication by its power of the reciprocal base. -/
theorem finitePoch_neg_inv_mul_pow
    (q : ℂ) (hq0 : q ≠ 0) (N k : ℕ) :
    Upstream.finiteQPoch (-(q ^ N)⁻¹) q k * (q ^ N) ^ k =
      Chapter01.Entry_1_3_2.scaledFinitePoch (q ^ N) 1 q k := by
  have h := Chapter01.Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
    (q ^ N) 1 q (pow_ne_zero N hq0) k
  convert h using 1 <;> (try rfl)
  congr 1
  field_simp [pow_ne_zero N hq0]

/-- Scaling the moving reciprocal suffix removes all negative powers of `q`.
This is the finite product identity used in the reciprocal endpoint of the
terminating telescope. -/
theorem reciprocal_tail_scale
    (x q : ℂ) (hq0 : q ≠ 0) (N k L : ℕ) :
    (q ^ N) ^ L *
        (∏ j ∈ Finset.range L,
          (-(q ^ N)⁻¹ - x * q ^ (k + j + 1))) =
      (-1 : ℂ) ^ L *
        Upstream.finiteQPoch (-x * q ^ (N + k + 1)) q L := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [pow_succ, Finset.prod_range_succ,
        Upstream.finiteQPoch_succ]
      have hqn : q ^ N ≠ 0 := pow_ne_zero N hq0
      have hfactor :
          q ^ N * (-(q ^ N)⁻¹ - x * q ^ (k + L + 1)) =
            -(1 - (-x * q ^ (N + k + 1)) * q ^ L) := by
        field_simp [hqn]
        have hpow :
            q ^ N * q ^ (k + L + 1) =
              q ^ (N + k + 1) * q ^ L := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        rw [show q ^ N * x * q ^ (k + L + 1) =
            x * (q ^ N * q ^ (k + L + 1)) by ring, hpow]
        ring
      calc
        (q ^ N) ^ L * q ^ N *
              ((∏ j ∈ Finset.range L,
                (-(q ^ N)⁻¹ - x * q ^ (k + j + 1))) *
              (-(q ^ N)⁻¹ - x * q ^ (k + L + 1))) =
            ((q ^ N) ^ L *
              (∏ j ∈ Finset.range L,
                (-(q ^ N)⁻¹ - x * q ^ (k + j + 1)))) *
              (q ^ N *
                (-(q ^ N)⁻¹ - x * q ^ (k + L + 1))) := by ring
        _ = ((-1 : ℂ) ^ L *
              Upstream.finiteQPoch (-x * q ^ (N + k + 1)) q L) *
              (-(1 - (-x * q ^ (N + k + 1)) * q ^ L)) := by
          rw [ih, hfactor]
        _ = (-1 : ℂ) ^ (L + 1) *
              Upstream.finiteQPoch (-x * q ^ (N + k + 1)) q (L + 1) := by
          rw [Upstream.finiteQPoch_succ, pow_succ]
          ring

theorem reverseEuler_scaled
    (q : ℂ) (N k : ℕ) :
    (∏ j ∈ Finset.range k, (q ^ N - q ^ j)) =
      Chapter01.Entry_1_3_2.scaledFinitePoch (q ^ N) (-1) q k := by
  unfold Chapter01.Entry_1_3_2.scaledFinitePoch
  apply Finset.prod_congr rfl
  intro j _hj
  ring

/-- Expanded summand of the reciprocal specialization of the private
terminating telescope exposed by `fixedBClearedSum_closed_expanded`. -/
noncomputable def entry435MasterTerm
    (x q : ℂ) (N k : ℕ) : ℂ :=
  RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation x q k *
    Upstream.finiteQPoch (-(q ^ N)⁻¹) q k *
    (-1 : ℂ) ^ k * q ^ Nat.choose k 2 * x ^ k * q ^ k *
    (∏ j ∈ Finset.range k, (q ^ N - q ^ j)) *
    (∏ j ∈ Finset.range (N - k),
      (-(q ^ N)⁻¹ - x * q ^ (k + j + 1))) *
    Upstream.finiteQPoch (q ^ (k + 1)) q (N - k) *
    Upstream.finiteQPoch
      (x * q ^ (N + k + 1)) q (N - k)

private theorem entry435MasterTerm_eq_wrapper_term
    (x q : ℂ) (N k : ℕ) :
    entry435MasterTerm x q N k =
      RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation x q k *
        Upstream.finiteQPoch (-(q ^ N)⁻¹) q k *
        (-1 : ℂ) ^ k * q ^ Nat.choose k 2 *
        x ^ k * q ^ k *
        (∏ j ∈ Finset.range k, (q ^ N - q ^ j)) *
        (∏ j ∈ Finset.range (N - k),
          (-(q ^ N)⁻¹ - x * q ^ (k + j + 1))) *
        Upstream.finiteQPoch (q ^ (k + 1)) q (N - k) *
        Upstream.finiteQPoch
          (x * q ^ (N + k + 1)) q (N - k) := by
  rfl

private theorem entry435_master_term_scaled
    (x q : ℂ) (hq0 : q ≠ 0) (N k : ℕ) (hk : k ≤ N) :
    q ^ (N ^ 2) * entry435MasterTerm x q N k =
      (-1 : ℂ) ^ N * entry435ClearedTerm x q N k := by
  have hsplit :
      q ^ (N ^ 2) = (q ^ N) ^ k * (q ^ N) ^ (N - k) := by
    calc
      q ^ (N ^ 2) = q ^ (N * N) := by congr 1 <;> ring
      _ = (q ^ N) ^ N := by rw [pow_mul]
      _ = (q ^ N) ^ k * (q ^ N) ^ (N - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk]
  have hprefix := finitePoch_neg_inv_mul_pow q hq0 N k
  have htail := reciprocal_tail_scale x q hq0 N k (N - k)
  have hpair := scaledFinitePoch_plus_minus (q ^ N) q k
  have hqNpair : (q ^ N) ^ 2 = (q ^ 2) ^ N := by
    rw [show (q ^ N) ^ 2 = q ^ (N * 2) by rw [pow_mul],
      show (q ^ 2) ^ N = q ^ (2 * N) by rw [← pow_mul]]
    congr 1
    ring
  have hlast := finiteQPoch_plus_minus
    (x * q ^ (N + k + 1)) q (N - k)
  have hlast' :
      Upstream.finiteQPoch (-(x * q ^ (N + k + 1))) q (N - k) *
          Upstream.finiteQPoch (x * q ^ (N + k + 1)) q (N - k) =
        Upstream.finiteQPoch
          ((x * q ^ (N + k + 1)) ^ 2) (q ^ 2) (N - k) := by
    rw [mul_comm]
    exact hlast
  have hlast'' :
      Upstream.finiteQPoch (-x * q ^ (N + k + 1)) q (N - k) *
          Upstream.finiteQPoch (x * q ^ (N + k + 1)) q (N - k) =
        Upstream.finiteQPoch
          ((x * q ^ (N + k + 1)) ^ 2) (q ^ 2) (N - k) := by
    simpa only [neg_mul] using hlast'
  have htri :
      Nat.choose k 2 + k = RNotesQseries.triangular k := by
    exact (RNotes.forward_triangular_eq_choose_add k).symm
  have hsign :
      (-1 : ℂ) ^ k * (-1 : ℂ) ^ (N - k) = (-1 : ℂ) ^ N := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have hReassoc (s w p₁ p₂ z y u v : ℂ) :
      s * (w * (p₁ * p₂) * z * y * u * v) =
        s * w * (p₁ * p₂) * z * y * u * v := by
    ring
  unfold entry435MasterTerm entry435ClearedTerm
  rw [hsplit]
  calc
    (q ^ N) ^ k * (q ^ N) ^ (N - k) *
          (RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation x q k *
            Upstream.finiteQPoch (-(q ^ N)⁻¹) q k *
            (-1 : ℂ) ^ k * q ^ Nat.choose k 2 * x ^ k * q ^ k *
            (∏ j ∈ Finset.range k, (q ^ N - q ^ j)) *
            (∏ j ∈ Finset.range (N - k),
              (-(q ^ N)⁻¹ - x * q ^ (k + j + 1))) *
            Upstream.finiteQPoch (q ^ (k + 1)) q (N - k) *
            Upstream.finiteQPoch
              (x * q ^ (N + k + 1)) q (N - k)) =
        RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation x q k *
          (Upstream.finiteQPoch (-(q ^ N)⁻¹) q k *
            (q ^ N) ^ k) *
          (-1 : ℂ) ^ k * q ^ Nat.choose k 2 * x ^ k * q ^ k *
          (∏ j ∈ Finset.range k, (q ^ N - q ^ j)) *
          ((q ^ N) ^ (N - k) *
            (∏ j ∈ Finset.range (N - k),
              (-(q ^ N)⁻¹ - x * q ^ (k + j + 1)))) *
          Upstream.finiteQPoch (q ^ (k + 1)) q (N - k) *
          Upstream.finiteQPoch
            (x * q ^ (N + k + 1)) q (N - k) := by ring
    _ = RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation x q k *
          (Chapter01.Entry_1_3_2.scaledFinitePoch (q ^ N) 1 q k) *
          (-1 : ℂ) ^ k * q ^ Nat.choose k 2 * x ^ k * q ^ k *
          (∏ j ∈ Finset.range k, (q ^ N - q ^ j)) *
          ((-1 : ℂ) ^ (N - k) *
            Upstream.finiteQPoch (-x * q ^ (N + k + 1)) q (N - k)) *
          Upstream.finiteQPoch (q ^ (k + 1)) q (N - k) *
          Upstream.finiteQPoch
            (x * q ^ (N + k + 1)) q (N - k) := by
      rw [hprefix, htail]
    _ = (-1 : ℂ) ^ N *
          RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation x q k *
          (Chapter01.Entry_1_3_2.scaledFinitePoch (q ^ N) 1 q k *
            Chapter01.Entry_1_3_2.scaledFinitePoch (q ^ N) (-1) q k) *
          q ^ (Nat.choose k 2 + k) * x ^ k *
          Upstream.finiteQPoch (q ^ (k + 1)) q (N - k) *
          (Upstream.finiteQPoch (-x * q ^ (N + k + 1)) q (N - k) *
            Upstream.finiteQPoch (x * q ^ (N + k + 1)) q (N - k)) := by
      calc
        _ = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (N - k)) *
              (RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation x q k *
                (Chapter01.Entry_1_3_2.scaledFinitePoch (q ^ N) 1 q k *
                  Chapter01.Entry_1_3_2.scaledFinitePoch (q ^ N) (-1) q k) *
                q ^ (Nat.choose k 2 + k) * x ^ k *
                Upstream.finiteQPoch (q ^ (k + 1)) q (N - k) *
                (Upstream.finiteQPoch (-x * q ^ (N + k + 1)) q (N - k) *
                  Upstream.finiteQPoch (x * q ^ (N + k + 1)) q (N - k))) := by
          rw [reverseEuler_scaled, ← pow_add]
          ring
        _ = _ := by
          rw [hsign]
          simpa only [mul_assoc] using
            hReassoc (-1 : ℂ)
              (RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation x q k)
              (Chapter01.Entry_1_3_2.scaledFinitePoch (q ^ N) 1 q k)
              (Chapter01.Entry_1_3_2.scaledFinitePoch (q ^ N) (-1) q k)
              (q ^ (Nat.choose k 2 + k)) (x ^ k)
              (Upstream.finiteQPoch (q ^ (k + 1)) q (N - k))
              (Upstream.finiteQPoch (-x * q ^ (N + k + 1)) q (N - k) *
                Upstream.finiteQPoch (x * q ^ (N + k + 1)) q (N - k))
    _ = (-1 : ℂ) ^ N *
          (RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation x q k *
            Chapter01.Entry_1_3_2.scaledFinitePoch
              ((q ^ 2) ^ N) (-1) (q ^ 2) k *
            x ^ k * q ^ RNotesQseries.triangular k *
            Upstream.finiteQPoch (q ^ (k + 1)) q (N - k) *
            Upstream.finiteQPoch
              (x ^ 2 * (q ^ 2) ^ (N + k + 1))
              (q ^ 2) (N - k)) := by
      rw [hpair, hqNpair, htri, hlast'']
      have hparam :
          (x * q ^ (N + k + 1)) ^ 2 =
            x ^ 2 * (q ^ 2) ^ (N + k + 1) := by
        have hqpow :
            (q ^ (N + k + 1)) ^ 2 =
              (q ^ 2) ^ (N + k + 1) := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          simp [Nat.mul_comm]
        rw [mul_pow, hqpow]
      rw [hparam]
      simp only [mul_assoc]
      rw [← mul_assoc (q ^ RNotesQseries.triangular k) (x ^ k)
        (Upstream.finiteQPoch (q ^ (k + 1)) q (N - k) *
          Upstream.finiteQPoch
            (x ^ 2 * (q ^ 2) ^ (N + k + 1)) (q ^ 2) (N - k))]
      rw [mul_comm (q ^ RNotesQseries.triangular k) (x ^ k)]
      ac_rfl

private theorem entry435_master_sum_scaled
    (x q : ℂ) (hq0 : q ≠ 0) (N : ℕ) :
    q ^ (N ^ 2) *
        (∑ k ∈ Finset.range (N + 1), entry435MasterTerm x q N k) =
      (-1 : ℂ) ^ N * entry435ClearedSum x q N := by
  unfold entry435ClearedSum
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact entry435_master_term_scaled x q hq0 N k
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

theorem entry435ClearedSum_closed
    (x q : ℂ) (N : ℕ) :
    entry435ClearedSum x q N =
      Upstream.finiteQPoch q q N *
        Upstream.finiteQPoch (x * q) q (2 * N) := by
  by_cases hq0 : q = 0
  · subst q
    have hzeroP (m : ℕ) :
        RNotesQseries.qPochhammer (0 : ℂ) m = 1 := by
      induction m with
      | zero => simp
      | succ m ih =>
          rw [RNotesQseries.qPochhammer_succ, ih]
          simp
    rw [entry435ClearedSum, Finset.sum_eq_single 0]
    · simp only [mul_zero]
      rw [Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter,
        Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter]
      simp [entry435ClearedTerm,
        RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation,
        hzeroP]
    · intro k _hk hk0
      have htri :
          RNotesQseries.triangular k = Nat.choose k 2 + k := by
        simpa [RNotesQseries.triangular] using
          RNotes.forward_triangular_eq_choose_add k
      have htriPos : 0 < RNotesQseries.triangular k := by
        rw [htri]
        omega
      have hzero :
          (0 : ℂ) ^ RNotesQseries.triangular k = 0 :=
        zero_pow (Nat.ne_of_gt htriPos)
      unfold entry435ClearedTerm
      rw [hzero]
      simp
    · simp
  · have hmaster :
        (∑ k ∈ Finset.range (N + 1), entry435MasterTerm x q N k) =
          (-(q ^ N)⁻¹) ^ N * Upstream.finiteQPoch q q N *
            Upstream.finiteQPoch (x * q) q (2 * N) := by
      simpa only [entry435MasterTerm] using
        RNotes.PartII.Chapter04.Entry_4_3_1.fixedBClearedSum_closed_expanded
          x (-(q ^ N)⁻¹) q N
    have hsum := entry435_master_sum_scaled x q hq0 N
    have hscaled :
        q ^ (N ^ 2) *
            (∑ k ∈ Finset.range (N + 1), entry435MasterTerm x q N k) =
          q ^ (N ^ 2) *
            ((-(q ^ N)⁻¹) ^ N * Upstream.finiteQPoch q q N *
              Upstream.finiteQPoch (x * q) q (2 * N)) :=
      congrArg (fun z : ℂ => q ^ (N ^ 2) * z) hmaster
    have hqN : q ^ N ≠ 0 := pow_ne_zero N hq0
    have hqNN : q ^ (N ^ 2) = (q ^ N) ^ N := by
      simpa [pow_two] using (pow_mul q N N)
    have hcoeff :
        q ^ (N ^ 2) * (-(q ^ N)⁻¹) ^ N = (-1 : ℂ) ^ N := by
      rw [hqNN, ← mul_pow, mul_neg, mul_inv_cancel₀ hqN]
    have hrhs :
        q ^ (N ^ 2) *
            ((-(q ^ N)⁻¹) ^ N * Upstream.finiteQPoch q q N *
              Upstream.finiteQPoch (x * q) q (2 * N)) =
          (-1 : ℂ) ^ N *
            (Upstream.finiteQPoch q q N *
              Upstream.finiteQPoch (x * q) q (2 * N)) := by
      calc
        _ = (q ^ (N ^ 2) * (-(q ^ N)⁻¹) ^ N) *
              (Upstream.finiteQPoch q q N *
                Upstream.finiteQPoch (x * q) q (2 * N)) := by ac_rfl
        _ = _ := by rw [hcoeff]
    have hcommon :
        (-1 : ℂ) ^ N * entry435ClearedSum x q N =
          (-1 : ℂ) ^ N *
            (Upstream.finiteQPoch q q N *
              Upstream.finiteQPoch (x * q) q (2 * N)) := by
      calc
        _ = q ^ (N ^ 2) *
              (∑ k ∈ Finset.range (N + 1), entry435MasterTerm x q N k) :=
          hsum.symm
        _ = q ^ (N ^ 2) *
              ((-(q ^ N)⁻¹) ^ N * Upstream.finiteQPoch q q N *
                Upstream.finiteQPoch (x * q) q (2 * N)) := hscaled
        _ = _ := hrhs
    exact mul_left_cancel₀
      (pow_ne_zero N (by norm_num : (-1 : ℂ) ≠ 0)) hcommon

/-! ## Recovery of the ordinary finite Bailey relation -/

/-- A common finite product clearing every denominator in one Bailey row.
Its three factors are respectively the base-`q` Euler prefix, the base-`q²`
Euler prefix, and the longest moving `x²q²` prefix. -/
noncomputable def entry435Common (x q : ℂ) (N : ℕ) : ℂ :=
  Upstream.finiteQPoch q q N *
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
    Upstream.finiteQPoch (x ^ 2 * q ^ 2) (q ^ 2) (2 * N)

/-- Multiplying one ordinary Bailey summand by the common row product gives
the corresponding polynomial summand.  The proof uses only prefix splitting
and the reverse-Euler identity above. -/
theorem entry435Common_mul_baileyTerm
    (x q : ℂ) (hq : ‖q‖ < 1)
    (hA : ∀ n : ℕ,
      Upstream.finiteQPoch (x ^ 2 * q ^ 2) (q ^ 2) n ≠ 0)
    (N k : ℕ) (hk : k ≤ N) :
    entry435Common x q N *
        (entry435AlphaCore x q k /
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k) *
            Upstream.finiteQPoch
              (x ^ 2 * q ^ 2) (q ^ 2) (N + k))) =
      entry435ClearedTerm x q N k := by
  have hqk : Upstream.finiteQPoch q q k ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq k
  have hQ :
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k) ≠ 0 := by
    exact finiteEulerPochhammer_ne_zero (q ^ 2)
      (by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)) (N - k)
  have hAk := hA (N + k)
  have hAk' :
      Upstream.finiteQPoch (q ^ 2 * x ^ 2) (q ^ 2) (N + k) ≠ 0 := by
    simpa only [mul_comm] using hAk
  have hqsplit := finiteQPoch_add q q k (N - k)
  rw [Nat.add_sub_of_le hk] at hqsplit
  have hqparam : q * q ^ k = q ^ (k + 1) := by
    rw [pow_succ']
  rw [hqparam] at hqsplit
  have hAsplit := finiteQPoch_add
    (x ^ 2 * q ^ 2) (q ^ 2) (N + k) (N - k)
  have hAlen : N + k + (N - k) = 2 * N := by omega
  have hAparam :
      (x ^ 2 * q ^ 2) * (q ^ 2) ^ (N + k) =
        x ^ 2 * (q ^ 2) ^ (N + k + 1) := by
    rw [pow_succ']
    ring
  rw [hAlen, hAparam] at hAsplit
  have hAsplit' :
      Upstream.finiteQPoch (q ^ 2 * x ^ 2) (q ^ 2) (2 * N) =
        Upstream.finiteQPoch (q ^ 2 * x ^ 2) (q ^ 2) (N + k) *
          Upstream.finiteQPoch
            (x ^ 2 * (q ^ 2) ^ (N + k + 1)) (q ^ 2) (N - k) := by
    simpa only [mul_comm] using hAsplit
  have hreverse := entry435EulerReverse_cleared q N k hk
  have hreverseScaled := congrArg
    (fun z : ℂ =>
      RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation x q k *
        x ^ k * Upstream.finiteQPoch q q k *
        Upstream.finiteQPoch (q ^ (k + 1)) q (N - k) *
        Upstream.finiteQPoch (q ^ 2 * x ^ 2) (q ^ 2) (N + k) *
        Upstream.finiteQPoch
          (x ^ 2 * (q ^ 2) ^ (N + k + 1)) (q ^ 2) (N - k) * z)
    hreverse
  unfold entry435Common entry435AlphaCore entry435ClearedTerm
  field_simp [hqk, hQ, hAk, hAk']
  rw [hqsplit, hAsplit']
  linear_combination hreverseScaled

/-- The common product normalizes the beta value to the finite closed form.
The only non-Euler cancellation is the sign-paired factorization of the
`(x*q;q)_(2N)` prefixes. -/
theorem entry435Common_mul_beta
    (x q : ℂ) (hq : ‖q‖ < 1)
    (hA : ∀ n : ℕ,
      Upstream.finiteQPoch (x ^ 2 * q ^ 2) (q ^ 2) n ≠ 0)
    (N : ℕ) :
    entry435Common x q N * entry435BetaCore x q N =
      Upstream.finiteQPoch q q N *
        Upstream.finiteQPoch (x * q) q (2 * N) := by
  have hQ : Upstream.finiteQPoch (q ^ 2) (q ^ 2) N ≠ 0 :=
    finiteEulerPochhammer_ne_zero (q ^ 2)
      (by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)) N
  have hpair := finiteQPoch_plus_minus (x * q) q (2 * N)
  have hparam : (x * q) ^ 2 = x ^ 2 * q ^ 2 := by ring
  rw [hparam] at hpair
  have hpair' :
      Upstream.finiteQPoch (q * x) q (2 * N) *
          Upstream.finiteQPoch (-(q * x)) q (2 * N) =
        Upstream.finiteQPoch (q ^ 2 * x ^ 2) (q ^ 2) (2 * N) := by
    simpa only [mul_comm] using hpair
  have hprod' :
      Upstream.finiteQPoch (q * x) q (2 * N) *
          Upstream.finiteQPoch (-(q * x)) q (2 * N) ≠ 0 := by
    rw [hpair']
    simpa only [mul_comm] using hA (2 * N)
  have hminus' : Upstream.finiteQPoch (-(q * x)) q (2 * N) ≠ 0 :=
    (mul_ne_zero_iff.mp hprod').2
  have hminus : Upstream.finiteQPoch (-x * q) q (2 * N) ≠ 0 := by
    convert hminus' using 1 <;> (try rfl) <;> ring
  unfold entry435Common entry435BetaCore
  field_simp [hQ, hminus, hminus']
  rw [← hpair']
  ring

/-- The finite Bailey pair relative to `x²` in base `q²`.  All apparent
reciprocal parameters have disappeared; the sole non-Euler regularity is the
moving `x²q²` prefix family required by the ordinary quotient kernel. -/
theorem entry435BaileyRelation
    (x q : ℂ) (hq : ‖q‖ < 1)
    (hA : ∀ n : ℕ,
      Upstream.finiteQPoch (x ^ 2 * q ^ 2) (q ^ 2) n ≠ 0)
    (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1),
      entry435AlphaCore x q k /
        (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k) *
          Upstream.finiteQPoch
            (x ^ 2 * q ^ 2) (q ^ 2) (N + k))) =
      entry435BetaCore x q N := by
  have hqN := finiteEulerPochhammer_ne_zero q hq N
  have hQ : Upstream.finiteQPoch (q ^ 2) (q ^ 2) N ≠ 0 :=
    finiteEulerPochhammer_ne_zero (q ^ 2)
      (by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)) N
  have hcommon : entry435Common x q N ≠ 0 := by
    unfold entry435Common
    exact mul_ne_zero (mul_ne_zero hqN hQ) (hA (2 * N))
  apply mul_left_cancel₀ hcommon
  calc
    entry435Common x q N *
          (∑ k ∈ Finset.range (N + 1),
            entry435AlphaCore x q k /
              (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k) *
                Upstream.finiteQPoch
                  (x ^ 2 * q ^ 2) (q ^ 2) (N + k))) =
        entry435ClearedSum x q N := by
      unfold entry435ClearedSum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      exact entry435Common_mul_baileyTerm x q hq hA N k
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = Upstream.finiteQPoch q q N *
          Upstream.finiteQPoch (x * q) q (2 * N) :=
      entry435ClearedSum_closed x q N
    _ = entry435Common x q N * entry435BetaCore x q N :=
      (entry435Common_mul_beta x q hq hA N).symm

/-- Homogeneous continuation of `(a^2*q^2/b;q^2)_n*b^n`. -/
noncomputable def H435 (a b q : ℂ) (n : ℕ) : ℂ :=
  Chapter01.Entry_1_3_2.scaledFinitePoch
    b (-(a ^ 2 * q ^ 2)) (q ^ 2) n

/-- The exponent normalization used by every even-base product in the
homogeneous block and in the infinite `b`-tail split. -/
theorem q_sq_mul_sq_pow435 (q : ℂ) (n : ℕ) :
    q ^ 2 * (q ^ 2) ^ n = q ^ (2 * n + 2) := by
  rw [← pow_mul]
  rw [show 2 * n + 2 = 2 + 2 * n by omega, pow_add]

/-- Factorwise expansion of the homogeneous block.  This is the polynomial
continuation of the printed quotient block and is valid at `b=0`. -/
theorem H435_eq_prod (a b q : ℂ) (n : ℕ) :
    H435 a b q n =
      ∏ k ∈ Finset.range n, (b - a ^ 2 * q ^ (2 * k + 2)) := by
  unfold H435 Chapter01.Entry_1_3_2.scaledFinitePoch
  apply Finset.prod_congr rfl
  intro k _hk
  have hpow : q ^ 2 * (q ^ 2) ^ k = q ^ (2 * k + 2) :=
    q_sq_mul_sq_pow435 q k
  calc
    b + -(a ^ 2 * q ^ 2) * (q ^ 2) ^ k =
        b - a ^ 2 * (q ^ 2 * (q ^ 2) ^ k) := by ring
    _ = b - a ^ 2 * q ^ (2 * k + 2) := by rw [hpow]

/-- Away from `b = 0`, the homogeneous block is the printed quotient block. -/
theorem literalPoch_mul_pow_eq_H435
    (a b q : ℂ) (hb : b ≠ 0) (n : ℕ) :
    Upstream.finiteQPoch (a ^ 2 * q ^ 2 / b) (q ^ 2) n * b ^ n =
      H435 a b q n := by
  unfold H435
  have h :=
    Chapter01.Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
      b (-(a ^ 2 * q ^ 2)) (q ^ 2) hb n
  convert h using 1 <;> (try rfl)
  ring

/-- One more homogeneous factor has exponent `2*n+2` in the original base. -/
theorem H435_succ (a b q : ℂ) (n : ℕ) :
    H435 a b q (n + 1) =
      H435 a b q n * (b - a ^ 2 * q ^ (2 * n + 2)) := by
  have hfactor :
      b + (-(a ^ 2 * q ^ 2)) * (q ^ 2) ^ n =
        b - a ^ 2 * q ^ (2 * n + 2) := by
    rw [show (q ^ 2) ^ n = q ^ (2 * n) by rw [← pow_mul]]
    rw [show 2 * n + 2 = 2 + 2 * n by omega, pow_add]
    simp only [pow_two]
    ring_nf
  unfold H435
  rw [Chapter01.Entry_1_3_2.scaledFinitePoch_succ, hfactor]

/-- The removable `b=0` value of the homogeneous block. -/
theorem H435_zero_b (a q : ℂ) (n : ℕ) :
    H435 a 0 q n =
      (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n * (n + 1)) := by
  induction n with
  | zero =>
      simp [H435]
  | succ n ih =>
      rw [H435_succ, ih]
      simp only [zero_sub]
      have hpow :
          (n + 1) * (n + 2) = n * (n + 1) + (2 * n + 2) := by
        ring
      have haexp : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [hpow, haexp, pow_add, pow_add]
      simp only [pow_one, pow_two]
      ring

/-- The immediate specialization `b=a^2` removes the homogeneous parameter. -/
theorem H435_b_eq_sq (a q : ℂ) (n : ℕ) :
    H435 a (a ^ 2) q n =
      a ^ (2 * n) * Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
  induction n with
  | zero => simp [H435]
  | succ n ih =>
      rw [H435_succ, ih, Upstream.finiteQPoch_succ, pow_succ]
      have hpow :
          q ^ (2 * n + 2) = (q ^ 2) ^ (n + 1) := by
        rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul]
      rw [hpow]
      ring

/-- The exponent in the printed right-hand series is integral. -/
theorem sourceExponent435_eq (n : ℕ) :
    n * (5 * n + 3) / 2 =
      2 * n ^ 2 + RNotesQseries.triangular n + n := by
  have htri := RNotesQseries.two_mul_triangular n
  have hprod :
      n * (5 * n + 3) =
        2 * (2 * n ^ 2 + RNotesQseries.triangular n + n) := by
    nlinarith
  rw [hprod]
  omega

end

end RNotes.PartII.Chapter04.Entry_4_3_5


