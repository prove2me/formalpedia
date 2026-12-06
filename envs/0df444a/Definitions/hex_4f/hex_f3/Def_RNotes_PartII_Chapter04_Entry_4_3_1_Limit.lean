-- Prove2me | Definitions.hex_4f.hex_f3.Def_RNotes_PartII_Chapter04_Entry_4_3_1_Limit
-- name    : RNotes_PartII_Chapter04_Entry_4_3_1_Limit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:16:31.485683+00:00
-- url     : https://prove2.me/theorems/4ff3b6e0-cd85-5f9e-bd51-8997368e1c36
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_1_Limit
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_1_Limit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 60 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_1_Limit of the rnote repository at 10f18208.

import Definitions.hex_33.hex_52.Def_RNotes_PartII_Chapter04_Entry_4_3_1_Bailey
import Definitions.hex_68.hex_76.Def_RNotes_PartII_Chapter04_Entry_4_3_1_Continuity
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 4.3.1: first limiting-Bailey row block

This is the first dependency-closed analytic block for Entry 4.3.1. The
homogeneous numerator is split along a Bailey row and evaluated with the
removable Entry 1.3.2 identity, so no nonzero condition on the source
parameter `b` is introduced.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_1

open RNotes

/-- Scaling both polynomial parameters by `c` scales a length-`n`
`scaledFinitePoch` by `c^n`. -/
theorem scaledFinitePoch_scale
    (c x y q : ℂ) (n : ℕ) :
    Chapter01.Entry_1_3_2.scaledFinitePoch
        (c * x) (c * y) q n =
      c ^ n * Chapter01.Entry_1_3_2.scaledFinitePoch x y q n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Chapter01.Entry_1_3_2.scaledFinitePoch_succ,
        Chapter01.Entry_1_3_2.scaledFinitePoch_succ,
        ih, pow_succ]
      ring

/-- Split `H` after the first `k` factors. Before the triangular-power shift
is absorbed, the remaining polynomial has parameters `b` and
`a*q^(k+1)`. -/
theorem H_add_shifted
    (a b q : ℂ) (k s : ℕ) :
    H a b q (k + s) =
      H a b q k *
        Chapter01.Entry_1_3_2.scaledFinitePoch
          b (a * q ^ (k + 1)) q s := by
  induction s with
  | zero =>
      simp
  | succ s ih =>
      rw [Nat.add_succ, H_succ, ih,
        Chapter01.Entry_1_3_2.scaledFinitePoch_succ]
      have hpow :
          q ^ (k + s + 1) = q ^ (k + 1) * q ^ s := by
        rw [show k + s + 1 = (k + 1) + s by omega, pow_add]
      rw [hpow]
      ring

/-- The factor `q^(k*s)` produced by triangular addition can be absorbed
homogeneously into the two polynomial parameters of the shifted row. -/
theorem scaledFinitePoch_row_scale
    (a b q : ℂ) (k s : ℕ) :
    Chapter01.Entry_1_3_2.scaledFinitePoch
        (b * q ^ k) (a * q ^ (2 * k + 1)) q s =
      q ^ (k * s) *
        Chapter01.Entry_1_3_2.scaledFinitePoch
          b (a * q ^ (k + 1)) q s := by
  have hparam :
      (q ^ k) * (a * q ^ (k + 1)) =
        a * q ^ (2 * k + 1) := by
    rw [show 2 * k + 1 = k + (k + 1) by omega, pow_add]
    ring
  calc
    Chapter01.Entry_1_3_2.scaledFinitePoch
          (b * q ^ k) (a * q ^ (2 * k + 1)) q s =
        Chapter01.Entry_1_3_2.scaledFinitePoch
          ((q ^ k) * b) ((q ^ k) * (a * q ^ (k + 1))) q s := by
      rw [mul_comm b (q ^ k), hparam]
    _ = (q ^ k) ^ s *
          Chapter01.Entry_1_3_2.scaledFinitePoch
            b (a * q ^ (k + 1)) q s :=
      scaledFinitePoch_scale (q ^ k) b (a * q ^ (k + 1)) q s
    _ = q ^ (k * s) *
          Chapter01.Entry_1_3_2.scaledFinitePoch
            b (a * q ^ (k + 1)) q s := by
      rw [pow_mul]

/-- Combined polynomial factorization used by a fixed Bailey row. -/
theorem H_add_row_factor
    (a b q : ℂ) (k s : ℕ) :
    H a b q (k + s) * q ^ (k * s) =
      H a b q k *
        Chapter01.Entry_1_3_2.scaledFinitePoch
          (b * q ^ k) (a * q ^ (2 * k + 1)) q s := by
  rw [H_add_shifted, scaledFinitePoch_row_scale]
  ring

/-- Triangular addition in the exact form needed by the row split:
`T_(k+s) = T_k + k*s + T_s`. -/
theorem triangular_add_row (k s : ℕ) :
    RNotesQseries.triangular (k + s) =
      RNotesQseries.triangular k + k * s +
        RNotesQseries.triangular s := by
  induction s with
  | zero =>
      simp
  | succ s ih =>
      rw [Nat.add_succ,
        RNotesQseries.triangular_succ,
        RNotesQseries.triangular_succ,
        ih, Nat.mul_succ]
      simp only [Nat.succ_eq_add_one]
      ring

/-- Split the homogeneous numerator along a Bailey row. The row parameters
are exactly those of Entry 1.3.2 after the denominator has been shifted by
`2*k`. -/
theorem H_add_row
    (a b q : ℂ) (k s : ℕ) :
    H a b q (k + s) *
        q ^ RNotesQseries.triangular (k + s) =
      H a b q k * q ^ RNotesQseries.triangular k *
        Chapter01.Entry_1_3_2.scaledFinitePoch
          (b * q ^ k) (a * q ^ (2 * k + 1)) q s *
        q ^ RNotesQseries.triangular s := by
  have htriPow :
      q ^ RNotesQseries.triangular (k + s) =
        q ^ RNotesQseries.triangular k * q ^ (k * s) *
          q ^ RNotesQseries.triangular s := by
    rw [triangular_add_row k s, pow_add, pow_add]
  rw [htriPow]
  have hfactor := H_add_row_factor a b q k s
  calc
    H a b q (k + s) *
          (q ^ RNotesQseries.triangular k * q ^ (k * s) *
            q ^ RNotesQseries.triangular s) =
        (H a b q (k + s) * q ^ (k * s)) *
          q ^ RNotesQseries.triangular k *
            q ^ RNotesQseries.triangular s := by
      ring
    _ =
        (H a b q k *
          Chapter01.Entry_1_3_2.scaledFinitePoch
            (b * q ^ k) (a * q ^ (2 * k + 1)) q s) *
          q ^ RNotesQseries.triangular k *
            q ^ RNotesQseries.triangular s := by
      rw [hfactor]
    _ =
        H a b q k * q ^ RNotesQseries.triangular k *
          Chapter01.Entry_1_3_2.scaledFinitePoch
            (b * q ^ k) (a * q ^ (2 * k + 1)) q s *
          q ^ RNotesQseries.triangular s := by
      ring

/-- Iterate the existing one-step `finiteQPoch_shift_ne_zero` API. -/
theorem finiteQPoch_pow_shift_ne_zero
    (x q : ℂ)
    (hfinite : ∀ n : ℕ, Upstream.finiteQPoch x q n ≠ 0)
    (r : ℕ) :
    ∀ n : ℕ, Upstream.finiteQPoch (x * q ^ r) q n ≠ 0 := by
  induction r with
  | zero =>
      simpa using hfinite
  | succ r ih =>
      have hshift :=
        RNotes.finiteQPoch_shift_ne_zero (x * q ^ r) q ih
      simpa [pow_succ, mul_assoc] using hshift

/-- Every shifted Entry-1.3.2 row denominator is admissible from the single
all-step hypothesis on `(a*q^2;q)_n`. -/
theorem rowDenominatorAdmissible
    (a q : ℂ)
    (haAll :
      ∀ n : ℕ,
        Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0)
    (k : ℕ) :
    Chapter01.Entry_1_3_2.DenominatorAdmissible
      (a * q ^ (2 * k + 1)) q := by
  unfold Chapter01.Entry_1_3_2.DenominatorAdmissible
  have hshift :=
    finiteQPoch_pow_shift_ne_zero
      (a * q ^ 2) q haAll (2 * k)
  have hparam :
      (a * q ^ (2 * k + 1)) * q =
        (a * q ^ 2) * q ^ (2 * k) := by
    rw [pow_succ]
    ring
  intro n
  rw [hparam]
  exact hshift n

/-- Evaluate one homogeneous Bailey row by the already-proved removable
Entry-1.3.2 identity. There is deliberately no nonzero hypothesis on `b`. -/
theorem entry431_row_crossMultiplied
    (a b q : ℂ) (hq : chapterDomain q)
    (haAll :
      ∀ n : ℕ,
        Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0)
    (k : ℕ) :
    Chapter01.Entry_1_3_2.crossMultipliedStatement
      (b * q ^ k) (a * q ^ (2 * k + 1)) q := by
  apply Chapter01.Entry_1_3_2.removableExtension
  · simpa [
      RNotes.PartII.Chapter04.Entry_4_3_1.chapterDomain,
      Chapter01.Entry_1_3_2.chapterDomain] using hq
  · exact rowDenominatorAdmissible a q haAll k

/-! ## Absolute summability of the limiting-Bailey kernel -/

/-- The standard limiting-Bailey double kernel after writing the outer
finite-Bailey index as `N = k+s`. -/
noncomputable def entry431DoubleTerm
    (a b q : ℂ) (alpha : ℕ → ℂ) (k s : ℕ) : ℂ :=
  alpha k *
      H a b q (k + s) *
      q ^ RNotesQseries.triangular (k + s) /
    (Upstream.finiteQPoch q q s *
      Upstream.finiteQPoch (a * q ^ 2) q (2 * k + s))

/-- Any fixed exponential factor is summable against the triangular weight
on the chapter disk. -/
theorem entry431_summable_pow_mul_triangular
    (K : ℝ) (q : ℂ) (hK : 0 ≤ K) (hq : chapterDomain q) :
    Summable
      (fun n : ℕ =>
        K ^ n * ‖q ^ RNotesQseries.triangular n‖) := by
  let z : ℂ := (K : ℂ) * q
  have ht := (summable_thetaNatTerm z q hq).norm
  apply ht.congr
  intro n
  dsimp [z]
  simp only [thetaNatTerm, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hK, mul_pow,
    RNotesQseries.triangular,
    RNotes.forward_triangular_eq_choose_add, pow_add]
  ring

/-- The Bailey coefficient with its outer triangular weight has a summable
square-decay majorant. Odd coefficients vanish, so the estimate is stated in
the original Bailey index. -/
theorem exists_entry431Alpha_weight_majorant
    (a b q : ℂ) (hq : chapterDomain q) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ k : ℕ,
        ‖entry431Alpha a q k‖ *
            (‖b‖ + ‖a * q‖) ^ k *
            ‖q ^ RNotesQseries.triangular k‖ ≤
          C * (K ^ k * ‖q ^ (k ^ 2)‖) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  obtain ⟨Cv, hCv0, hCv⟩ :=
    Entry_4_2_16.exists_vwpContinuation_norm_bound
      (a * q) (q ^ 2) hq2
  have hEuler2 : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  obtain ⟨C2, hC2⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2 hEuler2
  have hC20 : 0 ≤ C2 :=
    (norm_nonneg (Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans
      (hC2 0)
  let B : ℝ := ‖b‖ + ‖a * q‖
  let A : ℝ := 1 + ‖a‖
  let K : ℝ := B * A
  let C : ℝ := Cv * C2
  have hB0 : 0 ≤ B := by
    dsimp [B]
    positivity
  have hA0 : 0 ≤ A := by
    dsimp [A]
    positivity
  have hK0 : 0 ≤ K := mul_nonneg hB0 hA0
  have hC0 : 0 ≤ C := mul_nonneg hCv0 hC20
  have haA2 : ‖a‖ ≤ A ^ 2 := by
    dsimp [A]
    nlinarith [norm_nonneg a]
  refine ⟨C, K, hC0, hK0, ?_⟩
  intro k
  rcases Nat.even_or_odd' k with ⟨n, hk | hk⟩
  · rw [hk]
    have hAlpha :
        ‖entry431Alpha a q (2 * n)‖ ≤
          C * (‖a‖ ^ n * ‖q‖ ^ (3 * n ^ 2)) := by
      rw [entry431Alpha_even]
      unfold entry431EvenAlphaNumerator
      rw [div_eq_mul_inv]
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul]
      have hvscaled :
          ‖RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
                (a * q) (q ^ 2) n‖ *
              ‖a‖ ^ n * ‖q‖ ^ (3 * n ^ 2) ≤
            Cv * ‖a‖ ^ n * ‖q‖ ^ (3 * n ^ 2) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hCv n)
            (pow_nonneg (norm_nonneg a) n))
          (pow_nonneg (norm_nonneg q) (3 * n ^ 2))
      calc
        ‖RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (a * q) (q ^ 2) n‖ *
              ‖a‖ ^ n * ‖q‖ ^ (3 * n ^ 2) *
              ‖(Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤
            Cv * ‖a‖ ^ n * ‖q‖ ^ (3 * n ^ 2) *
              ‖(Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ :=
          mul_le_mul_of_nonneg_right hvscaled (norm_nonneg _)
        _ ≤ Cv * ‖a‖ ^ n * ‖q‖ ^ (3 * n ^ 2) * C2 :=
          mul_le_mul_of_nonneg_left (hC2 n) (by positivity)
        _ = C * (‖a‖ ^ n * ‖q‖ ^ (3 * n ^ 2)) := by
          dsimp [C]
          ring
    have hapow : ‖a‖ ^ n ≤ (A ^ 2) ^ n :=
      pow_le_pow_left₀ (norm_nonneg a) haA2 n
    have hExp :
        B ^ (2 * n) * ‖a‖ ^ n ≤ K ^ (2 * n) := by
      calc
        B ^ (2 * n) * ‖a‖ ^ n ≤
            B ^ (2 * n) * (A ^ 2) ^ n :=
          mul_le_mul_of_nonneg_left hapow (pow_nonneg hB0 (2 * n))
        _ = B ^ (2 * n) * A ^ (2 * n) := by
          rw [← pow_mul]
        _ = K ^ (2 * n) := by
          dsimp [K]
          rw [mul_pow]
    have htriLower :
        n ^ 2 ≤ RNotesQseries.triangular (2 * n) := by
      rw [show 2 * n = n + n by omega, triangular_add_row n n]
      simp only [pow_two]
      omega
    have hqtri :
        ‖q‖ ^ RNotesQseries.triangular (2 * n) ≤
          ‖q‖ ^ (n ^ 2) :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le htriLower
    have hqweight :
        ‖q‖ ^ (3 * n ^ 2) *
            ‖q ^ RNotesQseries.triangular (2 * n)‖ ≤
          ‖q ^ ((2 * n) ^ 2)‖ := by
      simp only [norm_pow]
      calc
        ‖q‖ ^ (3 * n ^ 2) *
              ‖q‖ ^ RNotesQseries.triangular (2 * n) ≤
            ‖q‖ ^ (3 * n ^ 2) * ‖q‖ ^ (n ^ 2) :=
          mul_le_mul_of_nonneg_left hqtri
            (pow_nonneg (norm_nonneg q) (3 * n ^ 2))
        _ = ‖q‖ ^ ((2 * n) ^ 2) := by
          rw [← pow_add]
          congr 1
          ring
    calc
      ‖entry431Alpha a q (2 * n)‖ * B ^ (2 * n) *
            ‖q ^ RNotesQseries.triangular (2 * n)‖ ≤
          (C * (‖a‖ ^ n * ‖q‖ ^ (3 * n ^ 2))) * B ^ (2 * n) *
            ‖q ^ RNotesQseries.triangular (2 * n)‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hAlpha
            (pow_nonneg hB0 (2 * n)))
          (norm_nonneg _)
      _ = C * (B ^ (2 * n) * ‖a‖ ^ n) *
            (‖q‖ ^ (3 * n ^ 2) *
              ‖q ^ RNotesQseries.triangular (2 * n)‖) := by
        ring
      _ ≤ C * K ^ (2 * n) * ‖q ^ ((2 * n) ^ 2)‖ := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hExp hC0)
          hqweight (by positivity) (by positivity)
      _ = C * (K ^ (2 * n) * ‖q ^ ((2 * n) ^ 2)‖) := by
        ring
  · rw [hk, entry431Alpha_odd]
    simp only [norm_zero, zero_mul]
    exact mul_nonneg hC0
      (mul_nonneg (pow_nonneg hK0 (2 * n + 1)) (norm_nonneg _))

/-- The outer coefficient weight is absolutely summable. -/
theorem entry431Alpha_rowWeight_summable
    (a b q : ℂ) (hq : chapterDomain q) :
    Summable
      (fun k : ℕ =>
        ‖entry431Alpha a q k‖ *
          (‖b‖ + ‖a * q‖) ^ k *
          ‖q ^ RNotesQseries.triangular k‖) := by
  obtain ⟨C, K, hC0, hK0, hbound⟩ :=
    exists_entry431Alpha_weight_majorant a b q hq
  have hmajor :
      Summable (fun k : ℕ => C * (K ^ k * ‖q ^ (k ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left C
  exact Summable.of_nonneg_of_le
    (fun k => by positivity) hbound hmajor

/-- The limiting-Bailey double kernel is absolutely summable on the
temporary all-step `a` proof locus. No nonzero hypothesis on `b` is used. -/
theorem entry431DoubleTerm_summable
    (a b q : ℂ) (hq : chapterDomain q)
    (haAll :
      ∀ n : ℕ,
        Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0) :
    Summable
      (Function.uncurry
        (entry431DoubleTerm a b q (entry431Alpha a q))) := by
  let B : ℝ := ‖b‖ + ‖a * q‖
  have hB0 : 0 ≤ B := by
    dsimp [B]
    positivity
  have houter :
      Summable
        (fun k : ℕ =>
          ‖entry431Alpha a q k‖ * B ^ k *
            ‖q ^ RNotesQseries.triangular k‖) := by
    simpa [B] using entry431Alpha_rowWeight_summable a b q hq
  have hinner :
      Summable
        (fun s : ℕ =>
          B ^ s * ‖q ^ RNotesQseries.triangular s‖) :=
    entry431_summable_pow_mul_triangular B q hB0 hq
  have hEuler : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hEuler
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hCq 0)
  have haInf : qPochhammerInfinity (a * q ^ 2) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (a * q ^ 2) q hq haAll
  obtain ⟨Ca, hCa⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (a * q ^ 2) q hq haInf
  have hCa0 : 0 ≤ Ca :=
    (norm_nonneg (Upstream.finiteQPoch (a * q ^ 2) q 0)⁻¹).trans
      (hCa 0)
  let D : ℝ := Cq * Ca
  have hD0 : 0 ≤ D := mul_nonneg hCq0 hCa0
  have hmajor :
      Summable
        (fun p : ℕ × ℕ =>
          D *
            ((‖entry431Alpha a q p.1‖ * B ^ p.1 *
                ‖q ^ RNotesQseries.triangular p.1‖) *
              (B ^ p.2 *
                ‖q ^ RNotesQseries.triangular p.2‖))) :=
    (houter.mul_of_nonneg hinner
      (fun _ => by positivity) (fun _ => by positivity)).mul_left D
  apply hmajor.of_norm_bounded
  rintro ⟨k, s⟩
  have hH0 := norm_H_le a b q hq (k + s)
  have hH :
      ‖H a b q (k + s)‖ ≤ B ^ k * B ^ s := by
    calc
      ‖H a b q (k + s)‖ ≤ B ^ (k + s) := by
        simpa [B] using hH0
      _ = B ^ k * B ^ s := by rw [pow_add]
  have hqpow :
      ‖q ^ RNotesQseries.triangular (k + s)‖ ≤
        ‖q ^ RNotesQseries.triangular k‖ *
          ‖q ^ RNotesQseries.triangular s‖ := by
    simp only [norm_pow, ← pow_add]
    apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
    rw [triangular_add_row k s]
    omega
  rw [Function.uncurry_apply_pair, entry431DoubleTerm,
    div_eq_mul_inv, mul_inv]
  simp only [norm_mul]
  calc
    ‖entry431Alpha a q k‖ * ‖H a b q (k + s)‖ *
          ‖q ^ RNotesQseries.triangular (k + s)‖ *
        (‖(Upstream.finiteQPoch q q s)⁻¹‖ *
          ‖(Upstream.finiteQPoch (a * q ^ 2) q (2 * k + s))⁻¹‖) ≤
      ‖entry431Alpha a q k‖ * (B ^ k * B ^ s) *
          (‖q ^ RNotesQseries.triangular k‖ *
            ‖q ^ RNotesQseries.triangular s‖) *
        (Cq * Ca) := by
      gcongr
      · exact hCq s
      · exact hCa (2 * k + s)
    _ = D *
        ((‖entry431Alpha a q k‖ * B ^ k *
            ‖q ^ RNotesQseries.triangular k‖) *
          (B ^ s * ‖q ^ RNotesQseries.triangular s‖)) := by
      dsimp [D]
      ring

/-- The limiting-Bailey double kernel is absolutely summable whenever the
outer alpha row-weight is summable. This is the source-neutral analytic
estimate used by later specializations. -/
theorem entry431DoubleTerm_summable_of_rowWeight
    (a b q : ℂ) (alpha : ℕ → ℂ)
    (hq : chapterDomain q)
    (haAll :
      ∀ n : ℕ,
        Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0)
    (houter :
      Summable
        (fun k : ℕ =>
          ‖alpha k‖ *
            (‖b‖ + ‖a * q‖) ^ k *
            ‖q ^ RNotesQseries.triangular k‖)) :
    Summable
      (Function.uncurry
        (entry431DoubleTerm a b q alpha)) := by
  let B : ℝ := ‖b‖ + ‖a * q‖
  have hB0 : 0 ≤ B := by
    dsimp [B]
    positivity
  have houterB :
      Summable
        (fun k : ℕ =>
          ‖alpha k‖ * B ^ k *
            ‖q ^ RNotesQseries.triangular k‖) := by
    simpa [B] using houter
  have hinner :
      Summable
        (fun s : ℕ =>
          B ^ s * ‖q ^ RNotesQseries.triangular s‖) :=
    entry431_summable_pow_mul_triangular B q hB0 hq
  have hEuler : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hEuler
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans
      (hCq 0)
  have haInf : qPochhammerInfinity (a * q ^ 2) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (a * q ^ 2) q hq haAll
  obtain ⟨Ca, hCa⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (a * q ^ 2) q hq haInf
  have hCa0 : 0 ≤ Ca :=
    (norm_nonneg (Upstream.finiteQPoch (a * q ^ 2) q 0)⁻¹).trans
      (hCa 0)
  let D : ℝ := Cq * Ca
  have hD0 : 0 ≤ D := mul_nonneg hCq0 hCa0
  have hmajor :
      Summable
        (fun p : ℕ × ℕ =>
          D *
            ((‖alpha p.1‖ * B ^ p.1 *
                ‖q ^ RNotesQseries.triangular p.1‖) *
              (B ^ p.2 *
                ‖q ^ RNotesQseries.triangular p.2‖))) :=
    (houterB.mul_of_nonneg hinner
      (fun _ => by positivity) (fun _ => by positivity)).mul_left D
  apply hmajor.of_norm_bounded
  rintro ⟨k, s⟩
  have hH0 := norm_H_le a b q hq (k + s)
  have hH :
      ‖H a b q (k + s)‖ ≤ B ^ k * B ^ s := by
    calc
      ‖H a b q (k + s)‖ ≤ B ^ (k + s) := by
        simpa [B] using hH0
      _ = B ^ k * B ^ s := by rw [pow_add]
  have hqpow :
      ‖q ^ RNotesQseries.triangular (k + s)‖ ≤
        ‖q ^ RNotesQseries.triangular k‖ *
          ‖q ^ RNotesQseries.triangular s‖ := by
    simp only [norm_pow, ← pow_add]
    apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
    rw [triangular_add_row k s]
    omega
  rw [Function.uncurry_apply_pair, entry431DoubleTerm,
    div_eq_mul_inv, mul_inv]
  simp only [norm_mul]
  calc
    ‖alpha k‖ * ‖H a b q (k + s)‖ *
          ‖q ^ RNotesQseries.triangular (k + s)‖ *
        (‖(Upstream.finiteQPoch q q s)⁻¹‖ *
          ‖(Upstream.finiteQPoch (a * q ^ 2) q (2 * k + s))⁻¹‖) ≤
      ‖alpha k‖ * (B ^ k * B ^ s) *
          (‖q ^ RNotesQseries.triangular k‖ *
            ‖q ^ RNotesQseries.triangular s‖) *
        (Cq * Ca) := by
      gcongr
      · exact hCq s
      · exact hCa (2 * k + s)
    _ = D *
        ((‖alpha k‖ * B ^ k *
            ‖q ^ RNotesQseries.triangular k‖) *
          (B ^ s * ‖q ^ RNotesQseries.triangular s‖)) := by
      dsimp [D]
      ring

/-! ## Fubini and antidiagonal regrouping -/

/-- Pair-form version of `entry431DoubleTerm_summable`, in the shape consumed
by the product-series APIs. -/
theorem entry431DoubleTerm_summable_pair
    (a b q : ℂ) (hq : chapterDomain q)
    (haAll :
      ∀ n : ℕ,
        Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0) :
    Summable
      (fun p : ℕ × ℕ =>
        entry431DoubleTerm a b q (entry431Alpha a q) p.1 p.2) := by
  first | exact entry431DoubleTerm_summable a b q hq haAll
        | (have hsimpa_aux := entry431DoubleTerm_summable a b q hq haAll; simp [Function.uncurry_apply_pair] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := entry431DoubleTerm_summable a b q hq haAll; simp [Function.uncurry_apply_pair] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta Function.uncurry_apply_pair; simpa [Function.uncurry_apply_pair] using entry431DoubleTerm_summable a b q hq haAll)
        | simpa [Function.uncurry_apply_pair] using entry431DoubleTerm_summable a b q hq haAll

/-- Every fixed Bailey row is summable. -/
theorem entry431DoubleTerm_row_summable
    (a b q : ℂ) (hq : chapterDomain q)
    (haAll :
      ∀ n : ℕ,
        Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0)
    (k : ℕ) :
    Summable
      (fun s : ℕ =>
        entry431DoubleTerm a b q (entry431Alpha a q) k s) := by
  exact (entry431DoubleTerm_summable_pair a b q hq haAll).prod_factor k

/-- The sequence of row sums is itself summable. -/
theorem entry431DoubleTerm_rowTsum_summable
    (a b q : ℂ) (hq : chapterDomain q)
    (haAll :
      ∀ n : ℕ,
        Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0) :
    Summable
      (fun k : ℕ =>
        ∑' s : ℕ,
          entry431DoubleTerm a b q (entry431Alpha a q) k s) := by
  have hdouble := entry431DoubleTerm_summable_pair a b q hq haAll
  have hiter : HasSum
      (fun k : ℕ =>
        ∑' s : ℕ,
          entry431DoubleTerm a b q (entry431Alpha a q) k s)
      (∑' p : ℕ × ℕ,
        entry431DoubleTerm a b q (entry431Alpha a q) p.1 p.2) := by
    exact hdouble.hasSum.prod_fiberwise fun k =>
      (hdouble.prod_factor k).hasSum
  exact hiter.summable

/-- Fubini in the fixed-row order. -/
theorem entry431DoubleTerm_tsum_prod
    (a b q : ℂ) (hq : chapterDomain q)
    (haAll :
      ∀ n : ℕ,
        Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0) :
    (∑' p : ℕ × ℕ,
        entry431DoubleTerm a b q (entry431Alpha a q) p.1 p.2) =
      ∑' k : ℕ, ∑' s : ℕ,
        entry431DoubleTerm a b q (entry431Alpha a q) k s := by
  exact (entry431DoubleTerm_summable_pair a b q hq haAll).tsum_prod

/-- Absolutely convergent regrouping by the antidiagonals `k+s=N`. -/
theorem entry431DoubleTerm_tsum_antidiagonal
    (a b q : ℂ) (hq : chapterDomain q)
    (haAll :
      ∀ n : ℕ,
        Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0) :
    (∑' p : ℕ × ℕ,
        entry431DoubleTerm a b q (entry431Alpha a q) p.1 p.2) =
      ∑' N : ℕ,
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
          entry431DoubleTerm a b q (entry431Alpha a q) p.1 p.2 := by
  exact
    Chapter01.Entry_1_7_3.tsum_prod_eq_tsum_antidiagonal
      _ (entry431DoubleTerm_summable_pair a b q hq haAll)

/-- Direct equality between the two absolutely convergent summation orders. -/
theorem entry431DoubleTerm_iterated_eq_antidiagonal
    (a b q : ℂ) (hq : chapterDomain q)
    (haAll :
      ∀ n : ℕ,
        Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0) :
    (∑' k : ℕ, ∑' s : ℕ,
        entry431DoubleTerm a b q (entry431Alpha a q) k s) =
      ∑' N : ℕ,
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
          entry431DoubleTerm a b q (entry431Alpha a q) p.1 p.2 := by
  calc
    (∑' k : ℕ, ∑' s : ℕ,
        entry431DoubleTerm a b q (entry431Alpha a q) k s) =
        ∑' p : ℕ × ℕ,
          entry431DoubleTerm a b q (entry431Alpha a q) p.1 p.2 :=
      (entry431DoubleTerm_tsum_prod a b q hq haAll).symm
    _ = ∑' N : ℕ,
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
          entry431DoubleTerm a b q (entry431Alpha a q) p.1 p.2 :=
      entry431DoubleTerm_tsum_antidiagonal a b q hq haAll

/-- A single antidiagonal is the finite Bailey kernel at outer index `N`,
multiplied by its homogeneous outer weight. -/
theorem entry431DoubleTerm_antidiagonal_eq_baileyKernel
    (a b q : ℂ) (alpha : ℕ → ℂ) (N : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
        entry431DoubleTerm a b q alpha p.1 p.2) =
      H a b q N * q ^ RNotesQseries.triangular N *
        (∑ k ∈ Finset.range (N + 1),
          alpha k /
            (Upstream.finiteQPoch q q (N - k) *
              Upstream.finiteQPoch (a * q ^ 2) q (N + k))) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k ≤ N := by
    have hk' := Finset.mem_range.mp hk
    omega
  unfold entry431DoubleTerm
  rw [show k + (N - k) = N by omega,
    show 2 * k + (N - k) = N + k by omega]
  ring

/-- Source-neutral homogeneous limiting Bailey identity.

The finite Bailey relation supplies the antidiagonal sum.  Absolute
summability supplies Fubini/regrouping.  Each fixed row is then evaluated by
the already-proved removable Entry-1.3.2 identity. -/
theorem homogeneousLimitingBailey
    (a b q : ℂ) (alpha beta : ℕ → ℂ)
    (hq : chapterDomain q)
    (haAll :
      ∀ n : ℕ,
        Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0)
    (hbailey :
      ∀ N : ℕ,
        (∑ k ∈ Finset.range (N + 1),
            alpha k /
              (Upstream.finiteQPoch q q (N - k) *
                Upstream.finiteQPoch (a * q ^ 2) q (N + k))) =
          beta N)
    (hdouble :
      Summable
        (Function.uncurry
          (entry431DoubleTerm a b q alpha))) :
    qPochhammerInfinity (a * q ^ 2) q *
        (∑' N : ℕ,
          H a b q N *
            q ^ RNotesQseries.triangular N * beta N) =
      ∑' k : ℕ,
        alpha k * H a b q k *
          q ^ RNotesQseries.triangular k *
          qPochhammerInfinity (-b * q ^ (k + 1)) q := by
  have hp :
      Summable
        (fun p : ℕ × ℕ =>
          entry431DoubleTerm a b q alpha p.1 p.2) := by
    first | exact hdouble | (have hsimpa_aux := hdouble; simp [Function.uncurry_apply_pair] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hdouble; simp [Function.uncurry_apply_pair] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta Function.uncurry_apply_pair; simpa [Function.uncurry_apply_pair] using hdouble) | simpa [Function.uncurry_apply_pair] using hdouble

  have hbeta :
      (∑' N : ℕ,
          H a b q N *
            q ^ RNotesQseries.triangular N * beta N) =
        ∑' k : ℕ, ∑' s : ℕ,
          entry431DoubleTerm a b q alpha k s := by
    calc
      (∑' N : ℕ,
          H a b q N *
            q ^ RNotesQseries.triangular N * beta N) =
          ∑' N : ℕ,
            ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
              entry431DoubleTerm a b q alpha p.1 p.2 := by
        apply tsum_congr
        intro N
        symm
        rw [entry431DoubleTerm_antidiagonal_eq_baileyKernel
          a b q alpha N, hbailey N]
      _ = ∑' p : ℕ × ℕ,
          entry431DoubleTerm a b q alpha p.1 p.2 := by
        exact
          (Chapter01.Entry_1_7_3.tsum_prod_eq_tsum_antidiagonal
            _ hp).symm
      _ = ∑' k : ℕ, ∑' s : ℕ,
          entry431DoubleTerm a b q alpha k s :=
        hp.tsum_prod

  have hrowSeries (k : ℕ) :
      (∑' s : ℕ,
          entry431DoubleTerm a b q alpha k s) =
        (alpha k * H a b q k *
            q ^ RNotesQseries.triangular k /
          Upstream.finiteQPoch (a * q ^ 2) q (2 * k)) *
          Chapter01.Entry_1_3_2.series
            (b * q ^ k) (a * q ^ (2 * k + 1)) q := by
    calc
      (∑' s : ℕ,
          entry431DoubleTerm a b q alpha k s) =
          ∑' s : ℕ,
            (alpha k * H a b q k *
                q ^ RNotesQseries.triangular k /
              Upstream.finiteQPoch (a * q ^ 2) q (2 * k)) *
              Chapter01.Entry_1_3_2.extendedTerm
                (b * q ^ k) (a * q ^ (2 * k + 1)) q s := by
        apply tsum_congr
        intro s
        have hden :=
          finiteQPoch_add (a * q ^ 2) q (2 * k) s
        have hparam :
            (a * q ^ 2) * q ^ (2 * k) =
              (a * q ^ (2 * k + 1)) * q := by
          rw [show 2 * k + 1 = 1 + 2 * k by omega, pow_add]
          simp only [pow_one]
          ring
        have hnum :
            alpha k * H a b q (k + s) *
                q ^ RNotesQseries.triangular (k + s) =
              alpha k *
                (H a b q k *
                  q ^ RNotesQseries.triangular k *
                  Chapter01.Entry_1_3_2.scaledFinitePoch
                    (b * q ^ k) (a * q ^ (2 * k + 1)) q s *
                  q ^ RNotesQseries.triangular s) := by
          rw [show
            alpha k * H a b q (k + s) *
                q ^ RNotesQseries.triangular (k + s) =
              alpha k *
                (H a b q (k + s) *
                  q ^ RNotesQseries.triangular (k + s)) by ring,
            H_add_row a b q k s]
        rw [entry431DoubleTerm,
          Chapter01.Entry_1_3_2.extendedTerm,
          hnum, hden, hparam]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      _ =
          (alpha k * H a b q k *
              q ^ RNotesQseries.triangular k /
            Upstream.finiteQPoch (a * q ^ 2) q (2 * k)) *
            (∑' s : ℕ,
              Chapter01.Entry_1_3_2.extendedTerm
                (b * q ^ k) (a * q ^ (2 * k + 1)) q s) := by
        rw [tsum_mul_left]
      _ =
          (alpha k * H a b q k *
              q ^ RNotesQseries.triangular k /
              Upstream.finiteQPoch (a * q ^ 2) q (2 * k)) *
            Chapter01.Entry_1_3_2.series
              (b * q ^ k) (a * q ^ (2 * k + 1)) q := by
        rfl

  have hrowCross (k : ℕ) :
      qPochhammerInfinity (a * q ^ 2) q *
          (∑' s : ℕ,
            entry431DoubleTerm a b q alpha k s) =
        alpha k * H a b q k *
          q ^ RNotesQseries.triangular k *
          qPochhammerInfinity (-b * q ^ (k + 1)) q := by
    have hcross :=
      entry431_row_crossMultiplied a b q hq haAll k
    rw [Chapter01.Entry_1_3_2.crossMultipliedStatement] at hcross
    have hneg :
        -(b * q ^ k) * q = -b * q ^ (k + 1) := by
      rw [pow_succ]
      ring
    have hpos :
        (a * q ^ (2 * k + 1)) * q =
          a * q ^ (2 * k + 2) := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega,
        pow_succ]
      ring
    rw [hneg, hpos] at hcross

    have hsplit :=
      qPochhammerInfinity_eq_finite_mul_shift
        (a * q ^ 2) q hq (2 * k)
    have hshift :
        (a * q ^ 2) * q ^ (2 * k) =
          a * q ^ (2 * k + 2) := by
      rw [show 2 * k + 2 = 2 + 2 * k by omega, pow_add]
      ring
    rw [hshift] at hsplit

    have hcancel :
        Upstream.finiteQPoch (a * q ^ 2) q (2 * k) *
            (Upstream.finiteQPoch (a * q ^ 2) q (2 * k))⁻¹ =
          1 :=
      mul_inv_cancel₀ (haAll (2 * k))

    calc
      qPochhammerInfinity (a * q ^ 2) q *
            (∑' s : ℕ,
              entry431DoubleTerm a b q alpha k s) =
          (Upstream.finiteQPoch (a * q ^ 2) q (2 * k) *
              qPochhammerInfinity (a * q ^ (2 * k + 2)) q) *
            ((alpha k * H a b q k *
                  q ^ RNotesQseries.triangular k /
                Upstream.finiteQPoch (a * q ^ 2) q (2 * k)) *
              Chapter01.Entry_1_3_2.series
                (b * q ^ k) (a * q ^ (2 * k + 1)) q) := by
        rw [hsplit, hrowSeries k]
      _ =
          (alpha k * H a b q k *
              q ^ RNotesQseries.triangular k) *
            (qPochhammerInfinity (a * q ^ (2 * k + 2)) q *
              Chapter01.Entry_1_3_2.series
                (b * q ^ k) (a * q ^ (2 * k + 1)) q) := by
        rw [div_eq_mul_inv]
        calc
          (Upstream.finiteQPoch (a * q ^ 2) q (2 * k) *
                qPochhammerInfinity (a * q ^ (2 * k + 2)) q) *
              ((alpha k * H a b q k *
                    q ^ RNotesQseries.triangular k *
                    (Upstream.finiteQPoch
                      (a * q ^ 2) q (2 * k))⁻¹) *
                Chapter01.Entry_1_3_2.series
                  (b * q ^ k) (a * q ^ (2 * k + 1)) q) =
            (alpha k * H a b q k *
                q ^ RNotesQseries.triangular k) *
              ((Upstream.finiteQPoch (a * q ^ 2) q (2 * k) *
                  (Upstream.finiteQPoch
                    (a * q ^ 2) q (2 * k))⁻¹) *
                (qPochhammerInfinity (a * q ^ (2 * k + 2)) q *
                  Chapter01.Entry_1_3_2.series
                    (b * q ^ k) (a * q ^ (2 * k + 1)) q)) := by
            ring
          _ =
              (alpha k * H a b q k *
                  q ^ RNotesQseries.triangular k) *
                (qPochhammerInfinity (a * q ^ (2 * k + 2)) q *
                  Chapter01.Entry_1_3_2.series
                    (b * q ^ k) (a * q ^ (2 * k + 1)) q) := by
            rw [hcancel]
            ring
      _ =
          (alpha k * H a b q k *
              q ^ RNotesQseries.triangular k) *
            qPochhammerInfinity (-b * q ^ (k + 1)) q := by
        rw [← hcross]
      _ =
          alpha k * H a b q k *
            q ^ RNotesQseries.triangular k *
            qPochhammerInfinity (-b * q ^ (k + 1)) q := by
        ring

  calc
    qPochhammerInfinity (a * q ^ 2) q *
          (∑' N : ℕ,
            H a b q N *
              q ^ RNotesQseries.triangular N * beta N) =
        qPochhammerInfinity (a * q ^ 2) q *
          (∑' k : ℕ, ∑' s : ℕ,
            entry431DoubleTerm a b q alpha k s) := by
      rw [hbeta]
    _ = ∑' k : ℕ,
        qPochhammerInfinity (a * q ^ 2) q *
          (∑' s : ℕ,
            entry431DoubleTerm a b q alpha k s) := by
      rw [tsum_mul_left]
    _ = ∑' k : ℕ,
        alpha k * H a b q k *
          q ^ RNotesQseries.triangular k *
          qPochhammerInfinity (-b * q ^ (k + 1)) q := by
      apply tsum_congr
      exact hrowCross

/-! Global antidiagonal reindexing into the exact finite Bailey kernel. -/
theorem entry431DoubleTerm_tsum_eq_baileyKernel
    (a b q : ℂ) (hq : chapterDomain q)
    (haAll :
      ∀ n : ℕ,
        Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0) :
    (∑' p : ℕ × ℕ,
        entry431DoubleTerm a b q (entry431Alpha a q) p.1 p.2) =
      ∑' N : ℕ,
        H a b q N * q ^ RNotesQseries.triangular N *
          (∑ k ∈ Finset.range (N + 1),
            entry431Alpha a q k /
              (Upstream.finiteQPoch q q (N - k) *
                Upstream.finiteQPoch (a * q ^ 2) q (N + k))) := by
  calc
    (∑' p : ℕ × ℕ,
        entry431DoubleTerm a b q (entry431Alpha a q) p.1 p.2) =
        ∑' N : ℕ,
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N,
            entry431DoubleTerm a b q (entry431Alpha a q) p.1 p.2 :=
      entry431DoubleTerm_tsum_antidiagonal a b q hq haAll
    _ = ∑' N : ℕ,
        H a b q N * q ^ RNotesQseries.triangular N *
          (∑ k ∈ Finset.range (N + 1),
            entry431Alpha a q k /
              (Upstream.finiteQPoch q q (N - k) *
                Upstream.finiteQPoch (a * q ^ 2) q (N + k))) := by
      apply tsum_congr
      intro N
      exact entry431DoubleTerm_antidiagonal_eq_baileyKernel
        a b q (entry431Alpha a q) N

/-- Row-Fubini form of the same finite Bailey-kernel expansion. -/
theorem entry431DoubleTerm_iterated_tsum_eq_baileyKernel
    (a b q : ℂ) (hq : chapterDomain q)
    (haAll :
      ∀ n : ℕ,
        Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0) :
    (∑' k : ℕ, ∑' s : ℕ,
        entry431DoubleTerm a b q (entry431Alpha a q) k s) =
      ∑' N : ℕ,
        H a b q N * q ^ RNotesQseries.triangular N *
          (∑ k ∈ Finset.range (N + 1),
            entry431Alpha a q k /
              (Upstream.finiteQPoch q q (N - k) *
                Upstream.finiteQPoch (a * q ^ 2) q (N + k))) := by
  calc
    (∑' k : ℕ, ∑' s : ℕ,
        entry431DoubleTerm a b q (entry431Alpha a q) k s) =
        ∑' p : ℕ × ℕ,
          entry431DoubleTerm a b q (entry431Alpha a q) p.1 p.2 :=
      (entry431DoubleTerm_tsum_prod a b q hq haAll).symm
    _ = ∑' N : ℕ,
        H a b q N * q ^ RNotesQseries.triangular N *
          (∑ k ∈ Finset.range (N + 1),
            entry431Alpha a q k /
              (Upstream.finiteQPoch q q (N - k) *
                Upstream.finiteQPoch (a * q ^ 2) q (N + k))) :=
      entry431DoubleTerm_tsum_eq_baileyKernel a b q hq haAll

/-! ## Algebraic evaluation of the double-series rows -/

/-- The beta sequence in the specialized Bailey pair. -/
noncomputable def entry431Beta (a q : ℂ) (N : ℕ) : ℂ :=
  1 /
    (Upstream.finiteQPoch q q N *
      Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) N)

/-- The limiting-Bailey outer weight times beta is the corrected left
summand. -/
theorem entry431_betaWeight_eq_leftTerm
    (a b q : ℂ) (N : ℕ) :
    H a b q N * q ^ RNotesQseries.triangular N *
        entry431Beta a q N =
      leftTerm a b q N := by
  unfold entry431Beta leftTerm
  simp only [div_eq_mul_inv]
  ring

/-- The finite Bailey relation, oriented as an identity for beta. -/
theorem entry431Beta_eq_baileySum
    (a q : ℂ) (N : ℕ)
    (hq : chapterDomain q)
    (haAll : ∀ n : ℕ,
      Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0) :
    entry431Beta a q N =
      ∑ k ∈ Finset.range (N + 1),
        entry431Alpha a q k /
          (Upstream.finiteQPoch q q (N - k) *
            Upstream.finiteQPoch (a * q ^ 2) q (N + k)) := by
  simpa [entry431Beta] using
    (entry431_bailey_relation a q N hq haAll).symm

/-- Reindex the corrected left series as the absolutely convergent sequence
of fixed Bailey rows. -/
theorem entry431_leftSeries_eq_doubleRows
    (a b q : ℂ) (hq : chapterDomain q)
    (haAll : ∀ n : ℕ,
      Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0) :
    leftSeries a b q =
      ∑' k : ℕ, ∑' s : ℕ,
        entry431DoubleTerm a b q (entry431Alpha a q) k s := by
  rw [entry431DoubleTerm_iterated_tsum_eq_baileyKernel
    a b q hq haAll]
  unfold leftSeries
  apply tsum_congr
  intro N
  rw [← entry431Beta_eq_baileySum a q N hq haAll]
  exact (entry431_betaWeight_eq_leftTerm a b q N).symm

/-- Split the full base-q `a` denominator after its first `2*k` factors. -/
theorem entry431_aKernel_split
    (a q : ℂ) (k s : ℕ) :
    Upstream.finiteQPoch (a * q ^ 2) q (2 * k + s) =
      Upstream.finiteQPoch (a * q ^ 2) q (2 * k) *
        Upstream.finiteQPoch (a * q ^ (2 * k + 2)) q s := by
  have h := finiteQPoch_add (a * q ^ 2) q (2 * k) s
  have hshift :
      (a * q ^ 2) * q ^ (2 * k) =
        a * q ^ (2 * k + 2) := by
    rw [show 2 * k + 2 = 2 + 2 * k by omega, pow_add]
    ring
  simpa only [hshift] using h

/-- The factor independent of the inner row index. -/
noncomputable def entry431RowPrefactor
    (a b q : ℂ) (k : ℕ) : ℂ :=
  entry431Alpha a q k * H a b q k *
      q ^ RNotesQseries.triangular k /
    Upstream.finiteQPoch (a * q ^ 2) q (2 * k)

/-- Factor one double-kernel term into its fixed-row prefactor and the
polynomially extended Entry 1.3.2 summand. -/
theorem entry431DoubleTerm_eq_rowTerm
    (a b q : ℂ) (k s : ℕ) :
    entry431DoubleTerm a b q (entry431Alpha a q) k s =
      entry431RowPrefactor a b q k *
        Chapter01.Entry_1_3_2.extendedTerm
          (b * q ^ k) (a * q ^ (2 * k + 1)) q s := by
  have hrowB :
      (a * q ^ (2 * k + 1)) * q =
        a * q ^ (2 * k + 2) := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
    ring
  unfold entry431DoubleTerm entry431RowPrefactor
    Chapter01.Entry_1_3_2.extendedTerm
  rw [mul_assoc (entry431Alpha a q k) (H a b q (k + s))
      (q ^ RNotesQseries.triangular (k + s)),
    H_add_row a b q k s, entry431_aKernel_split a q k s, hrowB]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Summing one fixed row exposes the Entry 1.3.2 extended series. -/
theorem entry431_row_eq_series
    (a b q : ℂ) (k : ℕ) :
    (∑' s : ℕ,
        entry431DoubleTerm a b q (entry431Alpha a q) k s) =
      entry431RowPrefactor a b q k *
        Chapter01.Entry_1_3_2.series
          (b * q ^ k) (a * q ^ (2 * k + 1)) q := by
  calc
    (∑' s : ℕ,
        entry431DoubleTerm a b q (entry431Alpha a q) k s) =
        ∑' s : ℕ,
          entry431RowPrefactor a b q k *
            Chapter01.Entry_1_3_2.extendedTerm
              (b * q ^ k) (a * q ^ (2 * k + 1)) q s :=
      tsum_congr (entry431DoubleTerm_eq_rowTerm a b q k)
    _ = entry431RowPrefactor a b q k *
          (∑' s : ℕ,
            Chapter01.Entry_1_3_2.extendedTerm
              (b * q ^ k) (a * q ^ (2 * k + 1)) q s) := by
      rw [tsum_mul_left]
    _ = entry431RowPrefactor a b q k *
          Chapter01.Entry_1_3_2.series
            (b * q ^ k) (a * q ^ (2 * k + 1)) q := by
      rfl

/-- The removable Entry 1.3.2 row identity in the concrete product form used
by the limiting-Bailey calculation. -/
theorem entry431_row_crossMultiplied_eq
    (a b q : ℂ) (k : ℕ)
    (hq : chapterDomain q)
    (haAll : ∀ n : ℕ,
      Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0) :
    qPochhammerInfinity (-b * q ^ (k + 1)) q =
      qPochhammerInfinity (a * q ^ (2 * k + 2)) q *
        Chapter01.Entry_1_3_2.series
          (b * q ^ k) (a * q ^ (2 * k + 1)) q := by
  have hcross := entry431_row_crossMultiplied a b q hq haAll k
  rw [Chapter01.Entry_1_3_2.crossMultipliedStatement] at hcross
  have hneg :
      -(b * q ^ k) * q = -b * q ^ (k + 1) := by
    rw [pow_succ]
    ring
  have hpos :
      (a * q ^ (2 * k + 1)) * q =
        a * q ^ (2 * k + 2) := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
    ring
  simpa only [hneg, hpos] using hcross

/-- Split the global base-q product after the first `2*k` factors. -/
theorem entry431_aq2Infinity_split_baseq
    (a q : ℂ) (k : ℕ) (hq : chapterDomain q) :
    qPochhammerInfinity (a * q ^ 2) q =
      Upstream.finiteQPoch (a * q ^ 2) q (2 * k) *
        qPochhammerInfinity (a * q ^ (2 * k + 2)) q := by
  have h := qPochhammerInfinity_eq_finite_mul_shift
    (a * q ^ 2) q hq (2 * k)
  have hshift :
      (a * q ^ 2) * q ^ (2 * k) =
        a * q ^ (2 * k + 2) := by
    rw [show 2 * k + 2 = 2 + 2 * k by omega, pow_add]
    ring
  simpa only [hshift] using h

/-- The closed value of one row after multiplication by the global clearing
product. -/
noncomputable def entry431ClosedRowTerm
    (a b q : ℂ) (k : ℕ) : ℂ :=
  entry431Alpha a q k * H a b q k *
    q ^ RNotesQseries.triangular k *
    qPochhammerInfinity (-b * q ^ (k + 1)) q

/-- Multiply a fixed row by the global product and evaluate it. Only the
finite prefix `(a*q^2;q)_(2*k)` is cancelled. -/
theorem entry431_global_mul_row_eq_closed
    (a b q : ℂ) (k : ℕ)
    (hq : chapterDomain q)
    (haAll : ∀ n : ℕ,
      Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0) :
    qPochhammerInfinity (a * q ^ 2) q *
        (∑' s : ℕ,
          entry431DoubleTerm a b q (entry431Alpha a q) k s) =
      entry431ClosedRowTerm a b q k := by
  rw [entry431_row_eq_series a b q k]
  have hsplit := entry431_aq2Infinity_split_baseq a q k hq
  have hcross := entry431_row_crossMultiplied_eq a b q k hq haAll
  have hprefix :
      Upstream.finiteQPoch (a * q ^ 2) q (2 * k) ≠ 0 :=
    haAll (2 * k)
  have hcancel :
      Upstream.finiteQPoch (a * q ^ 2) q (2 * k) *
          (Upstream.finiteQPoch (a * q ^ 2) q (2 * k))⁻¹ = 1 :=
    mul_inv_cancel₀ hprefix
  unfold entry431RowPrefactor entry431ClosedRowTerm
  rw [hsplit]
  simp only [div_eq_mul_inv]
  calc
    (Upstream.finiteQPoch (a * q ^ 2) q (2 * k) *
          qPochhammerInfinity (a * q ^ (2 * k + 2)) q) *
        (entry431Alpha a q k * H a b q k *
          q ^ RNotesQseries.triangular k *
          (Upstream.finiteQPoch (a * q ^ 2) q (2 * k))⁻¹ *
          Chapter01.Entry_1_3_2.series
            (b * q ^ k) (a * q ^ (2 * k + 1)) q) =
      entry431Alpha a q k * H a b q k *
        q ^ RNotesQseries.triangular k *
        (Upstream.finiteQPoch (a * q ^ 2) q (2 * k) *
          (Upstream.finiteQPoch (a * q ^ 2) q (2 * k))⁻¹) *
        (qPochhammerInfinity (a * q ^ (2 * k + 2)) q *
          Chapter01.Entry_1_3_2.series
            (b * q ^ k) (a * q ^ (2 * k + 1)) q) := by
      ring
    _ = entry431Alpha a q k * H a b q k *
        q ^ RNotesQseries.triangular k *
        (qPochhammerInfinity (a * q ^ (2 * k + 2)) q *
          Chapter01.Entry_1_3_2.series
            (b * q ^ k) (a * q ^ (2 * k + 1)) q) := by
      rw [hcancel]
      ring
    _ = entry431Alpha a q k * H a b q k *
        q ^ RNotesQseries.triangular k *
        qPochhammerInfinity (-b * q ^ (k + 1)) q := by
      rw [← hcross]

/-- Apply the fixed-row evaluation under the outer sum. -/
theorem entry431_global_mul_leftSeries_eq_closedRows
    (a b q : ℂ) (hq : chapterDomain q)
    (haAll : ∀ n : ℕ,
      Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0) :
    qPochhammerInfinity (a * q ^ 2) q * leftSeries a b q =
      ∑' k : ℕ, entry431ClosedRowTerm a b q k := by
  rw [entry431_leftSeries_eq_doubleRows a b q hq haAll]
  calc
    qPochhammerInfinity (a * q ^ 2) q *
          (∑' k : ℕ, ∑' s : ℕ,
            entry431DoubleTerm a b q (entry431Alpha a q) k s) =
        ∑' k : ℕ,
          qPochhammerInfinity (a * q ^ 2) q *
            (∑' s : ℕ,
              entry431DoubleTerm a b q (entry431Alpha a q) k s) := by
      rw [← tsum_mul_left]
    _ = ∑' k : ℕ, entry431ClosedRowTerm a b q k := by
      exact tsum_congr fun k =>
        entry431_global_mul_row_eq_closed a b q k hq haAll

/-- Summability of the closed rows follows from double-kernel summability and
the pointwise row evaluation. -/
private theorem entry431ClosedRowTerm_summable
    (a b q : ℂ) (hq : chapterDomain q)
    (haAll : ∀ n : ℕ,
      Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0) :
    Summable (entry431ClosedRowTerm a b q) := by
  have hrows := entry431DoubleTerm_rowTsum_summable a b q hq haAll
  have hscaled :
      Summable (fun k : ℕ =>
        qPochhammerInfinity (a * q ^ 2) q *
          (∑' s : ℕ,
            entry431DoubleTerm a b q (entry431Alpha a q) k s)) :=
    hrows.mul_left (qPochhammerInfinity (a * q ^ 2) q)
  apply hscaled.congr
  intro k
  exact entry431_global_mul_row_eq_closed a b q k hq haAll

private theorem entry431_triangular_two_mul (n : ℕ) :
    2 * n * (2 * n + 1) / 2 = n * (2 * n + 1) := by
  rw [show 2 * n * (2 * n + 1) =
      2 * (n * (2 * n + 1)) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]

/-- The alpha exponent plus the even-row triangular exponent is the source
exponent `5*n^2+n`. -/
theorem entry431_even_weight_exponent (n : ℕ) :
    3 * n ^ 2 + RNotesQseries.triangular (2 * n) =
      sourceExponent n := by
  unfold sourceExponent RNotesQseries.triangular
  rw [entry431_triangular_two_mul]
  ring

/-- An even closed Bailey row is one corrected right summand. -/
@[simp] theorem entry431ClosedRowTerm_even
    (a b q : ℂ) (n : ℕ) :
    entry431ClosedRowTerm a b q (2 * n) =
      correctedRightTerm a b q n := by
  unfold entry431ClosedRowTerm
  rw [entry431Alpha_even]
  unfold entry431EvenAlphaNumerator correctedRightTerm rightTail
  have hpow :
      q ^ (3 * n ^ 2) *
          q ^ RNotesQseries.triangular (2 * n) =
        q ^ sourceExponent n := by
    rw [← pow_add, entry431_even_weight_exponent]
  simp only [div_eq_mul_inv]
  calc
    (((-1 : ℂ) ^ n *
          Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (a * q) (q ^ 2) n *
          a ^ n * q ^ (3 * n ^ 2)) *
        (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹) *
        H a b q (2 * n) *
        q ^ RNotesQseries.triangular (2 * n) *
        qPochhammerInfinity (-b * q ^ (2 * n + 1)) q =
      (-1 : ℂ) ^ n *
        Chapter03.Entry_3_6_6.Watson.vwpContinuation
          (a * q) (q ^ 2) n *
        H a b q (2 * n) * a ^ n *
        (q ^ (3 * n ^ 2) *
          q ^ RNotesQseries.triangular (2 * n)) *
        qPochhammerInfinity (-b * q ^ (2 * n + 1)) q *
        (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹ := by
      ring
    _ = (-1 : ℂ) ^ n *
        Chapter03.Entry_3_6_6.Watson.vwpContinuation
          (a * q) (q ^ 2) n *
        H a b q (2 * n) * a ^ n *
        q ^ sourceExponent n *
        qPochhammerInfinity (-b * q ^ (2 * n + 1)) q *
        (Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹ := by
      rw [hpow]

/-- Odd closed rows vanish because the specialized alpha coefficient does. -/
@[simp] theorem entry431ClosedRowTerm_odd
    (a b q : ℂ) (n : ℕ) :
    entry431ClosedRowTerm a b q (2 * n + 1) = 0 := by
  unfold entry431ClosedRowTerm
  rw [entry431Alpha_odd]
  ring

/-- Splitting the closed-row series by parity recovers the corrected right
series. -/
theorem entry431_closedRows_eq_correctedRightSeries
    (a b q : ℂ)
    (hclosed : Summable (entry431ClosedRowTerm a b q)) :
    (∑' k : ℕ, entry431ClosedRowTerm a b q k) =
      correctedRightSeries a b q := by
  have heven :
      Summable (fun n : ℕ => entry431ClosedRowTerm a b q (2 * n)) :=
    hclosed.comp_injective (fun _ _ h => by omega)
  have hodd :
      Summable (fun n : ℕ => entry431ClosedRowTerm a b q (2 * n + 1)) :=
    hclosed.comp_injective (fun _ _ h => by omega)
  have hparity :=
    tsum_even_add_odd (f := entry431ClosedRowTerm a b q) heven hodd
  calc
    (∑' k : ℕ, entry431ClosedRowTerm a b q k) =
        (∑' n : ℕ, entry431ClosedRowTerm a b q (2 * n)) +
          ∑' n : ℕ, entry431ClosedRowTerm a b q (2 * n + 1) :=
      hparity.symm
    _ = (∑' n : ℕ, correctedRightTerm a b q n) +
          ∑' _n : ℕ, (0 : ℂ) := by
      congr 1
      · exact tsum_congr fun n => entry431ClosedRowTerm_even a b q n
      · exact tsum_congr fun n => entry431ClosedRowTerm_odd a b q n
    _ = correctedRightSeries a b q := by
      simp [correctedRightSeries]

/-- Entry 4.3.1 on the temporary all-step finite regular locus. -/
theorem entry431_allStep_corrected
    (a b q : ℂ) (hq : chapterDomain q)
    (haAll : ∀ n : ℕ,
      Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0) :
    correctedStatement a b q := by
  unfold correctedStatement
  calc
    qPochhammerInfinity (a * q ^ 2) q * leftSeries a b q =
        ∑' k : ℕ, entry431ClosedRowTerm a b q k :=
      entry431_global_mul_leftSeries_eq_closedRows a b q hq haAll
    _ = correctedRightSeries a b q :=
      entry431_closedRows_eq_correctedRightSeries a b q
        (entry431ClosedRowTerm_summable a b q hq haAll)

/-! ## The zero-base endpoint -/

/-- The infinite product value needed at `q = 0`, exposed in the raw
`qPochhammerInfinity` notation used by this entry. -/
@[simp] theorem qPochhammerInfinity_zero_zero :
    qPochhammerInfinity (0 : ℂ) 0 = 1 := by
  change eulerFunction (0 : ℂ) = 1
  exact eulerFunction_zero

/-- Every positive-index left summand vanishes at `q = 0`. -/
theorem leftTerm_q_zero_succ (a b : ℂ) (n : ℕ) :
    leftTerm a b 0 (n + 1) = 0 := by
  rw [leftTerm, RNotesQseries.triangular_succ, pow_add]
  simp

/-- The corrected left series has only its zeroth contribution at zero
base. -/
@[simp] theorem leftSeries_q_zero (a b : ℂ) :
    leftSeries a b 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ a b n

/-- Every positive-index corrected right summand vanishes at `q = 0`. -/
theorem correctedRightTerm_q_zero_succ (a b : ℂ) (n : ℕ) :
    correctedRightTerm a b 0 (n + 1) = 0 := by
  have hpow : (0 : ℂ) ^ sourceExponent (n + 1) = 0 := by
    unfold sourceExponent
    rw [pow_add]
    simp
  unfold correctedRightTerm
  rw [hpow]
  simp

/-- The zeroth corrected right summand is one. -/
@[simp] theorem correctedRightTerm_q_zero_zero (a b : ℂ) :
    correctedRightTerm a b 0 0 = 1 := by
  simp [correctedRightTerm, sourceExponent, rightTail,
    Chapter03.Entry_3_6_6.Watson.vwpContinuation]

/-- The corrected right series has only its zeroth contribution at zero
base. -/
@[simp] theorem correctedRightSeries_q_zero (a b : ℂ) :
    correctedRightSeries a b 0 = 1 := by
  rw [correctedRightSeries, tsum_eq_single 0]
  · exact correctedRightTerm_q_zero_zero a b
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact correctedRightTerm_q_zero_succ a b n

/-- The genuine corrected domain is automatic at `q = 0`. -/
@[simp] theorem correctedDomain_q_zero (a b : ℂ) :
    correctedDomain a b 0 := by
  constructor
  · norm_num [chapterDomain]
  · intro n
    norm_num only [zero_pow, mul_zero]
    rw [Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter]
    norm_num

/-- The corrected Entry 4.3.1 identity holds at zero base for all source
parameters. -/
@[simp] theorem correctedStatement_q_zero (a b : ℂ) :
    correctedStatement a b 0 := by
  simp [correctedStatement]

/-! ## Final closure wrapper -/

/-- A theorem on the temporary all-step Bailey locus closes the result on
exactly `correctedDomain`: the zero-base branch is direct, and the nonzero
branch removes proof-only odd exclusions by continuity. -/
theorem correctedStatement_of_allStep_corrected
    (hAllStep :
      ∀ a b q : ℂ,
        chapterDomain q →
        (∀ n : ℕ,
          Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0) →
        correctedStatement a b q)
    (a b q : ℂ) (hdom : correctedDomain a b q) :
    correctedStatement a b q := by
  by_cases hq0 : q = 0
  · subst q
    exact correctedStatement_q_zero a b
  · apply correctedStatement_of_aAllStep_regular a b q hdom hq0
    intro a' haAll
    have hdom' : correctedDomain a' b q :=
      correctedDomain_of_allStep a' b q hdom.1 haAll
    apply (correctedStatement_iff_clearedStatement a' b q hdom').1
    exact hAllStep a' b q hdom.1 haAll

/-! ## Final source-fidelity layer -/

/-- The unrestricted printed claim permits both genuine corrected-domain
poles and points where the literal quotient display is undefined. -/
theorem printedDomain_failures :
    (∃ a b q : ℂ,
      printedDomain a b q ∧ ¬ correctedDomain a b q) ∧
    (∃ a b q : ℂ,
      printedDomain a b q ∧ ¬ literalDomain a b q) := by
  constructor
  · exact printedDomain_not_subset_correctedDomain
  · rcases correctedDomain_not_literalDomain with
      ⟨a, b, q, hcorr, hnotLiteral⟩
    exact
      ⟨a, b, q,
        correctedDomain_subset_printedDomain a b q hcorr,
        hnotLiteral⟩

/-- Pass the normalized termwise source bridge through the right-hand
infinite sum. Both multipliers are independent of the summation index. -/
theorem correctedRightSeries_eq_normalizedLiteralRightSeries
    (a b q : ℂ) (hdom : literalDomain a b q) :
    correctedRightSeries a b q =
      qPochhammerInfinity (a * q ^ 2) q *
        (literalPrefactor a b q * literalRightSeries a b q) := by
  unfold correctedRightSeries literalRightSeries
  calc
    (∑' n : ℕ, correctedRightTerm a b q n) =
        ∑' n : ℕ, normalizedLiteralRightTerm a b q n := by
      apply tsum_congr
      intro n
      exact
        (normalizedLiteralRightTerm_eq_correctedRightTerm
          a b q hdom n).symm
    _ = qPochhammerInfinity (a * q ^ 2) q *
          (∑' n : ℕ,
            literalPrefactor a b q * literalRightTerm a b q n) := by
      unfold normalizedLiteralRightTerm
      rw [tsum_mul_left]
    _ = qPochhammerInfinity (a * q ^ 2) q *
          (literalPrefactor a b q *
            ∑' n : ℕ, literalRightTerm a b q n) := by
      rw [tsum_mul_left]

/-- On the literal source locus, the corrected global clearing product is
nonzero. This is the only new cancellation fact needed below. -/
theorem aq2Infinity_ne_zero_of_literalDomain
    (a b q : ℂ) (hdom : literalDomain a b q) :
    qPochhammerInfinity (a * q ^ 2) q ≠ 0 := by
  have hprod :
      (1 - a * q) * qPochhammerInfinity (a * q ^ 2) q ≠ 0 := by
    rw [← aqInfinity_split a q hdom.1]
    exact hdom.2.2.1
  exact right_ne_zero_of_mul hprod

/-- On the literal domain, the corrected normalization is equivalent to the
source display. The forward implication cancels only the justified global
clearing product. -/
theorem relationToSource
    (a b q : ℂ) (hdom : literalDomain a b q) :
    correctedStatement a b q ↔ literalStatement a b q := by
  have hA2 : qPochhammerInfinity (a * q ^ 2) q ≠ 0 :=
    aq2Infinity_ne_zero_of_literalDomain a b q hdom
  have hleft :
      literalLeftSeries a b q = leftSeries a b q :=
    literalLeftSeries_eq_leftSeries a b q hdom.2.1
  have hright :
      correctedRightSeries a b q =
        qPochhammerInfinity (a * q ^ 2) q *
          (literalPrefactor a b q * literalRightSeries a b q) :=
    correctedRightSeries_eq_normalizedLiteralRightSeries a b q hdom
  constructor
  · intro hcorr
    unfold correctedStatement at hcorr
    unfold literalStatement
    apply mul_left_cancel₀ hA2
    calc
      qPochhammerInfinity (a * q ^ 2) q *
            literalLeftSeries a b q =
          qPochhammerInfinity (a * q ^ 2) q *
            leftSeries a b q :=
        congrArg
          (fun z : ℂ => qPochhammerInfinity (a * q ^ 2) q * z)
          hleft
      _ = correctedRightSeries a b q := hcorr
      _ = qPochhammerInfinity (a * q ^ 2) q *
            (literalPrefactor a b q * literalRightSeries a b q) :=
        hright
  · intro hlit
    unfold literalStatement at hlit
    unfold correctedStatement
    calc
      qPochhammerInfinity (a * q ^ 2) q *
            leftSeries a b q =
          qPochhammerInfinity (a * q ^ 2) q *
            literalLeftSeries a b q :=
        (congrArg
          (fun z : ℂ => qPochhammerInfinity (a * q ^ 2) q * z)
          hleft).symm
      _ = qPochhammerInfinity (a * q ^ 2) q *
            (literalPrefactor a b q * literalRightSeries a b q) :=
        congrArg
          (fun z : ℂ => qPochhammerInfinity (a * q ^ 2) q * z)
          hlit
      _ = correctedRightSeries a b q := hright.symm

/-- Corrected Entry 4.3.1 on exactly the genuine denominator domain. -/
theorem identity
    (a b q : ℂ) (hdom : correctedDomain a b q) :
    correctedStatement a b q := by
  exact correctedStatement_of_allStep_corrected
    (fun a b q hq haAll =>
      entry431_allStep_corrected a b q hq haAll)
    a b q hdom

/-- The corrected theorem recovers Ramanujan's literal quotient display on
the locus where every printed denominator has its ordinary meaning. -/
theorem literalIdentity
    (a b q : ℂ) (hdom : literalDomain a b q) :
    literalStatement a b q := by
  exact (relationToSource a b q hdom).1
    (identity a b q (literalDomain_subset_correctedDomain a b q hdom))

end RNotes.PartII.Chapter04.Entry_4_3_1


