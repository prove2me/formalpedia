-- Prove2me | Definitions.hex_ca.hex_d1.Def_RNotes_PartII_Chapter03_Entry_3_5_6_Finite
-- name    : RNotes_PartII_Chapter03_Entry_3_5_6_Finite
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:47:03.357532+00:00
-- url     : https://prove2.me/theorems/cad10ade-b516-524a-b140-7915cc4ad7fe
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_5_6_Finite
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_5_6_Finite` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 41 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_5_6_Finite of the rnote repository at ff7e780a.

import Definitions.hex_9f.hex_b5.Def_RNotes_PartII_Chapter03_Entry_3_5_4

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# The finite Bailey polynomial for Part II, Entry 3.5.6

This auxiliary file proves Slater's A(4) Bailey pair from a finite
q-Gosper recurrence.  It is separated from the analytic realization of
Entry 3.5.6 so that the polynomial certificate remains small and reusable.
-/

namespace RNotes.PartII.Chapter03.Entry_3_5_6_Finite

open RNotes

private noncomputable def gaussianZ (q : ℂ) (N : ℕ) (k : ℤ) : ℂ :=
  RNotesQseries.PartII.Ch07.gBz q N k

private def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-! ## Odd-top finite q-Gosper recurrence -/

/-- The nonnegative exponent `6j²+4j` in the bilateral A(4) polynomial. -/
private noncomputable def a4Exponent (j : ℤ) : ℕ :=
  (6 * j ^ 2 + 4 * j).toNat

private theorem a4Exponent_nonneg (j : ℤ) :
    0 ≤ 6 * j ^ 2 + 4 * j := by
  by_cases hj : 0 ≤ j
  · nlinarith [sq_nonneg j]
  · have hj' : j ≤ -1 := by omega
    have hp : 0 ≤ j * (3 * j + 2) :=
      mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    nlinarith

/-- One bilateral summand whose positive and negative halves produce the
three residue classes of Slater's A(4) alpha sequence. -/
private noncomputable def a4Term (q : ℂ) (n : ℕ) (j : ℤ) : ℂ :=
  q ^ a4Exponent j *
    (gaussianZ q (2 * n + 1) ((n : ℤ) - 3 * j) -
      gaussianZ q (2 * n + 1) ((n : ℤ) - 3 * j - 1))

/-- The neighboring q-Gosper carry for the first-order recurrence of the
odd-top finite polynomial. -/
private noncomputable def a4Carry (q : ℂ) (n : ℕ) (j : ℤ) : ℂ :=
  -q ^ (6 * j ^ 2 + 10 * j + 2 * (n : ℤ) + 6).toNat *
    gaussianZ q (2 * n + 1) ((n : ℤ) - 3 * j - 2)

private theorem a4CarryExponent_nonneg (n : ℕ) (j : ℤ) :
    0 ≤ 6 * j ^ 2 + 10 * j + 2 * (n : ℤ) + 6 := by
  by_cases hj : 0 ≤ j
  · have hp : 0 ≤ (3 * j + 2) * (j + 1) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  · by_cases hjOne : j = -1
    · subst j
      norm_num
      omega
    · have hj' : j ≤ -2 := by omega
      have hp : 0 ≤ (3 * j + 2) * (j + 1) :=
        mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      nlinarith

/-- Per-index certificate for `S_(n+1)=q*S_n`: after two q-Pascal steps,
the residual of an A(4) summand is the difference of adjacent carries. -/
private theorem a4Term_succ_sub (q : ℂ) (hq : chapterDomain q)
    (n : ℕ) (j : ℤ) :
    a4Term q (n + 1) j - q * a4Term q n j =
      a4Carry q n j - a4Carry q n (j - 1) := by
  let k : ℤ := (n : ℤ) - 3 * j
  have hstep := Entry_3_5_4.gaussianZ_difference_two_step q hq
    (2 * n + 1) k
  have he0 := a4Exponent_nonneg j
  have heCarry := a4CarryExponent_nonneg n j
  have heCarryPrev := a4CarryExponent_nonneg n (j - 1)
  have hfirstProduct :
      q ^ a4Exponent j *
          (q ^ (2 * k + 2).toNat * gaussianZ q (2 * n + 1) (k + 1)) =
        q ^ (6 * (j - 1) ^ 2 + 10 * (j - 1) +
          2 * (n : ℤ) + 6).toNat * gaussianZ q (2 * n + 1) (k + 1) := by
    by_cases hz : gaussianZ q (2 * n + 1) (k + 1) = 0
    · rw [hz]
      ring
    · have hkLow : 0 ≤ k + 1 := by
        by_contra hc
        apply hz
        exact RNotesQseries.PartII.Ch07.gBz_neg q (2 * n + 1)
          (k + 1) (by omega)
      have hkHigh : k + 1 ≤ ((2 * n + 1 : ℕ) : ℤ) := by
        by_contra hc
        apply hz
        exact RNotesQseries.PartII.Ch07.gBz_gt q (2 * n + 1)
          (k + 1) (by omega)
      have hexp :
          a4Exponent j + (2 * k + 2).toNat =
            (6 * (j - 1) ^ 2 + 10 * (j - 1) +
              2 * (n : ℤ) + 6).toNat := by
        unfold a4Exponent
        have hring :
            (6 * j ^ 2 + 4 * j) + (2 * k + 2) =
              6 * (j - 1) ^ 2 + 10 * (j - 1) +
                2 * (n : ℤ) + 6 := by
          unfold k
          ring
        omega
      rw [← mul_assoc, ← pow_add, hexp]
  have hsecondProduct :
      q ^ a4Exponent j *
          (q ^ (2 * (((2 * n + 1 : ℕ) : ℤ) - k + 2)).toNat *
            gaussianZ q (2 * n + 1) (k - 2)) =
        q ^ (6 * j ^ 2 + 10 * j + 2 * (n : ℤ) + 6).toNat *
          gaussianZ q (2 * n + 1) (k - 2) := by
    by_cases hz : gaussianZ q (2 * n + 1) (k - 2) = 0
    · rw [hz]
      ring
    · have hkLow : 0 ≤ k - 2 := by
        by_contra hc
        apply hz
        exact RNotesQseries.PartII.Ch07.gBz_neg q (2 * n + 1)
          (k - 2) (by omega)
      have hkHigh : k - 2 ≤ ((2 * n + 1 : ℕ) : ℤ) := by
        by_contra hc
        apply hz
        exact RNotesQseries.PartII.Ch07.gBz_gt q (2 * n + 1)
          (k - 2) (by omega)
      have hexp :
          a4Exponent j +
              (2 * (((2 * n + 1 : ℕ) : ℤ) - k + 2)).toNat =
            (6 * j ^ 2 + 10 * j + 2 * (n : ℤ) + 6).toNat := by
        unfold a4Exponent
        have hring :
            (6 * j ^ 2 + 4 * j) +
                2 * (((2 * n + 1 : ℕ) : ℤ) - k + 2) =
              6 * j ^ 2 + 10 * j + 2 * (n : ℤ) + 6 := by
          unfold k
          push_cast
          ring
        omega
      rw [← mul_assoc, ← pow_add, hexp]
  have hscaled :
      q ^ a4Exponent j *
          (gaussianZ q (2 * n + 3) (k + 1) -
            gaussianZ q (2 * n + 3) k) -
        q * (q ^ a4Exponent j *
          (gaussianZ q (2 * n + 1) k -
            gaussianZ q (2 * n + 1) (k - 1))) =
      q ^ (6 * (j - 1) ^ 2 + 10 * (j - 1) +
          2 * (n : ℤ) + 6).toNat * gaussianZ q (2 * n + 1) (k + 1) -
        q ^ (6 * j ^ 2 + 10 * j + 2 * (n : ℤ) + 6).toNat *
          gaussianZ q (2 * n + 1) (k - 2) := by
    calc
      _ = q ^ a4Exponent j *
          ((gaussianZ q (2 * n + 3) (k + 1) -
              gaussianZ q (2 * n + 3) k) -
            q * (gaussianZ q (2 * n + 1) k -
              gaussianZ q (2 * n + 1) (k - 1))) := by ring
      _ = q ^ a4Exponent j *
          (q ^ (2 * k + 2).toNat * gaussianZ q (2 * n + 1) (k + 1) -
            q ^ (2 * (((2 * n + 1 : ℕ) : ℤ) - k + 2)).toNat *
              gaussianZ q (2 * n + 1) (k - 2)) := by
            first | exact congrArg (fun z : ℂ => q ^ a4Exponent j * z) hstep
                  | (have hsimpa_aux := congrArg (fun z : ℂ => q ^ a4Exponent j * z) hstep; simp only [show 2 * n + 1 + 2 = 2 * n + 3 by omega] at hsimpa_aux; exact hsimpa_aux)
                  | (have hsimpa_aux := congrArg (fun z : ℂ => q ^ a4Exponent j * z) hstep; simp only [show 2 * n + 1 + 2 = 2 * n + 3 by omega] at hsimpa_aux ⊢; exact hsimpa_aux)
                  | simpa only [show 2 * n + 1 + 2 = 2 * n + 3 by omega] using congrArg (fun z : ℂ => q ^ a4Exponent j * z) hstep
      _ = _ := by rw [mul_sub, hfirstProduct, hsecondProduct]
  unfold a4Term a4Carry
  dsimp [k] at hscaled
  convert hscaled using 1 <;> (try rfl) <;> push_cast <;> ring

private noncomputable def a4Range (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(n : ℤ) - 2) ((n : ℤ) + 2)

/-- The finitely supported bilateral A(4) polynomial. -/
private noncomputable def a4FiniteSum (q : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ a4Range n, a4Term q n j

private theorem a4Term_left_zero (q : ℂ) (n : ℕ) (j : ℤ)
    (hj : j < -(n : ℤ) - 2) : a4Term q n j = 0 := by
  unfold a4Term gaussianZ
  rw [RNotesQseries.PartII.Ch07.gBz_gt q (2 * n + 1)
      ((n : ℤ) - 3 * j) (by omega),
    RNotesQseries.PartII.Ch07.gBz_gt q (2 * n + 1)
      ((n : ℤ) - 3 * j - 1) (by omega)]
  ring

private theorem a4Term_right_zero (q : ℂ) (n : ℕ) (j : ℤ)
    (hj : (n : ℤ) + 2 < j) : a4Term q n j = 0 := by
  unfold a4Term gaussianZ
  rw [RNotesQseries.PartII.Ch07.gBz_neg q (2 * n + 1)
      ((n : ℤ) - 3 * j) (by omega),
    RNotesQseries.PartII.Ch07.gBz_neg q (2 * n + 1)
      ((n : ℤ) - 3 * j - 1) (by omega)]
  ring

private theorem a4FiniteSum_extend_succ (q : ℂ) (n : ℕ) :
    a4FiniteSum q n = ∑ j ∈ a4Range (n + 1), a4Term q n j := by
  unfold a4FiniteSum
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    simp only [a4Range, Finset.mem_Icc] at hj ⊢
    push_cast
    omega
  · intro j hjWide hjNarrow
    simp only [a4Range, Finset.mem_Icc] at hjWide
    simp only [a4Range, Finset.mem_Icc, not_and, not_le] at hjNarrow
    by_cases hleft : -(n : ℤ) - 2 ≤ j
    · exact a4Term_right_zero q n j (by have := hjNarrow hleft; omega)
    · exact a4Term_left_zero q n j (by omega)

private lemma sumIcc_sub_prev_telescope (F : ℤ → ℂ) (a : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.Icc a (a + (n : ℤ) - 1), (F j - F (j - 1)) =
      F (a + (n : ℤ) - 1) - F (a - 1) := by
  induction n with
  | zero =>
      simp [Finset.Icc_eq_empty (by omega : ¬ a ≤ a + ((0 : ℕ) : ℤ) - 1)]
  | succ k ih =>
      have hsplit :
          Finset.Icc a (a + ((k + 1 : ℕ) : ℤ) - 1) =
            insert (a + (k : ℤ)) (Finset.Icc a (a + (k : ℤ) - 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        push_cast
        omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
      push_cast
      ring

private theorem a4Carry_right_zero (q : ℂ) (n : ℕ) :
    a4Carry q n ((n : ℤ) + 3) = 0 := by
  unfold a4Carry gaussianZ
  rw [RNotesQseries.PartII.Ch07.gBz_neg q (2 * n + 1)
    ((n : ℤ) - 3 * ((n : ℤ) + 3) - 2) (by omega)]
  ring

private theorem a4Carry_left_zero (q : ℂ) (n : ℕ) :
    a4Carry q n (-(n : ℤ) - 4) = 0 := by
  unfold a4Carry gaussianZ
  rw [RNotesQseries.PartII.Ch07.gBz_gt q (2 * n + 1)
    ((n : ℤ) - 3 * (-(n : ℤ) - 4) - 2) (by omega)]
  ring

/-- The finite A(4) polynomial obeys `S_(n+1)=q*S_n`. -/
private theorem a4FiniteSum_succ (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    a4FiniteSum q (n + 1) = q * a4FiniteSum q n := by
  have hextend := a4FiniteSum_extend_succ q n
  have hresidual :
      a4FiniteSum q (n + 1) - q * a4FiniteSum q n =
        ∑ j ∈ a4Range (n + 1),
          (a4Carry q n j - a4Carry q n (j - 1)) := by
    rw [a4FiniteSum, hextend, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => a4Term_succ_sub q hq n j
  have hrange :
      a4Range (n + 1) =
        Finset.Icc (-(n : ℤ) - 3)
          ((-(n : ℤ) - 3) + ((2 * n + 7 : ℕ) : ℤ) - 1) := by
    unfold a4Range
    ext j
    simp only [Finset.mem_Icc]
    push_cast
    omega
  have htel := sumIcc_sub_prev_telescope (a4Carry q n)
    (-(n : ℤ) - 3) (2 * n + 7)
  have hright :
      (-(n : ℤ) - 3) + ((2 * n + 7 : ℕ) : ℤ) - 1 =
        (n : ℤ) + 3 := by
    push_cast
    ring
  have hleft : -(n : ℤ) - 3 - 1 = -(n : ℤ) - 4 := by ring
  rw [hright, hleft, a4Carry_right_zero, a4Carry_left_zero, sub_self] at htel
  apply sub_eq_zero.mp
  rw [hresidual, hrange, hright, htel]

private theorem a4FiniteSum_zero (q : ℂ) : a4FiniteSum q 0 = 1 := by
  have hset : a4Range 0 = ({-2, -1, 0, 1, 2} : Finset ℤ) := by
    ext j
    simp [a4Range]
    omega
  rw [a4FiniteSum, hset]
  norm_num [Finset.sum_insert, Finset.mem_insert, a4Term, a4Exponent,
    gaussianZ, RNotesQseries.PartII.Ch07.gBz,
    RNotesQseries.gaussianBinom]

/-- Warnaar's finite polynomial form of Slater's A(4) pair. -/
private theorem a4FiniteSum_eq_pow (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    a4FiniteSum q n = q ^ n := by
  induction n with
  | zero => simpa using a4FiniteSum_zero q
  | succ n ih => rw [a4FiniteSum_succ q hq n, ih, pow_succ']

/-! ## Residue-class alpha polynomial -/

/-- Slater's A(4) alpha sequence, grouped by residue class modulo three. -/
noncomputable def a4Alpha (q : ℂ) (k : ℕ) : ℂ :=
  match k % 3 with
  | 0 => q ^ (6 * (k / 3) ^ 2 + 4 * (k / 3))
  | 1 =>
      -q ^ (6 * (k / 3) ^ 2 + 4 * (k / 3)) -
        q ^ (6 * (k / 3) ^ 2 + 8 * (k / 3) + 2)
  | _ => q ^ (6 * (k / 3) ^ 2 + 8 * (k / 3) + 2)

@[simp] theorem a4Alpha_three_mul (q : ℂ) (r : ℕ) :
    a4Alpha q (3 * r) = q ^ (6 * r ^ 2 + 4 * r) := by
  simp [a4Alpha, Nat.mul_mod, Nat.mul_div_left]

@[simp] theorem a4Alpha_three_mul_add_one (q : ℂ) (r : ℕ) :
    a4Alpha q (3 * r + 1) =
      -q ^ (6 * r ^ 2 + 4 * r) - q ^ (6 * r ^ 2 + 8 * r + 2) := by
  simp [a4Alpha, Nat.add_mod, Nat.add_div]

@[simp] theorem a4Alpha_three_mul_add_two (q : ℂ) (r : ℕ) :
    a4Alpha q (3 * r + 2) = q ^ (6 * r ^ 2 + 8 * r + 2) := by
  simp [a4Alpha, Nat.add_mod, Nat.add_div]

/-- The centered odd-top Gaussian coefficient in the A(4) relation. -/
private noncomputable def centeredGaussian (q : ℂ) (n k : ℕ) : ℂ :=
  gaussianZ q (2 * n + 1) ((n : ℤ) - (k : ℤ))

private theorem gaussianZ_odd_center_symm (q : ℂ) (n r : ℕ) :
    gaussianZ q (2 * n + 1) ((n : ℤ) + (r : ℤ) + 1) =
      centeredGaussian q n r := by
  unfold centeredGaussian gaussianZ
  by_cases hr : r ≤ n
  · rw [RNotesQseries.PartII.Ch07.gBz_eq q (2 * n + 1)
        ((n : ℤ) + (r : ℤ) + 1) (by omega) (by omega),
      RNotesQseries.PartII.Ch07.gBz_eq q (2 * n + 1)
        ((n : ℤ) - (r : ℤ)) (by omega) (by omega)]
    have hsymm := Upstream.gaussianBinomial_symm q (2 * n + 1) (n - r)
      (by omega)
    have hleft : ((n : ℤ) + (r : ℤ) + 1).toNat = n + r + 1 := by omega
    have hright : ((n : ℤ) - (r : ℤ)).toNat = n - r := by omega
    rw [hleft, hright]
    rw [show 2 * n + 1 - (n - r) = n + r + 1 by omega] at hsymm
    exact hsymm.symm
  · rw [RNotesQseries.PartII.Ch07.gBz_gt q (2 * n + 1)
        ((n : ℤ) + (r : ℤ) + 1) (by omega),
      RNotesQseries.PartII.Ch07.gBz_neg q (2 * n + 1)
        ((n : ℤ) - (r : ℤ)) (by omega)]

private theorem centeredGaussian_eq_zero_of_lt (q : ℂ) (n k : ℕ)
    (hk : n < k) : centeredGaussian q n k = 0 := by
  exact RNotesQseries.PartII.Ch07.gBz_neg q (2 * n + 1)
    ((n : ℤ) - (k : ℤ)) (by omega)

private theorem a4Term_natCast (q : ℂ) (n r : ℕ) :
    a4Term q n (r : ℤ) =
      q ^ (6 * r ^ 2 + 4 * r) *
        (centeredGaussian q n (3 * r) - centeredGaussian q n (3 * r + 1)) := by
  unfold a4Term a4Exponent centeredGaussian
  have hnonneg : 0 ≤ 6 * (r : ℤ) ^ 2 + 4 * (r : ℤ) := by positivity
  have hexp : (6 * (r : ℤ) ^ 2 + 4 * (r : ℤ)).toNat =
      6 * r ^ 2 + 4 * r := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg hnonneg]
    push_cast
    ring
  rw [hexp]
  push_cast
  ring_nf

private theorem a4Term_negSucc (q : ℂ) (n r : ℕ) :
    a4Term q n (-((r + 1 : ℕ) : ℤ)) =
      q ^ (6 * r ^ 2 + 8 * r + 2) *
        (centeredGaussian q n (3 * r + 2) -
          centeredGaussian q n (3 * r + 1)) := by
  have hexp :
      (6 * (-((r + 1 : ℕ) : ℤ)) ^ 2 +
          4 * (-((r + 1 : ℕ) : ℤ))).toNat =
        6 * r ^ 2 + 8 * r + 2 := by
    have hnonneg :
        0 ≤ 6 * (-((r + 1 : ℕ) : ℤ)) ^ 2 +
          4 * (-((r + 1 : ℕ) : ℤ)) := a4Exponent_nonneg _
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg hnonneg]
    push_cast
    ring
  rw [a4Term, a4Exponent, hexp]
  have hfirst :
      (n : ℤ) - 3 * (-((r + 1 : ℕ) : ℤ)) =
        (n : ℤ) + (3 * r + 2 : ℕ) + 1 := by
    push_cast
    ring
  have hsecond :
      (n : ℤ) - 3 * (-((r + 1 : ℕ) : ℤ)) - 1 =
        (n : ℤ) + (3 * r + 1 : ℕ) + 1 := by
    push_cast
    ring
  rw [hsecond, hfirst, gaussianZ_odd_center_symm, gaussianZ_odd_center_symm]

private theorem a4Alpha_block (q : ℂ) (n r : ℕ) :
    a4Alpha q (3 * r) * centeredGaussian q n (3 * r) +
        a4Alpha q (3 * r + 1) * centeredGaussian q n (3 * r + 1) +
        a4Alpha q (3 * r + 2) * centeredGaussian q n (3 * r + 2) =
      a4Term q n (r : ℤ) + a4Term q n (-((r + 1 : ℕ) : ℤ)) := by
  rw [a4Alpha_three_mul, a4Alpha_three_mul_add_one,
    a4Alpha_three_mul_add_two, a4Term_natCast, a4Term_negSucc]
  ring

private lemma sum_range_three_mul (f : ℕ → ℂ) (M : ℕ) :
    ∑ k ∈ Finset.range (3 * M), f k =
      ∑ r ∈ Finset.range M, (f (3 * r) + f (3 * r + 1) + f (3 * r + 2)) := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [show 3 * (M + 1) = 3 * M + 3 by ring,
        Finset.sum_range_add, ih, Finset.sum_range_succ]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      ring

private lemma sum_Icc_symmetric (f : ℤ → ℂ) (M : ℕ) :
    ∑ j ∈ Finset.Icc (-((M : ℕ) : ℤ)) (M : ℤ), f j =
      f 0 + ∑ r ∈ Finset.range M,
        (f ((r + 1 : ℕ) : ℤ) + f (-((r + 1 : ℕ) : ℤ))) := by
  induction M with
  | zero => simp
  | succ M ih =>
      have hset :
          Finset.Icc (-(((M + 1 : ℕ) : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
            insert (-((M + 1 : ℕ) : ℤ))
              (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        constructor
        · intro hj
          by_cases hleft : j = -((M + 1 : ℕ) : ℤ)
          · exact Or.inl hleft
          · right
            by_cases hright : j = ((M + 1 : ℕ) : ℤ)
            · exact Or.inl hright
            · exact Or.inr (by omega)
        · rintro (rfl | rfl | hj) <;> omega
      rw [hset, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ]
      · ring
      · simp only [Finset.mem_Icc]
        omega
      · simp only [Finset.mem_insert, Finset.mem_Icc, not_or]
        constructor <;> omega

private lemma sum_range_int_pair_shift (f : ℤ → ℂ) (M : ℕ) :
    ∑ r ∈ Finset.range (M + 1),
        (f (r : ℤ) + f (-((r + 1 : ℕ) : ℤ))) =
      f 0 + ∑ r ∈ Finset.range M,
        (f ((r + 1 : ℕ) : ℤ) + f (-((r + 1 : ℕ) : ℤ))) +
          f (-((M + 1 : ℕ) : ℤ)) := by
  rw [Finset.sum_add_distrib, Finset.sum_range_succ',
    Finset.sum_range_succ, Finset.sum_add_distrib]
  ring

private theorem a4Term_blocks_eq_finite (q : ℂ) (n : ℕ) :
    ∑ r ∈ Finset.range (n + 3),
        (a4Term q n (r : ℤ) + a4Term q n (-((r + 1 : ℕ) : ℤ))) =
      a4FiniteSum q n := by
  rw [show n + 3 = (n + 2) + 1 by omega, sum_range_int_pair_shift]
  have hsymmetric := sum_Icc_symmetric (a4Term q n) (n + 2)
  have hfinite :
      a4FiniteSum q n =
        a4Term q n 0 + ∑ r ∈ Finset.range (n + 2),
          (a4Term q n ((r + 1 : ℕ) : ℤ) +
            a4Term q n (-((r + 1 : ℕ) : ℤ))) := by
    unfold a4FiniteSum a4Range
    convert hsymmetric using 1 <;> (try rfl) <;> push_cast <;> ring
  rw [← hfinite]
  rw [a4Term_left_zero q n (-((n + 2 + 1 : ℕ) : ℤ)) (by omega)]
  ring

/-- The cleared-denominator finite A(4) polynomial. -/
private noncomputable def a4AlphaPolynomial (q : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), a4Alpha q k * centeredGaussian q n k

private theorem a4AlphaPolynomial_eq_pow (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    a4AlphaPolynomial q n = q ^ n := by
  have hsubset : Finset.range (n + 1) ⊆ Finset.range (3 * (n + 3)) := by
    intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  have hextend :
      (∑ k ∈ Finset.range (n + 1), a4Alpha q k * centeredGaussian q n k) =
        ∑ k ∈ Finset.range (3 * (n + 3)),
          a4Alpha q k * centeredGaussian q n k := by
    apply Finset.sum_subset hsubset
    intro k hkWide hkNarrow
    simp only [Finset.mem_range, not_lt] at hkNarrow
    rw [centeredGaussian_eq_zero_of_lt q n k (by omega), mul_zero]
  rw [a4AlphaPolynomial, hextend, sum_range_three_mul]
  calc
    _ = ∑ r ∈ Finset.range (n + 3),
          (a4Term q n (r : ℤ) + a4Term q n (-((r + 1 : ℕ) : ℤ))) := by
        apply Finset.sum_congr rfl
        intro r hr
        exact a4Alpha_block q n r
    _ = a4FiniteSum q n := a4Term_blocks_eq_finite q n
    _ = q ^ n := a4FiniteSum_eq_pow q hq n

private theorem centeredGaussian_eq_gaussianBinomial (q : ℂ) (n k : ℕ)
    (hk : k ≤ n) :
    centeredGaussian q n k =
      Upstream.gaussianBinomial q (2 * n + 1) (n - k) := by
  unfold centeredGaussian gaussianZ
  rw [RNotesQseries.PartII.Ch07.gBz_eq q (2 * n + 1)
      ((n : ℤ) - (k : ℤ)) (by omega) (by omega)]
  congr 1
  omega

private theorem finite_euler_shift_two (q : ℂ) (m : ℕ) :
    Upstream.finiteQPoch q q (m + 1) =
      (1 - q) * Upstream.finiteQPoch (q ^ 2) q m := by
  have h := finiteQPoch_add q q 1 m
  have hfirst : Upstream.finiteQPoch q q 1 = 1 - q := by
    simp [Upstream.finiteQPoch]
  have hparam : q * q ^ 1 = q ^ 2 := by ring
  rw [show m + 1 = 1 + m by omega, h, hfirst, hparam]

private noncomputable def a4BetaSum (q : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    a4Alpha q k /
      (Upstream.finiteQPoch q q (n - k) *
        Upstream.finiteQPoch (q ^ 2) q (n + k))

private theorem a4Beta_kernel_mul (q : ℂ) (hq : chapterDomain q)
    (n k : ℕ) (hk : k ≤ n) :
    Upstream.finiteQPoch (q ^ 2) q (2 * n) *
        (a4Alpha q k /
          (Upstream.finiteQPoch q q (n - k) *
            Upstream.finiteQPoch (q ^ 2) q (n + k))) =
      a4Alpha q k * centeredGaussian q n k := by
  have hleft := finiteEulerPochhammer_ne_zero q hq (n - k)
  have hright :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (q ^ 2) q (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
      hq (n + k)
  have hqOne : (1 - q : ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have : q = 1 := h.symm
    subst q
    norm_num [chapterDomain] at hq
  have hgauss :
      Upstream.gaussianBinomial q (2 * n + 1) (n - k) *
          Upstream.finiteQPoch q q (n - k) *
            Upstream.finiteQPoch q q (n + k + 1) =
        Upstream.finiteQPoch q q (2 * n + 1) := by
    have h := Upstream.gaussianBinomial_mul_finiteQPochhammer
      q (2 * n + 1) (n - k) (by omega)
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer,
      show 2 * n + 1 - (n - k) = n + k + 1 by omega] using h
  rw [finite_euler_shift_two q (n + k),
    finite_euler_shift_two q (2 * n)] at hgauss
  have hgauss' :
      Upstream.gaussianBinomial q (2 * n + 1) (n - k) *
          Upstream.finiteQPoch q q (n - k) *
            Upstream.finiteQPoch (q ^ 2) q (n + k) =
        Upstream.finiteQPoch (q ^ 2) q (2 * n) := by
    apply (mul_left_cancel₀ hqOne)
    linear_combination hgauss
  rw [centeredGaussian_eq_gaussianBinomial q n k hk, ← hgauss']
  field_simp [hleft, hright]

/-- Slater's A(4) finite Bailey relation, relative to `a=q`.  Its proof is
the odd-top q-Gosper recurrence above, not an imported table lookup. -/
theorem a4BaileyPair (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        a4Alpha q k /
          (Upstream.finiteQPoch q q (n - k) *
            Upstream.finiteQPoch (q ^ 2) q (n + k))) =
      q ^ n / Upstream.finiteQPoch (q ^ 2) q (2 * n) := by
  have hden :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (q ^ 2) q (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
      hq (2 * n)
  apply (eq_div_iff hden).2
  rw [mul_comm, Finset.mul_sum]
  calc
    _ = a4AlphaPolynomial q n := by
      unfold a4AlphaPolynomial
      apply Finset.sum_congr rfl
      intro k hk
      exact a4Beta_kernel_mul q hq n k (by simpa using hk)
    _ = q ^ n := a4AlphaPolynomial_eq_pow q hq n

/-- A uniform disk bound for A(4), used to justify the limiting Bailey
double series. -/
theorem norm_a4Alpha_le_two (q : ℂ) (hq : chapterDomain q) (k : ℕ) :
    ‖a4Alpha q k‖ ≤ 2 := by
  have hpow (m : ℕ) : ‖q ^ m‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  unfold a4Alpha
  split
  · exact (hpow _).trans (by norm_num)
  · calc
      ‖-q ^ (6 * (k / 3) ^ 2 + 4 * (k / 3)) -
          q ^ (6 * (k / 3) ^ 2 + 8 * (k / 3) + 2)‖ ≤
          ‖q ^ (6 * (k / 3) ^ 2 + 4 * (k / 3))‖ +
            ‖q ^ (6 * (k / 3) ^ 2 + 8 * (k / 3) + 2)‖ := by
            first | exact norm_add_le (-q ^ (6 * (k / 3) ^ 2 + 4 * (k / 3))) (-q ^ (6 * (k / 3) ^ 2 + 8 * (k / 3) + 2))
                  | (have hsimpa_aux := norm_add_le (-q ^ (6 * (k / 3) ^ 2 + 4 * (k / 3))) (-q ^ (6 * (k / 3) ^ 2 + 8 * (k / 3) + 2)); simp only [norm_neg] at hsimpa_aux; exact hsimpa_aux)
                  | (have hsimpa_aux := norm_add_le (-q ^ (6 * (k / 3) ^ 2 + 4 * (k / 3))) (-q ^ (6 * (k / 3) ^ 2 + 8 * (k / 3) + 2)); simp only [norm_neg] at hsimpa_aux ⊢; exact hsimpa_aux)
                  | (delta norm_neg; simpa only [norm_neg] using norm_add_le (-q ^ (6 * (k / 3) ^ 2 + 4 * (k / 3))) (-q ^ (6 * (k / 3) ^ 2 + 8 * (k / 3) + 2)))
                  | simpa only [norm_neg] using norm_add_le (-q ^ (6 * (k / 3) ^ 2 + 4 * (k / 3))) (-q ^ (6 * (k / 3) ^ 2 + 8 * (k / 3) + 2))
      _ ≤ 1 + 1 := add_le_add (hpow _) (hpow _)
      _ = 2 := by norm_num
  · exact (hpow _).trans (by norm_num)

end RNotes.PartII.Chapter03.Entry_3_5_6_Finite


