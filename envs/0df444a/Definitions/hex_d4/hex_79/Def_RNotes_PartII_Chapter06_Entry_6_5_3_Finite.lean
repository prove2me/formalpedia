-- Prove2me | Definitions.hex_d4.hex_79.Def_RNotes_PartII_Chapter06_Entry_6_5_3_Finite
-- name    : RNotes_PartII_Chapter06_Entry_6_5_3_Finite
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:47:23.100583+00:00
-- url     : https://prove2.me/theorems/d47964ef-7ee7-5c01-930b-8ecc5d4eb2a0
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_5_3_Finite
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_5_3_Finite` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 17 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_5_3_Finite of the rnote repository at ff7e780a.

import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# The finite triangular identity used in Entry 6.5.3

Andrews--Berndt, Lost Notebook Part II, printed p.140 / PDF148,
Lemma 6.5.2. Both finite rows satisfy the same first-order recurrence.
All denominators here depend only on the base, so the open disk suffices.
-/
namespace RNotes.PartII.Chapter06.Entry_6_5_3_Finite
open RNotes
open scoped BigOperators

/-- The three finite products separating the positive exponents into parity classes. -/
noncomputable def P (q : ℂ) (n : ℕ) := Upstream.finiteQPoch q q n
/-- The product over positive even powers supplies the triangular convolution denominators. -/
noncomputable def D (q : ℂ) (n : ℕ) := Upstream.finiteQPoch (q^2) (q^2) n
/-- The product over positive odd powers multiplies the alternating prefix. -/
noncomputable def O (q : ℂ) (n : ℕ) := Upstream.finiteQPoch q (q^2) n

/-- Positive powers of a disk base cannot produce a zero Euler factor. -/
theorem P_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) : P q n ≠ 0 :=
  finiteQPoch_ne_zero_of_norm_lt_one q q hq hq n

/-- The even Euler denominator is nonzero since the squared base is also inside the disk. -/
theorem D_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) : D q n ≠ 0 := by
  have h : ‖q^2‖ < 1 := by simpa [norm_pow] using pow_lt_one₀ (norm_nonneg q) hq (by norm_num : 2 ≠ 0)
  exact finiteQPoch_ne_zero_of_norm_lt_one _ _ h h n

/-- Appending the next positive exponent gives the Euler prefix recurrence. -/
theorem P_succ (q : ℂ) (n : ℕ) : P q (n+1) = P q n*(1-q^(n+1)) := by
  simp only [P, Upstream.finiteQPoch_succ, pow_succ]; ring

/-- Appending the next even exponent gives the even-prefix recurrence. -/
theorem D_succ (q : ℂ) (n : ℕ) : D q (n+1) = D q n*(1-q^(2*n+2)) := by
  simp only [D, Upstream.finiteQPoch_succ, ← pow_mul]
  rw [← pow_add]
  congr 2; ring

/-- Appending the next odd exponent gives the odd-prefix recurrence. -/
theorem O_succ (q : ℂ) (n : ℕ) : O q (n+1) = O q n*(1-q^(2*n+1)) := by
  simp only [O, Upstream.finiteQPoch_succ, ← pow_mul]
  rw [← pow_succ']

/-- Pairing consecutive factors gives the finite odd/even Euler factorization. -/
theorem even_split (q : ℂ) (m : ℕ) : P q (2*m) = O q m*D q m := by
  induction m with
  | zero => simp [P, O, D, Upstream.finiteQPoch]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega, P_succ, P_succ, ih, O_succ, D_succ]
    ring

/-- The alternating Euler prefix multiplied by its odd-factor product. -/
noncomputable def A (q : ℂ) (m : ℕ) : ℂ :=
  O q m * ∑ j ∈ Finset.range (2*m+1), (-1:ℂ)^j/P q j

/-- The finite triangular convolution of the square-exponent lane. -/
noncomputable def term (q : ℂ) (m j : ℕ) : ℂ := (-1:ℂ)^j*q^(j^2)/D q (m-j)
/-- Summation over the complete finite triangle includes both boundary indices. -/
noncomputable def B (q : ℂ) (m : ℕ) : ℂ := ∑ j ∈ Finset.range (m+1), term q m j

/-- Adding two alternating prefix terms produces the inhomogeneous term in (6.5.12). -/
theorem A_succ (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    A q (m+1) = (1-q^(2*m+1))*A q m + q^(2*m+2)/D q (m+1) := by
  have hP := P_ne_zero q hq (2*m+1)
  have hP' := P_ne_zero q hq (2*m+2)
  have hD := D_ne_zero q hq (m+1)
  have hsplit := even_split q (m+1)
  have hs := P_succ q (2*m+1)
  have hsign : (-1:ℂ)^(2*m+1) = -1 := by simp [pow_add, pow_mul]
  have hsign' : (-1:ℂ)^(2*m+2) = 1 := by simp [pow_add, pow_mul]
  unfold A
  rw [show 2*(m+1)+1=(2*m+1)+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
  rw [show 2*m+1+1=2*m+2 by omega, hsign, hsign', O_succ]
  have he : O q m*(1-q^(2*m+1))*(-1/P q (2*m+1)+1/P q (2*m+2)) =
      q^(2*m+2)/D q (m+1) := by
    rw [show 2*(m+1)=2*m+2 by omega, O_succ] at hsplit
    rw [show 2*m+1+1=2*m+2 by omega] at hs
    field_simp [hP, hP', hD]
    linear_combination -(P q (2*m+1)-P q (2*m+2))*hsplit - P q (2*m+2)*hs
  linear_combination he

/-- Moving one denominator index accounts for the difference of consecutive triangular rows. -/
theorem term_previous (q : ℂ) (hq : ‖q‖ < 1) (m j : ℕ) (hj : j ≤ m) :
    term q m j = (1-q^(2*(m+1-j)))*term q (m+1) j := by
  have hd := D_ne_zero q hq (m-j)
  have hd' := D_ne_zero q hq (m+1-j)
  have hs := D_succ q (m-j)
  rw [show m-j+1=m+1-j by omega, show 2*(m-j)+2=2*(m+1-j) by omega] at hs
  unfold term
  field_simp
  rw [hs]
  ring

/-- After removing the zeroth term, the difference row is a shifted copy of the previous row. -/
theorem term_difference_shift (q : ℂ) (m j : ℕ) (hj : j ≤ m) :
    q^(2*(m+1-(j+1)))*term q (m+1) (j+1) = -q^(2*m+1)*term q m j := by
  unfold term
  rw [show m+1-(j+1)=m-j by omega, pow_succ, ← mul_div_assoc, ← mul_div_assoc]
  have he : 2*(m-j)+(j+1)^2=2*m+1+j^2 := by
    have h : m-j+j=m := Nat.sub_add_cancel hj
    nlinarith
  rw [show q^(2*(m-j))*(((-1:ℂ)^j*(-1))*q^((j+1)^2)) =
    -((-1:ℂ)^j)*(q^(2*(m-j))*q^((j+1)^2)) by ring, ← pow_add, he, pow_add]
  ring

/-- The source's second recurrence (6.5.13), obtained by a finite index shift. -/
theorem B_succ (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    B q (m+1) = (1-q^(2*m+1))*B q m + q^(2*m+2)/D q (m+1) := by
  have hp : B q m = ∑ j ∈ Finset.range (m+2), (1-q^(2*(m+1-j)))*term q (m+1) j := by
    rw [show m+2=(m+1)+1 by omega, Finset.sum_range_succ]
    simp only [Nat.sub_self, mul_zero, pow_zero, sub_self, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    exact term_previous q hq m j (by simpa only [Finset.mem_range] using Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hd : B q (m+1)-B q m = ∑ j ∈ Finset.range (m+2), q^(2*(m+1-j))*term q (m+1) j := by
    rw [hp, B, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [show m+2=(m+1)+1 by omega, Finset.sum_range_succ'] at hd
  have hsum : (∑ j ∈ Finset.range (m+1), q^(2*(m+1-(j+1)))*term q (m+1) (j+1)) =
      -q^(2*m+1)*B q m := by
    rw [B, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact term_difference_shift q m j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [hsum] at hd
  simp only [term, Nat.sub_zero, pow_zero, one_mul] at hd
  rw [show 2*(m+1)=2*m+2 by omega] at hd
  linear_combination hd

/-- Lemma 6.5.2: equality follows from the common initial value and recurrence. -/
theorem triangular_identity (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    O q m*(∑ j ∈ Finset.range (2*m+1), (-1:ℂ)^j/P q j) =
      ∑ j ∈ Finset.range (m+1), (-1:ℂ)^j*q^(j^2)/D q (m-j) := by
  change A q m = B q m
  induction m with
  | zero => simp [A, B, term, O, P, D, Upstream.finiteQPoch]
  | succ m ih => rw [A_succ q hq, B_succ q hq, ih]

end RNotes.PartII.Chapter06.Entry_6_5_3_Finite


