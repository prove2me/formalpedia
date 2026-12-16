-- Prove2me | Definitions.hex_dd.hex_74.Def_RNotes_PartII_Chapter06_Entry_6_3_15_Final
-- name    : RNotes_PartII_Chapter06_Entry_6_3_15_Final
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:03:16.765026+00:00
-- url     : https://prove2.me/theorems/dd743d8d-3cd2-544b-8372-8b0dd33b0552
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_15_Final
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_15_Final` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 18 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_15_Final of the rnote repository at ff7e780a.

import Definitions.hex_e7.hex_45.Def_RNotes_PartII_Chapter06_Entry_6_3_15_Products

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 6.3.15: the literal statement

Entry 6.3.9 (proved in `Entry_6_3_9_Proof`) is specialized at the two
parameters `a = -ω` and `a = -ω²`, where `ω` is a primitive cube root of
unity.  Both specializations have the same left series (the Entry 6.3.15
left series, by the cubic factorization in `Entry_6_3_15_Products`) and the
same Euler-product quotient.  Adding the two identities, the first theta rows
combine (residues of `n` modulo 3, grouped in blocks of six) into
`3 * firstRightSeries`, and the cubic rows combine termwise into
`-secondRightSeries`.  No real-part operation and no restriction to real `q`
is used; the domain is exactly `printedDomain q`, i.e. `‖q‖ < 1`.
-/
namespace RNotes.PartII.Chapter06.Entry_6_3_15_Final
open RNotes Filter Entry_6_3_15_Cube Entry_6_3_15_Analytic Entry_6_3_15_Products
open scoped BigOperators Topology

/-- The combined first-row summand from the two cubic-root specializations. -/
noncomputable def combTerm (q : ℂ) (n : ℕ) : ℂ :=
  (1 - omega3) * Entry_6_3_9.thetaTerm (-omega3) q n +
    (1 - omega3^2) * Entry_6_3_9.thetaTerm (-omega3^2) q n

theorem omega3_pow_three_mul (j r : ℕ) : omega3^(3*j+r) = omega3^r := by
  rw [pow_add, pow_mul, omega3_cube, one_pow, one_mul]

theorem omega3_sq_pow_three_mul (j r : ℕ) : (omega3^2)^(3*j+r) = (omega3^2)^r := by
  have h : (omega3^2)^3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, omega3_cube, one_pow]
  rw [pow_add, pow_mul, h, one_pow, one_mul]

/-- Coefficient of the combined summand. -/
theorem combTerm_eq (q : ℂ) (n : ℕ) :
    combTerm q n = ((1 - omega3) * omega3^n + (1 - omega3^2) * (omega3^2)^n) *
      q^(n*(n+1)/2) := by
  simp only [combTerm, Entry_6_3_9.thetaTerm, neg_neg]
  ring

theorem coeff0 (j : ℕ) :
    (1 - omega3) * omega3^(3*j+0) + (1 - omega3^2) * (omega3^2)^(3*j+0) = 3 := by
  rw [omega3_pow_three_mul, omega3_sq_pow_three_mul]
  linear_combination (-1 : ℂ) * omega3_poly

theorem coeff1 (j : ℕ) :
    (1 - omega3) * omega3^(3*j+1) + (1 - omega3^2) * (omega3^2)^(3*j+1) = 0 := by
  rw [omega3_pow_three_mul, omega3_sq_pow_three_mul]
  linear_combination (-omega3) * omega3_cube

theorem coeff2 (j : ℕ) :
    (1 - omega3) * omega3^(3*j+2) + (1 - omega3^2) * (omega3^2)^(3*j+2) = -3 := by
  rw [omega3_pow_three_mul, omega3_sq_pow_three_mul]
  linear_combination omega3_poly + (omega3 - 2 - omega3^3) * omega3_cube

theorem tri_eq (n e : ℕ) (h : n*(n+1) = 2*e) : n*(n+1)/2 = e := by
  rw [h, Nat.mul_div_cancel_left _ two_pos]

/-- A block of six consecutive combined summands is three first-row summands. -/
theorem block (q : ℂ) (m : ℕ) :
    combTerm q (6*m) + combTerm q (6*m+1) + combTerm q (6*m+2) + combTerm q (6*m+3) +
      combTerm q (6*m+4) + combTerm q (6*m+5) = 3 * Entry_6_3_15.firstRightTerm q m := by
  have hA : combTerm q (6*m) = 3 * q^(18*m^2+3*m) := by
    rw [combTerm_eq, show 6*m = 3*(2*m)+0 by ring, coeff0,
      tri_eq _ (18*m^2+3*m) (by ring)]
  have hB : combTerm q (6*m+1) = 0 := by
    rw [combTerm_eq, show 6*m+1 = 3*(2*m)+1 by ring, coeff1, zero_mul]
  have hC : combTerm q (6*m+2) = -3 * q^(18*m^2+3*m+(12*m+3)) := by
    rw [combTerm_eq, show 6*m+2 = 3*(2*m)+2 by ring, coeff2,
      tri_eq _ (18*m^2+3*m+(12*m+3)) (by ring)]
  have hD : combTerm q (6*m+3) = 3 * q^(18*m^2+3*m+(18*m+6)) := by
    rw [combTerm_eq, show 6*m+3 = 3*(2*m+1)+0 by ring, coeff0,
      tri_eq _ (18*m^2+3*m+(18*m+6)) (by ring)]
  have hE : combTerm q (6*m+4) = 0 := by
    rw [combTerm_eq, show 6*m+4 = 3*(2*m+1)+1 by ring, coeff1, zero_mul]
  have hF : combTerm q (6*m+5) = -3 * q^(18*m^2+3*m+(30*m+15)) := by
    rw [combTerm_eq, show 6*m+5 = 3*(2*m+1)+2 by ring, coeff2,
      tri_eq _ (18*m^2+3*m+(30*m+15)) (by ring)]
  rw [hA, hB, hC, hD, hE, hF]
  simp only [Entry_6_3_15.firstRightTerm, pow_add]
  ring

theorem finite_blocks (q : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range (6*N), combTerm q n) =
      ∑ n ∈ Finset.range N, 3 * Entry_6_3_15.firstRightTerm q n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 6*(N+1) = 6*N+5+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, ← block]
    ring

theorem firstRightTerm_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (Entry_6_3_15.firstRightTerm q) := by
  have h1 := Entry_6_3_15_Main.monomial_summable 1 q hq 0 (fun n => 18*n^2+3*n)
    (by intro n; (try dsimp); nlinarith)
  have h2 := Entry_6_3_15_Main.monomial_summable 1 q hq 0 (fun n => 18*n^2+3*n+(12*n+3))
    (by intro n; (try dsimp); nlinarith)
  have h3 := Entry_6_3_15_Main.monomial_summable 1 q hq 0 (fun n => 18*n^2+3*n+(18*n+6))
    (by intro n; (try dsimp); nlinarith)
  have h4 := Entry_6_3_15_Main.monomial_summable 1 q hq 0 (fun n => 18*n^2+3*n+(30*n+15))
    (by intro n; (try dsimp); nlinarith)
  apply (((h1.sub h2).add h3).sub h4).congr
  intro n
  simp only [Entry_6_3_15.firstRightTerm, pow_add, one_pow, one_mul]
  ring

theorem combTerm_summable (q : ℂ) (hq : ‖q‖ < 1) : Summable (combTerm q) :=
  ((Entry_6_3_9_Proof.thetaTerm_summable (-omega3) q hq).mul_left (1 - omega3)).add
    ((Entry_6_3_9_Proof.thetaTerm_summable (-omega3^2) q hq).mul_left (1 - omega3^2))

/-- The two first rows combine to three times the first right series. -/
theorem theta_combination (q : ℂ) (hq : ‖q‖ < 1) :
    (1 - omega3) * Entry_6_3_9.thetaSeries (-omega3) q +
      (1 - omega3^2) * Entry_6_3_9.thetaSeries (-omega3^2) q =
      3 * Entry_6_3_15.firstRightSeries q := by
  have hs : (1 - omega3) * Entry_6_3_9.thetaSeries (-omega3) q +
      (1 - omega3^2) * Entry_6_3_9.thetaSeries (-omega3^2) q = ∑' n, combTerm q n := by
    unfold Entry_6_3_9.thetaSeries combTerm
    rw [((Entry_6_3_9_Proof.thetaTerm_summable (-omega3) q hq).mul_left _).tsum_add
      ((Entry_6_3_9_Proof.thetaTerm_summable (-omega3^2) q hq).mul_left _),
      tsum_mul_left, tsum_mul_left]
  rw [hs]
  have hsub : Tendsto (fun n : ℕ => 6*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 6*n; omega) tendsto_id
  have ht := (combTerm_summable q hq).hasSum.tendsto_sum_nat.comp hsub
  have hp := ((firstRightTerm_summable q hq).hasSum.mul_left 3).tendsto_sum_nat
  unfold Entry_6_3_15.firstRightSeries
  rw [← tsum_mul_left]
  rw [← ((firstRightTerm_summable q hq).hasSum.mul_left 3).tsum_eq] at hp
  apply tendsto_nhds_unique ht
  exact hp.congr' (Filter.Eventually.of_forall fun N => (finite_blocks q N).symm)

/-- The two cubic rows combine termwise to minus the second right summand. -/
theorem cubic_pair (q : ℂ) (n : ℕ) :
    omega3 * Entry_6_3_9.cubicTerm (-omega3) q n +
      omega3^2 * Entry_6_3_9.cubicTerm (-omega3^2) q n =
      -Entry_6_3_15.secondRightTerm q n := by
  have h1 : (-omega3)^(3*n) = (-1 : ℂ)^n := by
    rw [pow_mul]; congr 1; linear_combination (-1 : ℂ) * omega3_cube
  have h2 : (-omega3^2)^(3*n) = (-1 : ℂ)^n := by
    rw [pow_mul]; congr 1; linear_combination (-(omega3^3) - 1) * omega3_cube
  simp only [Entry_6_3_9.cubicTerm, Entry_6_3_15.secondRightTerm, h1, h2]
  linear_combination (-1 : ℂ)^n * q^(3*n^2+2*n) * (1 + q^(2*n+1)) * omega3_poly +
    (-1 : ℂ)^n * q^(3*n^2+2*n) * q^(2*n+1) * omega3 * omega3_cube

theorem cubic_combination (q : ℂ) (hq : ‖q‖ < 1) :
    omega3 * Entry_6_3_9.cubicSeries (-omega3) q +
      omega3^2 * Entry_6_3_9.cubicSeries (-omega3^2) q =
      -Entry_6_3_15.secondRightSeries q := by
  unfold Entry_6_3_9.cubicSeries Entry_6_3_15.secondRightSeries
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← ((Entry_6_3_9_Proof.cubicTerm_summable (-omega3) q hq).mul_left _).tsum_add
      ((Entry_6_3_9_Proof.cubicTerm_summable (-omega3^2) q hq).mul_left _),
    ← tsum_neg]
  exact tsum_congr (cubic_pair q)

theorem leftSeries_first (q : ℂ) (hq : ‖q‖ < 1) :
    Entry_6_3_9.leftSeries (-omega3) q = Entry_6_3_15.leftSeries q := by
  unfold Entry_6_3_9.leftSeries Entry_6_3_15.leftSeries
  exact tsum_congr (leftTerm_first q hq)

theorem leftSeries_second (q : ℂ) (hq : ‖q‖ < 1) :
    Entry_6_3_9.leftSeries (-omega3^2) q = Entry_6_3_15.leftSeries q := by
  unfold Entry_6_3_9.leftSeries Entry_6_3_15.leftSeries
  exact tsum_congr (leftTerm_second q hq)

/-- Entry 6.3.15, literal statement, on the source's printed domain `‖q‖ < 1`. -/
theorem entry_6_3_15 (q : ℂ) (h : Entry_6_3_15.printedDomain q) :
    Entry_6_3_15.literalStatement q := by
  have hq : ‖q‖ < 1 := h
  have hn1 : ‖-omega3‖ = 1 := by simpa using omega3_norm
  have hn2 : ‖-omega3^2‖ = 1 := by simp [norm_pow, omega3_norm]
  have e1 := Entry_6_3_9_Proof.entry (-omega3) q ⟨hq, neg_ne_zero.mpr omega3_ne_zero⟩
    (unit_admissible _ q hn1 hq)
  have e2 := Entry_6_3_9_Proof.entry (-omega3^2) q
    ⟨hq, neg_ne_zero.mpr (pow_ne_zero 2 omega3_ne_zero)⟩ (unit_admissible _ q hn2 hq)
  have hc := correction_factor q hq
  have hc2 : oddProduct q / Entry_6_3_9_Proof.clearingProduct (-omega3^2) q =
      Entry_6_3_15.rightProductFactor q := by rw [clearing_symm]; exact hc
  unfold oddProduct Entry_6_3_9_Proof.clearingProduct at hc hc2
  unfold Entry_6_3_9.literalStatement at e1 e2
  rw [mul_div_assoc, hc, leftSeries_first q hq] at e1
  rw [mul_div_assoc, hc2, leftSeries_second q hq] at e2
  have ht := theta_combination q hq
  have hs := cubic_combination q hq
  unfold Entry_6_3_15.literalStatement
  linear_combination (1/2 : ℂ) * e1 + (1/2 : ℂ) * e2 + (1/2 : ℂ) * ht +
    (1/2 : ℂ) * Entry_6_3_15.rightProductFactor q * hs

end RNotes.PartII.Chapter06.Entry_6_3_15_Final


