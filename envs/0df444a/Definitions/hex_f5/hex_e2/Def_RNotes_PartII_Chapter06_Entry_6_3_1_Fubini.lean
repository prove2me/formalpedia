-- Prove2me | Definitions.hex_f5.hex_e2.Def_RNotes_PartII_Chapter06_Entry_6_3_1_Fubini
-- name    : RNotes_PartII_Chapter06_Entry_6_3_1_Fubini
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:45:31.716479+00:00
-- url     : https://prove2.me/theorems/f5e2929e-37b3-5d23-83df-c25baf4981f8
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_1_Fubini
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_1_Fubini` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 25 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_1_Fubini of the rnote repository at ff7e780a.

import Definitions.hex_8e.hex_a9.Def_RNotes_PartII_Chapter06_Entry_6_3_1_Coefficients
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Absolute regrouping for Entry 6.3.1

Euler expansion of the shifted `b`-product turns both sides of the corrected
identity into absolutely summable double series.  Columns of the left double
series are the normalized coefficients proved in the companion recurrence
file.  Antidiagonals of the right double series give the finite convolution
in the explicit coefficient.
-/

namespace RNotes.PartII.Chapter06.Entry_6_3_1_Fubini

open RNotes
open Filter
open scoped Topology BigOperators
open Entry_6_3_1_Coefficients

/-- The denominator-free left summand after multiplication by both infinite
lower products. -/
noncomputable def leftCorrectedTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  q ^ n * shiftedTail a q n * shiftedTail b q n

noncomputable def leftCorrectedSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, leftCorrectedTerm a b q n

/-- The first partial-theta branch in the source. -/
noncomputable def firstTerm (a b q : ℂ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ (m + 1) * a⁻¹ ^ (m + 1) * b ^ m *
    q ^ RNotesQseries.triangular m

noncomputable def firstSeries (a b q : ℂ) : ℂ :=
  ∑' m : ℕ, firstTerm a b q m

/-- The second branch after its finite `(-b*q;q)_m` denominator has been
absorbed into the shifted infinite tail. -/
noncomputable def secondCorrectedTerm (a b q : ℂ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * a⁻¹ ^ m * b ^ m *
    q ^ RNotesQseries.triangular m * shiftedTail b q m

noncomputable def secondCorrectedSeries (a b q : ℂ) : ℂ :=
  ∑' m : ℕ, secondCorrectedTerm a b q m

/-- Pole-safe form of Entry 6.3.1 after multiplication by
`(-a*q;q)_infinity (-b*q;q)_infinity`. -/
noncomputable def correctedStatement (a b q : ℂ) : Prop :=
  leftCorrectedSeries a b q =
    firstSeries a b q +
      (1 + a⁻¹) * shiftedTail a q 0 * secondCorrectedSeries a b q

/-! ## The left double series -/

/-- Expand only the shifted `b`-tail in the corrected left summand. -/
noncomputable def leftDoubleTerm (a b q : ℂ) (n m : ℕ) : ℂ :=
  q ^ n * shiftedTail a q n *
    Chapter01.Entry_1_4_6.eulerParameterTerm q (b * q ^ n) m

/-- Moving the mixed q-power into the first index exposes the geometric tail
coefficient. -/
theorem leftDoubleTerm_rearrange (a b q : ℂ) (n m : ℕ) :
    leftDoubleTerm a b q n m =
      Chapter01.Entry_1_4_6.eulerParameterTerm q b m *
        (q ^ ((m + 1) * n) * shiftedTail a q n) := by
  unfold leftDoubleTerm Chapter01.Entry_1_4_6.eulerParameterTerm
  rw [mul_pow]
  have hpower : q ^ ((m + 1) * n) = q ^ n * (q ^ n) ^ m := by
    rw [← pow_mul, Nat.add_mul, one_mul, pow_add]
    ring
  rw [hpower]
  ring

/-- The left double series is absolutely summable for arbitrary `a,b`. -/
theorem leftDoubleTerm_summable (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (Function.uncurry (leftDoubleTerm a b q)) := by
  obtain ⟨C, hC0, hC⟩ := exists_shiftedTail_norm_bound a q hq
  have hgeom : Summable (fun n : ℕ => C * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  have heuler := Chapter01.Entry_1_4_8.eulerParameterSeries_summable q b hq
  have hmajor : Summable (fun p : ℕ × ℕ =>
      (C * ‖q‖ ^ p.1) *
        ‖Chapter01.Entry_1_4_6.eulerParameterTerm q b p.2‖) :=
    hgeom.mul_of_nonneg heuler.norm
      (fun n => mul_nonneg hC0 (pow_nonneg (norm_nonneg q) n))
      (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  rw [Function.uncurry_apply_pair, leftDoubleTerm_rearrange, norm_mul,
    norm_mul, norm_pow]
  have hcross : ‖q‖ ^ (m * n) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  have hqmn : ‖q‖ ^ ((m + 1) * n) = ‖q‖ ^ n * ‖q‖ ^ (m * n) := by
    rw [Nat.add_mul, one_mul, pow_add]
    ring
  rw [hqmn]
  calc
    ‖Chapter01.Entry_1_4_6.eulerParameterTerm q b m‖ *
        (‖q‖ ^ n * ‖q‖ ^ (m * n) * ‖shiftedTail a q n‖) ≤
      ‖Chapter01.Entry_1_4_6.eulerParameterTerm q b m‖ *
        (‖q‖ ^ n * 1 * C) := by
      gcongr
      exact hC n
    _ = (C * ‖q‖ ^ n) *
        ‖Chapter01.Entry_1_4_6.eulerParameterTerm q b m‖ := by ring

/-- Euler's series evaluates each row to the shifted `b`-tail. -/
theorem leftDouble_row (a b q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    (∑' m : ℕ, leftDoubleTerm a b q n m) =
      leftCorrectedTerm a b q n := by
  have hparameter : -(b * q ^ n) * q = (-b * q) * q ^ n := by ring
  calc
    (∑' m : ℕ, leftDoubleTerm a b q n m) =
        q ^ n * shiftedTail a q n *
          Chapter01.Entry_1_4_6.eulerParameterSeries q (b * q ^ n) := by
      change (∑' m : ℕ, q ^ n * shiftedTail a q n *
        Chapter01.Entry_1_4_6.eulerParameterTerm q (b * q ^ n) m) = _
      rw [Chapter01.Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = q ^ n * shiftedTail a q n *
          qPochhammerInfinity (-(b * q ^ n) * q) q := by
      rw [Chapter01.Entry_1_4_6.eulerParameterSeries_eq_product
        q (b * q ^ n) hq]
    _ = leftCorrectedTerm a b q n := by
      rw [hparameter]
      rfl

/-- A left column is `b^m q^triangular(m)` times the normalized recurrence
coefficient. -/
theorem leftDouble_column (a b q : ℂ) (m : ℕ) :
    (∑' n : ℕ, leftDoubleTerm a b q n m) =
      b ^ m * q ^ RNotesQseries.triangular m *
        normalizedCoefficient a q m := by
  calc
    (∑' n : ℕ, leftDoubleTerm a b q n m) =
        Chapter01.Entry_1_4_6.eulerParameterTerm q b m *
          geometricTailSum a q (m + 1) := by
      rw [geometricTailSum, ← tsum_mul_left]
      exact tsum_congr (leftDoubleTerm_rearrange a b q · m)
    _ = b ^ m * q ^ RNotesQseries.triangular m *
          normalizedCoefficient a q m := by
      unfold Chapter01.Entry_1_4_6.eulerParameterTerm normalizedCoefficient
      ring

/-- Regrouping the absolutely summable left double series by columns. -/
theorem leftCorrectedSeries_eq_coefficients (a b q : ℂ) (hq : ‖q‖ < 1) :
    leftCorrectedSeries a b q =
      ∑' m : ℕ, b ^ m * q ^ RNotesQseries.triangular m *
        normalizedCoefficient a q m := by
  have hd := leftDoubleTerm_summable a b q hq
  calc
    leftCorrectedSeries a b q =
        ∑' n : ℕ, ∑' m : ℕ, leftDoubleTerm a b q n m := by
      rw [leftCorrectedSeries]
      exact tsum_congr fun n => (leftDouble_row a b q hq n).symm
    _ = ∑' m : ℕ, ∑' n : ℕ, leftDoubleTerm a b q n m :=
      hd.tsum_comm.symm
    _ = ∑' m : ℕ, b ^ m * q ^ RNotesQseries.triangular m *
        normalizedCoefficient a q m :=
      tsum_congr (leftDouble_column a b q)

/-- Absolute summability of the normalized coefficient expansion follows
from the left double series. -/
theorem coefficientTerm_summable (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun m : ℕ =>
      b ^ m * q ^ RNotesQseries.triangular m *
        normalizedCoefficient a q m) := by
  have hcolumns := (leftDoubleTerm_summable a b q hq).prod_symm.prod
  exact hcolumns.congr (leftDouble_column a b q)

/-! ## The right double series -/

/-- The partial-theta factor before expanding its shifted `b`-tail. -/
noncomputable def rightAxisTerm (a b q : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * a⁻¹ ^ k * b ^ k *
    q ^ RNotesQseries.triangular k

/-- Euler expansion of the tail in the second corrected branch. -/
noncomputable def rightDoubleTerm (a b q : ℂ) (k r : ℕ) : ℂ :=
  rightAxisTerm a b q k *
    Chapter01.Entry_1_4_6.eulerParameterTerm q (b * q ^ k) r

/-- The mixed power is the only interaction between the two right axes. -/
theorem rightDoubleTerm_rearrange (a b q : ℂ) (k r : ℕ) :
    rightDoubleTerm a b q k r =
      rightAxisTerm a b q k *
        Chapter01.Entry_1_4_6.eulerParameterTerm q b r * q ^ (k * r) := by
  unfold rightDoubleTerm Chapter01.Entry_1_4_6.eulerParameterTerm
  rw [mul_pow]
  ring

/-- The unshifted right axis is an entire partial-theta series. -/
theorem rightAxisTerm_summable (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (rightAxisTerm a b q) := by
  have hmajor := Chapter01.EntirePochSeries.summable_pow_mul_triangular
    ‖a⁻¹ * b‖ q (norm_nonneg _) hq
  apply hmajor.of_norm_bounded
  intro k
  rw [rightAxisTerm, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_pow, norm_pow, norm_neg, norm_one, one_pow]
  rw [norm_mul a⁻¹ b]
  change 1 * ‖a⁻¹‖ ^ k * ‖b‖ ^ k *
      ‖q‖ ^ RNotesQseries.triangular k ≤
    (‖a⁻¹‖ * ‖b‖) ^ k * ‖q‖ ^ RNotesQseries.triangular k
  rw [mul_pow]
  simp only [one_mul]
  exact le_rfl

/-- The right double series is absolutely summable. -/
theorem rightDoubleTerm_summable (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (Function.uncurry (rightDoubleTerm a b q)) := by
  have haxis := rightAxisTerm_summable a b q hq
  have heuler := Chapter01.Entry_1_4_8.eulerParameterSeries_summable q b hq
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖rightAxisTerm a b q p.1‖ *
        ‖Chapter01.Entry_1_4_6.eulerParameterTerm q b p.2‖) :=
    haxis.norm.mul_of_nonneg heuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨k, r⟩
  rw [Function.uncurry_apply_pair, rightDoubleTerm_rearrange,
    norm_mul, norm_mul, norm_pow]
  have hcross : ‖q‖ ^ (k * r) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hcross
    (mul_nonneg (norm_nonneg (rightAxisTerm a b q k))
      (norm_nonneg (Chapter01.Entry_1_4_6.eulerParameterTerm q b r)))

/-- Rows recover the second corrected partial-theta series. -/
theorem rightDouble_row (a b q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    (∑' r : ℕ, rightDoubleTerm a b q k r) =
      secondCorrectedTerm a b q k := by
  have hparameter : -(b * q ^ k) * q = (-b * q) * q ^ k := by ring
  calc
    (∑' r : ℕ, rightDoubleTerm a b q k r) =
        rightAxisTerm a b q k *
          Chapter01.Entry_1_4_6.eulerParameterSeries q (b * q ^ k) := by
      change (∑' r : ℕ, rightAxisTerm a b q k *
        Chapter01.Entry_1_4_6.eulerParameterTerm q (b * q ^ k) r) = _
      rw [Chapter01.Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = rightAxisTerm a b q k *
          qPochhammerInfinity (-(b * q ^ k) * q) q := by
      rw [Chapter01.Entry_1_4_6.eulerParameterSeries_eq_product
        q (b * q ^ k) hq]
    _ = secondCorrectedTerm a b q k := by
      rw [hparameter]
      rfl

/-- One right antidiagonal is the finite convolution of the explicit
coefficient. -/
theorem rightDouble_antidiagonal (a b q : ℂ) (m : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      rightDoubleTerm a b q p.1 p.2) =
      b ^ m * q ^ RNotesQseries.triangular m *
        finiteConvolution a q m := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    finiteConvolution, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hdegree : k + (m - k) = m := Nat.add_sub_of_le hkm
  have htri := Chapter01.Entry_1_7_1.triangular_add k (m - k)
  rw [hdegree] at htri
  have hbpow : b ^ k * b ^ (m - k) = b ^ m := by
    rw [← pow_add, hdegree]
  have hqmix : (q ^ k) ^ (m - k) = q ^ (k * (m - k)) := by
    rw [pow_mul]
  have hqpow :
      q ^ RNotesQseries.triangular k *
          q ^ RNotesQseries.triangular (m - k) *
          q ^ (k * (m - k)) =
        q ^ RNotesQseries.triangular m := by
    rw [← pow_add, ← pow_add, ← htri]
  unfold rightDoubleTerm rightAxisTerm
  unfold Chapter01.Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, hqmix]
  calc
    (-1 : ℂ) ^ k * a⁻¹ ^ k * b ^ k *
          q ^ RNotesQseries.triangular k *
        (b ^ (m - k) * q ^ (k * (m - k)) *
            q ^ RNotesQseries.triangular (m - k) /
          RNotes.Upstream.finiteQPoch q q (m - k)) =
      (b ^ k * b ^ (m - k)) *
        (q ^ RNotesQseries.triangular k *
          q ^ RNotesQseries.triangular (m - k) *
          q ^ (k * (m - k))) *
        ((-1 : ℂ) ^ k * a⁻¹ ^ k /
          RNotes.Upstream.finiteQPoch q q (m - k)) := by ring
    _ = b ^ m * q ^ RNotesQseries.triangular m *
        ((-1 : ℂ) ^ k * a⁻¹ ^ k /
          RNotes.Upstream.finiteQPoch q q (m - k)) := by
      rw [hbpow, hqpow]

set_option maxHeartbeats 600000 in
/-- The antidiagonal coefficient sequence is summable. -/
theorem convolutionTerm_summable (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun m : ℕ =>
      b ^ m * q ^ RNotesQseries.triangular m *
        finiteConvolution a q m) := by
  let e : (Σ m : ℕ, Finset.HasAntidiagonal.antidiagonal m) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hd := rightDoubleTerm_summable a b q hq
  have hsigma : Summable (fun x : Σ m : ℕ, Finset.HasAntidiagonal.antidiagonal m =>
      Function.uncurry (rightDoubleTerm a b q) (x.2 : ℕ × ℕ)) :=
    e.summable_iff.mpr hd
  have houter : Summable (fun m : ℕ =>
      ∑' p : Finset.HasAntidiagonal.antidiagonal m,
        Function.uncurry (rightDoubleTerm a b q) (p : ℕ × ℕ)) :=
    hsigma.sigma' fun _ => (hasSum_fintype _).summable
  apply houter.congr
  intro m
  calc
    (∑' p : Finset.HasAntidiagonal.antidiagonal m,
        Function.uncurry (rightDoubleTerm a b q) (p : ℕ × ℕ)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        rightDoubleTerm a b q p.1 p.2 := by
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal m)
        (Function.uncurry (rightDoubleTerm a b q))
    _ = b ^ m * q ^ RNotesQseries.triangular m *
        finiteConvolution a q m := rightDouble_antidiagonal a b q m

/-- Regrouping the right double series identifies the corrected second
branch with the convolution coefficient series. -/
theorem secondCorrectedSeries_eq_convolution (a b q : ℂ) (hq : ‖q‖ < 1) :
    secondCorrectedSeries a b q =
      ∑' m : ℕ, b ^ m * q ^ RNotesQseries.triangular m *
        finiteConvolution a q m := by
  have hd := rightDoubleTerm_summable a b q hq
  calc
    secondCorrectedSeries a b q =
        ∑' k : ℕ, ∑' r : ℕ, rightDoubleTerm a b q k r := by
      rw [secondCorrectedSeries]
      exact tsum_congr fun k => (rightDouble_row a b q hq k).symm
    _ = ∑' p : ℕ × ℕ, Function.uncurry (rightDoubleTerm a b q) p := by
      exact hd.hasSum.prod_fiberwise
        (fun k => (hd.prod_factor k).hasSum) |>.tsum_eq
    _ = ∑' m : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        Function.uncurry (rightDoubleTerm a b q) p :=
      Chapter01.Entry_1_7_3.tsum_prod_eq_tsum_antidiagonal _ hd
    _ = ∑' m : ℕ, b ^ m * q ^ RNotesQseries.triangular m *
        finiteConvolution a q m := by
      exact tsum_congr fun m => rightDouble_antidiagonal a b q m

/-! ## Assembly -/

theorem firstTerm_summable (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (firstTerm a b q) := by
  have hbase := Chapter01.EntirePochSeries.summable_pow_mul_triangular
    ‖a⁻¹ * b‖ q (norm_nonneg _) hq
  have hmajor : Summable (fun m : ℕ =>
      ‖a⁻¹‖ * (‖a⁻¹ * b‖ ^ m *
        ‖q ^ RNotesQseries.triangular m‖)) :=
    hbase.mul_left ‖a⁻¹‖
  apply hmajor.of_norm_bounded
  intro m
  simp only [firstTerm, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    norm_inv]
  rw [mul_pow, pow_succ]
  ring_nf
  exact le_rfl

/-- Coefficientwise equality plus absolute regrouping proves the pole-safe
identity. -/
theorem correctedIdentity (a b q : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    correctedStatement a b q := by
  have hfirst := firstTerm_summable a b q hq
  have hconv := convolutionTerm_summable a b q hq
  rw [correctedStatement, leftCorrectedSeries_eq_coefficients a b q hq,
    firstSeries, secondCorrectedSeries_eq_convolution a b q hq]
  calc
    (∑' m : ℕ, b ^ m * q ^ RNotesQseries.triangular m *
        normalizedCoefficient a q m) =
      ∑' m : ℕ, b ^ m * q ^ RNotesQseries.triangular m *
        explicitCoefficient a q m := by
      apply tsum_congr
      intro m
      rw [normalizedCoefficient_eq_explicit a q hq ha m]
    _ = ∑' m : ℕ,
        (firstTerm a b q m +
          (1 + a⁻¹) * shiftedTail a q 0 *
            (b ^ m * q ^ RNotesQseries.triangular m *
              finiteConvolution a q m)) := by
      apply tsum_congr
      intro m
      unfold explicitCoefficient firstTerm
      ring
    _ = (∑' m : ℕ, firstTerm a b q m) +
        ∑' m : ℕ, (1 + a⁻¹) * shiftedTail a q 0 *
          (b ^ m * q ^ RNotesQseries.triangular m *
            finiteConvolution a q m) :=
      hfirst.tsum_add (hconv.mul_left ((1 + a⁻¹) * shiftedTail a q 0))
    _ = (∑' m : ℕ, firstTerm a b q m) +
        (1 + a⁻¹) * shiftedTail a q 0 *
          ∑' m : ℕ, b ^ m * q ^ RNotesQseries.triangular m *
            finiteConvolution a q m := by
      rw [tsum_mul_left]

end RNotes.PartII.Chapter06.Entry_6_3_1_Fubini


