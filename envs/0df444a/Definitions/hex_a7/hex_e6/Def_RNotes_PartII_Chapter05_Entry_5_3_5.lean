-- Prove2me | Definitions.hex_a7.hex_e6.Def_RNotes_PartII_Chapter05_Entry_5_3_5
-- name    : RNotes_PartII_Chapter05_Entry_5_3_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T02:06:10.420927+00:00
-- url     : https://prove2.me/theorems/a7e6bd2d-38a0-5797-9851-ee284ef6fc63
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_3_5
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_3_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 25 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_3_5 of the rnote repository at 10f18208.

import Definitions.hex_dc.hex_9a.Def_RNotes_PartII_Chapter05_Entry_5_3_1_Limit
import Definitions.hex_17.hex_46.Def_RNotes_PartII_Chapter02_Entry_2_3_1

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 5.3.5

The source specializes the Section 5.2 Bailey identity at `x=a`,
`rho₁=-q`, and `rho₂→∞`.  We reuse the finite Bailey pair from Entry
5.3.1 and specialize the source-neutral homogeneous limiting theorem at
`(A,B,Q)=((q²)⁻¹,q⁻¹,q²)`.
-/

namespace RNotes.PartII.Chapter05.Entry_5_3_5

open RNotes

noncomputable section

/-- The exact source domain: the printed Laurent parameter condition and the
inherited Chapter 5 disk. -/
def sourceDomain (a q : ℂ) : Prop :=
  a ≠ 0 ∧ ‖q‖ < 1

/-- The summand printed in Entry 5.3.5. -/
noncomputable def sourceTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (Upstream.finiteQPoch (-a * q) (q ^ 2) n *
      Upstream.finiteQPoch (-(a⁻¹) * q) (q ^ 2) n /
    (Upstream.finiteQPoch q (q ^ 2) n *
      Upstream.finiteQPoch (q ^ 4) (q ^ 4) n)) *
    q ^ (n ^ 2)

noncomputable def sourceSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, sourceTerm a q n

/-- Entry 5.3.5 exactly as printed. -/
def statement (a q : ℂ) : Prop :=
  sourceSeries a q =
    ramanujanTheta (a * q ^ 2) (q ^ 2 / a) /
      Chapter01.Entry_1_6_6.psi (-q)

/-- Ordinary nonvanishing of the three displayed denominator families. -/
def DenominatorAdmissible (q : ℂ) : Prop :=
  (∀ n : ℕ, Upstream.finiteQPoch q (q ^ 2) n ≠ 0) ∧
    (∀ n : ℕ, Upstream.finiteQPoch (q ^ 4) (q ^ 4) n ≠ 0) ∧
      Chapter01.Entry_1_6_6.psi (-q) ≠ 0

private theorem norm_pow_lt_one (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) :
    ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

theorem sourceDomain_denominatorAdmissible
    (a q : ℂ) (h : sourceDomain a q) : DenominatorAdmissible q := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q h.2 2 (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one q h.2 4 (by norm_num)
  refine ⟨fun n =>
      Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
        q (q ^ 2) h.2 hq2 n,
    fun n => finiteEulerPochhammer_ne_zero (q ^ 4) hq4 n, ?_⟩
  rw [Chapter01.Entry_1_6_6.psi_eq_gaussProduct (-q) (by
    simpa [Chapter01.Entry_1_6_6.chapterDomain] using h.2)]
  apply mul_ne_zero
  · exact qPochhammerInfinity_ne_zero_of_norm_lt_one
      ((-q) ^ 2) ((-q) ^ 2) (by simpa using hq2) (by simpa using hq2)
  · simpa using
      (qPochhammerInfinity_ne_zero_of_norm_lt_one q (-q) h.2 (by simpa using h.2))

private theorem invPow_mul_triangular (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    (q⁻¹) ^ n * (q ^ 2) ^ RNotesQseries.triangular n = q ^ (n ^ 2) := by
  rw [show (q ^ 2) ^ RNotesQseries.triangular n =
      q ^ (2 * RNotesQseries.triangular n) by rw [← pow_mul],
    inv_pow]
  field_simp [pow_ne_zero n hq0]
  rw [← pow_add, RNotesQseries.two_mul_triangular]
  congr 1
  ring

/-- The homogeneous Bailey weight at `B=q⁻¹` is the finite factor left by
the source's `rho₁=-q` specialization. -/
theorem specializedHWeight (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    Chapter04.Entry_4_3_1.H (q ^ 2)⁻¹ q⁻¹ (q ^ 2) n *
        (q ^ 2) ^ RNotesQseries.triangular n =
      Upstream.finiteQPoch (-q) (q ^ 2) n * q ^ (n ^ 2) := by
  have hH := Chapter04.Entry_4_3_1.literalPoch_mul_pow_eq_H
    (q ^ 2)⁻¹ q⁻¹ (q ^ 2) (inv_ne_zero hq0) n
  have hparam : -((q ^ 2)⁻¹) * (q ^ 2) / q⁻¹ = -q := by
    field_simp [hq0]
  rw [hparam] at hH
  calc
    Chapter04.Entry_4_3_1.H (q ^ 2)⁻¹ q⁻¹ (q ^ 2) n *
          (q ^ 2) ^ RNotesQseries.triangular n =
        (Upstream.finiteQPoch (-q) (q ^ 2) n * (q⁻¹) ^ n) *
          (q ^ 2) ^ RNotesQseries.triangular n := by rw [hH]
    _ = Upstream.finiteQPoch (-q) (q ^ 2) n *
          ((q⁻¹) ^ n * (q ^ 2) ^ RNotesQseries.triangular n) := by ring
    _ = Upstream.finiteQPoch (-q) (q ^ 2) n * q ^ (n ^ 2) := by
      rw [invPow_mul_triangular q hq0 n]

/-- The old central Euler denominator factors into the two denominators
printed in Entry 5.3.5 and the finite `(-q;q²)` weight. -/
theorem centralDenominatorFactorization (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n) =
      Upstream.finiteQPoch q (q ^ 2) n *
        Upstream.finiteQPoch (-q) (q ^ 2) n *
          Upstream.finiteQPoch (q ^ 4) (q ^ 4) n := by
  have heven := finiteQPoch_even_odd (q ^ 2) (q ^ 2) n
  have hpair := Chapter02.Entry_2_3_1.finiteQPoch_mul_neg q (q ^ 2) n
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at heven hpair
  rw [heven, ← hpair]
  ring

/-- The generic homogeneous beta term is exactly the printed source term. -/
theorem sourceTerm_eq_weightedBeta
    (a q : ℂ) (h : sourceDomain a q) (hq0 : q ≠ 0) (n : ℕ) :
    sourceTerm a q n =
      Chapter04.Entry_4_3_1.H (q ^ 2)⁻¹ q⁻¹ (q ^ 2) n *
        (q ^ 2) ^ RNotesQseries.triangular n *
          Entry_5_3_1.sourceBeta a q n := by
  have hadm := sourceDomain_denominatorAdmissible a q h
  have hcentral : Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * n) ≠ 0 :=
    finiteEulerPochhammer_ne_zero (q ^ 2)
      (norm_pow_lt_one q h.2 2 (by norm_num)) (2 * n)
  have hneg : Upstream.finiteQPoch (-q) (q ^ 2) n ≠ 0 :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-q) (q ^ 2) (by simpa using h.2)
        (norm_pow_lt_one q h.2 2 (by norm_num)) n
  have hden := centralDenominatorFactorization q n
  have hinv : -(a⁻¹) * q = -q / a := by
    field_simp [h.1]
  rw [sourceTerm, Entry_5_3_1.sourceBeta, hinv,
    specializedHWeight q hq0 n]
  rw [hden]
  field_simp [hadm.1 n, hadm.2.1 n, hcentral, hneg]

/-- Absolute convergence of the unilateral series printed by the source. -/
theorem sourceTerm_summable
    (a q : ℂ) (h : sourceDomain a q) : Summable (sourceTerm a q) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q h.2 2 (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one q h.2 4 (by norm_num)
  obtain ⟨Ca, hCa⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (-a * q) (q ^ 2) hq2
  obtain ⟨Cb, hCb⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (-(a⁻¹) * q) (q ^ 2) hq2
  have hqInf : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) h.2 hq2
  obtain ⟨Ci, hCi⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q (q ^ 2) hq2 hqInf
  have hq4Inf : qPochhammerInfinity (q ^ 4) (q ^ 4) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 4) hq4
  obtain ⟨Cj, hCj⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 4) (q ^ 4) hq4 hq4Inf
  have hCa0 : 0 ≤ Ca := (norm_nonneg _).trans (hCa 0)
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0)
  have hCi0 : 0 ≤ Ci := (norm_nonneg _).trans (hCi 0)
  have hCj0 : 0 ≤ Cj := (norm_nonneg _).trans (hCj 0)
  let D : ℝ := Ca * Cb * Ci * Cj
  have hmajor : Summable (fun n : ℕ => D * (1 ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Chapter04.Entry_4_2_1.summable_pow_mul_square 1 q (by norm_num) h.2).mul_left D
  apply hmajor.of_norm_bounded
  intro n
  simp only [sourceTerm, div_eq_mul_inv, mul_inv_rev, norm_mul, one_pow, one_mul]
  have hab := mul_le_mul (hCa n) (hCb n) (norm_nonneg _) hCa0
  have habi := mul_le_mul hab (hCi n) (norm_nonneg _) (mul_nonneg hCa0 hCb0)
  have habij := mul_le_mul habi (hCj n) (norm_nonneg _)
    (mul_nonneg (mul_nonneg hCa0 hCb0) hCi0)
  apply mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc
    ‖Upstream.finiteQPoch (-a * q) (q ^ 2) n‖ *
          ‖Upstream.finiteQPoch (-(a⁻¹) * q) (q ^ 2) n‖ *
          (‖(Upstream.finiteQPoch (q ^ 4) (q ^ 4) n)⁻¹‖ *
            ‖(Upstream.finiteQPoch q (q ^ 2) n)⁻¹‖) =
        ‖Upstream.finiteQPoch (-a * q) (q ^ 2) n‖ *
          ‖Upstream.finiteQPoch (-(a⁻¹) * q) (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch q (q ^ 2) n)⁻¹‖ *
          ‖(Upstream.finiteQPoch (q ^ 4) (q ^ 4) n)⁻¹‖ := by ring
    _ ≤ Ca * Cb * Ci * Cj := habij
    _ = D := by rfl

/-- Row-weight convergence for the nonzero homogeneous parameter `B=q⁻¹`. -/
theorem sourceAlpha_rowWeight_summable
    (a q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable
      (fun k : ℕ =>
        ‖Entry_5_3_1.sourceAlpha a q k‖ *
          (‖q⁻¹‖ + ‖(q ^ 2)⁻¹ * (q ^ 2)‖) ^ k *
          ‖(q ^ 2) ^ RNotesQseries.triangular k‖) := by
  let C : ℝ := ‖q⁻¹‖ + 1
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hbase : Summable
      (fun k : ℕ =>
        2 * ((Entry_5_3_1.alphaGrowth a * C) ^ k * ‖q ^ (k ^ 2)‖)) :=
    (Chapter04.Entry_4_2_1.summable_pow_mul_square
      (Entry_5_3_1.alphaGrowth a * C) q
      (mul_nonneg (Entry_5_3_1.alphaGrowth_nonneg a) hC0) hq).mul_left 2
  apply Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hbase
  have hunit : (q ^ 2)⁻¹ * (q ^ 2) = (1 : ℂ) :=
    inv_mul_cancel₀ (pow_ne_zero 2 hq0)
  rw [hunit, norm_one]
  have htri : ‖(q ^ 2) ^ RNotesQseries.triangular k‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg (q ^ 2))
      (Chapter04.Entry_4_3_1.norm_sq_lt_one q hq).le
  calc
    ‖Entry_5_3_1.sourceAlpha a q k‖ * C ^ k *
          ‖(q ^ 2) ^ RNotesQseries.triangular k‖ ≤
        ‖Entry_5_3_1.sourceAlpha a q k‖ * C ^ k := by
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (pow_nonneg hC0 k)) htri
    _ ≤ 2 * (Entry_5_3_1.alphaGrowth a ^ k * ‖q ^ (k ^ 2)‖) * C ^ k := by
      gcongr
      exact Entry_5_3_1.norm_sourceAlpha_le a q k
    _ = 2 * ((Entry_5_3_1.alphaGrowth a * C) ^ k * ‖q ^ (k ^ 2)‖) := by
      rw [mul_pow]
      ring

/-- Absolute summability of the specialized double kernel. -/
theorem sourceAlpha_doubleTerm_summable
    (a q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable
      (Function.uncurry
        (Chapter04.Entry_4_3_1.entry431DoubleTerm
          (q ^ 2)⁻¹ q⁻¹ (q ^ 2) (Entry_5_3_1.sourceAlpha a q))) := by
  have hq2 : ‖q ^ 2‖ < 1 := Chapter04.Entry_4_3_1.norm_sq_lt_one q hq
  have hparam : (q ^ 2)⁻¹ * (q ^ 2) ^ 2 = q ^ 2 := by
    field_simp [hq0]
  apply Chapter04.Entry_4_3_1.entry431DoubleTerm_summable_of_rowWeight
    (q ^ 2)⁻¹ q⁻¹ (q ^ 2) (Entry_5_3_1.sourceAlpha a q) hq2
  · intro n
    rw [hparam]
    exact finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  · exact sourceAlpha_rowWeight_summable a q hq hq0

noncomputable def alphaSquareSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, Entry_5_3_1.sourceAlpha a q n * q ^ (n ^ 2)

theorem sourceAlpha_square_summable
    (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => Entry_5_3_1.sourceAlpha a q n * q ^ (n ^ 2)) := by
  have hbase : Summable
      (fun n : ℕ =>
        2 * (Entry_5_3_1.alphaGrowth a ^ n * ‖q ^ (2 * n ^ 2)‖)) :=
    (Chapter04.Entry_4_2_1.summable_pow_mul_doubleSquare
      (Entry_5_3_1.alphaGrowth a) q
      (Entry_5_3_1.alphaGrowth_nonneg a) hq).mul_left 2
  apply hbase.of_norm_bounded
  intro n
  rw [norm_mul]
  have hqq : ‖q ^ (n ^ 2)‖ * ‖q ^ (n ^ 2)‖ = ‖q ^ (2 * n ^ 2)‖ := by
    rw [← norm_mul, ← pow_add]
    congr 2
    ring
  calc
    ‖Entry_5_3_1.sourceAlpha a q n‖ * ‖q ^ (n ^ 2)‖ ≤
        (2 * (Entry_5_3_1.alphaGrowth a ^ n * ‖q ^ (n ^ 2)‖)) *
          ‖q ^ (n ^ 2)‖ := by
      gcongr
      exact Entry_5_3_1.norm_sourceAlpha_le a q n
    _ = 2 * (Entry_5_3_1.alphaGrowth a ^ n * ‖q ^ (2 * n ^ 2)‖) := by
      rw [show
        2 * (Entry_5_3_1.alphaGrowth a ^ n * ‖q ^ (n ^ 2)‖) *
            ‖q ^ (n ^ 2)‖ =
          2 * Entry_5_3_1.alphaGrowth a ^ n *
            (‖q ^ (n ^ 2)‖ * ‖q ^ (n ^ 2)‖) by ring,
        hqq]
      ring

/-- Positive theta terms at the parameters printed in Entry 5.3.5. -/
theorem thetaPositiveTerm (a q : ℂ) (ha : a ≠ 0) (n : ℕ) :
    ramanujanThetaTerm (a * q ^ 2) (q ^ 2 / a) (n : ℤ) =
      a ^ n * q ^ (2 * n ^ 2) := by
  have hprod : (a * q ^ 2) * (q ^ 2 / a) = q ^ 4 := by
    field_simp [ha]
  rw [ramanujanThetaTerm_natCast, thetaNatTerm, hprod, mul_pow]
  have hqpow : q ^ (2 * n) * (q ^ 4) ^ Nat.choose n 2 =
      q ^ (2 * n ^ 2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    have hchoose := Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
    omega
  rw [show (q ^ 2) ^ n = q ^ (2 * n) by rw [← pow_mul]]
  rw [show a ^ n * q ^ (2 * n) * (q ^ 4) ^ Nat.choose n 2 =
      a ^ n * (q ^ (2 * n) * (q ^ 4) ^ Nat.choose n 2) by ring,
    hqpow]

/-- Negative theta terms give the reciprocal Laurent half. -/
theorem thetaNegativeTerm (a q : ℂ) (ha : a ≠ 0) (n : ℕ) :
    ramanujanThetaTerm (a * q ^ 2) (q ^ 2 / a) (-(n : ℤ)) =
      a⁻¹ ^ n * q ^ (2 * n ^ 2) := by
  have hprod : (a * q ^ 2) * (q ^ 2 / a) = q ^ 4 := by
    field_simp [ha]
  rw [ramanujanThetaTerm_neg_natCast, thetaNatTerm, hprod, div_pow,
    div_eq_mul_inv]
  have hqpow : q ^ (2 * n) * (q ^ 4) ^ Nat.choose n 2 =
      q ^ (2 * n ^ 2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    have hchoose := Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
    omega
  rw [show (q ^ 2) ^ n = q ^ (2 * n) by rw [← pow_mul]]
  rw [show q ^ (2 * n) * (a ^ n)⁻¹ * (q ^ 4) ^ Nat.choose n 2 =
      (a ^ n)⁻¹ * (q ^ (2 * n) * (q ^ 4) ^ Nat.choose n 2) by ring,
    hqpow, ← inv_pow]

/-- The alpha side is exactly the bilateral theta function in the source. -/
theorem alphaSquareSeries_eq_ramanujanTheta
    (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1) :
    alphaSquareSeries a q = ramanujanTheta (a * q ^ 2) (q ^ 2 / a) := by
  let A : ℂ := a * q ^ 2
  let B : ℂ := q ^ 2 / a
  have hprod : A * B = q ^ 4 := by
    dsimp [A, B]
    field_simp [ha]
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one q hq 4 (by norm_num)
  have hs : ThetaSummable A B := by
    apply thetaSummable_of_norm_mul_lt_one
    rw [hprod]
    exact hq4
  rw [ThetaSummable, summable_int_iff_summable_nat_and_neg] at hs
  have hneg : Summable
      (fun n : ℕ => ramanujanThetaTerm A B (-((n : ℤ) + 1))) := by
    simpa using (summable_nat_add_iff 1).2 hs.2
  have hposShift : Summable
      (fun n : ℕ => ramanujanThetaTerm A B ((n + 1 : ℕ) : ℤ)) := by
    simpa using (summable_nat_add_iff 1).2 hs.1
  have hsplit := tsum_of_nat_of_neg_add_one hs.1 hneg
  have halpha := sourceAlpha_square_summable a q hq
  rw [alphaSquareSeries, halpha.tsum_eq_zero_add, ramanujanTheta, hsplit]
  rw [Entry_5_3_1.sourceAlpha_zero]
  have hpair :
      (∑' n : ℕ, Entry_5_3_1.sourceAlpha a q (n + 1) * q ^ ((n + 1) ^ 2)) =
        (∑' n : ℕ, ramanujanThetaTerm A B (n : ℤ)) - 1 +
          ∑' n : ℕ, ramanujanThetaTerm A B (-((n : ℤ) + 1)) := by
    rw [show (∑' n : ℕ, ramanujanThetaTerm A B (n : ℤ)) - 1 =
        ∑' n : ℕ, ramanujanThetaTerm A B ((n + 1 : ℕ) : ℤ) by
      rw [hs.1.tsum_eq_zero_add]
      have hzero : ramanujanThetaTerm A B (0 : ℤ) = 1 := by
        norm_num [ramanujanThetaTerm, thetaForwardExponent,
          thetaBackwardExponent]
      norm_num only [Nat.cast_zero]
      rw [hzero]
      ring]
    rw [← hposShift.tsum_add hneg]
    apply tsum_congr
    intro n
    dsimp [A, B]
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega,
      thetaPositiveTerm a q ha (n + 1),
      thetaNegativeTerm a q ha (n + 1)]
    have hqcombine :
        q ^ ((n + 1) ^ 2) * q ^ ((n + 1) ^ 2) =
          q ^ (2 * (n + 1) ^ 2) := by
      rw [← pow_add]
      congr 1
      ring
    rw [show
      (a ^ (n + 1) + a⁻¹ ^ (n + 1)) * q ^ ((n + 1) ^ 2) *
          q ^ ((n + 1) ^ 2) =
        (a ^ (n + 1) + a⁻¹ ^ (n + 1)) *
          (q ^ ((n + 1) ^ 2) * q ^ ((n + 1) ^ 2)) by ring,
      hqcombine]
    ring
  rw [hpair]
  ring

/-- The specialized homogeneous limiting Bailey identity, with the infinite
tail recombined with its finite prefix. -/
theorem limitingBailey_crossMultiplied
    (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    qPochhammerInfinity (q ^ 2) (q ^ 2) * sourceSeries a q =
      qPochhammerInfinity (-q) (q ^ 2) * alphaSquareSeries a q := by
  have hq2 : ‖q ^ 2‖ < 1 := Chapter04.Entry_4_3_1.norm_sq_lt_one q hq
  have hparam : (q ^ 2)⁻¹ * (q ^ 2) ^ 2 = q ^ 2 := by
    field_simp [hq0]
  have hbailey (N : ℕ) :
      (∑ k ∈ Finset.range (N + 1),
          Entry_5_3_1.sourceAlpha a q k /
            (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k) *
              Upstream.finiteQPoch
                ((q ^ 2)⁻¹ * (q ^ 2) ^ 2) (q ^ 2) (N + k))) =
        Entry_5_3_1.sourceBeta a q N := by
    rw [hparam]
    exact (Entry_5_3_1.sourceBeta_eq_baileySum a q ha hq N).symm
  have hlimit := Chapter04.Entry_4_3_1.homogeneousLimitingBailey
    (q ^ 2)⁻¹ q⁻¹ (q ^ 2)
    (Entry_5_3_1.sourceAlpha a q) (Entry_5_3_1.sourceBeta a q)
    hq2 (fun n => by
      rw [hparam]
      exact finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n)
    hbailey (sourceAlpha_doubleTerm_summable a q hq hq0)
  rw [hparam] at hlimit
  have htailParam (k : ℕ) :
      -q⁻¹ * (q ^ 2) ^ (k + 1) = (-q) * (q ^ 2) ^ k := by
    rw [pow_succ]
    field_simp [hq0]
  calc
    qPochhammerInfinity (q ^ 2) (q ^ 2) * sourceSeries a q =
        qPochhammerInfinity (q ^ 2) (q ^ 2) *
          (∑' n : ℕ,
            Chapter04.Entry_4_3_1.H (q ^ 2)⁻¹ q⁻¹ (q ^ 2) n *
              (q ^ 2) ^ RNotesQseries.triangular n *
                Entry_5_3_1.sourceBeta a q n) := by
      congr 1
      rw [sourceSeries]
      exact tsum_congr (fun n => sourceTerm_eq_weightedBeta a q ⟨ha, hq⟩ hq0 n)
    _ = ∑' k : ℕ,
          Entry_5_3_1.sourceAlpha a q k *
            Chapter04.Entry_4_3_1.H (q ^ 2)⁻¹ q⁻¹ (q ^ 2) k *
              (q ^ 2) ^ RNotesQseries.triangular k *
                qPochhammerInfinity (-q⁻¹ * (q ^ 2) ^ (k + 1)) (q ^ 2) :=
      hlimit
    _ = ∑' k : ℕ,
          qPochhammerInfinity (-q) (q ^ 2) *
            (Entry_5_3_1.sourceAlpha a q k * q ^ (k ^ 2)) := by
      apply tsum_congr
      intro k
      have hsplit := qPochhammerInfinity_eq_finite_mul_shift
        (-q) (q ^ 2) hq2 k
      rw [htailParam k]
      rw [show
        Entry_5_3_1.sourceAlpha a q k *
              Chapter04.Entry_4_3_1.H (q ^ 2)⁻¹ q⁻¹ (q ^ 2) k *
                (q ^ 2) ^ RNotesQseries.triangular k =
            Entry_5_3_1.sourceAlpha a q k *
              (Chapter04.Entry_4_3_1.H (q ^ 2)⁻¹ q⁻¹ (q ^ 2) k *
                (q ^ 2) ^ RNotesQseries.triangular k) by ring,
        specializedHWeight q hq0 k]
      rw [hsplit]
      ring
    _ = qPochhammerInfinity (-q) (q ^ 2) * alphaSquareSeries a q := by
      rw [alphaSquareSeries, tsum_mul_left]

/-- Gauss's product at `-q`, followed by the reciprocal product at that base. -/
theorem psiNegProductBridge
    (q : ℂ) (hq : ‖q‖ < 1) :
    Chapter01.Entry_1_6_6.psi (-q) *
        qPochhammerInfinity (-q) (q ^ 2) =
      qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  have h166 : Chapter01.Entry_1_6_6.chapterDomain (-q) := by
    simpa [Chapter01.Entry_1_6_6.chapterDomain] using hq
  have h153 : Chapter01.Entry_1_5_3.chapterDomain (-q) := by
    simpa [Chapter01.Entry_1_5_3.chapterDomain] using hq
  have hrecip :
      qPochhammerInfinity q (-q) *
          qPochhammerInfinity (-q) (q ^ 2) = 1 := by
    simpa [show (-q) ^ 2 = q ^ 2 by ring] using
      (Chapter01.Entry_1_5_3.reciprocalProduct (-q) h153)
  rw [Chapter01.Entry_1_6_6.psi_eq_gaussProduct (-q) h166]
  rw [show (-q) ^ 2 = q ^ 2 by ring, neg_neg,
    mul_assoc, hrecip, mul_one]

/-- Product-cleared form of the source identity on the punctured disk. -/
theorem crossMultipliedIdentity_of_ne_zero
    (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    qPochhammerInfinity (q ^ 2) (q ^ 2) * sourceSeries a q =
      qPochhammerInfinity (-q) (q ^ 2) *
        ramanujanTheta (a * q ^ 2) (q ^ 2 / a) := by
  rw [limitingBailey_crossMultiplied a q ha hq hq0,
    alphaSquareSeries_eq_ramanujanTheta a q ha hq]

/-- The literal quotient identity away from the zero nome. -/
theorem identity_of_ne_zero
    (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    statement a q := by
  have hadm := sourceDomain_denominatorAdmissible a q ⟨ha, hq⟩
  have hneg : qPochhammerInfinity (-q) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) (q ^ 2)
      (by simpa using hq) (Chapter04.Entry_4_3_1.norm_sq_lt_one q hq)
  rw [statement, eq_div_iff hadm.2.2]
  apply mul_left_cancel₀ hneg
  calc
    qPochhammerInfinity (-q) (q ^ 2) *
          (sourceSeries a q * Chapter01.Entry_1_6_6.psi (-q)) =
        qPochhammerInfinity (q ^ 2) (q ^ 2) * sourceSeries a q := by
      rw [← psiNegProductBridge q hq]
      ring
    _ = qPochhammerInfinity (-q) (q ^ 2) *
          ramanujanTheta (a * q ^ 2) (q ^ 2 / a) :=
      crossMultipliedIdentity_of_ne_zero a q ha hq hq0

/-- At `q=0`, the printed series and quotient both equal one. -/
theorem identity_zero (a : ℂ) : statement a 0 := by
  have hfinite : ∀ n : ℕ, RNotesQseries.qPochhammer (0 : ℂ) n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [RNotesQseries.qPochhammer_succ, ih]
        simp
  have hsource : sourceSeries a 0 = 1 := by
    rw [sourceSeries, tsum_eq_single 0]
    · simp [sourceTerm, hfinite]
    · intro n hn
      cases n with
      | zero => exact (hn rfl).elim
      | succ n => simp [sourceTerm, hfinite]
  have htheta : ramanujanTheta (a * 0 ^ 2) (0 ^ 2 / a) = 1 := by
    simpa using ramanujanTheta_right_zero (0 : ℂ)
  have hpsi : Chapter01.Entry_1_6_6.psi (-(0 : ℂ)) = 1 := by
    have hp := Chapter01.Entry_1_6_6.psi_eq_gaussProduct (0 : ℂ) (by
      norm_num [Chapter01.Entry_1_6_6.chapterDomain])
    simpa [qPochhammerInfinity, qPochhammerFactor] using hp
  rw [statement, hsource, htheta, hpsi, div_one]

/-- Faithful formalization of Part II, Entry 5.3.5. -/
theorem identity (a q : ℂ) (h : sourceDomain a q) : statement a q := by
  by_cases hq0 : q = 0
  · subst q
    exact identity_zero a
  · exact identity_of_ne_zero a q h.1 h.2 hq0

end

end RNotes.PartII.Chapter05.Entry_5_3_5


