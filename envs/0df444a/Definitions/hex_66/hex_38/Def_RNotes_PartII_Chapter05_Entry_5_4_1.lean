-- Prove2me | Definitions.hex_66.hex_38.Def_RNotes_PartII_Chapter05_Entry_5_4_1
-- name    : RNotes_PartII_Chapter05_Entry_5_4_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:42:27.238919+00:00
-- url     : https://prove2.me/theorems/66383bd7-7500-5408-896e-dd3a17dbb97e
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_4_1
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_4_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 20 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_4_1 of the rnote repository at ff7e780a.

import Definitions.hex_aa.hex_9d.Def_RNotes_Foundation_LimitingBailey
import Definitions.hex_40.hex_87.Def_RNotes_PartII_Chapter05_Entry_5_3_1
import Definitions.hex_cf.hex_e8.Def_RNotes_PartII_Chapter05_Entry_5_4_1_Finite

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 5.4.1

For `a ≠ 0, -1` and `‖q‖ < 1`, the source identifies a unilateral
q-Pochhammer series with a Laurent power sum.  The printed displayed form
uses `a^{1/2}`, but the equivalent cleared identity (5.4.1) avoids square
roots:

  `(1+a) ∑ (-1)^n (-aq;q)_n (-q/a;q)_n / (q^{n+1};q)_{n+1} · q^{n(n+1)/2}`
  `= ∑ (-1)^n (a^{n+1} + a^{-n}) q^{n(n+1)}`

The proof specializes (5.2.4) at `x=a, ρ₁=q, ρ₂→∞`.
-/

namespace RNotes.PartII.Chapter05.Entry_5_4_1

open RNotes

noncomputable section

/-- The domain printed for Entry 5.4.1. -/
def sourceDomain (a q : ℂ) : Prop :=
  a ≠ 0 ∧ a ≠ -1 ∧ ‖q‖ < 1

/-- The summand on the left side of (5.4.1). -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
    Upstream.finiteQPoch (-a * q) q n *
      Upstream.finiteQPoch (-q / a) q n /
        Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1) *
    q ^ RNotesQseries.triangular n

noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

/-- The `n`-th term of the right-side Laurent power sum. -/
noncomputable def rightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * (a ^ (n + 1) + (a⁻¹) ^ n) * q ^ (n * (n + 1))

noncomputable def rightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a q n

/-- The cleared identity (5.4.1). -/
def statement (a q : ℂ) : Prop :=
  (1 + a) * leftSeries a q = rightSeries a q

/-- Ordinary nonvanishing of every denominator displayed by the source. -/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  a ≠ 0 ∧ (∀ n : ℕ, Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1) ≠ 0)

/-! ## q-Pochhammer splitting -/

/-- Division-free: `(q;q)_n · (q^{n+1};q)_{n+1} = (q;q)_{2n+1}` -/
theorem shiftedQPoch_mul (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch q q n *
        Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1) =
      Upstream.finiteQPoch q q (2 * n + 1) := by
  have h2n : 2 * n + 1 = n + (n + 1) := by omega
  conv_rhs => rw [h2n, finiteQPoch_add]
  have hbase : q * q ^ n = q ^ (n + 1) := by ring
  rw [hbase]

/-- `(q^{n+1};q)_{n+1} = (q;q)_{2n+1} / (q;q)_n` -/
theorem shiftedQPoch_eq_quotient (q : ℂ) (n : ℕ)
    (hqn : Upstream.finiteQPoch q q n ≠ 0) :
    Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1) =
      Upstream.finiteQPoch q q (2 * n + 1) /
        Upstream.finiteQPoch q q n := by
  rw [eq_div_iff hqn, mul_comm]
  exact shiftedQPoch_mul q n

/-! ## Summability -/

theorem leftTerm_summable (a q : ℂ) (h : sourceDomain a q) :
    Summable (leftTerm a q) := by
  obtain ⟨C₁, hC₁⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (-a * q) q h.2.2
  obtain ⟨C₂, hC₂⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (-q / a) q h.2.2
  have hEuler : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q h.2.2
  obtain ⟨C₃, hC₃⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      q q h.2.2
  obtain ⟨C₄, hC₄⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q h.2.2 hEuler
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch (-a * q) q 0)).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg (Upstream.finiteQPoch (-q / a) q 0)).trans (hC₂ 0)
  have hC₃0 : 0 ≤ C₃ :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)).trans (hC₃ 0)
  have hC₄0 : 0 ≤ C₄ :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hC₄ 0)
  have htri : Summable (fun n : ℕ => ‖q ^ RNotesQseries.triangular n‖) := by
    have ht := (summable_thetaNatTerm q q h.2.2).norm
    apply ht.congr
    intro n
    rw [thetaNatTerm, ← pow_add]
    congr 2
    rw [RNotesQseries.triangular, forward_triangular_eq_choose_add]
    omega
  let C : ℝ := C₁ * C₂ * C₃ * C₄
  have hmajor : Summable
      (fun n : ℕ => C * ‖q ^ RNotesQseries.triangular n‖) :=
    htri.mul_left C
  apply hmajor.of_norm_bounded
  intro n
  have hD : Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1) ≠ 0 := by
    apply RNotes.PartII.Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) h.2.2 (by omega)
    · exact h.2.2
  have hPn : Upstream.finiteQPoch q q n ≠ 0 :=
    finiteEulerPochhammer_ne_zero q h.2.2 n
  have hP2n : Upstream.finiteQPoch q q (2 * n + 1) ≠ 0 :=
    finiteEulerPochhammer_ne_zero q h.2.2 (2 * n + 1)
  have hDinv :
      (Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1))⁻¹ =
        Upstream.finiteQPoch q q n *
          (Upstream.finiteQPoch q q (2 * n + 1))⁻¹ := by
    rw [← shiftedQPoch_mul q n]
    field_simp [hD, hPn, hP2n]
  have hden :
      ‖(Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1))⁻¹‖ ≤ C₃ * C₄ := by
    rw [hDinv, norm_mul]
    exact mul_le_mul (hC₃ n) (hC₄ (2 * n + 1))
      (norm_nonneg _) hC₃0
  have hab := mul_le_mul (hC₁ n) (hC₂ n) (norm_nonneg _) hC₁0
  have habd := mul_le_mul hab hden (norm_nonneg _)
    (mul_nonneg hC₁0 hC₂0)
  rw [leftTerm, div_eq_mul_inv]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    ‖Upstream.finiteQPoch (-a * q) q n‖ *
          ‖Upstream.finiteQPoch (-q / a) q n‖ *
          ‖(Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1))⁻¹‖ *
          ‖q‖ ^ RNotesQseries.triangular n ≤
        C * ‖q‖ ^ RNotesQseries.triangular n := by
      apply mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) _)
      calc
        ‖Upstream.finiteQPoch (-a * q) q n‖ *
              ‖Upstream.finiteQPoch (-q / a) q n‖ *
              ‖(Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1))⁻¹‖ ≤
            (C₁ * C₂) * (C₃ * C₄) := habd
        _ = C := by dsimp [C]; ring

theorem rightTerm_summable (a q : ℂ) (h : sourceDomain a q) :
    Summable (rightTerm a q) := by
  let G : ℝ := RNotes.PartII.Chapter05.Entry_5_3_1.alphaGrowth a
  have hG0 : 0 ≤ G := by
    dsimp [G]
    exact RNotes.PartII.Chapter05.Entry_5_3_1.alphaGrowth_nonneg a
  have hG1 : 1 ≤ G := by
    dsimp [G, RNotes.PartII.Chapter05.Entry_5_3_1.alphaGrowth]
    linarith [norm_nonneg a, norm_nonneg a⁻¹]
  have haG : ‖a‖ ≤ G := by
    dsimp [G, RNotes.PartII.Chapter05.Entry_5_3_1.alphaGrowth]
    linarith [norm_nonneg a, norm_nonneg a⁻¹]
  have haiG : ‖a⁻¹‖ ≤ G := by
    dsimp [G, RNotes.PartII.Chapter05.Entry_5_3_1.alphaGrowth]
    linarith [norm_nonneg a, norm_nonneg a⁻¹]
  have hbase : Summable
      (fun n : ℕ => 2 * G * (G ^ n * ‖q ^ (n ^ 2)‖)) :=
    (RNotes.PartII.Chapter04.Entry_4_2_1.summable_pow_mul_square
      G q hG0 h.2.2).mul_left (2 * G)
  apply hbase.of_norm_bounded
  intro n
  have hGn : G ^ n ≤ G ^ (n + 1) := by
    rw [pow_succ]
    simpa using (mul_le_mul_of_nonneg_left hG1 (pow_nonneg hG0 n))
  have hA : ‖a‖ ^ (n + 1) ≤ G ^ (n + 1) :=
    pow_le_pow_left₀ (norm_nonneg a) haG (n + 1)
  have hI : ‖a⁻¹‖ ^ n ≤ G ^ (n + 1) :=
    (pow_le_pow_left₀ (norm_nonneg a⁻¹) haiG n).trans hGn
  have hsum :
      ‖a ^ (n + 1) + (a⁻¹) ^ n‖ ≤ 2 * G ^ (n + 1) := by
    have hsum' :
        ‖a ^ (n + 1) + (a⁻¹) ^ n‖ ≤
          ‖a‖ ^ (n + 1) + ‖a⁻¹‖ ^ n := by
      simpa only [norm_pow] using norm_add_le (a ^ (n + 1)) ((a⁻¹) ^ n)
    calc
      ‖a ^ (n + 1) + (a⁻¹) ^ n‖ ≤
          ‖a‖ ^ (n + 1) + ‖a⁻¹‖ ^ n := hsum'
      _ ≤ G ^ (n + 1) + G ^ (n + 1) := add_le_add hA hI
      _ = 2 * G ^ (n + 1) := by ring
  have hqpow :
      ‖q ^ (n * (n + 1))‖ ≤ ‖q ^ (n ^ 2)‖ := by
    simp only [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) h.2.2.le (by nlinarith)
  rw [rightTerm]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    ‖a ^ (n + 1) + (a⁻¹) ^ n‖ * ‖q‖ ^ (n * (n + 1)) ≤
        (2 * G ^ (n + 1)) * ‖q‖ ^ (n * (n + 1)) :=
      mul_le_mul_of_nonneg_right hsum (pow_nonneg (norm_nonneg q) _)
    _ ≤ (2 * G ^ (n + 1)) * ‖q ^ (n ^ 2)‖ := by
      exact mul_le_mul_of_nonneg_left
        (by simpa only [norm_pow] using hqpow)
        (by positivity)
    _ = 2 * G * (G ^ n * ‖q‖ ^ (n ^ 2)) := by
      rw [pow_succ, norm_pow]
      ring

/-! ## Denominator admissibility -/

theorem sourceDomain_denominatorAdmissible
    (a q : ℂ) (h : sourceDomain a q) : DenominatorAdmissible a q := by
  refine ⟨h.1, ?_⟩
  intro n
  apply RNotes.PartII.Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
  · rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) h.2.2 (by omega)
  · exact h.2.2

/-! ## Homogeneous limiting-Bailey specialization -/

theorem H_one_neg_one (q : ℂ) (n : ℕ) :
    Chapter04.Entry_4_3_1.H 1 (-1) q n =
      Upstream.finiteQPoch q q n * (-1 : ℂ) ^ n := by
  have h := Chapter04.Entry_4_3_1.literalPoch_mul_pow_eq_H
    (1 : ℂ) (-1) q (by norm_num) n
  simpa using h.symm

theorem rawAlpha_rowWeight_summable
    (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable
      (fun n : ℕ =>
        ‖rawAlpha a q n‖ * (1 + ‖q‖) ^ n *
          ‖q ^ RNotesQseries.triangular n‖) := by
  let G : ℝ := RNotes.PartII.Chapter05.Entry_5_3_1.alphaGrowth a
  let B : ℝ := 1 + ‖q‖
  have hG0 : 0 ≤ G := by
    dsimp [G]
    exact RNotes.PartII.Chapter05.Entry_5_3_1.alphaGrowth_nonneg a
  have hG1 : 1 ≤ G := by
    dsimp [G, RNotes.PartII.Chapter05.Entry_5_3_1.alphaGrowth]
    linarith [norm_nonneg a, norm_nonneg a⁻¹]
  have haG : ‖a‖ ≤ G := by
    dsimp [G, RNotes.PartII.Chapter05.Entry_5_3_1.alphaGrowth]
    linarith [norm_nonneg a, norm_nonneg a⁻¹]
  have haiG : ‖a⁻¹‖ ≤ G := by
    dsimp [G, RNotes.PartII.Chapter05.Entry_5_3_1.alphaGrowth]
    linarith [norm_nonneg a, norm_nonneg a⁻¹]
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hGB0 : 0 ≤ G * B := mul_nonneg hG0 hB0
  have hbase : Summable
      (fun n : ℕ => 2 * G * ((G * B) ^ n * ‖q ^ (n ^ 2)‖)) :=
    (RNotes.PartII.Chapter04.Entry_4_2_1.summable_pow_mul_square
      (G * B) q hGB0 hq).mul_left (2 * G)
  apply hbase.of_norm_bounded
  intro n
  have hGn : G ^ n ≤ G ^ (n + 1) := by
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_left hG1 (pow_nonneg hG0 n)
  have hA : ‖a‖ ^ (n + 1) ≤ G ^ (n + 1) :=
    pow_le_pow_left₀ (norm_nonneg a) haG (n + 1)
  have hI : ‖a⁻¹‖ ^ n ≤ G ^ (n + 1) :=
    (pow_le_pow_left₀ (norm_nonneg a⁻¹) haiG n).trans hGn
  have hsum :
      ‖a ^ (n + 1) + (a⁻¹) ^ n‖ ≤ 2 * G ^ (n + 1) := by
    calc
      ‖a ^ (n + 1) + (a⁻¹) ^ n‖ ≤
          ‖a‖ ^ (n + 1) + ‖a⁻¹‖ ^ n := by
        simpa only [norm_pow] using norm_add_le (a ^ (n + 1)) ((a⁻¹) ^ n)
      _ ≤ G ^ (n + 1) + G ^ (n + 1) := add_le_add hA hI
      _ = 2 * G ^ (n + 1) := by ring
  have htwotri :
      RNotesQseries.triangular n +
          RNotesQseries.triangular n = n * (n + 1) := by
    nlinarith [RNotesQseries.two_mul_triangular n]
  have hqpair :
      ‖q ^ RNotesQseries.triangular n‖ *
          ‖q ^ RNotesQseries.triangular n‖ =
        ‖q ^ (n * (n + 1))‖ := by
    rw [← norm_mul, ← pow_add, htwotri]
  have hqpow : ‖q ^ (n * (n + 1))‖ ≤ ‖q ^ (n ^ 2)‖ := by
    simp only [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
  have hnonneg :
      0 ≤ ‖rawAlpha a q n‖ * B ^ n *
        ‖q ^ RNotesQseries.triangular n‖ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  simp only [rawAlpha, norm_mul]
  calc
    (‖a ^ (n + 1) + (a⁻¹) ^ n‖ *
          ‖q ^ RNotesQseries.triangular n‖) * B ^ n *
          ‖q ^ RNotesQseries.triangular n‖ =
        ‖a ^ (n + 1) + (a⁻¹) ^ n‖ * B ^ n *
          (‖q ^ RNotesQseries.triangular n‖ *
            ‖q ^ RNotesQseries.triangular n‖) := by ring
    _ ≤ (2 * G ^ (n + 1)) * B ^ n *
          (‖q ^ RNotesQseries.triangular n‖ *
            ‖q ^ RNotesQseries.triangular n‖) := by gcongr
    _ = (2 * G ^ (n + 1)) * B ^ n * ‖q ^ (n * (n + 1))‖ := by
      rw [hqpair]
    _ ≤ (2 * G ^ (n + 1)) * B ^ n * ‖q ^ (n ^ 2)‖ := by gcongr
    _ = 2 * G * ((G * B) ^ n * ‖q ^ (n ^ 2)‖) := by
      rw [pow_succ, mul_pow]
      ring

theorem rawAlpha_doubleTerm_summable
    (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable
      (Function.uncurry
        (Chapter04.Entry_4_3_1.entry431DoubleTerm
          1 (-1) q (rawAlpha a q))) := by
  have hq2 := Chapter04.Entry_4_3_1.norm_sq_lt_one q hq
  apply Chapter04.Entry_4_3_1.entry431DoubleTerm_summable_of_rowWeight
    1 (-1) q (rawAlpha a q) hq
  · intro n
    simpa using
      Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
        (q ^ 2) q hq2 hq n
  · simpa [norm_neg, norm_one] using rawAlpha_rowWeight_summable a q hq

theorem weightedRawBeta_eq_leftTerm
    (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Chapter04.Entry_4_3_1.H 1 (-1) q n *
        q ^ RNotesQseries.triangular n * rawBeta a q n =
      (1 + a) * (1 - q) * leftTerm a q n := by
  have hD : Upstream.finiteQPoch (q ^ (n + 1)) q (n + 1) ≠ 0 := by
    apply Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    · exact hq
  have hP : Upstream.finiteQPoch q q (2 * n + 1) ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq (2 * n + 1)
  have hsplit := shiftedQPoch_mul q n
  rw [H_one_neg_one]
  unfold rawBeta leftTerm
  field_simp [hD, hP]
  rw [← hsplit]
  ring

theorem weightedRawAlphaTail_eq_rightTerm
    (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    rawAlpha a q n * Chapter04.Entry_4_3_1.H 1 (-1) q n *
        q ^ RNotesQseries.triangular n *
        qPochhammerInfinity (q ^ (n + 1)) q =
      qPochhammerInfinity q q * rightTerm a q n := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift q q hq n
  have hparam : q * q ^ n = q ^ (n + 1) := by rw [pow_succ']
  rw [hparam] at hsplit
  have htwotri :
      RNotesQseries.triangular n +
          RNotesQseries.triangular n = n * (n + 1) := by
    nlinarith [RNotesQseries.two_mul_triangular n]
  have hpow :
      q ^ RNotesQseries.triangular n *
          q ^ RNotesQseries.triangular n =
        q ^ (n * (n + 1)) := by
    rw [← pow_add, htwotri]
  rw [H_one_neg_one]
  unfold rawAlpha rightTerm
  calc
    (a ^ (n + 1) + (a⁻¹) ^ n) *
          q ^ RNotesQseries.triangular n *
          (Upstream.finiteQPoch q q n * (-1 : ℂ) ^ n) *
          q ^ RNotesQseries.triangular n *
          qPochhammerInfinity (q ^ (n + 1)) q =
        (Upstream.finiteQPoch q q n *
          qPochhammerInfinity (q ^ (n + 1)) q) *
          ((-1 : ℂ) ^ n * (a ^ (n + 1) + (a⁻¹) ^ n) *
            (q ^ RNotesQseries.triangular n *
              q ^ RNotesQseries.triangular n)) := by ring
    _ = qPochhammerInfinity q q *
          ((-1 : ℂ) ^ n * (a ^ (n + 1) + (a⁻¹) ^ n) *
            (q ^ RNotesQseries.triangular n *
              q ^ RNotesQseries.triangular n)) := by rw [← hsplit]
    _ = qPochhammerInfinity q q *
          ((-1 : ℂ) ^ n * (a ^ (n + 1) + (a⁻¹) ^ n) *
            q ^ (n * (n + 1))) := by rw [hpow]

/-! ## Main identity -/

theorem identity_of_ne_zero
    (a q : ℂ) (h : sourceDomain a q) (hq0 : q ≠ 0) :
    statement a q := by
  have hq2 := Chapter04.Entry_4_3_1.norm_sq_lt_one q h.2.2
  have haAll :
      ∀ n : ℕ, Upstream.finiteQPoch ((1 : ℂ) * q ^ 2) q n ≠ 0 := by
    intro n
    simpa using
      Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
        (q ^ 2) q hq2 h.2.2 n
  have hlimit := Chapter04.Entry_4_3_1.homogeneousLimitingBailey
    1 (-1) q (rawAlpha a q) (rawBeta a q)
    h.2.2 haAll
    (fun N => by
      first | exact (rawBeta_eq_rawBaileySum_of_ne_zero a q h.1 h.2.2 hq0 N).symm
            | (have hsimpa_aux := (rawBeta_eq_rawBaileySum_of_ne_zero a q h.1 h.2.2 hq0 N).symm; simp only [one_mul] at hsimpa_aux; exact hsimpa_aux)
            | (have hsimpa_aux := (rawBeta_eq_rawBaileySum_of_ne_zero a q h.1 h.2.2 hq0 N).symm; simp only [one_mul] at hsimpa_aux ⊢; exact hsimpa_aux)
            | (delta one_mul; simpa only [one_mul] using (rawBeta_eq_rawBaileySum_of_ne_zero a q h.1 h.2.2 hq0 N).symm)
            | simpa only [one_mul] using (rawBeta_eq_rawBaileySum_of_ne_zero a q h.1 h.2.2 hq0 N).symm )
    (rawAlpha_doubleTerm_summable a q h.2.2)
  simp only [one_mul, neg_neg] at hlimit
  have hleft :
      (∑' N : ℕ,
        Chapter04.Entry_4_3_1.H 1 (-1) q N *
          q ^ RNotesQseries.triangular N * rawBeta a q N) =
        (1 + a) * (1 - q) * leftSeries a q := by
    calc
      _ = ∑' N : ℕ, (1 + a) * (1 - q) * leftTerm a q N := by
        apply tsum_congr
        intro N
        exact weightedRawBeta_eq_leftTerm a q h.2.2 N
      _ = (1 + a) * (1 - q) * (∑' N : ℕ, leftTerm a q N) := by
        rw [tsum_mul_left]
      _ = _ := by rfl
  have hright :
      (∑' n : ℕ,
        rawAlpha a q n * Chapter04.Entry_4_3_1.H 1 (-1) q n *
          q ^ RNotesQseries.triangular n *
          qPochhammerInfinity (q ^ (n + 1)) q) =
        qPochhammerInfinity q q * rightSeries a q := by
    calc
      _ = ∑' n : ℕ, qPochhammerInfinity q q * rightTerm a q n := by
        apply tsum_congr
        intro n
        exact weightedRawAlphaTail_eq_rightTerm a q h.2.2 n
      _ = qPochhammerInfinity q q * (∑' n : ℕ, rightTerm a q n) := by
        rw [tsum_mul_left]
      _ = _ := by rfl
  rw [hleft, hright] at hlimit
  have hEulerSplit :
      qPochhammerInfinity q q =
        (1 - q) * qPochhammerInfinity (q ^ 2) q := by
    have hs := qPochhammerInfinity_eq_finite_mul_shift q q h.2.2 1
    simpa [Upstream.finiteQPoch_succ, pow_two] using hs
  have hcross :
      qPochhammerInfinity q q * ((1 + a) * leftSeries a q) =
        qPochhammerInfinity q q * rightSeries a q := by
    calc
      qPochhammerInfinity q q * ((1 + a) * leftSeries a q) =
          qPochhammerInfinity (q ^ 2) q *
            ((1 + a) * (1 - q) * leftSeries a q) := by
        rw [hEulerSplit]
        ring
      _ = qPochhammerInfinity q q * rightSeries a q := hlimit
  have hEuler : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q h.2.2
  rw [statement]
  exact mul_left_cancel₀ hEuler hcross

theorem identity_zero (a : ℂ) (_ha : a ≠ 0) (_ha1 : a ≠ -1) :
    statement a 0 := by
  have hleft : leftSeries a 0 = 1 := by
    rw [leftSeries, tsum_eq_single 0]
    · simp [leftTerm]
    · intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [leftTerm, RNotesQseries.triangular_succ, pow_add]
      simp
  have hright : rightSeries a 0 = a + 1 := by
    rw [rightSeries, tsum_eq_single 0]
    · simp [rightTerm]
    · intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [rightTerm]
  rw [statement, hleft, hright]
  ring

/-- Faithful formalization of Part II, Entry 5.4.1, equation (5.4.1). -/
theorem identity
    (a q : ℂ) (h : sourceDomain a q) :
    statement a q := by
  by_cases hq0 : q = 0
  · subst q
    exact identity_zero a h.1 h.2.1
  · exact identity_of_ne_zero a q h hq0

end

end RNotes.PartII.Chapter05.Entry_5_4_1


