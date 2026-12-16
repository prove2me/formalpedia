-- Prove2me | Definitions.hex_c8.hex_59.Def_RNotes_PartII_Chapter04_Entry_4_3_5_Continuity
-- name    : RNotes_PartII_Chapter04_Entry_4_3_5_Continuity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:21:25.080704+00:00
-- url     : https://prove2.me/theorems/c8593bf2-715d-5898-a5b1-37b43091e587
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_5_Continuity
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_5_Continuity` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 15 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_5_Continuity of the rnote repository at ff7e780a.

import Definitions.hex_41.hex_de.Def_RNotes_PartII_Chapter04_Entry_4_3_5_Limit
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Sequences

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 4.3.5: removal of the proof-only all-step locus

Both sides of the denominator-cleared identity are locally normally
convergent in `a`.  This file therefore extends the all-step identity across
the countable exceptional set used by the ordinary Bailey kernel.  No source
quotient is restored until the separate literal-domain theorem at the end.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_5

open RNotes
open Filter Topology

noncomputable section

/-! ## Shifted products as reusable denominator tails -/

theorem aPositiveInfinity_eq_denominatorTail (a q : ℂ) :
    aPositiveInfinity a q =
      Entry_4_2_16.denominatorTail (-a) q 0 := by
  simp [aPositiveInfinity, Entry_4_2_16.denominatorTail]

theorem aNegativeTail_eq_denominatorTail (a q : ℂ) (n : ℕ) :
    aNegativeTail a q n =
      Entry_4_2_16.denominatorTail a q (2 * n + 1) := by
  unfold aNegativeTail Entry_4_2_16.denominatorTail
  congr 1
  rw [pow_succ]
  ring

theorem bTail_eq_denominatorTail (b q : ℂ) (n : ℕ) :
    bTail b q n =
      Entry_4_2_16.denominatorTail (-b) (q ^ 2) n := by
  unfold bTail Entry_4_2_16.denominatorTail
  congr 1
  rw [show (q ^ 2) ^ n = q ^ (2 * n) by rw [← pow_mul],
    show 2 * n + 2 = 2 + 2 * n by omega, pow_add]
  ring

theorem continuous_aPositiveInfinity_parameter
    (q : ℂ) (hq : ‖q‖ < 1) :
    Continuous (fun a : ℂ => aPositiveInfinity a q) := by
  rw [show (fun a : ℂ => aPositiveInfinity a q) =
      fun a : ℂ => Entry_4_2_16.denominatorTail (-a) q 0 by
    funext a
    rw [aPositiveInfinity_eq_denominatorTail]]
  exact (Entry_4_2_16.continuous_denominatorTail_parameter q hq 0).comp
    continuous_neg

theorem continuous_aNegativeTail_parameter
    (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Continuous (fun a : ℂ => aNegativeTail a q n) := by
  simpa only [aNegativeTail_eq_denominatorTail] using
    Entry_4_2_16.continuous_denominatorTail_parameter q hq (2 * n + 1)

theorem continuous_H435_parameter
    (b q : ℂ) (n : ℕ) :
    Continuous (fun a : ℂ => H435 a b q n) := by
  unfold H435 Chapter01.Entry_1_3_2.scaledFinitePoch
  fun_prop

/-! ## Normal convergence of the cleared left series -/

theorem continuous_clearedLeftSeries_parameter
    (b q : ℂ) (hq : ‖q‖ < 1) :
    Continuous (fun a : ℂ => clearedLeftSeries a b q) := by
  rw [continuous_iff_continuousAt]
  intro a
  let R : ℝ := ‖a‖ + 1
  let K : ℝ := ‖b‖ + R ^ 2 * ‖q ^ 2‖
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨Ct, hCt0, hCt⟩ :=
    Entry_4_2_16.exists_denominatorTail_norm_bound q hq R hR0
  have hEuler : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hq2
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2 hEuler
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg
      (Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans (hCq 0)
  let D : ℝ := Ct * Ct * Cq
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hmajor : Summable (fun n : ℕ =>
      D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
  have hcont : ContinuousOn
      (fun x : ℂ => ∑' n : ℕ, clearedLeftTerm x b q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      exact (((((continuous_const.mul
        (continuous_H435_parameter b q n)).mul continuous_const).mul
        (continuous_aPositiveInfinity_parameter q hq)).mul
        (continuous_aNegativeTail_parameter q hq n)).div_const _).continuousOn
    · exact hmajor
    · intro n x hx
      have hxR : ‖x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hx2 : ‖x ^ 2‖ ≤ R ^ 2 := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg x) hxR 2
      have hparam : ‖b‖ + ‖-(x ^ 2 * q ^ 2)‖ ≤ K := by
        dsimp [K]
        simp only [norm_neg, norm_mul]
        have hmul :=
          mul_le_mul_of_nonneg_right hx2 (norm_nonneg (q ^ 2))
        linarith
      have hH0 := Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
        b (-(x ^ 2 * q ^ 2)) (q ^ 2) hq2 n
      have hH : ‖H435 x b q n‖ ≤ K ^ n := by
        unfold H435
        exact hH0.trans (pow_le_pow_left₀ (by positivity) hparam n)
      have hpos : ‖aPositiveInfinity x q‖ ≤ Ct := by
        rw [aPositiveInfinity_eq_denominatorTail]
        exact hCt (-x) (by simpa using hxR) 0
      have hneg : ‖aNegativeTail x q n‖ ≤ Ct := by
        rw [aNegativeTail_eq_denominatorTail]
        exact hCt x hxR (2 * n + 1)
      have hweight :
          ‖q ^ (n * (n + 1))‖ ≤ ‖q ^ (n ^ 2)‖ := by
        simp only [norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
      unfold clearedLeftTerm
      simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow]
      have h1 :
          (1 * ‖H435 x b q n‖) * ‖q‖ ^ (n * (n + 1)) ≤
            K ^ n * ‖q‖ ^ (n ^ 2) := by
        exact mul_le_mul (by simpa using hH)
          (by simpa [norm_pow] using hweight) (by positivity) (by positivity)
      have h2 :
          ((1 * ‖H435 x b q n‖) * ‖q‖ ^ (n * (n + 1))) *
              ‖aPositiveInfinity x q‖ ≤
            (K ^ n * ‖q‖ ^ (n ^ 2)) * Ct :=
        mul_le_mul h1 hpos (norm_nonneg _) (by positivity)
      have h3 :
          (((1 * ‖H435 x b q n‖) * ‖q‖ ^ (n * (n + 1))) *
              ‖aPositiveInfinity x q‖) * ‖aNegativeTail x q n‖ ≤
            ((K ^ n * ‖q‖ ^ (n ^ 2)) * Ct) * Ct :=
        mul_le_mul h2 hneg (norm_nonneg _) (by positivity)
      have h4 :
          ((((1 * ‖H435 x b q n‖) * ‖q‖ ^ (n * (n + 1))) *
              ‖aPositiveInfinity x q‖) * ‖aNegativeTail x q n‖) *
              ‖(Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤
            (((K ^ n * ‖q‖ ^ (n ^ 2)) * Ct) * Ct) * Cq :=
        mul_le_mul h3 (hCq n) (norm_nonneg _) (by positivity)
      calc
        1 * ‖H435 x b q n‖ * ‖q‖ ^ (n * (n + 1)) *
              ‖aPositiveInfinity x q‖ * ‖aNegativeTail x q n‖ *
              ‖(Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤
            K ^ n * ‖q‖ ^ (n ^ 2) * Ct * Ct * Cq := h4
        _ = D * (K ^ n * ‖q‖ ^ (n ^ 2)) := by
          dsimp [D]
          ring
  have haOpen : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  simpa [clearedLeftSeries] using
    hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem haOpen)

/-! ## Normal convergence of the cleared right series -/

theorem continuous_clearedRightSeries_parameter
    (b q : ℂ) (hq : ‖q‖ < 1) :
    Continuous (fun a : ℂ => clearedRightSeries a b q) := by
  rw [continuous_iff_continuousAt]
  intro a
  let R : ℝ := ‖a‖ + 1
  let P : ℝ := 1 + R * ‖q‖
  let B : ℝ := ‖b‖ + R ^ 2 * ‖q ^ 2‖
  let K : ℝ := P * B * R
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨Cb, hCb0, hCb⟩ :=
    Entry_4_2_16.exists_denominatorTail_norm_bound
      (q ^ 2) hq2 ‖b‖ (norm_nonneg b)
  have hEuler : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hEuler
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hCq 0)
  let D : ℝ := (1 + R) * Cb * Cq
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hmajor : Summable (fun n : ℕ =>
      D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
  have hcont : ContinuousOn
      (fun x : ℂ => ∑' n : ℕ, clearedRightTerm x b q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      have hp : Continuous
          (fun x : ℂ => Upstream.finiteQPoch (x * q) q n) :=
        (RNotes.PartII.Chapter03.Entry_3_4_2.continuous_finiteQPoch_parameter
          q n).comp (continuous_id.mul continuous_const)
      have hf : Continuous
          (fun x : ℂ => 1 - x * q ^ (2 * n + 1)) := by fun_prop
      exact ((((((hp.mul (continuous_H435_parameter b q n)).mul hf).mul
        (continuous_id.pow n)).mul continuous_const).mul
        continuous_const).div_const _).continuousOn
    · exact hmajor
    · intro n x hx
      have hxR : ‖x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hfinite := Chapter01.EntirePochSeries.norm_finiteQPoch_parameter_le
        q q x R hq hR0 hxR n
      have hfinite' :
          ‖Upstream.finiteQPoch (x * q) q n‖ ≤ P ^ n := by
        simpa [P] using hfinite
      have hx2 : ‖x ^ 2‖ ≤ R ^ 2 := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg x) hxR 2
      have hparam : ‖b‖ + ‖-(x ^ 2 * q ^ 2)‖ ≤ B := by
        dsimp [B]
        simp only [norm_neg, norm_mul]
        have hmul :=
          mul_le_mul_of_nonneg_right hx2 (norm_nonneg (q ^ 2))
        linarith
      have hH0 := Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
        b (-(x ^ 2 * q ^ 2)) (q ^ 2) hq2 n
      have hH : ‖H435 x b q n‖ ≤ B ^ n := by
        unfold H435
        exact hH0.trans (pow_le_pow_left₀ (by positivity) hparam n)
      have hfactor : ‖1 - x * q ^ (2 * n + 1)‖ ≤ 1 + R := by
        calc
          _ ≤ ‖(1 : ℂ)‖ + ‖x * q ^ (2 * n + 1)‖ := norm_sub_le _ _
          _ ≤ 1 + R := by
            rw [norm_one, norm_mul, norm_pow]
            have hpow : ‖q‖ ^ (2 * n + 1) ≤ 1 :=
              pow_le_one₀ (norm_nonneg q) hq.le
            have hmul := mul_le_mul hxR hpow (by positivity) (by positivity)
            nlinarith [hR0]
      have hxpow : ‖x‖ ^ n ≤ R ^ n :=
        pow_le_pow_left₀ (norm_nonneg x) hxR n
      have hcoef :
          ‖Upstream.finiteQPoch (x * q) q n‖ *
              ‖H435 x b q n‖ * ‖x‖ ^ n ≤ K ^ n := by
        calc
          _ ≤ P ^ n * B ^ n * R ^ n := by
            exact mul_le_mul
              (mul_le_mul hfinite' hH (norm_nonneg _) (by positivity))
              hxpow (by positivity) (by positivity)
          _ = K ^ n := by dsimp [K]; rw [mul_pow, mul_pow]
      have hexp : n ^ 2 ≤ n * (5 * n + 3) / 2 := by
        rw [sourceExponent435_eq]
        omega
      have hweight :
          ‖q ^ (n * (5 * n + 3) / 2)‖ ≤ ‖q ^ (n ^ 2)‖ := by
        simp only [norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp
      have htail : ‖bTail b q n‖ ≤ Cb := by
        rw [bTail_eq_denominatorTail]
        exact hCb (-b) (by simp) n
      have h1 :
          (‖Upstream.finiteQPoch (x * q) q n‖ *
              ‖H435 x b q n‖ * ‖x‖ ^ n) *
              ‖1 - x * q ^ (2 * n + 1)‖ ≤
            K ^ n * (1 + R) :=
        mul_le_mul hcoef hfactor (norm_nonneg _) (by positivity)
      have h2 :
          ((‖Upstream.finiteQPoch (x * q) q n‖ *
              ‖H435 x b q n‖ * ‖x‖ ^ n) *
              ‖1 - x * q ^ (2 * n + 1)‖) *
              ‖q ^ (n * (5 * n + 3) / 2)‖ ≤
            (K ^ n * (1 + R)) * ‖q ^ (n ^ 2)‖ :=
        mul_le_mul h1 hweight (norm_nonneg _) (by positivity)
      have h3 :
          (((‖Upstream.finiteQPoch (x * q) q n‖ *
              ‖H435 x b q n‖ * ‖x‖ ^ n) *
              ‖1 - x * q ^ (2 * n + 1)‖) *
              ‖q ^ (n * (5 * n + 3) / 2)‖) * ‖bTail b q n‖ ≤
            ((K ^ n * (1 + R)) * ‖q ^ (n ^ 2)‖) * Cb :=
        mul_le_mul h2 htail (norm_nonneg _) (by positivity)
      have h4 :
          ((((‖Upstream.finiteQPoch (x * q) q n‖ *
              ‖H435 x b q n‖ * ‖x‖ ^ n) *
              ‖1 - x * q ^ (2 * n + 1)‖) *
              ‖q ^ (n * (5 * n + 3) / 2)‖) * ‖bTail b q n‖) *
              ‖(Upstream.finiteQPoch q q n)⁻¹‖ ≤
            (((K ^ n * (1 + R)) * ‖q ^ (n ^ 2)‖) * Cb) * Cq :=
        mul_le_mul h3 (hCq n) (norm_nonneg _) (by positivity)
      unfold clearedRightTerm
      simp only [div_eq_mul_inv, norm_mul, norm_pow]
      calc
        ‖Upstream.finiteQPoch (x * q) q n‖ * ‖H435 x b q n‖ *
              ‖1 - x * q ^ (2 * n + 1)‖ * ‖x‖ ^ n *
              ‖q‖ ^ (n * (5 * n + 3) / 2) * ‖bTail b q n‖ *
              ‖(Upstream.finiteQPoch q q n)⁻¹‖ ≤
            (((K ^ n * (1 + R)) * ‖q ^ (n ^ 2)‖) * Cb) * Cq := by
          convert h4 using 1 <;> (try rfl) <;> simp only [norm_pow] <;> ring
        _ = D * (K ^ n * ‖q‖ ^ (n ^ 2)) := by
          rw [norm_pow]
          dsimp [D]
          ring
  have haOpen : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  simpa [clearedRightSeries] using
    hcont.continuousAt (Metric.closedBall_mem_nhds_of_mem haOpen)

/-! ## Countable proof-only exceptional set -/

/-- The temporary Bailey denominator can vanish only at the two reciprocal
power sequences recorded here. -/
def entry435AllStepExceptional (q : ℂ) : Set ℂ :=
  Set.range (fun m : ℕ => (q ^ (m + 2))⁻¹) ∪
    Set.range (fun m : ℕ => -(q ^ (m + 2))⁻¹)

theorem entry435AllStepExceptional_countable (q : ℂ) :
    (entry435AllStepExceptional q).Countable := by
  exact (Set.countable_range _).union (Set.countable_range _)

theorem entry435AllStepRegular_dense (q : ℂ) :
    Dense (entry435AllStepExceptional q)ᶜ :=
  (entry435AllStepExceptional_countable q).dense_compl ℂ

/-- Outside the explicit two-sequence set, all ordinary Bailey prefixes are
nonzero. -/
theorem entry435AllStepRegular_of_not_mem
    (a q : ℂ) (hq0 : q ≠ 0)
    (ha : a ∉ entry435AllStepExceptional q) :
    ∀ n : ℕ,
      Upstream.finiteQPoch (a ^ 2 * q ^ 4) (q ^ 2) n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro m
  change 1 - (a ^ 2 * q ^ 4) * (q ^ 2) ^ m ≠ 0
  intro hzero
  have hprod : (a ^ 2 * q ^ 4) * (q ^ 2) ^ m = 1 :=
    (sub_eq_zero.mp hzero).symm
  let z : ℂ := a * q ^ (m + 2)
  have hzsq : z ^ 2 = 1 := by
    dsimp [z]
    calc
      (a * q ^ (m + 2)) ^ 2 =
          (a ^ 2 * q ^ 4) * (q ^ 2) ^ m := by
        rw [mul_pow, ← pow_mul]
        ring
      _ = 1 := hprod
  have hfactor : (z - 1) * (z + 1) = 0 := by
    calc
      (z - 1) * (z + 1) = z ^ 2 - 1 := by ring
      _ = 0 := by rw [hzsq]; ring
  rcases mul_eq_zero.mp hfactor with hpos | hneg
  · have hz : z = 1 := sub_eq_zero.mp hpos
    have hqpow : q ^ (m + 2) ≠ 0 := pow_ne_zero _ hq0
    have hvalue : a = (q ^ (m + 2))⁻¹ := by
      dsimp [z] at hz
      field_simp [hqpow]
      exact hz
    apply ha
    apply Set.mem_union_left
    exact ⟨m, hvalue.symm⟩
  · have hz : z = -1 := by
      exact eq_neg_of_add_eq_zero_left hneg
    have hqpow : q ^ (m + 2) ≠ 0 := pow_ne_zero _ hq0
    have hvalue : a = -(q ^ (m + 2))⁻¹ := by
      dsimp [z] at hz
      field_simp [hqpow]
      exact hz
    apply ha
    apply Set.mem_union_right
    exact ⟨m, hvalue.symm⟩

/-- Every target parameter is approached by all-step regular parameters. -/
theorem exists_entry435AllStep_approximation
    (a q : ℂ) (hq0 : q ≠ 0) :
    ∃ u : ℕ → ℂ,
      Tendsto u atTop (𝓝 a) ∧
      ∀ j n : ℕ,
        Upstream.finiteQPoch
          ((u j) ^ 2 * q ^ 4) (q ^ 2) n ≠ 0 := by
  have hclosure : a ∈ closure (entry435AllStepExceptional q)ᶜ := by
    rw [(entry435AllStepRegular_dense q).closure_eq]
    exact Set.mem_univ a
  obtain ⟨u, huMem, huLim⟩ := mem_closure_iff_seq_limit.mp hclosure
  refine ⟨u, huLim, ?_⟩
  intro j
  exact entry435AllStepRegular_of_not_mem (u j) q hq0 (huMem j)

/-! ## Corrected and literal theorems -/

/-- Corrected denominator-cleared Entry 4.3.5 on the full chapter disk. -/
theorem entry435_cleared_identity
    (a b q : ℂ) (hq : ‖q‖ < 1) :
    clearedStatement a b q := by
  by_cases hq0 : q = 0
  · subst q
    apply entry435_cleared_identity_allStep a b 0 (by norm_num)
    intro n
    simpa using finiteEulerPochhammer_ne_zero (0 : ℂ) (by norm_num) n
  · obtain ⟨u, huLim, huAll⟩ :=
      exists_entry435AllStep_approximation a q hq0
    have hseq : ∀ j : ℕ,
        clearedLeftSeries (u j) b q = clearedRightSeries (u j) b q := by
      intro j
      exact entry435_cleared_identity_allStep
        (u j) b q hq (huAll j)
    have hL :
        Tendsto (fun j : ℕ => clearedLeftSeries (u j) b q)
          atTop (𝓝 (clearedLeftSeries a b q)) :=
      (continuous_clearedLeftSeries_parameter b q hq).continuousAt.tendsto.comp
        huLim
    have hR :
        Tendsto (fun j : ℕ => clearedRightSeries (u j) b q)
          atTop (𝓝 (clearedRightSeries a b q)) :=
      (continuous_clearedRightSeries_parameter b q hq).continuousAt.tendsto.comp
        huLim
    have hR' :
        Tendsto (fun j : ℕ => clearedLeftSeries (u j) b q)
          atTop (𝓝 (clearedRightSeries a b q)) := by
      have heq :
          (fun j : ℕ => clearedLeftSeries (u j) b q) =
            (fun j : ℕ => clearedRightSeries (u j) b q) := by
        funext j
        exact hseq j
      rw [heq]
      exact hR
    exact tendsto_nhds_unique hL hR'

/-- The printed quotient identity on the explicit locus where its ordinary
division syntax is meaningful. -/
theorem entry435_literal_identity
    (a b q : ℂ) (h : literalDomain a b q) :
    statement a b q := by
  unfold statement
  apply mul_left_cancel₀ (a_infinity_ne_zero_of_literalDomain a b q h)
  calc
    aInfinity a q * leftSeries a b q = clearedLeftSeries a b q :=
      leftSeries_bridge a b q h
    _ = clearedRightSeries a b q :=
      entry435_cleared_identity a b q h.1
    _ = aInfinity a q * rightSeries a b q :=
      (rightSeries_bridge a b q h).symm

end

end RNotes.PartII.Chapter04.Entry_4_3_5


