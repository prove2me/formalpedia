-- Prove2me | Definitions.hex_9f.hex_6e.Def_RNotes_P2M_PartII_entry_4_2_4_aux
-- name    : RNotes_P2M_PartII_entry_4_2_4_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:15:15.064856+00:00
-- url     : https://prove2.me/theorems/9f6e40df-3838-5b73-b060-6d892aa223cd
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_4_2_4_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_4_2_4_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_4_2_4_aux of the rnote repository at ff7e780a.

import Definitions.hex_e1.hex_fb.Def_RamanujanLostNotebook_PartII_ch04_ch04ScaledPoch
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_fb.hex_3a.Def_RNotes_PartII_Chapter04_Entry_4_2_4
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-! Continuity of the two homogeneous series of Entry 4.2.4 in the
parameter `b`, used to remove the `DenominatorAdmissible` hypothesis
by a density argument. -/

namespace RamanujanLostNotebook.PartII

noncomputable section

private lemma qPoch_prod_form : ∀ (x y : ℂ) (m : ℕ),
    RNotesQseries.qPoch x y m = ∏ j ∈ Finset.range m, (1 - x * y ^ j) := by
  intro x y m
  induction m with
  | zero => simp [RNotesQseries.qPoch_zero]
  | succ m ih =>
      rw [RNotesQseries.qPoch_succ, ih, Finset.prod_range_succ]

private lemma qPoch_eq_finite : ∀ (x y : ℂ) (m : ℕ),
    qPoch x y m = RNotes.Upstream.finiteQPoch x y m := by
  intro x y m
  change qPoch x y m = RNotesQseries.qPoch x y m
  rw [qPoch_prod_form]
  rfl

private lemma qPochInf_eq : ∀ (x y : ℂ),
    qPochInf x y = RNotes.qPochhammerInfinity x y := by
  intro x y
  simp [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]

/-- Continuity of the left homogeneous series in the parameter `b`. -/
theorem continuous_leftSeries_in_b (a q : ℂ) (hq : ‖q‖ < 1) :
    Continuous (fun b : ℂ => ∑' n : ℕ,
      ch04ScaledPoch b (a * q) q n * q ^ (n * (n + 1) / 2) / qPoch q q n) := by
  rw [continuous_iff_continuousAt]
  intro b0
  let R : ℝ := ‖b0‖ + 1
  let K : ℝ := R + ‖a‖
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hb0closed : b0 ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [R]; linarith
  have hEuler : qPochInf q q ≠ 0 := by
    rw [qPochInf_eq]
    exact RNotes.eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cq, hCq⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hEuler
  have hCq0 : 0 ≤ Cq := (norm_nonneg _).trans (hCq 0)
  let z : ℂ := (K : ℂ) * q
  have hmajor : Summable (fun n : ℕ => Cq * ‖RNotes.thetaNatTerm z q n‖) :=
    (RNotes.summable_thetaNatTerm z q hq).norm.mul_left Cq
  have hcontinuous : ContinuousOn
      (fun X : ℂ => ∑' n : ℕ,
        ch04ScaledPoch X (a * q) q n * q ^ (n * (n + 1) / 2) / qPoch q q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      unfold ch04ScaledPoch
      fun_prop
    · exact hmajor
    · intro n X hX
      have hXR : ‖X‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hX
      have hch : ch04ScaledPoch X (a * q) q n =
          RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch X (-(a * q)) q n := by
        simp only [ch04ScaledPoch, RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch]
        apply Finset.prod_congr rfl
        intro k hk
        ring
      have hH : ‖ch04ScaledPoch X (a * q) q n‖ ≤ K ^ n := by
        rw [hch]
        have h := RNotes.PartII.Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
          X (-(a * q)) q hq n
        calc
          ‖RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch X (-(a * q)) q n‖
              ≤ (‖X‖ + ‖-(a * q)‖) ^ n := h
          _ ≤ (R + ‖a‖) ^ n := by
                apply pow_le_pow_left₀ (by positivity)
                rw [norm_neg, norm_mul]
                nlinarith [mul_le_of_le_one_right (norm_nonneg a) hq.le]
          _ = K ^ n := rfl
      have htheta : K ^ n * ‖q‖ ^ (n * (n + 1) / 2) = ‖RNotes.thetaNatTerm z q n‖ := by
        dsimp [z]
        simp only [RNotes.thetaNatTerm, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hK0, mul_pow,
          RNotes.forward_triangular_eq_choose_add, pow_add]
        ring
      have hCq' : ‖qPoch q q n‖⁻¹ ≤ Cq := by
        rw [← norm_inv, qPoch_eq_finite]; exact hCq n
      simp only [norm_mul, norm_pow, norm_inv, div_eq_mul_inv]
      calc
        ‖ch04ScaledPoch X (a * q) q n‖ * ‖q‖ ^ (n * (n + 1) / 2) *
            ‖qPoch q q n‖⁻¹
            ≤ (K ^ n * ‖q‖ ^ (n * (n + 1) / 2)) * Cq := by
              exact mul_le_mul (mul_le_mul_of_nonneg_right hH (by positivity))
                hCq' (by positivity) (by positivity)
        _ = Cq * ‖RNotes.thetaNatTerm z q n‖ := by rw [htheta]; ring
  have hb0open : b0 ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]; linarith
  exact hcontinuous.continuousAt (Metric.closedBall_mem_nhds_of_mem hb0open)

/-- Continuity of the right homogeneous series in the parameter `b`. -/
theorem continuous_rightSeries_in_b (a q : ℂ) (hq : ‖q‖ < 1) :
    Continuous (fun b : ℂ => ∑' n : ℕ,
      ch04ScaledPoch b (a * q) q n * qPoch (-a * q) q n *
        (1 + a * q ^ (2 * n + 1)) * a ^ n * q ^ (2 * n ^ 2 + n) *
        qPochInf (-b * q ^ (n + 1)) q / qPoch q q n) := by
  rw [continuous_iff_continuousAt]
  intro b0
  let R : ℝ := ‖b0‖ + 1
  let K : ℝ := (R + ‖a‖) * ‖a‖
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hb0closed : b0 ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [R]; linarith
  have hEuler : qPochInf q q ≠ 0 := by
    rw [qPochInf_eq]
    exact RNotes.eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cq, hCq⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hEuler
  have hCq0 : 0 ≤ Cq := (norm_nonneg _).trans (hCq 0)
  obtain ⟨CP, hCP⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-a * q) q hq
  have hCP0 : 0 ≤ CP := (norm_nonneg _).trans (hCP 0)
  have hqInfCont : Continuous (fun x : ℂ => RNotes.qPochhammerInfinity (x * q) q) :=
    RNotes.PartII.Chapter04.Entry_4_2_1.continuous_aqPochhammerInfinity q hq
  obtain ⟨CQinf0, hCQinf0⟩ :=
    (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hqInfCont.continuousOn
  let CQinf : ℝ := max 0 CQinf0
  have hCQinf0' : 0 ≤ CQinf := le_max_left _ _
  have hQinf : ∀ (b : ℂ), ‖b‖ ≤ R → ∀ n,
      ‖qPochInf (-b * q ^ (n + 1)) q‖ ≤ CQinf := by
    intro b hb n
    have hx : ‖-b * q ^ n‖ ≤ R := by
      rw [norm_mul, norm_neg, norm_pow]
      calc
        ‖b‖ * ‖q‖ ^ n ≤ R * 1 := by
          apply mul_le_mul hb (pow_le_one₀ (norm_nonneg q) hq.le)
            (by positivity) (by positivity)
        _ = R := by ring
    have hmem : -b * q ^ n ∈ Metric.closedBall (0 : ℂ) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx
    have h := hCQinf0 (-b * q ^ n) hmem
    have harg : (-b * q ^ n) * q = -b * q ^ (n + 1) := by
      rw [pow_succ]; ring
    rw [qPochInf_eq, ← harg]
    exact h.trans (le_max_right _ _)
  let D : ℝ := CP * (1 + ‖a‖) * CQinf * Cq
  have hD0 : 0 ≤ D := by positivity
  have hmajor : Summable (fun n : ℕ => D * (K ^ n * ‖q ^ (n ^ 2)‖)) :=
    (RNotes.PartII.Chapter04.Entry_4_2_1.summable_pow_mul_square K q hK0 hq).mul_left D
  have hcontinuous : ContinuousOn
      (fun X : ℂ => ∑' n : ℕ,
        ch04ScaledPoch X (a * q) q n * qPoch (-a * q) q n *
          (1 + a * q ^ (2 * n + 1)) * a ^ n * q ^ (2 * n ^ 2 + n) *
          qPochInf (-X * q ^ (n + 1)) q / qPoch q q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      have hqinf_cont : Continuous (fun X : ℂ => qPochInf (-X * q ^ (n + 1)) q) := by
        simp only [qPochInf_eq]
        have hcomp : Continuous (fun X : ℂ =>
            RNotes.qPochhammerInfinity ((-(X * q ^ n)) * q) q) :=
          hqInfCont.comp (by fun_prop)
        convert hcomp using 1
        funext X
        rw [pow_succ]; ring
      unfold ch04ScaledPoch
      fun_prop
    · exact hmajor
    · intro n X hX
      have hXR : ‖X‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hX
      have hch : ch04ScaledPoch X (a * q) q n =
          RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch X (-(a * q)) q n := by
        unfold ch04ScaledPoch RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
        apply Finset.prod_congr rfl
        intro k hk
        ring
      have hH : ‖ch04ScaledPoch X (a * q) q n‖ ≤ (R + ‖a‖) ^ n := by
        rw [hch]
        have h := RNotes.PartII.Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
          X (-(a * q)) q hq n
        calc
          ‖RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch X (-(a * q)) q n‖
              ≤ (‖X‖ + ‖-(a * q)‖) ^ n := h
          _ ≤ (R + ‖a‖) ^ n := by
                apply pow_le_pow_left₀ (by positivity)
                rw [norm_neg, norm_mul]
                linarith [mul_le_of_le_one_right (norm_nonneg a) hq.le]
      have hP : ‖qPoch (-a * q) q n‖ ≤ CP := by
        rw [qPoch_eq_finite]; exact hCP n
      have hlin : ‖1 + a * q ^ (2 * n + 1)‖ ≤ 1 + ‖a‖ := by
        calc
          ‖1 + a * q ^ (2 * n + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖a * q ^ (2 * n + 1)‖ := norm_add_le _ _
          _ = 1 + ‖a‖ * ‖q‖ ^ (2 * n + 1) := by rw [norm_mul, norm_pow]; norm_num
          _ ≤ 1 + ‖a‖ := by
            have hqpow : ‖q‖ ^ (2 * n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
            nlinarith [mul_le_of_le_one_right (norm_nonneg a) hqpow]
      have hQinv : ‖qPoch q q n‖⁻¹ ≤ Cq := by
        rw [← norm_inv, qPoch_eq_finite]; exact hCq n
      have hqpow : ‖q‖ ^ (2 * n ^ 2 + n) ≤ ‖q‖ ^ (n ^ 2) := by
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
      have hQinf_n := hQinf X hXR n
      simp only [norm_mul, norm_pow, norm_inv, div_eq_mul_inv]
      calc
        ‖ch04ScaledPoch X (a * q) q n‖ * ‖qPoch (-a * q) q n‖ *
            ‖1 + a * q ^ (2 * n + 1)‖ * ‖a‖ ^ n * ‖q‖ ^ (2 * n ^ 2 + n) *
            ‖qPochInf (-X * q ^ (n + 1)) q‖ * ‖qPoch q q n‖⁻¹
            ≤ (R + ‖a‖) ^ n * CP * (1 + ‖a‖) * ‖a‖ ^ n *
                ‖q‖ ^ (n ^ 2) * CQinf * Cq := by
              gcongr
        _ = D * (K ^ n * ‖q‖ ^ (n ^ 2)) := by
              dsimp [D, K]
              rw [mul_pow]
              ring
  have hb0open : b0 ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]; linarith
  exact hcontinuous.continuousAt (Metric.closedBall_mem_nhds_of_mem hb0open)

end

end RamanujanLostNotebook.PartII


