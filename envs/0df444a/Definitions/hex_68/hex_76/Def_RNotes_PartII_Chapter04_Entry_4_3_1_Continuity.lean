-- Prove2me | Definitions.hex_68.hex_76.Def_RNotes_PartII_Chapter04_Entry_4_3_1_Continuity
-- name    : RNotes_PartII_Chapter04_Entry_4_3_1_Continuity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:15:01.45285+00:00
-- url     : https://prove2.me/theorems/6876241f-3c0d-5a1f-9441-3459abe8bf13
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_1_Continuity
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_1_Continuity` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 34 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_1_Continuity of the rnote repository at 10f18208.

import Definitions.hex_a6.hex_3b.Def_RNotes_PartII_Chapter04_Entry_4_3_1
import Definitions.hex_f0.hex_6e.Def_RNotes_PartII_Chapter04_Entry_4_2_16_Continuity

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Analytic continuation helpers for Entry 4.3.1

The finite Bailey certificate is elementary. Passing from it to the source
identity requires locally normal convergence; this file keeps that analytic
layer separate from the finite algebra.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_1

open RNotes
open Filter Topology
open scoped BigOperators

/-- The right tail is the already bounded denominator tail at the even
shift. -/
theorem rightTail_eq_denominatorTail (b q : ℂ) (n : ℕ) :
    rightTail b q n =
      Entry_4_2_16.denominatorTail b q (2 * n) := by
  simp only [rightTail, Entry_4_2_16.denominatorTail]
  apply congrArg (fun z : ℂ => qPochhammerInfinity z q)
  rw [pow_succ]
  ring

theorem continuous_rightTail_parameter
    (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    Continuous (fun b : ℂ => rightTail b q n) := by
  simpa only [rightTail_eq_denominatorTail] using
    Entry_4_2_16.continuous_denominatorTail_parameter q hq (2 * n)

/-- Numerator tails are uniformly bounded on parameter disks; no
nonvanishing premise is involved because these products are never divided
out. -/
theorem exists_rightTail_norm_bound
    (q : ℂ) (hq : chapterDomain q) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℂ, ‖b‖ ≤ R →
      ∀ n : ℕ, ‖rightTail b q n‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ :=
    Entry_4_2_16.exists_denominatorTail_norm_bound q hq R hR
  exact ⟨C, hC0, fun b hb n => by
    rw [rightTail_eq_denominatorTail]
    exact hC b hb (2 * n)⟩

theorem continuous_oddAQInfinity_parameter
    (q : ℂ) (hq : chapterDomain q) :
    Continuous (fun a : ℂ => oddAQInfinity a q) := by
  have hbase := Entry_4_2_1.continuous_aqPochhammerInfinity
    (q ^ 2) (norm_sq_lt_one q hq)
  have hin : Continuous (fun a : ℂ => a * q) :=
    continuous_id.mul continuous_const
  have hcomp := hbase.comp hin
  have heq :
      (fun a : ℂ => oddAQInfinity a q) =
        (fun a : ℂ =>
          qPochhammerInfinity ((a * q) * q ^ 2) (q ^ 2)) := by
    funext a
    unfold oddAQInfinity
    apply congrArg (fun z : ℂ => qPochhammerInfinity z (q ^ 2))
    ring
  rw [heq]
  first | exact hcomp | (have hsimpa_aux := hcomp; simp only [Function.comp_apply, Continuous] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hcomp; simp only [Function.comp_apply, Continuous] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta Function.comp_apply; simpa only [Function.comp_apply, Continuous] using hcomp) | (delta Continuous; simpa only [Function.comp_apply, Continuous] using hcomp) | simpa only [Function.comp_apply, Continuous] using hcomp

theorem continuous_evenAQTail_parameter
    (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    Continuous (fun a : ℂ => evenAQTail a q n) := by
  have hbase := Entry_4_2_1.continuous_aqPochhammerInfinity
    (q ^ 2) (norm_sq_lt_one q hq)
  have hin : Continuous (fun a : ℂ => a * q ^ (2 * n)) :=
    continuous_id.mul continuous_const
  have hcomp := hbase.comp hin
  have heq :
      (fun a : ℂ => evenAQTail a q n) =
        (fun a : ℂ =>
          qPochhammerInfinity ((a * q ^ (2 * n)) * q ^ 2) (q ^ 2)) := by
    funext a
    unfold evenAQTail
    apply congrArg (fun z : ℂ => qPochhammerInfinity z (q ^ 2))
    rw [pow_add]
    ring
  rw [heq]
  first | exact hcomp | (have hsimpa_aux := hcomp; simp only [Function.comp_apply, Continuous] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hcomp; simp only [Function.comp_apply, Continuous] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta Function.comp_apply; simpa only [Function.comp_apply, Continuous] using hcomp) | (delta Continuous; simpa only [Function.comp_apply, Continuous] using hcomp) | simpa only [Function.comp_apply, Continuous] using hcomp

theorem exists_evenAQTail_norm_bound
    (q : ℂ) (hq : chapterDomain q) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℂ, ‖a‖ ≤ R →
      ∀ n : ℕ, ‖evenAQTail a q n‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ :=
    Entry_4_2_16.exists_denominatorTail_norm_bound
      (q ^ 2) (norm_sq_lt_one q hq) R hR
  refine ⟨C, hC0, fun a ha n => ?_⟩
  have h := hC (-a) (by simpa using ha) n
  simp only [Entry_4_2_16.denominatorTail, neg_neg] at h
  change
    ‖qPochhammerInfinity (a * q ^ 2 * (q ^ 2) ^ n) (q ^ 2)‖ ≤ C
    at h
  have harg :
      a * q ^ 2 * (q ^ 2) ^ n =
        a * q ^ (2 * n + 2) := by
    rw [(pow_mul q 2 n).symm, pow_add]
    ring
  rw [harg] at h
  exact h

theorem exists_oddAQInfinity_norm_bound
    (q : ℂ) (hq : chapterDomain q) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℂ, ‖a‖ ≤ R →
      ‖oddAQInfinity a q‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ :=
    Entry_4_2_16.exists_denominatorTail_norm_bound
      (q ^ 2) (norm_sq_lt_one q hq) R hR
  refine ⟨C, hC0, fun a ha => ?_⟩
  have haq : ‖a * q‖ ≤ R := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg a) hq.le).trans ha
  have h := hC (-(a * q)) (by simpa using haq) 0
  simp only [Entry_4_2_16.denominatorTail, neg_neg, pow_zero, mul_one] at h
  change ‖qPochhammerInfinity (a * q * q ^ 2) (q ^ 2)‖ ≤ C at h
  have harg : a * q * q ^ 2 = a * q ^ 3 := by
    ring
  rw [harg] at h
  exact h

theorem norm_H_le
    (a b q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    ‖H a b q n‖ ≤ (‖b‖ + ‖a * q‖) ^ n := by
  simpa [H] using
    Chapter01.Entry_1_3_2.norm_scaledFinitePoch_le_general
      b (a * q) q hq n

/-- The source exponent gives at least square decay, so any fixed
exponential coefficient is summable on the chapter disk. -/
theorem summable_pow_mul_sourceExponent
    (K : ℝ) (q : ℂ) (hK : 0 ≤ K) (hq : chapterDomain q) :
    Summable (fun n : ℕ => K ^ n * ‖q ^ sourceExponent n‖) := by
  have hbase := Entry_4_2_1.summable_pow_mul_square K q hK hq
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg hK n) (norm_nonneg _)) _ hbase
  intro n
  have hexp : n ^ 2 ≤ sourceExponent n := by
    unfold sourceExponent
    omega
  rw [norm_pow, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp)
    (pow_nonneg hK n)

/-- After the genuine even denominator family is cleared globally, the
left series is entire in `a`; the triangular q-weight controls the finite
homogeneous numerator on every parameter disk. -/
theorem continuous_clearedLeftSeries_parameter
    (b q : ℂ) (hq : chapterDomain q) :
    Continuous (fun a : ℂ => clearedLeftSeries a b q) := by
  rw [continuous_iff_continuousAt]
  intro a
  let R : ℝ := ‖a‖ + 1
  let K : ℝ := ‖b‖ + R * ‖q‖
  have hR0 : 0 ≤ R := by
    dsimp [R]
    positivity
  have hK0 : 0 ≤ K := by
    dsimp [K]
    positivity
  obtain ⟨Ce, hCe0, hCe⟩ :=
    exists_evenAQTail_norm_bound q hq R hR0
  obtain ⟨Co, hCo0, hCo⟩ :=
    exists_oddAQInfinity_norm_bound q hq R hR0
  have hEuler : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hEuler
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hCq 0)
  let D : ℝ := Ce * Co * Cq
  have hD0 : 0 ≤ D := by
    dsimp [D]
    positivity
  let z : ℂ := (K : ℂ) * q
  have hmajor : Summable (fun n : ℕ =>
      D * ‖thetaNatTerm z q n‖) :=
    (summable_thetaNatTerm z q hq).norm.mul_left D
  have hcont : ContinuousOn
      (fun x : ℂ => ∑' n : ℕ, clearedLeftTerm x b q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      have hH : Continuous (fun x : ℂ => H x b q n) := by
        unfold H Chapter01.Entry_1_3_2.scaledFinitePoch
        fun_prop
      exact ((((hH.mul continuous_const).mul
        (continuous_evenAQTail_parameter q hq n)).mul
        (continuous_oddAQInfinity_parameter q hq)).div_const _).continuousOn
    · exact hmajor
    · intro n x hx
      have hxR : ‖x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hxq : ‖x * q‖ ≤ R * ‖q‖ := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hxR (norm_nonneg q)
      have hsum : ‖b‖ + ‖x * q‖ ≤ K := by
        dsimp [K]
        linarith
      have hH0 := norm_H_le x b q hq n
      have hH : ‖H x b q n‖ ≤ K ^ n :=
        hH0.trans (pow_le_pow_left₀ (by positivity) hsum n)
      have he := hCe x hxR n
      have ho := hCo x hxR
      have htheta :
          K ^ n * ‖q ^ RNotesQseries.triangular n‖ =
            ‖thetaNatTerm z q n‖ := by
        dsimp [z]
        simp only [thetaNatTerm, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hK0, mul_pow,
          RNotesQseries.triangular,
          RNotes.forward_triangular_eq_choose_add, pow_add]
        ring
      have h1 :
          ‖H x b q n‖ *
              ‖q ^ RNotesQseries.triangular n‖ ≤
            K ^ n * ‖q ^ RNotesQseries.triangular n‖ :=
        mul_le_mul_of_nonneg_right hH (norm_nonneg _)
      have h2 :
          (‖H x b q n‖ *
              ‖q ^ RNotesQseries.triangular n‖) *
              ‖evenAQTail x q n‖ ≤
            (K ^ n * ‖q ^ RNotesQseries.triangular n‖) * Ce :=
        mul_le_mul h1 he (norm_nonneg _) (by positivity)
      have h3 :
          ((‖H x b q n‖ *
              ‖q ^ RNotesQseries.triangular n‖) *
              ‖evenAQTail x q n‖) * ‖oddAQInfinity x q‖ ≤
            ((K ^ n * ‖q ^ RNotesQseries.triangular n‖) * Ce) * Co :=
        mul_le_mul h2 ho (norm_nonneg _) (by positivity)
      have h4 :
          (((‖H x b q n‖ *
              ‖q ^ RNotesQseries.triangular n‖) *
              ‖evenAQTail x q n‖) * ‖oddAQInfinity x q‖) *
              ‖(Upstream.finiteQPoch q q n)⁻¹‖ ≤
            (((K ^ n * ‖q ^ RNotesQseries.triangular n‖) * Ce) * Co) * Cq :=
        mul_le_mul h3 (hCq n) (norm_nonneg _) (by positivity)
      unfold clearedLeftTerm
      simp only [div_eq_mul_inv, norm_mul]
      calc
        _ ≤ (((K ^ n * ‖q ^ RNotesQseries.triangular n‖) * Ce) * Co) * Cq := h4
        _ = D * ‖thetaNatTerm z q n‖ := by
          rw [← htheta]
          dsimp [D]
          ring
  have haOpen : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  exact hcont.continuousAt
    (Metric.closedBall_mem_nhds_of_mem haOpen)

theorem continuous_clearedLeftSeries_secondParameter
    (a q : ℂ) (hq : chapterDomain q) :
    Continuous (fun b : ℂ => clearedLeftSeries a b q) := by
  rw [continuous_iff_continuousAt]
  intro b
  let R : ℝ := ‖b‖ + 1
  let K : ℝ := R + ‖a * q‖
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨Ce, hCe0, hCe⟩ :=
    exists_evenAQTail_norm_bound q hq ‖a‖ (norm_nonneg a)
  obtain ⟨Co, hCo0, hCo⟩ :=
    exists_oddAQInfinity_norm_bound q hq ‖a‖ (norm_nonneg a)
  have hEuler : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hEuler
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hCq 0)
  let D : ℝ := Ce * Co * Cq
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  let z : ℂ := (K : ℂ) * q
  have hmajor : Summable (fun n : ℕ =>
      D * ‖thetaNatTerm z q n‖) :=
    (summable_thetaNatTerm z q hq).norm.mul_left D
  have hcont : ContinuousOn
      (fun x : ℂ => ∑' n : ℕ, clearedLeftTerm a x q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      have hH : Continuous (fun x : ℂ => H a x q n) := by
        unfold H Chapter01.Entry_1_3_2.scaledFinitePoch
        fun_prop
      exact ((((hH.mul continuous_const).mul continuous_const).mul
        continuous_const).div_const _).continuousOn
    · exact hmajor
    · intro n x hx
      have hxR : ‖x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hsum : ‖x‖ + ‖a * q‖ ≤ K := by
        dsimp [K]
        linarith
      have hH : ‖H a x q n‖ ≤ K ^ n :=
        (norm_H_le a x q hq n).trans
          (pow_le_pow_left₀ (by positivity) hsum n)
      have he := hCe a (le_refl _) n
      have ho := hCo a (le_refl _)
      have htheta :
          K ^ n * ‖q ^ RNotesQseries.triangular n‖ =
            ‖thetaNatTerm z q n‖ := by
        dsimp [z]
        simp only [thetaNatTerm, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hK0, mul_pow,
          RNotesQseries.triangular,
          RNotes.forward_triangular_eq_choose_add, pow_add]
        ring
      unfold clearedLeftTerm
      simp only [div_eq_mul_inv, norm_mul]
      calc
        _ ≤ K ^ n * ‖q ^ RNotesQseries.triangular n‖ *
              Ce * Co * Cq := by
          gcongr
          exact hCq n
        _ = D * ‖thetaNatTerm z q n‖ := by
          rw [← htheta]
          dsimp [D]
          ring
  have hbOpen : b ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  exact hcont.continuousAt
    (Metric.closedBall_mem_nhds_of_mem hbOpen)

/-- The polynomially continued right series is entire in `a`; all
parameter-dependent factors are numerators, and the exponent `5*n^2+n`
dominates their exponential growth on compact disks. -/
theorem continuous_correctedRightSeries_parameter
    (b q : ℂ) (hq : chapterDomain q) :
    Continuous (fun a : ℂ => correctedRightSeries a b q) := by
  rw [continuous_iff_continuousAt]
  intro a
  let R : ℝ := ‖a‖ + 1
  let Rv : ℝ := R * ‖q‖
  let Bv : ℝ := 1 + Rv * ‖q ^ 2‖
  let Bh : ℝ := ‖b‖ + R * ‖q‖
  let K : ℝ := Bv * Bh ^ 2 * R
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hRv0 : 0 ≤ Rv := mul_nonneg hR0 (norm_nonneg q)
  have hBv0 : 0 ≤ Bv := by dsimp [Bv]; positivity
  have hBh0 : 0 ≤ Bh := by dsimp [Bh]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨Ct, hCt0, hCt⟩ :=
    exists_rightTail_norm_bound q hq ‖b‖ (norm_nonneg b)
  have hEuler : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) (norm_sq_lt_one q hq)
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) (norm_sq_lt_one q hq) hEuler
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans
      (hCq 0)
  let D : ℝ := (1 + Rv) * Ct * Cq
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hmajor : Summable (fun n : ℕ =>
      D * (K ^ n * ‖q‖ ^ sourceExponent n)) := by
    simpa only [norm_pow] using
      (summable_pow_mul_sourceExponent K q hK0 hq).mul_left D
  have hcont : ContinuousOn
      (fun x : ℂ => ∑' n : ℕ, correctedRightTerm x b q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      have hv : Continuous (fun x : ℂ =>
          RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
            (x * q) (q ^ 2) n) :=
        (RNotes.PartII.Chapter03.Entry_3_6_6.Watson.continuous_vwpContinuation
          (q ^ 2) n).comp (continuous_id.mul continuous_const)
      have hH : Continuous (fun x : ℂ => H x b q (2 * n)) := by
        unfold H Chapter01.Entry_1_3_2.scaledFinitePoch
        fun_prop
      unfold correctedRightTerm
      exact ((((((continuous_const.mul hv).mul hH).mul
        (continuous_id.pow n)).mul continuous_const).mul
        continuous_const).div_const _).continuousOn
    · exact hmajor
    · intro n x hx
      have hxR : ‖x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hxq : ‖x * q‖ ≤ Rv := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hxR (norm_nonneg q)
      have hv := Entry_4_2_16.norm_vwpContinuation_le
        (x * q) (q ^ 2) Rv hRv0 hxq (norm_sq_lt_one q hq) n
      have hH0 := norm_H_le x b q hq (2 * n)
      have hbase : ‖b‖ + ‖x * q‖ ≤ Bh := by
        dsimp [Bh, Rv]
        linarith
      have hH : ‖H x b q (2 * n)‖ ≤ (Bh ^ 2) ^ n := by
        calc
          _ ≤ (‖b‖ + ‖x * q‖) ^ (2 * n) := hH0
          _ ≤ Bh ^ (2 * n) :=
            pow_le_pow_left₀ (by positivity) hbase (2 * n)
          _ = (Bh ^ 2) ^ n := by rw [pow_mul]
      have hxpow : ‖x‖ ^ n ≤ R ^ n :=
        pow_le_pow_left₀ (norm_nonneg x) hxR n
      have htail := hCt b (le_refl _) n
      have hcore :
          ‖RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (x * q) (q ^ 2) n‖ *
              ‖H x b q (2 * n)‖ * ‖x‖ ^ n ≤
            (1 + Rv) * K ^ n := by
        calc
          _ ≤ ((1 + Rv) * Bv ^ n) * (Bh ^ 2) ^ n * R ^ n :=
            mul_le_mul
              (mul_le_mul hv hH (norm_nonneg _) (by positivity))
              hxpow (by positivity) (by positivity)
          _ = (1 + Rv) * K ^ n := by
            dsimp [Bv, K]
            rw [mul_pow, mul_pow]
            ring
      unfold correctedRightTerm
      simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow]
      have hcore' :
          ‖RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (x * q) (q ^ 2) n‖ *
              ‖H x b q (n * 2)‖ * ‖x‖ ^ n ≤
            (1 + Rv) * K ^ n := by
        simpa only [Nat.mul_comm] using hcore
      have htailEuler :
          ‖q‖ ^ sourceExponent n * ‖rightTail b q n‖ *
              ‖(Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤
            ‖q‖ ^ sourceExponent n * Ct * Cq := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left htail
            (pow_nonneg (norm_nonneg q) _))
          (hCq n) (norm_nonneg _) (by positivity)
      calc
        _ = (‖RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (x * q) (q ^ 2) n‖ *
              ‖H x b q (n * 2)‖ * ‖x‖ ^ n) *
              (‖q‖ ^ sourceExponent n * ‖rightTail b q n‖ *
                ‖(Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖) := by
          ring
        _ ≤ ((1 + Rv) * K ^ n) *
              (‖q‖ ^ sourceExponent n * Ct * Cq) :=
          mul_le_mul hcore' htailEuler (by positivity) (by positivity)
        _ = D * (K ^ n * ‖q‖ ^ sourceExponent n) := by
          dsimp [D]
          ring
  have haOpen : a ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  simpa [correctedRightSeries] using hcont.continuousAt
    (Metric.closedBall_mem_nhds_of_mem haOpen)

theorem continuous_correctedRightSeries_secondParameter
    (a q : ℂ) (hq : chapterDomain q) :
    Continuous (fun b : ℂ => correctedRightSeries a b q) := by
  rw [continuous_iff_continuousAt]
  intro b
  let R : ℝ := ‖b‖ + 1
  let Bh : ℝ := R + ‖a * q‖
  let K : ℝ := Bh ^ 2 * ‖a‖
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hBh0 : 0 ≤ Bh := by dsimp [Bh]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨Cv, hCv0, hCv⟩ :=
    Entry_4_2_16.exists_vwpContinuation_norm_bound
      (a * q) (q ^ 2) (norm_sq_lt_one q hq)
  obtain ⟨Ct, hCt0, hCt⟩ :=
    exists_rightTail_norm_bound q hq R hR0
  have hEuler : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) (norm_sq_lt_one q hq)
  obtain ⟨Cq, hCq⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) (norm_sq_lt_one q hq) hEuler
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans
      (hCq 0)
  let D : ℝ := Cv * Ct * Cq
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hmajor : Summable (fun n : ℕ =>
      D * (K ^ n * ‖q‖ ^ sourceExponent n)) := by
    simpa only [norm_pow] using
      (summable_pow_mul_sourceExponent K q hK0 hq).mul_left D
  have hcont : ContinuousOn
      (fun x : ℂ => ∑' n : ℕ, correctedRightTerm a x q n)
      (Metric.closedBall (0 : ℂ) R) := by
    apply continuousOn_tsum
    · intro n
      have hH : Continuous (fun x : ℂ => H a x q (2 * n)) := by
        unfold H Chapter01.Entry_1_3_2.scaledFinitePoch
        fun_prop
      exact ((((((continuous_const.mul continuous_const).mul hH).mul
        continuous_const).mul continuous_const).mul
        (continuous_rightTail_parameter q hq n)).div_const _).continuousOn
    · exact hmajor
    · intro n x hx
      have hxR : ‖x‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hx
      have hbase : ‖x‖ + ‖a * q‖ ≤ Bh := by
        dsimp [Bh]
        linarith
      have hH0 := norm_H_le a x q hq (2 * n)
      have hH : ‖H a x q (2 * n)‖ ≤ (Bh ^ 2) ^ n := by
        calc
          _ ≤ (‖x‖ + ‖a * q‖) ^ (2 * n) := hH0
          _ ≤ Bh ^ (2 * n) :=
            pow_le_pow_left₀ (by positivity) hbase (2 * n)
          _ = (Bh ^ 2) ^ n := by rw [pow_mul]
      have hcore :
          ‖RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (a * q) (q ^ 2) n‖ *
              ‖H a x q (2 * n)‖ * ‖a‖ ^ n ≤
            Cv * K ^ n := by
        calc
          _ ≤ Cv * (Bh ^ 2) ^ n * ‖a‖ ^ n :=
            mul_le_mul
              (mul_le_mul (hCv n) hH (norm_nonneg _) hCv0)
              (le_refl _) (by positivity) (by positivity)
          _ = Cv * K ^ n := by
            dsimp [K]
            rw [mul_pow]
            ring
      have htail := hCt x hxR n
      have htailEuler :
          ‖q‖ ^ sourceExponent n * ‖rightTail x q n‖ *
              ‖(Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤
            ‖q‖ ^ sourceExponent n * Ct * Cq := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left htail
            (pow_nonneg (norm_nonneg q) _))
          (hCq n) (norm_nonneg _) (by positivity)
      unfold correctedRightTerm
      simp only [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul]
      have hcore' :
          ‖RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (a * q) (q ^ 2) n‖ *
              ‖H a x q (n * 2)‖ * ‖a‖ ^ n ≤
            Cv * K ^ n := by
        simpa only [Nat.mul_comm] using hcore
      calc
        _ = (‖RNotes.PartII.Chapter03.Entry_3_6_6.Watson.vwpContinuation
              (a * q) (q ^ 2) n‖ *
              ‖H a x q (n * 2)‖ * ‖a‖ ^ n) *
              (‖q‖ ^ sourceExponent n * ‖rightTail x q n‖ *
                ‖(Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖) := by
          ring
        _ ≤ (Cv * K ^ n) *
              (‖q‖ ^ sourceExponent n * Ct * Cq) :=
          mul_le_mul hcore' htailEuler (by positivity) (by positivity)
        _ = D * (K ^ n * ‖q‖ ^ sourceExponent n) := by
          dsimp [D]
          ring
  have hbOpen : b ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  simpa [correctedRightSeries] using hcont.continuousAt
    (Metric.closedBall_mem_nhds_of_mem hbOpen)

/-! ## Transform exceptional sets -/

/-- Proof-only exclusions introduced by the finite Bailey transform in the
second parameter. -/
def bTransformExceptional (q : ℂ) : Set ℂ :=
  ({0} : Set ℂ) ∪
    Set.range (fun m : ℕ => -(q ^ (m + 1))⁻¹)

theorem bTransformExceptional_countable (q : ℂ) :
    (bTransformExceptional q).Countable := by
  unfold bTransformExceptional
  exact (Set.countable_singleton (0 : ℂ)).union
    (Set.countable_range fun m : ℕ => -(q ^ (m + 1))⁻¹)

theorem bTransformRegular_dense (q : ℂ) :
    Dense (bTransformExceptional q)ᶜ :=
  (bTransformExceptional_countable q).dense_compl ℂ

theorem bTransformRegular_of_not_mem
    (b q : ℂ) (hq0 : q ≠ 0)
    (hb : b ∉ bTransformExceptional q) :
    b ≠ 0 ∧
      ∀ n : ℕ, Upstream.finiteQPoch (-b * q) q n ≠ 0 := by
  have hb0 : b ≠ 0 := by
    intro h
    apply hb
    simp [bTransformExceptional, h]
  refine ⟨hb0, ?_⟩
  apply finiteQPoch_ne_zero_of_factors
  intro m
  change 1 - (-b * q) * q ^ m ≠ 0
  intro h
  have hmul : b * q ^ (m + 1) = -1 := by
    have h1 := (sub_eq_zero.mp h).symm
    calc
      b * q ^ (m + 1) = b * q * q ^ m := by rw [pow_succ']; ring
      _ = -((-b * q) * q ^ m) := by ring
      _ = -1 := by rw [h1]
  have hqpow : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq0
  have hvalue : b = -(q ^ (m + 1))⁻¹ := by
    field_simp [hqpow]
    exact hmul
  apply hb
  simp only [bTransformExceptional, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_range]
  exact Or.inr ⟨m, hvalue.symm⟩

/-- Genuine even poles of the corrected source series. -/
def aEvenGenuineExceptional (q : ℂ) : Set ℂ :=
  Set.range (fun m : ℕ => (q ^ (2 * m + 2))⁻¹)

/-- Odd all-step zeros, together with the zero parameter, arise only from
the Bailey-transform proof route. -/
def aOddProofExceptional (q : ℂ) : Set ℂ :=
  ({0} : Set ℂ) ∪
    Set.range (fun m : ℕ => (q ^ (2 * m + 3))⁻¹)

/-- The complete temporary exceptional set for the first density pass. -/
def aTransformExceptional (q : ℂ) : Set ℂ :=
  ({0} : Set ℂ) ∪
    Set.range (fun m : ℕ => (q ^ (m + 2))⁻¹)

theorem aEvenGenuineExceptional_countable (q : ℂ) :
    (aEvenGenuineExceptional q).Countable :=
  Set.countable_range _

theorem aOddProofExceptional_countable (q : ℂ) :
    (aOddProofExceptional q).Countable := by
  unfold aOddProofExceptional
  exact (Set.countable_singleton (0 : ℂ)).union
    (Set.countable_range fun m : ℕ => (q ^ (2 * m + 3))⁻¹)

theorem aTransformExceptional_countable (q : ℂ) :
    (aTransformExceptional q).Countable := by
  unfold aTransformExceptional
  exact (Set.countable_singleton (0 : ℂ)).union
    (Set.countable_range fun m : ℕ => (q ^ (m + 2))⁻¹)

theorem aTransformRegular_dense (q : ℂ) :
    Dense (aTransformExceptional q)ᶜ :=
  (aTransformExceptional_countable q).dense_compl ℂ

theorem aTransformRegular_of_not_mem
    (a q : ℂ) (hq0 : q ≠ 0)
    (ha : a ∉ aTransformExceptional q) :
    a ≠ 0 ∧
      ∀ n : ℕ, Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0 := by
  have ha0 : a ≠ 0 := by
    intro h
    apply ha
    simp [aTransformExceptional, h]
  refine ⟨ha0, ?_⟩
  apply finiteQPoch_ne_zero_of_factors
  intro m
  change 1 - (a * q ^ 2) * q ^ m ≠ 0
  intro h
  have hmul : a * q ^ (m + 2) = 1 := by
    have h1 := (sub_eq_zero.mp h).symm
    rw [show m + 2 = 2 + m by omega, pow_add]
    simpa [mul_assoc] using h1
  have hqpow : q ^ (m + 2) ≠ 0 := pow_ne_zero _ hq0
  have hvalue : a = (q ^ (m + 2))⁻¹ := by
    field_simp [hqpow]
    exact hmul
  apply ha
  simp only [aTransformExceptional, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_range]
  exact Or.inr ⟨m, hvalue.symm⟩

/-! ## Minimal all-step proof locus and final density closure -/

/-- The globally regular equality to which the finite Bailey limit is
continued. Unlike `correctedStatement`, it contains no parameter-dependent
finite denominator. -/
def clearedStatement (a b q : ℂ) : Prop :=
  clearedLeftSeries a b q = correctedRightSeries a b q

/-- On the genuine corrected source domain, the globally cleared statement is
exactly the corrected source statement. No removable factor is cancelled in
this implication. -/
theorem correctedStatement_iff_clearedStatement
    (a b q : ℂ) (hdom : correctedDomain a b q) :
    correctedStatement a b q ↔ clearedStatement a b q := by
  unfold correctedStatement clearedStatement
  rw [normalizedLeftSeries_eq_clearedLeftSeries a b q hdom]

/-- The temporary all-step Bailey denominator locus. Its even members are the
genuine `(a*q^2;q^2)_n` poles; its odd members are proof-only exclusions.
Unlike `aTransformExceptional`, zero is not excluded. -/
def aAllStepExceptional (q : ℂ) : Set ℂ :=
  Set.range (fun m : ℕ => (q ^ (m + 2))⁻¹)

theorem aAllStepExceptional_countable (q : ℂ) :
    (aAllStepExceptional q).Countable :=
  Set.countable_range _

theorem aAllStepRegular_dense (q : ℂ) :
    Dense (aAllStepExceptional q)ᶜ :=
  (aAllStepExceptional_countable q).dense_compl ℂ

/-- Off the countable all-step exceptional set, every finite prefix required
by the Bailey kernel is nonzero. This is stronger than `correctedDomain` only
on the temporary proof locus. -/
theorem aAllStepRegular_of_not_mem
    (a q : ℂ) (hq0 : q ≠ 0)
    (ha : a ∉ aAllStepExceptional q) :
    ∀ n : ℕ, Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro m
  change 1 - (a * q ^ 2) * q ^ m ≠ 0
  intro h
  have hmul : a * q ^ (m + 2) = 1 := by
    have h1 := (sub_eq_zero.mp h).symm
    rw [show m + 2 = 2 + m by omega, pow_add]
    simpa [mul_assoc] using h1
  have hqpow : q ^ (m + 2) ≠ 0 := pow_ne_zero _ hq0
  have hvalue : a = (q ^ (m + 2))⁻¹ := by
    field_simp [hqpow]
    exact hmul
  apply ha
  exact ⟨m, hvalue.symm⟩

/-- All-step regularity implies the genuine even regularity of the corrected
source domain. This is the only conversion needed when the regular Bailey
limit is related back to `normalizedLeftSeries_eq_clearedLeftSeries`. -/
theorem correctedDomain_of_allStep
    (a b q : ℂ) (hq : chapterDomain q)
    (ha :
      ∀ n : ℕ, Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0) :
    correctedDomain a b q := by
  refine ⟨hq, ?_⟩
  have hfactors :
      ∀ k : ℕ, qPochhammerFactor (a * q ^ 2) q k ≠ 0 :=
    (finiteQPoch_ne_zero_iff_factors (a * q ^ 2) q).mp ha
  intro n
  apply finiteQPoch_ne_zero_of_factors
  intro k
  have hk := hfactors (2 * k)
  simp only [qPochhammerFactor] at hk ⊢
  have hpow : (q ^ 2) ^ k = q ^ (2 * k) := by
    rw [(pow_mul q 2 k).symm]
  rw [hpow]
  exact hk

/-- One density pass removes all odd all-step Bailey exclusions. There is no
second-parameter hypothesis: the homogeneous row proof handles every `b`,
including `b = 0`. -/
theorem clearedStatement_of_aAllStep_regular
    (b q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0)
    (hregular :
      ∀ a : ℂ,
        (∀ n : ℕ,
          Upstream.finiteQPoch (a * q ^ 2) q n ≠ 0) →
        clearedStatement a b q) :
    ∀ a : ℂ, clearedStatement a b q := by
  let f : ℂ → ℂ := fun a => clearedLeftSeries a b q
  let g : ℂ → ℂ := fun a => correctedRightSeries a b q
  have hf : Continuous f := by
    dsimp [f]
    exact continuous_clearedLeftSeries_parameter b q hq
  have hg : Continuous g := by
    dsimp [g]
    exact continuous_correctedRightSeries_parameter b q hq
  have hd := (aAllStepRegular_dense q).denseRange_val
  have heq : f = g := by
    apply hd.equalizer hf hg
    funext a
    exact hregular a
      (aAllStepRegular_of_not_mem a q hq0 a.property)
  intro a
  exact congrFun heq a

/-- Final nonzero-base closure wrapper. The future finite-to-infinite theorem
is used only through `hregular`; every proof-only odd denominator exclusion is
then removed by continuity before returning to `correctedStatement`. -/
theorem correctedStatement_of_aAllStep_regular
    (a b q : ℂ) (hdom : correctedDomain a b q) (hq0 : q ≠ 0)
    (hregular :
      ∀ a' : ℂ,
        (∀ n : ℕ,
          Upstream.finiteQPoch (a' * q ^ 2) q n ≠ 0) →
        clearedStatement a' b q) :
    correctedStatement a b q := by
  apply (correctedStatement_iff_clearedStatement a b q hdom).2
  exact clearedStatement_of_aAllStep_regular
    b q hdom.1 hq0 hregular a

end RNotes.PartII.Chapter04.Entry_4_3_1


