-- Prove2me | Definitions.hex_bd.hex_e4.Def_RNotes_PartI_Chapter12_Entry_12_2_2_NegI
-- name    : RNotes_PartI_Chapter12_Entry_12_2_2_NegI
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:39:55.367886+00:00
-- url     : https://prove2.me/theorems/bde4798f-5761-5c4f-b366-b9b92aa55cfc
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Entry_12_2_2_NegI
-- statement:
--   Support module `RNotes.PartI.Chapter12.Entry_12_2_2_NegI` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 25 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Entry_12_2_2_NegI of the rnote repository at ff7e780a.

import Definitions.hex_9f.hex_d8.Def_RNotes_PartI_Chapter12_Entry_12_2_2
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part I, Entry 12.2.9 at `c = -i`

This file proves the reciprocal-theta partial fraction needed by Part II,
Entry 3.6.6.  The finite certificate is the `c = -i` specialization of the
source partial fraction.  Pairing the indices `n` and `-n` rationalizes the
two conjugate linear denominators into `1 + q^(2*n)`.
-/

namespace RNotes.PartI.Chapter12.Entry_12_2_2

open RNotes
open Filter
open scoped BigOperators Topology

noncomputable def negIPairTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n *
    (1 + q ^ n) / (1 + q ^ (2 * n))

noncomputable def finiteNegIPairTerm (q : ℂ) (N n : ℕ) : ℂ :=
  finiteCoeff q N n * negIPairTerm q n

noncomputable def finiteNegIBase (q : ℂ) (N : ℕ) : ℂ :=
  1 / (2 * eulerFinite q N) +
    ∑ k ∈ Finset.range N, finiteNegIPairTerm q N (k + 1)

noncomputable def squareMinusFinite (q : ℂ) (N : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q ^ 2) (q ^ 2) N

theorem squareMinusFinite_succ (q : ℂ) (N : ℕ) :
    squareMinusFinite q (N + 1) =
      squareMinusFinite q N * (1 + q ^ (2 * (N + 1))) := by
  unfold squareMinusFinite
  rw [Upstream.finiteQPoch_succ]
  rw [show (-q ^ 2) * (q ^ 2) ^ N = -q ^ (2 * (N + 1)) by
    rw [show (q ^ 2) ^ N = q ^ (2 * N) by rw [← pow_mul]]
    have hpow : q ^ 2 * q ^ (2 * N) = q ^ (2 * (N + 1)) := by
      rw [← pow_add]
      congr 1
      omega
    rw [show -q ^ 2 * q ^ (2 * N) = -(q ^ 2 * q ^ (2 * N)) by ring,
      hpow]]
  ring

theorem squareMinusFinite_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    squareMinusFinite q N ≠ 0 := by
  apply finiteQPoch_ne_zero_of_norm_lt_one
  · simpa [norm_pow] using
      (pow_lt_one₀ (norm_nonneg q) hq (by norm_num : (2 : ℕ) ≠ 0))
  · simpa [norm_pow] using
      (pow_lt_one₀ (norm_nonneg q) hq (by norm_num : (2 : ℕ) ≠ 0))

private theorem neg_i_step_bracket (q : ℂ) {N n : ℕ} (hnN : n ≤ N) :
    (1 + q ^ (2 * N)) -
        (1 - q ^ (N - n)) * (1 - q ^ (N + n)) =
      q ^ (N - n) * (1 + q ^ (2 * n)) := by
  have hqN : q ^ N = q ^ (N - n) * q ^ n := by
    rw [← pow_add]
    congr 1
    omega
  have hqTwoN : q ^ (2 * N) = (q ^ N) ^ 2 := by
    rw [pow_two, ← pow_add]
    congr 1
    omega
  have hqNp : q ^ (N + n) = q ^ N * q ^ n := by rw [pow_add]
  rw [hqTwoN, hqNp, hqN]
  rw [show q ^ (2 * n) = (q ^ n) ^ 2 by
    rw [pow_two, ← pow_add]
    congr 1
    omega]
  ring

theorem finiteNegIPairTerm_step_top
    (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) (hN : 1 ≤ N) :
    (1 + q ^ (2 * N)) * finiteNegIPairTerm q N N =
      q ^ N * residualTerm q N N := by
  have hplusTwo : 1 + q ^ (2 * N) ≠ 0 :=
    one_add_qpow_ne_zero q hq (by omega)
  unfold finiteNegIPairTerm negIPairTerm residualTerm
  rw [RNotesQseries.triangular,
    RNotes.forward_triangular_eq_choose_add, pow_add]
  field_simp [hplusTwo]

theorem finiteNegIPairTerm_step_interior
    (q : ℂ) (hq : ‖q‖ < 1) {N n : ℕ}
    (hN : 1 ≤ N) (hn : 1 ≤ n) (hnN : n < N) :
    (1 + q ^ (2 * N)) * finiteNegIPairTerm q N n -
        (1 - q ^ N) * finiteNegIPairTerm q (N - 1) n =
      q ^ N * residualTerm q N n := by
  have hnle : n ≤ N := Nat.le_of_lt hnN
  have hc := finiteCoeff_step q hq hN hn hnN
  have hb := neg_i_step_bracket q hnle
  have hp := triangular_times_gap q hnle
  have hplusTwo : 1 + q ^ (2 * n) ≠ 0 :=
    one_add_qpow_ne_zero q hq (by omega)
  unfold finiteNegIPairTerm negIPairTerm residualTerm
  calc
    (1 + q ^ (2 * N)) *
          (finiteCoeff q N n *
            (((-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n *
              (1 + q ^ n)) / (1 + q ^ (2 * n)))) -
        (1 - q ^ N) *
          (finiteCoeff q (N - 1) n *
            (((-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n *
              (1 + q ^ n)) / (1 + q ^ (2 * n)))) =
      finiteCoeff q N n *
        (((-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n *
          (1 + q ^ n)) / (1 + q ^ (2 * n))) *
        ((1 + q ^ (2 * N)) -
          (1 - q ^ (N - n)) * (1 - q ^ (N + n))) := by
      rw [show
        (1 - q ^ N) *
            (finiteCoeff q (N - 1) n *
              (((-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n *
                (1 + q ^ n)) / (1 + q ^ (2 * n)))) =
          ((1 - q ^ N) * finiteCoeff q (N - 1) n) *
            (((-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n *
              (1 + q ^ n)) / (1 + q ^ (2 * n))) by ring,
        hc]
      ring
    _ = finiteCoeff q N n *
        (((-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n *
          (1 + q ^ n)) / (1 + q ^ (2 * n))) *
        (q ^ (N - n) * (1 + q ^ (2 * n))) := by rw [hb]
    _ = q ^ N * residualTerm q N n := by
      field_simp [hplusTwo]
      rw [show finiteCoeff q N n * (-1 : ℂ) ^ n *
          q ^ RNotesQseries.triangular n * (1 + q ^ n) *
            q ^ (N - n) =
        finiteCoeff q N n * (-1 : ℂ) ^ n *
          (q ^ RNotesQseries.triangular n * q ^ (N - n)) *
            (1 + q ^ n) by ring]
      rw [hp]
      unfold residualTerm
      ring

theorem finiteNegIBase_step (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ)
    (hN : 1 ≤ N) :
    (1 + q ^ (2 * N)) * finiteNegIBase q N =
      (1 - q ^ N) * finiteNegIBase q (N - 1) := by
  have hNm1 : N - 1 + 1 = N := by omega
  have hpairSplit :
      (∑ k ∈ Finset.range N, finiteNegIPairTerm q N (k + 1)) =
        (∑ k ∈ Finset.range (N - 1),
          finiteNegIPairTerm q N (k + 1)) +
          finiteNegIPairTerm q N N := by
    have hs := Finset.sum_range_succ
      (f := fun k => finiteNegIPairTerm q N (k + 1)) (N - 1)
    simpa [hNm1] using hs
  have hresSplit :
      (∑ k ∈ Finset.range (N - 1), residualTerm q N (k + 1)) +
          residualTerm q N N =
        -1 / eulerFinite q N := by
    have hfull := residual_sum q hq N hN
    have hs := Finset.sum_range_succ
      (f := fun k => residualTerm q N (k + 1)) (N - 1)
    have hsplit :
        (∑ k ∈ Finset.range N, residualTerm q N (k + 1)) =
          (∑ k ∈ Finset.range (N - 1), residualTerm q N (k + 1)) +
            residualTerm q N N := by
      simpa [hNm1] using hs
    rw [hsplit] at hfull
    exact hfull
  have hinterior :
      (1 + q ^ (2 * N)) *
          (∑ k ∈ Finset.range (N - 1),
            finiteNegIPairTerm q N (k + 1)) -
        (1 - q ^ N) *
          (∑ k ∈ Finset.range (N - 1),
            finiteNegIPairTerm q (N - 1) (k + 1)) =
      q ^ N *
        (∑ k ∈ Finset.range (N - 1), residualTerm q N (k + 1)) := by
    calc
      _ = ∑ k ∈ Finset.range (N - 1),
          ((1 + q ^ (2 * N)) * finiteNegIPairTerm q N (k + 1) -
            (1 - q ^ N) * finiteNegIPairTerm q (N - 1) (k + 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_sub_distrib]
      _ = ∑ k ∈ Finset.range (N - 1),
          q ^ N * residualTerm q N (k + 1) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hklt : k < N - 1 := Finset.mem_range.mp hk
        simpa using finiteNegIPairTerm_step_interior q hq hN
          (show 1 ≤ k + 1 by omega) (show k + 1 < N by omega)
      _ = _ := by rw [Finset.mul_sum]
  have hcentral :
      (1 + q ^ (2 * N)) * (1 / (2 * eulerFinite q N)) -
          (1 - q ^ N) * (1 / (2 * eulerFinite q (N - 1))) =
        q ^ N / eulerFinite q N := by
    have hPN := eulerFinite_pred q hN
    field_simp [eulerFinite_ne_zero q hq]
    rw [hPN]
    rw [show q ^ (2 * N) = (q ^ N) ^ 2 by
      rw [pow_two, ← pow_add]
      congr 1
      omega]
    ring
  have hzero :
      (1 + q ^ (2 * N)) * finiteNegIBase q N -
          (1 - q ^ N) * finiteNegIBase q (N - 1) = 0 := by
    calc
      _ = ((1 + q ^ (2 * N)) * (1 / (2 * eulerFinite q N)) -
          (1 - q ^ N) * (1 / (2 * eulerFinite q (N - 1)))) +
        ((1 + q ^ (2 * N)) *
              (∑ k ∈ Finset.range (N - 1),
                finiteNegIPairTerm q N (k + 1)) -
            (1 - q ^ N) *
              (∑ k ∈ Finset.range (N - 1),
                finiteNegIPairTerm q (N - 1) (k + 1))) +
        (1 + q ^ (2 * N)) * finiteNegIPairTerm q N N := by
          rw [finiteNegIBase, finiteNegIBase, hpairSplit]
          ring
      _ = q ^ N / eulerFinite q N +
          q ^ N *
            (∑ k ∈ Finset.range (N - 1),
              residualTerm q N (k + 1)) +
          q ^ N * residualTerm q N N := by
        rw [hcentral, hinterior,
          finiteNegIPairTerm_step_top q hq N hN]
      _ = q ^ N *
          (1 / eulerFinite q N +
            ((∑ k ∈ Finset.range (N - 1), residualTerm q N (k + 1)) +
              residualTerm q N N)) := by ring
      _ = 0 := by rw [hresSplit]; ring
  exact sub_eq_zero.mp hzero

theorem finite_neg_i_base (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    finiteNegIBase q N =
      eulerFinite q N / (2 * squareMinusFinite q N) := by
  induction N with
  | zero => simp [finiteNegIBase, eulerFinite, squareMinusFinite]
  | succ N ih =>
      have hstep := finiteNegIBase_step q hq (N + 1) (by omega)
      have hplusTwo : 1 + q ^ (2 * (N + 1)) ≠ 0 :=
        one_add_qpow_ne_zero q hq (by omega)
      calc
        finiteNegIBase q (N + 1) =
            ((1 - q ^ (N + 1)) * finiteNegIBase q N) /
              (1 + q ^ (2 * (N + 1))) := by
          apply (eq_div_iff hplusTwo).2
          simpa [mul_comm] using hstep
        _ = ((1 - q ^ (N + 1)) *
              (eulerFinite q N / (2 * squareMinusFinite q N))) /
              (1 + q ^ (2 * (N + 1))) := by rw [ih]
        _ = eulerFinite q (N + 1) /
            (2 * squareMinusFinite q (N + 1)) := by
          rw [eulerFinite_succ, squareMinusFinite_succ]
          field_simp [squareMinusFinite_ne_zero q hq N, hplusTwo]

/-! ## Analytic limit of the finite certificate -/

private theorem negIPairFactor_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => (1 + q ^ n) / (1 + q ^ (2 * n))) atTop
      (𝓝 1) := by
  have hpow : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hpowTwo : Tendsto (fun n : ℕ => q ^ (2 * n)) atTop (𝓝 0) := by
    convert tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq2 using 1 <;> (try rfl)
    · funext n
      rw [pow_mul]
  have hnum : Tendsto (fun n : ℕ => 1 + q ^ n) atTop (𝓝 (1 : ℂ)) := by
    simpa using tendsto_const_nhds.add hpow
  have hden : Tendsto (fun n : ℕ => 1 + q ^ (2 * n)) atTop
      (𝓝 (1 : ℂ)) := by
    simpa using tendsto_const_nhds.add hpowTwo
  first | exact hnum.div hden (by norm_num : (1 : ℂ) ≠ 0) | (have hsimpa_aux := hnum.div hden (by norm_num : (1 : ℂ) ≠ 0); simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hnum.div hden (by norm_num : (1 : ℂ) ≠ 0); simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hnum.div hden (by norm_num : (1 : ℂ) ≠ 0)

theorem negIPairTerm_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (negIPairTerm q) := by
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _
      (negIPairFactor_tendsto q hq)).exists_norm_le
  have hC0 : 0 ≤ C :=
    (norm_nonneg ((1 + q ^ 0) / (1 + q ^ (2 * 0)))).trans
      (hC _ ⟨0, rfl⟩)
  have hmajor : Summable (fun n : ℕ =>
      C * ‖q ^ RNotesQseries.triangular n‖) :=
    (triangularPower_summable q hq).norm.mul_left C
  apply hmajor.of_norm_bounded
  intro n
  have hf := hC _ ⟨n, rfl⟩
  rw [negIPairTerm]
  calc
    ‖(-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n *
          (1 + q ^ n) / (1 + q ^ (2 * n))‖ =
        ‖q ^ RNotesQseries.triangular n‖ *
          ‖(1 + q ^ n) / (1 + q ^ (2 * n))‖ := by
      simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul]
      ring
    _ ≤ ‖q ^ RNotesQseries.triangular n‖ * C :=
      mul_le_mul_of_nonneg_left hf
        (norm_nonneg (q ^ RNotesQseries.triangular n))
    _ = C * ‖q ^ RNotesQseries.triangular n‖ := by ring

noncomputable def negIPairCutoffTerm (q : ℂ) (N m : ℕ) : ℂ :=
  cutoffCoeff q N m * negIPairTerm q (m + 1)

theorem negIPairCutoffTerm_tendsto (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    Tendsto (fun N : ℕ => negIPairCutoffTerm q N m) atTop
      (𝓝 ((qPochhammerInfinity q q)⁻¹ * negIPairTerm q (m + 1))) := by
  exact (tendsto_cutoffCoeff q hq m).mul_const (negIPairTerm q (m + 1))

theorem negIPairCutoffTerm_tsum_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => ∑' m : ℕ, negIPairCutoffTerm q N m) atTop
      (𝓝 (∑' m : ℕ,
        (qPochhammerInfinity q q)⁻¹ * negIPairTerm q (m + 1))) := by
  obtain ⟨C, hC0, hC⟩ := exists_cutoffCoeff_norm_bound q hq
  have htail : Summable (fun m : ℕ => ‖negIPairTerm q (m + 1)‖) :=
    (summable_nat_add_iff 1).2 (negIPairTerm_summable q hq).norm
  have hbound : Summable (fun m : ℕ => C * ‖negIPairTerm q (m + 1)‖) :=
    htail.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun m => negIPairCutoffTerm_tendsto q hq m)
  exact Eventually.of_forall fun N m => by
    rw [negIPairCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N m)
      (norm_nonneg (negIPairTerm q (m + 1)))

theorem finiteNegIPairSum_eq_cutoff_tsum (q : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range N, finiteNegIPairTerm q N (k + 1)) =
      ∑' m : ℕ, negIPairCutoffTerm q N m := by
  rw [tsum_eq_sum (s := Finset.range N)]
  · apply Finset.sum_congr rfl
    intro m hm
    have hmN : m + 1 ≤ N :=
      Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hm)
    unfold finiteNegIPairTerm negIPairCutoffTerm finiteCoeff cutoffCoeff
    rw [if_pos hmN]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro m hm
    have hmN : ¬m + 1 ≤ N := by
      intro hle
      apply hm
      exact Finset.mem_range.mpr (by omega)
    simp [negIPairCutoffTerm, cutoffCoeff, hmN]

theorem finiteNegIBase_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => finiteNegIBase q N) atTop
      (𝓝 ((qPochhammerInfinity q q)⁻¹ *
        (1 / 2 + ∑' m : ℕ, negIPairTerm q (m + 1)))) := by
  have hinf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  have hcentral :
      Tendsto (fun N : ℕ => 1 / (2 * eulerFinite q N)) atTop
        (𝓝 (1 / (2 * qPochhammerInfinity q q))) := by
    exact tendsto_const_nhds.div
      (tendsto_const_nhds.mul (tendsto_finiteQPoch_atTop q q hq))
      (mul_ne_zero (by norm_num) hinf)
  have hraw := hcentral.add (negIPairCutoffTerm_tsum_tendsto q hq)
  have hseq :
      Tendsto (fun N : ℕ => finiteNegIBase q N) atTop
        (𝓝 (1 / (2 * qPochhammerInfinity q q) +
          ∑' m : ℕ,
            (qPochhammerInfinity q q)⁻¹ * negIPairTerm q (m + 1))) := by
    refine hraw.congr' (Eventually.of_forall fun N => ?_)
    change 1 / (2 * eulerFinite q N) +
        (∑' m : ℕ, negIPairCutoffTerm q N m) = finiteNegIBase q N
    rw [finiteNegIBase, finiteNegIPairSum_eq_cutoff_tsum]
  convert hseq using 1 <;> (try rfl)
  rw [tsum_mul_left]
  field_simp [hinf]

theorem finiteNegIBase_rhs_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto
      (fun N : ℕ => eulerFinite q N / (2 * squareMinusFinite q N))
      atTop
      (𝓝 (qPochhammerInfinity q q /
        (2 * qPochhammerInfinity (-q ^ 2) (q ^ 2)))) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hminus : qPochhammerInfinity (-q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q ^ 2) (q ^ 2) (by simpa using hq2) hq2
  exact (tendsto_finiteQPoch_atTop q q hq).div
    (tendsto_const_nhds.mul
      (tendsto_finiteQPoch_atTop (-q ^ 2) (q ^ 2) hq2))
    (mul_ne_zero (by norm_num) hminus)

theorem neg_i_paired_sum_product (q : ℂ) (hq : ‖q‖ < 1) :
    1 / 2 + ∑' m : ℕ, negIPairTerm q (m + 1) =
      qPochhammerInfinity q q ^ 2 /
        (2 * qPochhammerInfinity (-q ^ 2) (q ^ 2)) := by
  have hleft := finiteNegIBase_tendsto q hq
  have hright := finiteNegIBase_rhs_tendsto q hq
  have hsame :
      Tendsto (fun N : ℕ => finiteNegIBase q N) atTop
        (𝓝 (qPochhammerInfinity q q /
          (2 * qPochhammerInfinity (-q ^ 2) (q ^ 2)))) := by
    exact hright.congr' (Eventually.of_forall fun N =>
      (finite_neg_i_base q hq N).symm)
  have heq := tendsto_nhds_unique hleft hsame
  have hinf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hminus : qPochhammerInfinity (-q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q ^ 2) (q ^ 2) (by simpa using hq2) hq2
  field_simp [hinf, hminus] at heq ⊢
  simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using heq

/-! ## Bilateral pairing and product normalization -/

theorem positiveTerm_neg_i_zero (q : ℂ) :
    positiveTerm q (-Complex.I) 0 = (1 - Complex.I) / 2 := by
  have hne : 1 + Complex.I ≠ 0 := by
    intro hzero
    have := congrArg Complex.re hzero
    norm_num at this
  unfold positiveTerm
  norm_num [RNotesQseries.triangular]
  field_simp [hne]
  linear_combination Complex.I_sq

theorem positive_add_negative_neg_i
    (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    positiveTerm q (-Complex.I) (m + 1) +
        negativeTerm q (-Complex.I) m =
      (1 - Complex.I) * negIPairTerm q (m + 1) := by
  let n := m + 1
  have hn : 1 ≤ n := by omega
  have hpow : ‖q ^ n‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hplus : 1 + q ^ (2 * n) ≠ 0 :=
    one_add_qpow_ne_zero q hq (by omega)
  have hleft : 1 + Complex.I * q ^ n ≠ 0 := by
    intro hz
    have heq : Complex.I * q ^ n = -1 := eq_neg_of_add_eq_zero_right hz
    have := congrArg norm heq
    simp only [norm_mul, Complex.norm_I, one_mul, norm_neg, norm_one] at this
    linarith
  have hright : Complex.I + q ^ n ≠ 0 := by
    intro hz
    have heq : q ^ n = -Complex.I := eq_neg_of_add_eq_zero_right hz
    have := congrArg norm heq
    simp only [norm_neg, Complex.norm_I] at this
    linarith
  dsimp [n] at *
  unfold positiveTerm negativeTerm negIPairTerm
  change
    (-1 : ℂ) ^ (m + 1) * q ^ RNotesQseries.triangular (m + 1) /
          (1 - (-Complex.I) * q ^ (m + 1)) +
        -((-1 : ℂ) ^ (m + 1) * q ^ RNotesQseries.triangular (m + 1) /
          (-Complex.I - q ^ (m + 1))) =
      (1 - Complex.I) *
        (((-1 : ℂ) ^ (m + 1) *
          q ^ RNotesQseries.triangular (m + 1) *
          (1 + q ^ (m + 1))) / (1 + q ^ (2 * (m + 1))))
  rw [show 1 - (-Complex.I) * q ^ (m + 1) =
    1 + Complex.I * q ^ (m + 1) by ring]
  rw [show -Complex.I - q ^ (m + 1) =
    -(Complex.I + q ^ (m + 1)) by ring, div_neg]
  field_simp [hleft, hright, hplus]
  ring_nf
  rw [show Complex.I ^ 3 = -Complex.I by
    rw [pow_succ, Complex.I_sq]
    ring]
  rw [Complex.I_sq]
  ring

theorem series_neg_i_eq (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    series q (-Complex.I) =
      (1 - Complex.I) *
        (1 / 2 + ∑' m : ℕ, negIPairTerm q (m + 1)) := by
  have hpos := positiveTerm_summable q (-Complex.I) hq
  have hneg := negativeTerm_summable q (-Complex.I) hq (by simp)
  have hposTail : Summable (fun m : ℕ => positiveTerm q (-Complex.I) (m + 1)) :=
    (summable_nat_add_iff 1).2 hpos
  rw [series_eq_halves q (-Complex.I) hq hq0 (by simp),
    hpos.tsum_eq_zero_add, positiveTerm_neg_i_zero]
  have hpairs :
      (∑' m : ℕ,
        (positiveTerm q (-Complex.I) (m + 1) +
          negativeTerm q (-Complex.I) m)) =
        ∑' m : ℕ, (1 - Complex.I) * negIPairTerm q (m + 1) :=
    tsum_congr (positive_add_negative_neg_i q hq)
  calc
    (1 - Complex.I) / 2 +
          (∑' m : ℕ, positiveTerm q (-Complex.I) (m + 1)) +
          ∑' m : ℕ, negativeTerm q (-Complex.I) m =
        (1 - Complex.I) / 2 +
          ((∑' m : ℕ, positiveTerm q (-Complex.I) (m + 1)) +
            ∑' m : ℕ, negativeTerm q (-Complex.I) m) := by ring
    _ = (1 - Complex.I) / 2 +
          ∑' m : ℕ,
            (positiveTerm q (-Complex.I) (m + 1) +
              negativeTerm q (-Complex.I) m) := by
      rw [hposTail.tsum_add hneg]
    _ = (1 - Complex.I) / 2 +
          ∑' m : ℕ, (1 - Complex.I) * negIPairTerm q (m + 1) := by
      rw [hpairs]
    _ = _ := by rw [tsum_mul_left]; ring

theorem neg_i_product_pair (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity (-Complex.I) q *
        qPochhammerInfinity (Complex.I * q) q =
      (1 + Complex.I) * qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
  have hshift := qPochhammerInfinity_one_step (-Complex.I) q hq
  have hpair := qPochhammerInfinity_mul_neg (-Complex.I * q) q hq
  rw [show -(-Complex.I * q) = Complex.I * q by ring,
    show (-Complex.I * q) ^ 2 = -q ^ 2 by
      rw [mul_pow]
      have hi : (-Complex.I) ^ 2 = -1 := by
        calc
          (-Complex.I) ^ 2 = Complex.I ^ 2 := by ring
          _ = -1 := Complex.I_sq
      rw [hi]
      ring] at hpair
  rw [hshift]
  simpa [mul_assoc] using congrArg (fun z : ℂ => (1 + Complex.I) * z) hpair

theorem series_neg_i_product
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    series q (-Complex.I) =
      qPochhammerInfinity q q ^ 2 /
        (qPochhammerInfinity (-Complex.I) q *
          qPochhammerInfinity (Complex.I * q) q) := by
  rw [series_neg_i_eq q hq hq0, neg_i_paired_sum_product q hq,
    neg_i_product_pair q hq]
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hminus : qPochhammerInfinity (-q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q ^ 2) (q ^ 2) (by simpa using hq2) hq2
  have hI : 1 + Complex.I ≠ 0 := by
    intro hzero
    have := congrArg Complex.re hzero
    norm_num at this
  have hscalar : (1 - Complex.I) * (1 + Complex.I) = 2 := by
    calc
      (1 - Complex.I) * (1 + Complex.I) = 1 - Complex.I ^ 2 := by ring
      _ = 2 := by rw [Complex.I_sq]; norm_num
  field_simp [hminus, hI]
  rw [show (1 - Complex.I) * qPochhammerInfinity q q ^ 2 *
      (1 + Complex.I) =
    qPochhammerInfinity q q ^ 2 * ((1 - Complex.I) * (1 + Complex.I)) by
      ring,
    hscalar]

end RNotes.PartI.Chapter12.Entry_12_2_2


