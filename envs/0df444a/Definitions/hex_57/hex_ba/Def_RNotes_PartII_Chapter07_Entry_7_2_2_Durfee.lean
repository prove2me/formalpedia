-- Prove2me | Definitions.hex_57.hex_ba.Def_RNotes_PartII_Chapter07_Entry_7_2_2_Durfee
-- name    : RNotes_PartII_Chapter07_Entry_7_2_2_Durfee
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:50:03.60758+00:00
-- url     : https://prove2.me/theorems/57ba94f5-b519-5480-b583-24cbf01dc17c
-- title:
--   Lost Notebook formalization support module PartII.Chapter07.Entry_7_2_2_Durfee
-- statement:
--   Support module `RNotes.PartII.Chapter07.Entry_7_2_2_Durfee` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 14 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter07.Entry_7_2_2_Durfee of the rnote repository at 10f18208.

import Definitions.hex_68.hex_8d.Def_RNotes_PartII_Chapter07_Entry_7_2_1
import Definitions.hex_78.hex_3c.Def_RNotesQseries_Chapter03

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Durfee product evaluation for corrected Entry 7.2.2

UNCOMPILED CANDIDATE. No Lean execution, tests, or numerical experiments were
performed. The proof uses the finite Durfee identity, q-Pascal, and dominated
convergence. Its domain is the complete ordinary regular locus; in particular
there is no hypothesis `‖b‖ < 1` or `‖b*q‖ < 1`.
-/

namespace RNotes.PartII.Chapter07.Entry_7_2_2

open RNotes Filter
open scoped BigOperators Topology

noncomputable section

private abbrev gb (q : ℂ) (N n : ℕ) : ℂ :=
  RNotesQseries.gaussianBinom q N n

private def dw (b q : ℂ) (n : ℕ) : ℂ :=
  b ^ n * q ^ (n ^ 2) / Upstream.finiteQPoch (b * q) q n

private def df (b q : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1), gb q N n * dw b q n

private theorem dw_zero (b q : ℂ) : dw b q 0 = 1 := by
  simp [dw]

private theorem b_shift_regular (b q : ℂ)
    (hb : ∀ n : ℕ, Upstream.finiteQPoch (b * q) q n ≠ 0) :
    ∀ n : ℕ, Upstream.finiteQPoch ((b * q) * q) q n ≠ 0 :=
  finiteQPoch_shift_ne_zero (b * q) q hb

/-- The two terms supplied by q-Pascal combine without any restriction on b. -/
private theorem dw_pair (b q : ℂ)
    (hb : ∀ n : ℕ, Upstream.finiteQPoch (b * q) q n ≠ 0) (n : ℕ) :
    (1 - b * q) * (q ^ n * dw b q n + dw b q (n + 1)) =
      dw (b * q) q n := by
  have hhead : 1 - b * q ≠ 0 := by
    simpa [Upstream.finiteQPoch] using hb 1
  have hn := hb n
  have hnext := hb (n + 1)
  have hfactor : 1 - (b * q) * q ^ n ≠ 0 := by
    rw [Upstream.finiteQPoch_succ] at hnext
    exact right_ne_zero_of_mul hnext
  have hshift : Upstream.finiteQPoch ((b * q) * q) q n =
      Upstream.finiteQPoch (b * q) q n * (1 - b * q * q ^ n) /
        (1 - b * q) := by
    apply (eq_div_iff hhead).mpr
    have hs := finiteQPoch_parameter_shift (b * q) q n
    linear_combination hs
  unfold dw
  rw [Upstream.finiteQPoch_succ, hshift]
  have hexp : q ^ ((n + 1) ^ 2) = q ^ (n ^ 2) * (q ^ n) ^ 2 * q := by
    rw [← pow_mul, ← pow_add, ← pow_succ]
    congr 1
    ring
  rw [hexp, pow_succ b, mul_pow]
  field_simp [hn, hhead, hfactor]
  ring

/-- Finite Durfee recurrence: D_(N+1)(b) = D_N(bq)/(1-bq). -/
private theorem df_step (b q : ℂ)
    (hb : ∀ n : ℕ, Upstream.finiteQPoch (b * q) q n ≠ 0) (N : ℕ) :
    (1 - b * q) * df b q (N + 1) = df (b * q) q N := by
  let A : ℕ → ℂ := fun n => q ^ n * gb q N n * dw b q n
  let B : ℕ → ℂ := fun n => gb q N n * dw b q (n + 1)
  have hA0 : A 0 = 1 := by simp [A, gb, dw]
  have hAN : A (N + 1) = 0 := by
    simp [A, gb, RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt
      q (Nat.lt_succ_self N)]
  have hshift :
      (∑ n ∈ Finset.range (N + 1), A (n + 1)) =
        (∑ n ∈ Finset.range (N + 1), A n) - 1 := by
    have hs := Finset.sum_range_succ' A (N + 1)
    rw [Finset.sum_range_succ, hAN, hA0] at hs
    linear_combination -hs
  have hsplit : df b q (N + 1) =
      (∑ n ∈ Finset.range (N + 1), A n) +
        ∑ n ∈ Finset.range (N + 1), B n := by
    unfold df
    rw [Finset.sum_range_succ']
    have hp :
        (∑ n ∈ Finset.range (N + 1), gb q (N + 1) (n + 1) * dw b q (n + 1)) =
          (∑ n ∈ Finset.range (N + 1), A (n + 1)) +
            ∑ n ∈ Finset.range (N + 1), B n := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      dsimp [A, B, gb]
      rw [RNotesQseries.PartI.Ch03.gaussianBinom_pascal_alt q N n hnN]
      simp only [Nat.succ_eq_add_one]
      ring
    rw [hp, hshift]
    simp only [gb, RNotesQseries.gaussianBinom_zero_right, dw_zero, one_mul]
    ring
  rw [hsplit, ← Finset.sum_add_distrib, Finset.mul_sum]
  unfold df
  apply Finset.sum_congr rfl
  intro n _
  dsimp [A, B]
  calc
    (1 - b * q) * (q ^ n * gb q N n * dw b q n +
        gb q N n * dw b q (n + 1)) =
      gb q N n * ((1 - b * q) * (q ^ n * dw b q n + dw b q (n + 1))) := by ring
    _ = gb q N n * dw (b * q) q n := by rw [dw_pair b q hb n]

/-- The finite Durfee identity before the limit is taken. -/
private theorem finite_durfee (b q : ℂ)
    (hb : ∀ n : ℕ, Upstream.finiteQPoch (b * q) q n ≠ 0) (N : ℕ) :
    df b q N = (Upstream.finiteQPoch (b * q) q N)⁻¹ := by
  induction N generalizing b with
  | zero => simp [df, dw, gb]
  | succ N ih =>
      have hhead : 1 - b * q ≠ 0 := by
        simpa [Upstream.finiteQPoch] using hb 1
      have hbs := b_shift_regular b q hb
      have hs := df_step b q hb N
      rw [ih (b * q) hbs] at hs
      have hden : Upstream.finiteQPoch (b * q) q (N + 1) =
          (1 - b * q) * Upstream.finiteQPoch ((b * q) * q) q N :=
        finiteQPoch_succ_head (b * q) q N
      rw [hden, mul_inv]
      apply (mul_left_cancel₀ hhead)
      rw [hs]
      rw [← mul_assoc, mul_inv_cancel₀ hhead, one_mul]

private theorem gb_ratio (q : ℂ) (hq : ‖q‖ < 1) (N n : ℕ) (hn : n ≤ N) :
    gb q N n = Upstream.finiteQPoch q q N /
      (Upstream.finiteQPoch q q n * Upstream.finiteQPoch q q (N - n)) := by
  have h1 := finiteEulerPochhammer_ne_zero q hq n
  have h2 := finiteEulerPochhammer_ne_zero q hq (N - n)
  apply (eq_div_iff (mul_ne_zero h1 h2)).mpr
  have hclosed :=
    RNotesQseries.PartI.Ch03.gaussianBinom_mul_qPochhammer_eq q N n hn
  simpa only [gb, Upstream.finiteQPoch,
    RNotesQseries.qPoch_q_eq_qPochhammer, mul_assoc] using hclosed

private theorem gb_tendsto (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Tendsto (fun N : ℕ => gb q N n) atTop
      (𝓝 (Upstream.finiteQPoch q q n)⁻¹) := by
  have hE := eulerPochhammerInfinity_ne_zero q hq
  have hn := finiteEulerPochhammer_ne_zero q hq n
  have hsub : Tendsto (fun N : ℕ => N - n) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun k => ⟨k + n, fun N hN => by omega⟩
  have hp := tendsto_finiteQPoch_atTop q q hq
  have hr := hp.div (tendsto_const_nhds.mul (hp.comp hsub)) (mul_ne_zero hn hE)
  have hval : qPochhammerInfinity q q /
      (Upstream.finiteQPoch q q n * qPochhammerInfinity q q) =
      (Upstream.finiteQPoch q q n)⁻¹ := by field_simp
  rw [hval] at hr
  apply hr.congr'
  filter_upwards [Filter.eventually_atTop.mpr ⟨n, fun N hN => hN⟩] with N hN
  exact (gb_ratio q hq N n hN).symm

/-- Gaussian coefficients have a bound uniform in both finite indices. -/
private theorem gb_uniform_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N n : ℕ, ‖gb q N n‖ ≤ C := by
  obtain ⟨U, hU⟩ := Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q q hq
  obtain ⟨V, hV⟩ := Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    q q hq (eulerPochhammerInfinity_ne_zero q hq)
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0)
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV 0)
  refine ⟨U * (V * V), by positivity, fun N n => ?_⟩
  by_cases hn : n ≤ N
  · rw [gb_ratio q hq N n hn, div_eq_mul_inv, mul_inv, norm_mul, norm_mul]
    exact mul_le_mul (hU N)
      (mul_le_mul (hV n) (hV (N - n)) (norm_nonneg _) hV0)
      (by positivity) hU0
  · have hz : gb q N n = 0 :=
      RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q (by omega)
    rw [hz, norm_zero]
    positivity

/-- The Gaussian finite sum can be regarded as a finitely supported tsum. -/
private theorem df_eq_tsum (b q : ℂ) (N : ℕ) :
    df b q N = ∑' n : ℕ, gb q N n * dw b q n := by
  unfold df
  refine (tsum_eq_sum (s := Finset.range (N + 1)) ?_).symm
  intro n hn
  have hNn : N < n := by
    simp only [Finset.mem_range, not_lt] at hn
    omega
  rw [show gb q N n = 0 from
    RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q hNn, zero_mul]

/-- Absolute convergence independently of the product evaluation. -/
theorem durfee_summable (b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ n : ℕ, Upstream.finiteQPoch (b * q) q n ≠ 0) :
    Summable (fun n : ℕ => b ^ n * q ^ (n ^ 2) /
      (Upstream.finiteQPoch q q n * Upstream.finiteQPoch (b * q) q n)) := by
  have hs := Entry_7_2_1.quotientKernel_summable b q (b * q) q
    (fun n => n ^ 2) id id hq (finiteEulerPochhammer_ne_zero q hq) hb
    (fun n => le_rfl)
  first | exact hs | (have hsimpa_aux := hs; simp only [Entry_7_2_1.quotientKernel, id_eq] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hs; simp only [Entry_7_2_1.quotientKernel, id_eq] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta Entry_7_2_1.quotientKernel; simpa only [Entry_7_2_1.quotientKernel, id_eq] using hs) | (delta id_eq; simpa only [Entry_7_2_1.quotientKernel, id_eq] using hs) | simpa only [Entry_7_2_1.quotientKernel, id_eq] using hs

/-- The complex Durfee identity on its complete ordinary regular locus. -/
theorem durfee (b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ n : ℕ, Upstream.finiteQPoch (b * q) q n ≠ 0) :
    (∑' n : ℕ, b ^ n * q ^ (n ^ 2) /
      (Upstream.finiteQPoch q q n * Upstream.finiteQPoch (b * q) q n)) =
      (qPochhammerInfinity (b * q) q)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := gb_uniform_bound q hq
  have hB := qPochhammerInfinity_ne_zero_of_finiteQPoch (b * q) q hq hb
  obtain ⟨V, hV⟩ := Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    (b * q) q hq hB
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV 0)
  have hmajor : Summable (fun n : ℕ =>
      C * V * (‖b‖ ^ n * ‖q ^ (n ^ 2)‖)) :=
    (Chapter04.Entry_4_2_1.summable_pow_mul_square ‖b‖ q
      (norm_nonneg _) hq).mul_left (C * V)
  have hpoint : ∀ n : ℕ,
      Tendsto (fun N : ℕ => gb q N n * dw b q n) atTop
        (𝓝 (b ^ n * q ^ (n ^ 2) /
          (Upstream.finiteQPoch q q n * Upstream.finiteQPoch (b * q) q n))) := by
    intro n
    convert (gb_tendsto q hq n).mul_const (dw b q n) using 1 <;> (try rfl)
    simp only [dw, div_eq_mul_inv, mul_inv]
    ring
  have hdom : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
      ‖gb q N n * dw b q n‖ ≤ C * V * (‖b‖ ^ n * ‖q ^ (n ^ 2)‖) := by
    apply Eventually.of_forall
    intro N n
    simp only [dw, div_eq_mul_inv, norm_mul, norm_pow]
    calc
      ‖gb q N n‖ * (‖b‖ ^ n * ‖q‖ ^ (n ^ 2) *
          ‖(Upstream.finiteQPoch (b * q) q n)⁻¹‖) ≤
        C * (‖b‖ ^ n * ‖q‖ ^ (n ^ 2) * V) := by
          exact mul_le_mul (hC N n)
            (mul_le_mul_of_nonneg_left (hV n) (by positivity))
            (by positivity) hC0
      _ = C * V * (‖b‖ ^ n * ‖q‖ ^ (n ^ 2)) := by ring
  have hseries := tendsto_tsum_of_dominated_convergence hmajor hpoint hdom
  have hfinite : Tendsto (fun N : ℕ => df b q N) atTop
      (𝓝 (qPochhammerInfinity (b * q) q)⁻¹) := by
    have hp := (tendsto_finiteQPoch_atTop (b * q) q hq).inv₀ hB
    exact hp.congr' (Eventually.of_forall fun N => (finite_durfee b q hb N).symm)
  have hseries' : Tendsto (fun N : ℕ => df b q N) atTop
      (𝓝 (∑' n : ℕ, b ^ n * q ^ (n ^ 2) /
        (Upstream.finiteQPoch q q n * Upstream.finiteQPoch (b * q) q n))) := by
    simpa only [df_eq_tsum] using hseries
  exact tendsto_nhds_unique hseries' hfinite

end
end RNotes.PartII.Chapter07.Entry_7_2_2


