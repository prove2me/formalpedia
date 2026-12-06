-- Prove2me | Definitions.hex_d1.hex_9b.Def_RNotes_PartI_Chapter08_ConfluentBasis
-- name    : RNotes_PartI_Chapter08_ConfluentBasis
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:20:20.343288+00:00
-- url     : https://prove2.me/theorems/d19bd838-52cc-5ed0-a891-ca69653d9b90
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.ConfluentBasis
-- statement:
--   Support module `RNotes.PartI.Chapter08.ConfluentBasis` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 17 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.ConfluentBasis of the rnote repository at 10f18208.

import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Confluent series basis for Entry 8.3.1

This file provides the confluent series F_r and its q-difference equation,
which are the key tools for the continuant-based proof of Entry 8.3.1.

The confluent series is defined as:
F_r(t) = Σ_{n≥0} r^n * q^(n*(n+1)/2) * t^n / ((q;q)_n * (r²*q;q)_n)

The q-difference equation holds when r satisfies r² - r + 1 = 0,
which is the case for r = -ω and r = -ω² (primitive 6th roots of unity).
-/

namespace RNotes.PartI.Chapter08.ConfluentBasis

open RNotes
open scoped BigOperators
open Filter Topology

/-! ## Confluent series definition -/

/-- The coefficient of t^n in the confluent series F_r. -/
noncomputable def confluentCoeff (r q : ℂ) (n : ℕ) : ℂ :=
  r ^ n * q ^ RNotesQseries.triangular n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n)

/-- The n-th term of the confluent series F_r(t). -/
noncomputable def confluentTerm (r q t : ℂ) (n : ℕ) : ℂ :=
  confluentCoeff r q n * t ^ n

/-- The confluent series F_r(t). -/
noncomputable def confluentF (r q t : ℂ) : ℂ :=
  ∑' n : ℕ, confluentTerm r q t n

/-! ## Basic properties -/

/-- The 0-th coefficient is 1. -/
@[simp] lemma confluentCoeff_zero (r q : ℂ) :
    confluentCoeff r q 0 = 1 := by
  simp [confluentCoeff]

/-- The 0-th term is 1. -/
@[simp] lemma confluentTerm_zero (r q t : ℂ) :
    confluentTerm r q t 0 = 1 := by
  simp [confluentTerm]

/-- F_r(0) = 1. -/
lemma confluentF_zero (r q : ℂ) :
    confluentF r q 0 = 1 := by
  dsimp [confluentF]
  -- F_r(0) = ∑' n, confluentTerm r q 0 n
  -- For n = 0: confluentTerm r q 0 0 = 1
  -- For n > 0: confluentTerm r q 0 n = confluentCoeff r q n * 0^n = 0
  have hterm : ∀ n : ℕ, n > 0 → confluentTerm r q 0 n = 0 := by
    intro n hn
    unfold confluentTerm
    -- confluentTerm r q 0 n = confluentCoeff r q n * 0^n
    -- For n > 0, 0^n = 0
    have hzero_pow : (0 : ℂ) ^ n = 0 := by
      norm_cast
      induction' hn with k hk IH
      · simp
      · simp_all [pow_succ]
    rw [hzero_pow]
    simp
  -- The series is summable (all but one term is zero)
  have hsum : ∑' n : ℕ, confluentTerm r q 0 n = 1 := by
    -- Show that confluentTerm r q 0 n = if n = 0 then 1 else 0
    have hforall : ∀ n, confluentTerm r q 0 n = if n = 0 then (1 : ℂ) else 0 := by
      intro n
      by_cases hn : n = 0
      · rw [hn]
        simp [confluentTerm_zero]
      · have hpos : n > 0 := Nat.pos_of_ne_zero hn
        rw [hterm n hpos]
        simp [hn]
    -- Use tsum_congr to replace the terms
    calc
      ∑' n : ℕ, confluentTerm r q 0 n
          = ∑' n : ℕ, (if n = 0 then (1 : ℂ) else 0) := by
            apply tsum_congr
            intro n
            exact hforall n
      _ = 1 := by
        -- The sum of the single nonzero term is 1
        simp
  rw [hsum]

/-! ## Asymptotic behavior -/

/-- F_r(q^N) tends to 1 as N tends to infinity. -/
theorem confluentF_tendsto_one (r q : ℂ) (hq : ‖q‖ < 1) (hrnorm : ‖r‖ = 1) :
    Tendsto (fun N : ℕ => confluentF r q (q ^ N)) atTop (nhds 1) := by
  -- As N → ∞, q^N → 0, so F_r(q^N) → F_r(0) = 1
  -- F_r(q^N) = ∑' n, confluentCoeff r q n * q^(N*n)
  -- For n = 0: confluentCoeff r q 0 * 1 = 1
  -- For n ≥ 1: confluentCoeff r q n * q^(N*n) → 0 as N → ∞
  -- By dominated convergence, F_r(q^N) → 1
  -- Define the term function f N n = confluentCoeff r q n * q^(N*n)
  -- Note: f : ℕ → ℕ → ℂ, where first argument is the filter index
  let f : ℕ → ℕ → ℂ := fun N n => confluentCoeff r q n * q ^ (N * n)
  -- The limit function g n = if n = 0 then 1 else 0
  let g : ℕ → ℂ := fun n => if n = 0 then 1 else 0
  -- The dominating sequence bound n = |confluentCoeff r q n| * |q|^n
  let bound : ℕ → ℝ := fun n => ‖confluentCoeff r q n‖ * ‖q‖ ^ n
  -- Use tendsto_tsum_of_dominated_convergence
  have h_summable : Summable bound := by
    -- bound n = |confluentCoeff r q n| * |q|^n
    -- We use the same approach as ConfluentBasis.confluentTerm_summable
    -- First, establish that the q-Pochhammer symbols are bounded away from zero
    have hEulerInf := RNotes.eulerPochhammerInfinity_ne_zero q hq
    have hsecondFinite : ∀ n, RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n ≠ 0 := by
      intro n
      -- Inline the proof of secondDenom_ne_zero
      have h_norm_rsq_q_lt_one : ‖r ^ 2 * q‖ < 1 := by
        rw [norm_mul, norm_pow, hrnorm]
        simpa using hq
      exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one
        (r ^ 2 * q) q h_norm_rsq_q_lt_one hq n
    have hSecondInf := RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch
      (r ^ 2 * q) q hq hsecondFinite
    -- Get bounds on the inverse q-Pochhammer symbols
    obtain ⟨Cq, hCq⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hEulerInf
    obtain ⟨Cr, hCr⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (r ^ 2 * q) q hq hSecondInf
    -- Now we have bounds on the inverse q-Pochhammer symbols
    -- bound n = |confluentCoeff r q n| * |q|^n
    -- We use the majorant series approach
    have htemp := RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
      (‖r‖ * ‖q‖) q (mul_nonneg (norm_nonneg r) (norm_nonneg q)) hq
    -- Transform to use norm of q
    have htemp2 : Summable (fun n : ℕ => (‖r‖ * ‖q‖) ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by
      apply Summable.congr htemp
      intro n
      rw [← norm_pow]
    -- Multiply by the constant bound
    have hmajor : Summable (fun n : ℕ => (Cq * Cr) * ((‖r‖ * ‖q‖) ^ n * ‖q‖ ^ RNotesQseries.triangular n)) := by
      exact htemp2.mul_left (Cq * Cr)
    -- Now we need to show that bound n ≤ major n for all n
    apply hmajor.of_norm_bounded
    intro n
    have h_bound_nonneg : 0 ≤ bound n := by
      unfold bound
      positivity
    calc
      ‖bound n‖
        = bound n := by
          simp [abs_of_nonneg h_bound_nonneg, Real.norm_eq_abs]
        _ = ‖confluentCoeff r q n‖ * ‖q‖ ^ n := by rfl
        _ = ‖r ^ n * q ^ RNotesQseries.triangular n /
            (RNotes.Upstream.finiteQPoch q q n * RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n)‖ * ‖q‖ ^ n := by
          rfl
        _ = ‖r ^ n * q ^ RNotesQseries.triangular n *
            (RNotes.Upstream.finiteQPoch q q n * RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n)⁻¹‖ * ‖q‖ ^ n := by
          rw [div_eq_mul_inv]
        _ = (‖r ^ n‖ * ‖q ^ RNotesQseries.triangular n‖ *
            ‖(RNotes.Upstream.finiteQPoch q q n * RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n)⁻¹‖) * ‖q‖ ^ n := by
          simp only [norm_mul]
        _ = (‖r‖ ^ n * ‖q ^ RNotesQseries.triangular n‖ *
            ‖(RNotes.Upstream.finiteQPoch q q n * RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n)⁻¹‖) * ‖q‖ ^ n := by
          rw [norm_pow]
        _ = (‖r‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n *
            ‖(RNotes.Upstream.finiteQPoch q q n * RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n)⁻¹‖) * ‖q‖ ^ n := by
          rw [norm_pow]
        _ = (‖r‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n *
            ‖(RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n)⁻¹ * (RNotes.Upstream.finiteQPoch q q n)⁻¹‖) * ‖q‖ ^ n := by
          rw [mul_inv_rev]
        _ = (‖r‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n *
            (‖(RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n)⁻¹‖ * ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖)) * ‖q‖ ^ n := by
          simp only [norm_mul]
        _ ≤ (‖r‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n *
            (Cr * Cq)) * ‖q‖ ^ n := by
          have hCr_nonneg : 0 ≤ Cr := by
            have h₁ : 0 ≤ ‖(RNotes.Upstream.finiteQPoch (r ^ 2 * q) q 0)⁻¹‖ := by positivity
            linarith [hCr 0]
          have hCq_nonneg : 0 ≤ Cq := by
            have h₁ : 0 ≤ ‖(RNotes.Upstream.finiteQPoch q q 0)⁻¹‖ := by positivity
            linarith [hCq 0]
          have h_prod_le : ‖(RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n)⁻¹‖ * ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ ≤ Cr * Cq := by
            exact mul_le_mul (hCr n) (hCq n) (norm_nonneg _) hCr_nonneg
          gcongr
        _ = ‖r‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n * Cr * Cq * ‖q‖ ^ n := by ring
        _ = Cr * Cq * (‖r‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n * ‖q‖ ^ n) := by ring
        _ = Cr * Cq * (‖r‖ ^ n * ‖q‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by ring
        _ = Cr * Cq * ((‖r‖ * ‖q‖) ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by
          rw [← mul_pow]
        _ = Cq * Cr * ((‖r‖ * ‖q‖) ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by ring
  have h_tendsto_term : ∀ n : ℕ, Tendsto (fun N => f N n) atTop (nhds (g n)) := by
    intro n
    by_cases hn : n = 0
    · -- n = 0: f N 0 = confluentCoeff r q 0 * q^0 = 1 for all N
      simp [f, g, hn, confluentCoeff_zero]
    · -- n > 0: f N n = confluentCoeff r q n * q^(N*n) → 0 as N → ∞
      simp [f, g, hn]
      have h_pos : n > 0 := Nat.pos_of_ne_zero hn
      have h_tendsto_zero : Tendsto (fun N => q ^ (N * n)) atTop (nhds 0) := by
        have h_q_pow_tendsto_zero : Tendsto (fun N => q ^ N) atTop (nhds 0) := by
          apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
          exact hq
        have h_qn_norm_lt_one : ‖q ^ n‖ < 1 := by
          calc
            ‖q ^ n‖ = ‖q‖ ^ n := by simp [norm_pow]
            _ < 1 ^ n := by gcongr
            _ = 1 := by simp
        have h_qn_pow_tendsto_zero : Tendsto (fun N => (q ^ n) ^ N) atTop (nhds 0) := by
          apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
          exact h_qn_norm_lt_one
        have h_eq : (fun N => q ^ (N * n)) = (fun N => (q ^ n) ^ N) := by
          funext N
          rw [← pow_mul, Nat.mul_comm]
        rw [h_eq]
        exact h_qn_pow_tendsto_zero
      have h_const : Tendsto (fun N : ℕ => (confluentCoeff r q n : ℂ)) atTop (nhds (confluentCoeff r q n)) := by
        apply tendsto_const_nhds
      have h_mul : Tendsto (fun N => confluentCoeff r q n * q ^ (N * n)) atTop (nhds (confluentCoeff r q n * 0)) := by
        apply Tendsto.mul h_const h_tendsto_zero
      convert h_mul
      simp
  have h_dominated : ∀ᶠ N in atTop, ∀ n : ℕ, ‖f N n‖ ≤ bound n := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro n
    have h1 : ‖f N n‖ = ‖confluentCoeff r q n * q ^ (N * n)‖ := by rfl
    rw [h1]
    have h2 : ‖confluentCoeff r q n * q ^ (N * n)‖ = ‖confluentCoeff r q n‖ * ‖q ^ (N * n)‖ := by
      simp
    rw [h2]
    have h3 : ‖q ^ (N * n)‖ = ‖q‖ ^ (N * n) := by simp [norm_pow]
    rw [h3]
    have h4 : ‖q‖ ^ (N * n) ≤ ‖q‖ ^ n := by
      apply pow_le_pow_of_le_one
      · exact norm_nonneg q
      · exact hq.le
      · nlinarith
    calc
      ‖confluentCoeff r q n‖ * ‖q‖ ^ (N * n) ≤ ‖confluentCoeff r q n‖ * ‖q‖ ^ n := by gcongr
      _ = bound n := by rfl
  -- Apply the dominated convergence theorem
  have h_main : Tendsto (fun N => ∑' n, f N n) atTop (nhds (∑' n, g n)) := by
    apply tendsto_tsum_of_dominated_convergence h_summable h_tendsto_term h_dominated
  -- Show that ∑' n, g n = 1
  have h_sum_g : ∑' n, g n = 1 := by
    rw [tsum_eq_single 0]
    · simp [g]
    · intro k hk
      simp [g, hk]
  -- Show that confluentF r q (q^N) = ∑' n, f N n
  have h_eq : ∀ N, confluentF r q (q ^ N) = ∑' n, f N n := by
    intro N
    unfold confluentF f
    apply tsum_congr
    intro n
    unfold confluentTerm
    rw [pow_mul]
  -- Conclude
  have h_final : Tendsto (fun N => confluentF r q (q ^ N)) atTop (nhds 1) := by
    have h_fun_eq : (fun N => confluentF r q (q ^ N)) = (fun N => ∑' n, f N n) := by
      funext N
      rw [h_eq N]
    rw [h_fun_eq]
    convert h_main
    rw [h_sum_g]
  exact h_final

/-! ## Continuity -/

/-- F_r is continuous at 0. -/
lemma confluentF_continuousAt_zero (r q : ℂ) (hq : ‖q‖ < 1) (hrnorm : ‖r‖ = 1) :
    ContinuousAt (fun t : ℂ => confluentF r q t) 0 := by
  -- Use Weierstrass M-test on Metric.ball 0 1
  -- bound n = ‖confluentCoeff r q n‖
  -- This is summable by the same majorant argument as confluentTerm_summable
  -- but with ‖q‖^n replaced by 1

  -- First establish that the q-Pochhammer symbols are bounded away from zero
  have hEulerInf := RNotes.eulerPochhammerInfinity_ne_zero q hq
  have hsecondFinite : ∀ n, RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n ≠ 0 := by
    intro n
    have h_norm_rsq_q_lt_one : ‖r ^ 2 * q‖ < 1 := by
      rw [norm_mul, norm_pow, hrnorm]
      simpa using hq
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one
      (r ^ 2 * q) q h_norm_rsq_q_lt_one hq n
  have hSecondInf := RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch
    (r ^ 2 * q) q hq hsecondFinite

  -- Get bounds on the inverse q-Pochhammer symbols
  obtain ⟨Cq, hCq⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    q q hq hEulerInf
  obtain ⟨Cr, hCr⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    (r ^ 2 * q) q hq hSecondInf

  -- Define the bound sequence: bound n = ‖confluentCoeff r q n‖
  let bound : ℕ → ℝ := fun n => ‖confluentCoeff r q n‖

  -- Prove bound is summable using the majorant series approach
  -- (same as lines 113-145 but with ‖q‖^n replaced by 1)
  have h_summable_bound : Summable bound := by
    -- Use the majorant series
    have htemp := RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
      ‖r‖ q (norm_nonneg r) hq
    -- Transform to use norm of q
    have htemp2 : Summable (fun n : ℕ => ‖r‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by
      apply Summable.congr htemp
      intro n
      simp [norm_pow]
    -- Multiply by the constant bound
    have hmajor : Summable (fun n : ℕ => (Cq * Cr) * (‖r‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n)) := by
      exact htemp2.mul_left (Cq * Cr)
    -- Show that bound n ≤ major n for all n
    apply hmajor.of_norm_bounded
    intro n
    have h_bound_nonneg : 0 ≤ bound n := by
      unfold bound
      positivity
    calc
      ‖bound n‖
        = bound n := by
          simp [abs_of_nonneg h_bound_nonneg, Real.norm_eq_abs]
        _ = ‖confluentCoeff r q n‖ := by rfl
        _ = ‖r ^ n * q ^ RNotesQseries.triangular n /
            (RNotes.Upstream.finiteQPoch q q n * RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n)‖ := by
          rfl
        _ = ‖r ^ n * q ^ RNotesQseries.triangular n *
            (RNotes.Upstream.finiteQPoch q q n * RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n)⁻¹‖ := by
          rw [div_eq_mul_inv]
        _ = (‖r ^ n‖ * ‖q ^ RNotesQseries.triangular n‖ *
            ‖(RNotes.Upstream.finiteQPoch q q n * RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n)⁻¹‖) := by
          simp only [norm_mul]
        _ = (‖r‖ ^ n * ‖q ^ RNotesQseries.triangular n‖ *
            ‖(RNotes.Upstream.finiteQPoch q q n * RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n)⁻¹‖) := by
          simp [norm_pow]
        _ = (‖r‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n *
            ‖(RNotes.Upstream.finiteQPoch q q n * RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n)⁻¹‖) := by
          simp [norm_pow]
        _ = (‖r‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n *
            ‖(RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n)⁻¹ * (RNotes.Upstream.finiteQPoch q q n)⁻¹‖) := by
          rw [mul_inv_rev]
        _ = (‖r‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n *
            (‖(RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n)⁻¹‖ * ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖)) := by
          simp only [norm_mul]
        _ ≤ (‖r‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n *
            (Cr * Cq)) := by
          have hCr_nonneg : 0 ≤ Cr := by
            have h₁ : 0 ≤ ‖(RNotes.Upstream.finiteQPoch (r ^ 2 * q) q 0)⁻¹‖ := by positivity
            linarith [hCr 0]
          have hCq_nonneg : 0 ≤ Cq := by
            have h₁ : 0 ≤ ‖(RNotes.Upstream.finiteQPoch q q 0)⁻¹‖ := by positivity
            linarith [hCq 0]
          have h_prod_le : ‖(RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n)⁻¹‖ * ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ ≤ Cr * Cq := by
            exact mul_le_mul (hCr n) (hCq n) (norm_nonneg _) hCr_nonneg
          gcongr
        _ = Cr * Cq * (‖r‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by ring
        _ = Cq * Cr * (‖r‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by ring

  -- Now use continuousOn_tsum on Metric.ball (0 : ℂ) 1
  -- continuousOn_tsum requires:
  -- 1. Each term is continuous on the set
  -- 2. The bound sequence is summable
  -- 3. For all n and x in the set, ‖f n x‖ ≤ bound n

  let ball := Metric.ball (0 : ℂ) 1

  -- Each term t ↦ confluentTerm r q t n is continuous on ball
  have h_contOn_each : ∀ n, ContinuousOn (fun t : ℂ => confluentTerm r q t n) ball := by
    intro n
    have h_poly : Continuous (fun t : ℂ => confluentTerm r q t n) := by
      unfold confluentTerm
      continuity
    exact h_poly.continuousOn

  -- For all n and t in ball, ‖confluentTerm r q t n‖ ≤ bound n
  have h_bound_term : ∀ n t, t ∈ ball → ‖confluentTerm r q t n‖ ≤ bound n := by
    intro n t ht
    unfold confluentTerm bound
    -- ‖confluentCoeff r q n * t^n‖ = ‖confluentCoeff r q n‖ * ‖t‖^n
    -- Since ‖t‖ < 1, we have ‖t‖^n ≤ 1
    have h_norm_t_lt_one : ‖t‖ < 1 := by
      simp [ball, Metric.mem_ball] at ht
      exact ht
    have h_norm_t_pow_le_one : ‖t‖ ^ n ≤ 1 := by
      induction n with
      | zero => simp
      | succ n ih =>
        calc
          ‖t‖ ^ (n + 1) = ‖t‖ ^ n * ‖t‖ := by simp [pow_succ]
          _ ≤ 1 * ‖t‖ := by gcongr
          _ = ‖t‖ := by simp
          _ ≤ 1 := by exact h_norm_t_lt_one.le
    calc
      ‖confluentCoeff r q n * t ^ n‖
        = ‖confluentCoeff r q n‖ * ‖t‖ ^ n := by simp [norm_pow]
        _ ≤ ‖confluentCoeff r q n‖ * 1 := by gcongr
        _ = ‖confluentCoeff r q n‖ := by ring

  -- Apply continuousOn_tsum
  have h_contOn : ContinuousOn (fun t : ℂ => confluentF r q t) ball := by
    apply continuousOn_tsum h_contOn_each h_summable_bound h_bound_term

  -- Since 0 is in the interior of ball, we get continuity at 0
  -- ball is an open set containing 0, so it's a neighborhood of 0
  have h_open : IsOpen ball := Metric.isOpen_ball
  have h_mem : (0 : ℂ) ∈ ball := by
    simp [ball, Metric.mem_ball]
  -- An open set containing x is a neighborhood of x
  have h_nhds : ball ∈ 𝓝 (0 : ℂ) :=
    IsOpen.mem_nhds h_open h_mem
  exact h_contOn.continuousAt h_nhds

/-! ## Root algebra -/

/-- If r satisfies r² - r + 1 = 0, then r + r⁻¹ = 1. -/
lemma root_add_inv_eq_one
    {r : ℂ} (hr0 : r ≠ 0)
    (hrpoly : r ^ 2 - r + 1 = 0) :
    r + r⁻¹ = 1 := by
  field_simp [hr0]
  linear_combination hrpoly

/-! ## Denominator nonvanishing -/

/-- If ‖r‖ = 1 and ‖q‖ < 1, then ‖r² * q‖ < 1. -/
lemma norm_rsq_mul_q_lt_one
    (r q : ℂ) (hq : ‖q‖ < 1) (hrnorm : ‖r‖ = 1) :
    ‖r ^ 2 * q‖ < 1 := by
  rw [norm_mul, norm_pow, hrnorm]
  simpa using hq

/-- The second denominator is nonzero when ‖r‖ = 1 and ‖q‖ < 1. -/
lemma secondDenom_ne_zero
    (r q : ℂ) (hq : ‖q‖ < 1) (hrnorm : ‖r‖ = 1)
    (n : ℕ) :
    RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n ≠ 0 := by
  exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one
    (r ^ 2 * q) q
    (norm_rsq_mul_q_lt_one r q hq hrnorm) hq n

/-! ## Coefficient recurrence -/

/-- The fundamental recurrence relation for coefficients:
    (1 - q^(n+1)) * (1 - r² * q^(n+1)) * c_(n+1) = r * q^(n+1) * c_n -/
lemma confluentCoeff_succ
    (r q : ℂ) (hq : ‖q‖ < 1) (hrnorm : ‖r‖ = 1)
    (n : ℕ) :
    (1 - q ^ (n + 1)) *
        (1 - r ^ 2 * q ^ (n + 1)) *
        confluentCoeff r q (n + 1) =
      r * q ^ (n + 1) * confluentCoeff r q n := by
  have hq_n :=
    RNotes.finiteEulerPochhammer_ne_zero q hq n
  have hq_succ :=
    RNotes.finiteEulerPochhammer_ne_zero q hq (n + 1)
  have hr_n :=
    secondDenom_ne_zero r q hq hrnorm n
  have hr_succ :=
    secondDenom_ne_zero r q hq hrnorm (n + 1)

  unfold confluentCoeff

  field_simp [hq_n, hq_succ, hr_n, hr_succ]

  rw [RNotes.Upstream.finiteQPoch_succ,
      RNotes.Upstream.finiteQPoch_succ,
      RNotesQseries.triangular_succ,
      pow_add]

  rw [show q * q ^ n = q ^ (n + 1) by
        rw [pow_succ']]
  rw [show (r ^ 2 * q) * q ^ n =
        r ^ 2 * q ^ (n + 1) by
        rw [pow_succ']; ring]

  simp only [Nat.succ_eq_add_one, pow_succ]
  ring

/-- The coefficient identity needed for the q-difference equation.
    (r * q^(2(n+1)) + r⁻¹ - q^(n+1)) * c_(n+1) = q^(n+1) * c_n -/
lemma confluentCoeff_qdiff_succ
    (r q : ℂ)
    (hq : ‖q‖ < 1)
    (hrnorm : ‖r‖ = 1)
    (hr0 : r ≠ 0)
    (hrpoly : r ^ 2 - r + 1 = 0)
    (n : ℕ) :
    (r * q ^ (2 * (n + 1)) + r⁻¹ - q ^ (n + 1)) *
        confluentCoeff r q (n + 1) =
      q ^ (n + 1) * confluentCoeff r q n := by
  have hrec := confluentCoeff_succ r q hq hrnorm n
  have hrinv := root_add_inv_eq_one hr0 hrpoly

  have hfactor :
      r * q ^ (2 * (n + 1)) + r⁻¹ - q ^ (n + 1) =
        r⁻¹ *
          ((1 - q ^ (n + 1)) *
            (1 - r ^ 2 * q ^ (n + 1))) := by
    calc
      r * q ^ (2 * (n + 1)) + r⁻¹ - q ^ (n + 1)
          =
        r * q ^ (2 * (n + 1)) + r⁻¹ -
          (r + r⁻¹) * q ^ (n + 1) := by
            rw [hrinv]
            ring
      _ =
        r⁻¹ *
          ((1 - q ^ (n + 1)) *
            (1 - r ^ 2 * q ^ (n + 1))) := by
            field_simp [hr0]
            ring

  calc
    (r * q ^ (2 * (n + 1)) + r⁻¹ - q ^ (n + 1)) *
        confluentCoeff r q (n + 1)
        =
      r⁻¹ *
        (((1 - q ^ (n + 1)) *
          (1 - r ^ 2 * q ^ (n + 1))) *
          confluentCoeff r q (n + 1)) := by
            rw [hfactor]
            ring
    _ = r⁻¹ *
        (r * q ^ (n + 1) * confluentCoeff r q n) := by
          rw [hrec]
    _ = q ^ (n + 1) * confluentCoeff r q n := by
          field_simp [hr0]

/-! ## Summability -/

/-- Helper lemma: norm of q to a power equals norm of q to that power. -/
lemma norm_q_triangular (q : ℂ) (n : ℕ) :
    ‖q ^ RNotesQseries.triangular n‖ = ‖q‖ ^ RNotesQseries.triangular n := by
  rw [norm_pow]

/-- The confluent series converges for all t when ‖q‖ < 1 and ‖r‖ = 1. -/
theorem confluentTerm_summable
    (r q t : ℂ)
    (hq : ‖q‖ < 1)
    (hrnorm : ‖r‖ = 1) :
    Summable (confluentTerm r q t) := by
  have hEulerInf :=
    RNotes.eulerPochhammerInfinity_ne_zero q hq
  have hsecondFinite :
      ∀ n : ℕ,
        RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n ≠ 0 :=
    secondDenom_ne_zero r q hq hrnorm
  have hSecondInf :=
    RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch
      (r ^ 2 * q) q hq hsecondFinite

  obtain ⟨Cq, hCq⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
        q q hq hEulerInf
  obtain ⟨Cr, hCr⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
        (r ^ 2 * q) q hq hSecondInf

  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch q q 0)⁻¹).trans (hCq 0)
  have hCr0 : 0 ≤ Cr :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (r ^ 2 * q) q 0)⁻¹).trans (hCr 0)

  -- Get the majorant series
  have htemp :=
    RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
      ‖t‖ q (norm_nonneg t) hq

  -- Transform it to use norm of q instead of q in the power
  have htemp2 : Summable (fun n : ℕ => ‖t‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by
    apply Summable.congr htemp
    intro n
    rw [← norm_q_triangular q n]

  -- Multiply by the constant bound
  have hmajor :
      Summable (fun n : ℕ =>
        (Cq * Cr) *
          (‖t‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n)) := by
    exact htemp2.mul_left (Cq * Cr)

  apply hmajor.of_norm_bounded
  intro n

  unfold confluentTerm confluentCoeff
  simp only [div_eq_mul_inv, mul_inv, norm_mul, norm_pow, hrnorm, one_pow]

  have hden :
      ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ *
          ‖(RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n)⁻¹‖
        ≤ Cq * Cr := by
    exact mul_le_mul (hCq n) (hCr n) (norm_nonneg _) hCq0

  calc
    _ = ‖t‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n *
          (‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ *
           ‖(RNotes.Upstream.finiteQPoch (r ^ 2 * q) q n)⁻¹‖) := by
        ring
    _ ≤ ‖t‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n * (Cq * Cr) := by
        gcongr
    _ = (Cq * Cr) * (‖t‖ ^ n * ‖q‖ ^ RNotesQseries.triangular n) := by
        ring

/-! ## The q-difference equation -/

/-- The summand identity for the q-difference equation. -/
lemma confluentTerm_qdiff_succ
    (r q t : ℂ)
    (hq : ‖q‖ < 1)
    (hrnorm : ‖r‖ = 1)
    (hr0 : r ≠ 0)
    (hrpoly : r ^ 2 - r + 1 = 0)
    (n : ℕ) :
    r * confluentTerm r q (q ^ 2 * t) (n + 1) +
        r⁻¹ * confluentTerm r q t (n + 1) =
      confluentTerm r q (q * t) (n + 1) +
        q * t * confluentTerm r q (q * t) n := by
  have hc :=
    confluentCoeff_qdiff_succ r q hq hrnorm hr0 hrpoly n

  unfold confluentTerm at *

  have hq2 : (q ^ 2) ^ (n + 1) = q ^ (2 * (n + 1)) := by
    rw [← pow_mul]

  have hqt2 : (q ^ 2 * t) ^ (n + 1) = q ^ (2 * (n + 1)) * t ^ (n + 1) := by
    rw [mul_pow]
    rw [hq2]

  rw [hqt2]

  have hgoal :
      (r * q ^ (2 * (n + 1)) + r⁻¹) * confluentCoeff r q (n + 1) =
        q ^ (n + 1) * confluentCoeff r q (n + 1) + q ^ (n + 1) * confluentCoeff r q n := by
    have hc' :
        (r * q ^ (2 * (n + 1)) + r⁻¹ - q ^ (n + 1)) * confluentCoeff r q (n + 1) =
          q ^ (n + 1) * confluentCoeff r q n := hc
    calc
      (r * q ^ (2 * (n + 1)) + r⁻¹) * confluentCoeff r q (n + 1)
          = (r * q ^ (2 * (n + 1)) + r⁻¹ - q ^ (n + 1)) * confluentCoeff r q (n + 1) +
              q ^ (n + 1) * confluentCoeff r q (n + 1) := by ring
      _ = q ^ (n + 1) * confluentCoeff r q n + q ^ (n + 1) * confluentCoeff r q (n + 1) := by rw [hc']
      _ = q ^ (n + 1) * confluentCoeff r q (n + 1) + q ^ (n + 1) * confluentCoeff r q n := by ring

  have hRHS1 :
      confluentCoeff r q (n + 1) * ((q * t) ^ (n + 1)) +
        q * t * (confluentCoeff r q n * (q * t) ^ n) =
        q ^ (n + 1) * confluentCoeff r q (n + 1) * t ^ (n + 1) +
        q ^ (n + 1) * confluentCoeff r q n * t ^ (n + 1) := by
    have h1 : (q * t) ^ (n + 1) = q ^ (n + 1) * t ^ (n + 1) := by
      simp [mul_pow, pow_succ]
      ring
    have h2 : (q * t) ^ n = q ^ n * t ^ n := by simp [mul_pow]
    rw [h1, h2]
    have h3 : q * t * (confluentCoeff r q n * (q ^ n * t ^ n)) =
        q ^ (n + 1) * confluentCoeff r q n * t ^ (n + 1) := by
      simp [pow_succ, mul_assoc, mul_comm, mul_left_comm]
    rw [h3]
    ring

  calc
    _ = r * confluentCoeff r q (n + 1) * q ^ (2 * (n + 1)) * t ^ (n + 1) +
          r⁻¹ * confluentCoeff r q (n + 1) * t ^ (n + 1) := by
          simp [mul_assoc]
    _ = (r * q ^ (2 * (n + 1)) * confluentCoeff r q (n + 1) * t ^ (n + 1)) +
          (r⁻¹ * confluentCoeff r q (n + 1) * t ^ (n + 1)) := by
          simp [mul_assoc, mul_comm, mul_left_comm]
    _ = (r * q ^ (2 * (n + 1)) + r⁻¹) * confluentCoeff r q (n + 1) * t ^ (n + 1) := by
          simp [mul_assoc, mul_comm, mul_left_comm]
          ring
    _ = (q ^ (n + 1) * confluentCoeff r q (n + 1) + q ^ (n + 1) * confluentCoeff r q n) * t ^ (n + 1) := by rw [hgoal]
    _ = q ^ (n + 1) * confluentCoeff r q (n + 1) * t ^ (n + 1) + q ^ (n + 1) * confluentCoeff r q n * t ^ (n + 1) := by ring
    _ = confluentCoeff r q (n + 1) * ((q * t) ^ (n + 1)) +
        q * t * (confluentCoeff r q n * (q * t) ^ n) := by rw [hRHS1]
    _ = confluentTerm r q (q * t) (n + 1) + q * t * confluentTerm r q (q * t) n := by
          unfold confluentTerm; rfl

/-- The q-difference equation for the confluent series:
    r * F_r(q² * t) + r⁻¹ * F_r(t) = (1 + q * t) * F_r(q * t)

    This holds when r satisfies r² - r + 1 = 0.
-/
theorem confluentF_qdifference
    (r q t : ℂ)
    (hq : ‖q‖ < 1)
    (hrnorm : ‖r‖ = 1)
    (hr0 : r ≠ 0)
    (hrpoly : r ^ 2 - r + 1 = 0) :
    r * confluentF r q (q ^ 2 * t) +
        r⁻¹ * confluentF r q t =
      (1 + q * t) * confluentF r q (q * t) := by
  have hs0 := confluentTerm_summable r q t hq hrnorm
  have hs1 := confluentTerm_summable r q (q * t) hq hrnorm
  have hs2 := confluentTerm_summable r q (q ^ 2 * t) hq hrnorm

  have hs0tail :
      Summable (fun n : ℕ => confluentTerm r q t (n + 1)) :=
    hs0.comp_injective Nat.succ_injective
  have hs1tail :
      Summable (fun n : ℕ => confluentTerm r q (q * t) (n + 1)) :=
    hs1.comp_injective Nat.succ_injective
  have hs2tail :
      Summable (fun n : ℕ => confluentTerm r q (q ^ 2 * t) (n + 1)) :=
    hs2.comp_injective Nat.succ_injective

  have hsplit0 :
      confluentF r q t =
        1 + ∑' n : ℕ, confluentTerm r q t (n + 1) := by
    rw [confluentF, hs0.tsum_eq_zero_add, confluentTerm_zero]

  have hsplit1 :
      confluentF r q (q * t) =
        1 + ∑' n : ℕ, confluentTerm r q (q * t) (n + 1) := by
    rw [confluentF, hs1.tsum_eq_zero_add, confluentTerm_zero]

  have hsplit2 :
      confluentF r q (q ^ 2 * t) =
        1 + ∑' n : ℕ, confluentTerm r q (q ^ 2 * t) (n + 1) := by
    rw [confluentF, hs2.tsum_eq_zero_add, confluentTerm_zero]

  have hrinv := root_add_inv_eq_one hr0 hrpoly

  have hL :
      r * confluentF r q (q ^ 2 * t) +
          r⁻¹ * confluentF r q t =
        1 +
          ∑' n : ℕ,
            (r * confluentTerm r q (q ^ 2 * t) (n + 1) +
             r⁻¹ * confluentTerm r q t (n + 1)) := by
    calc
      r * confluentF r q (q ^ 2 * t) + r⁻¹ * confluentF r q t
          = r * (1 + ∑' n : ℕ, confluentTerm r q (q ^ 2 * t) (n + 1)) +
              r⁻¹ * (1 + ∑' n : ℕ, confluentTerm r q t (n + 1)) := by rw [hsplit2, hsplit0]
      _ = (r + r * ∑' n : ℕ, confluentTerm r q (q ^ 2 * t) (n + 1)) +
            (r⁻¹ + r⁻¹ * ∑' n : ℕ, confluentTerm r q t (n + 1)) := by ring
      _ = r + r⁻¹ + (r * ∑' n : ℕ, confluentTerm r q (q ^ 2 * t) (n + 1) +
                       r⁻¹ * ∑' n : ℕ, confluentTerm r q t (n + 1)) := by ring
      _ = 1 + (r * ∑' n : ℕ, confluentTerm r q (q ^ 2 * t) (n + 1) +
                 r⁻¹ * ∑' n : ℕ, confluentTerm r q t (n + 1)) := by rw [hrinv]
      _ = 1 + (∑' n : ℕ, r * confluentTerm r q (q ^ 2 * t) (n + 1) +
                 ∑' n : ℕ, r⁻¹ * confluentTerm r q t (n + 1)) := by
          rw [← hs2tail.tsum_mul_left, ← hs0tail.tsum_mul_left]
      _ = 1 + ∑' n : ℕ, (r * confluentTerm r q (q ^ 2 * t) (n + 1) +
                           r⁻¹ * confluentTerm r q t (n + 1)) := by
          rw [← (hs2tail.mul_left r).tsum_add (hs0tail.mul_left r⁻¹)]

  have hR :
      (1 + q * t) * confluentF r q (q * t) =
        1 +
          ∑' n : ℕ,
            (confluentTerm r q (q * t) (n + 1) +
             q * t * confluentTerm r q (q * t) n) := by
    have hR1 :
        (1 + q * t) * confluentF r q (q * t) =
          1 + ∑' n : ℕ, confluentTerm r q (q * t) (n + 1) +
            ∑' n : ℕ, q * t * confluentTerm r q (q * t) n := by
      calc
        (1 + q * t) * confluentF r q (q * t)
            = confluentF r q (q * t) + q * t * confluentF r q (q * t) := by ring
        _ = (1 + ∑' n : ℕ, confluentTerm r q (q * t) (n + 1)) +
              q * t * confluentF r q (q * t) := by rw [hsplit1]
        _ = 1 + ∑' n : ℕ, confluentTerm r q (q * t) (n + 1) +
              q * t * confluentF r q (q * t) := by ring
        _ = 1 + ∑' n : ℕ, confluentTerm r q (q * t) (n + 1) +
              q * t * (∑' n : ℕ, confluentTerm r q (q * t) n) := by rw [confluentF]
        _ = 1 + ∑' n : ℕ, confluentTerm r q (q * t) (n + 1) +
              ∑' n : ℕ, q * t * confluentTerm r q (q * t) n := by
            rw [← hs1.tsum_mul_left]
    have hR2 :
        ∑' n : ℕ, confluentTerm r q (q * t) (n + 1) +
          ∑' n : ℕ, q * t * confluentTerm r q (q * t) n =
          ∑' n : ℕ, (confluentTerm r q (q * t) (n + 1) +
                      q * t * confluentTerm r q (q * t) n) := by
      have hs1_mul : Summable (fun n : ℕ => q * t * confluentTerm r q (q * t) n) :=
        hs1.mul_left (q * t)
      rw [← hs1tail.tsum_add hs1_mul]
    calc
      (1 + q * t) * confluentF r q (q * t)
          = 1 + ∑' n : ℕ, confluentTerm r q (q * t) (n + 1) +
              ∑' n : ℕ, q * t * confluentTerm r q (q * t) n := hR1
      _ = 1 + (∑' n : ℕ, confluentTerm r q (q * t) (n + 1) +
                ∑' n : ℕ, q * t * confluentTerm r q (q * t) n) := by ring
      _ = 1 + ∑' n : ℕ, (confluentTerm r q (q * t) (n + 1) +
                           q * t * confluentTerm r q (q * t) n) := by rw [hR2]

  calc
    r * confluentF r q (q ^ 2 * t) +
        r⁻¹ * confluentF r q t
        =
      1 +
        ∑' n : ℕ,
          (r * confluentTerm r q (q ^ 2 * t) (n + 1) +
           r⁻¹ * confluentTerm r q t (n + 1)) := hL
    _ =
      1 +
        ∑' n : ℕ,
          (confluentTerm r q (q * t) (n + 1) +
           q * t * confluentTerm r q (q * t) n) := by
        congr 1
        apply tsum_congr
        intro n
        exact confluentTerm_qdiff_succ
          r q t hq hrnorm hr0 hrpoly n
    _ =
      (1 + q * t) * confluentF r q (q * t) := hR.symm

end RNotes.PartI.Chapter08.ConfluentBasis


