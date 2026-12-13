-- Prove2me | Definitions.hex_4b.hex_86.Def_DSubmissionAdaptiveNativeAdaptiveWalshRecurrence
-- name    : DSubmissionAdaptiveNativeAdaptiveWalshRecurrence
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T16:48:33.321039+00:00
-- url     : https://prove2.me/theorems/4b86c9b4-2f9e-5b9f-a02b-24b9fc739ced
-- title:
--   D module Submission.AdaptiveNative.AdaptiveWalshRecurrence
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The growing-template Walsh cost recurrence

The input to this proof is a charged child ledger. Its weights are
nonnegative normalized costs. The axis calls contract logarithmic width,
while the combined repair calls have a fixed normalized volume budget.
-/

namespace AdaptiveDFT.AdaptiveWalshRecurrence

open scoped BigOperators
open Finset

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

noncomputable def logWidth (k : ℕ) : ℝ := Real.log ((k : ℝ) + 1)

noncomputable def slack (x : ℝ) : ℝ := Real.sqrt (x * Real.log (1 + x))

noncomputable def envelope (C : ℝ) (k : ℕ) : ℝ :=
  Real.exp (C * slack (logWidth k))

theorem logWidth_nonneg (k : ℕ) : 0 ≤ logWidth k := by
  unfold logWidth
  apply Real.log_nonneg
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

theorem logWidth_mono {j k : ℕ} (h : j ≤ k) : logWidth j ≤ logWidth k := by
  unfold logWidth
  apply Real.log_le_log (by positivity)
  gcongr

theorem slack_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : slack x ≤ slack y := by
  unfold slack
  apply Real.sqrt_le_sqrt
  have hlog : Real.log (1 + x) ≤ Real.log (1 + y) :=
    Real.log_le_log (by positivity) (by linarith)
  exact mul_le_mul h hlog (Real.log_nonneg (by linarith)) (hx.trans h)

theorem slack_contract {x ρ : ℝ} (hx : 0 ≤ x) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    slack (ρ * x) ≤ Real.sqrt ρ * slack x := by
  unfold slack
  rw [← Real.sqrt_mul hρ]
  apply Real.sqrt_le_sqrt
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hρ hx)
  apply Real.log_le_log (by positivity)
  linarith [mul_le_mul_of_nonneg_right hρ₁ hx]

theorem exp_neg_two_le_quarter : Real.exp (-2) ≤ 1 / 4 := by
  have h : 2 ≤ Real.exp 1 := by
    calc
      _ = (1 : ℝ) + 1 := by norm_num
      _ ≤ _ := Real.add_one_le_exp 1
  have h4 : 4 ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  rw [Real.exp_neg]
  simpa [one_div] using (inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4)

private noncomputable def envelopeWith (supply : ℝ → ℝ) (C : ℝ) (k : ℕ) : ℝ :=
  Real.exp (C * supply (logWidth k))

noncomputable def squareRootEnvelope (C : ℝ) (k : ℕ) : ℝ :=
  Real.exp (C * Real.sqrt (logWidth k))

/-- Close the normalized recurrence when the chosen slack is monotone
and contracts on the axis children. -/
theorem closeWithSlack
    (supply : ℝ → ℝ)
    (hmono : ∀ {x y}, 0 ≤ x → x ≤ y → supply x ≤ supply y)
    (hcontract : ∀ {x ρ}, 0 ≤ x → 0 ≤ ρ → ρ ≤ 1 →
      supply (ρ * x) ≤ Real.sqrt ρ * supply x)
    (cost : ℕ → ℝ) (countAxis countRepair : ℕ → ℕ)
    (axis repair : ℕ → ℕ → ℕ) (wa wr : ℕ → ℕ → ℝ)
    (cutoff : ℕ) (ρ a C setup M : ℝ)
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hC : 0 ≤ C)
    (hgain : a + 2 ≤ C * (1 - Real.sqrt ρ))
    (hM : 0 ≤ M) (hsetup : setup ≤ M / 4)
    (hbase : ∀ k < cutoff, cost k ≤ M * envelopeWith supply C k)
    (hslack : ∀ k ≥ cutoff, 1 ≤ supply (logWidth k))
    (hstep : ∀ k ≥ cutoff, cost k ≤ setup +
      (∑ i ∈ range (countAxis k), wa k i * cost (axis k i)) +
      ∑ i ∈ range (countRepair k), wr k i * cost (repair k i))
    (ha : ∀ k ≥ cutoff, ∀ i ∈ range (countAxis k),
      0 ≤ wa k i ∧ axis k i < k ∧ logWidth (axis k i) ≤ ρ * logWidth k)
    (hr : ∀ k ≥ cutoff, ∀ i ∈ range (countRepair k),
      0 ≤ wr k i ∧ repair k i < k)
    (hasum : ∀ k ≥ cutoff,
      (∑ i ∈ range (countAxis k), wa k i) ≤ Real.exp (a * supply (logWidth k)))
    (hrsum : ∀ k ≥ cutoff, (∑ i ∈ range (countRepair k), wr k i) ≤ 1 / 4) :
    ∀ k, cost k ≤ M * envelopeWith supply C k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < cutoff
    · exact hbase k hk
    have hcut : cutoff ≤ k := Nat.le_of_not_gt hk
    let s := supply (logWidth k)
    have hs : 1 ≤ s := hslack k hcut
    have henv : 1 ≤ envelopeWith supply C k := Real.one_le_exp (mul_nonneg hC (by linarith))
    have he : 0 ≤ M * envelopeWith supply C k := mul_nonneg hM (by positivity)
    have hsetup' : setup ≤ M * envelopeWith supply C k / 4 := by
      apply hsetup.trans
      linarith [mul_le_mul_of_nonneg_left henv hM]
    let b := Real.exp (C * (Real.sqrt ρ * s))
    have ha' : (∑ i ∈ range (countAxis k), wa k i * cost (axis k i)) ≤
        M * envelopeWith supply C k / 4 := by
      calc
        _ ≤ ∑ i ∈ range (countAxis k), wa k i * (M * b) := by
          apply sum_le_sum
          intro i hi
          obtain ⟨hw, hj, hlog⟩ := ha k hcut i hi
          apply mul_le_mul_of_nonneg_left _ hw
          apply (ih _ hj).trans
          apply mul_le_mul_of_nonneg_left _ hM
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left
            ((hmono (logWidth_nonneg _) hlog).trans
              (hcontract (logWidth_nonneg _) hρ hρ₁)) hC
        _ = (∑ i ∈ range (countAxis k), wa k i) * (M * b) := by rw [sum_mul]
        _ ≤ Real.exp (a * s) * (M * b) :=
          mul_le_mul_of_nonneg_right (hasum k hcut) (mul_nonneg hM (by positivity))
        _ ≤ M * envelopeWith supply C k / 4 := by
          have hexp : a * s + C * (Real.sqrt ρ * s) ≤ C * s + (-2) := by
            have h := mul_le_mul_of_nonneg_right hgain (show 0 ≤ s by linarith)
            nlinarith
          have hfactor := Real.exp_le_exp.mpr hexp
          rw [Real.exp_add, Real.exp_add] at hfactor
          have hbound := mul_le_mul_of_nonneg_left
            (hfactor.trans (mul_le_mul_of_nonneg_left exp_neg_two_le_quarter (by positivity))) hM
          dsimp [b, envelopeWith, s] at *
          convert hbound using 1
          all_goals first | rfl | ring
    have hr' : (∑ i ∈ range (countRepair k), wr k i * cost (repair k i)) ≤
        M * envelopeWith supply C k / 4 := by
      calc
        _ ≤ ∑ i ∈ range (countRepair k), wr k i * (M * envelopeWith supply C k) := by
          apply sum_le_sum
          intro i hi
          obtain ⟨hw, hj⟩ := hr k hcut i hi
          apply mul_le_mul_of_nonneg_left _ hw
          apply (ih _ hj).trans
          apply mul_le_mul_of_nonneg_left _ hM
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left
            (hmono (logWidth_nonneg _) (logWidth_mono hj.le)) hC
        _ = (∑ i ∈ range (countRepair k), wr k i) * (M * envelopeWith supply C k) := by rw [sum_mul]
        _ ≤ (1 / 4) * (M * envelopeWith supply C k) := mul_le_mul_of_nonneg_right (hrsum k hcut) he
        _ = M * envelopeWith supply C k / 4 := by ring
    exact (hstep k hcut).trans (by linarith)

/-- Close a normalized recurrence for finite axis and repair ledgers. -/
theorem close
    (cost : ℕ → ℝ) (countAxis countRepair : ℕ → ℕ)
    (axis repair : ℕ → ℕ → ℕ) (wa wr : ℕ → ℕ → ℝ)
    (cutoff : ℕ) (ρ a C setup M : ℝ)
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hC : 0 ≤ C)
    (hgain : a + 2 ≤ C * (1 - Real.sqrt ρ))
    (hM : 0 ≤ M) (hsetup : setup ≤ M / 4)
    (hbase : ∀ k < cutoff, cost k ≤ M * envelope C k)
    (hslack : ∀ k ≥ cutoff, 1 ≤ slack (logWidth k))
    (hstep : ∀ k ≥ cutoff, cost k ≤ setup +
      (∑ i ∈ range (countAxis k), wa k i * cost (axis k i)) +
      ∑ i ∈ range (countRepair k), wr k i * cost (repair k i))
    (ha : ∀ k ≥ cutoff, ∀ i ∈ range (countAxis k),
      0 ≤ wa k i ∧ axis k i < k ∧ logWidth (axis k i) ≤ ρ * logWidth k)
    (hr : ∀ k ≥ cutoff, ∀ i ∈ range (countRepair k),
      0 ≤ wr k i ∧ repair k i < k)
    (hasum : ∀ k ≥ cutoff,
      (∑ i ∈ range (countAxis k), wa k i) ≤ Real.exp (a * slack (logWidth k)))
    (hrsum : ∀ k ≥ cutoff, (∑ i ∈ range (countRepair k), wr k i) ≤ 1 / 4) :
    ∀ k, cost k ≤ M * envelope C k :=
  closeWithSlack slack slack_mono slack_contract cost countAxis countRepair axis repair wa wr cutoff ρ a C setup M
    hρ hρ₁ hC hgain hM hsetup hbase hslack hstep ha hr hasum hrsum

/-- The weighted-cover recurrence needs only square-root logarithmic slack. -/
theorem closeSquareRoot
    (cost : ℕ → ℝ) (countAxis countRepair : ℕ → ℕ)
    (axis repair : ℕ → ℕ → ℕ) (wa wr : ℕ → ℕ → ℝ)
    (cutoff : ℕ) (ρ a C setup M : ℝ)
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hC : 0 ≤ C)
    (hgain : a + 2 ≤ C * (1 - Real.sqrt ρ))
    (hM : 0 ≤ M) (hsetup : setup ≤ M / 4)
    (hbase : ∀ k < cutoff, cost k ≤ M * squareRootEnvelope C k)
    (hslack : ∀ k ≥ cutoff, 1 ≤ Real.sqrt (logWidth k))
    (hstep : ∀ k ≥ cutoff, cost k ≤ setup +
      (∑ i ∈ range (countAxis k), wa k i * cost (axis k i)) +
      ∑ i ∈ range (countRepair k), wr k i * cost (repair k i))
    (ha : ∀ k ≥ cutoff, ∀ i ∈ range (countAxis k),
      0 ≤ wa k i ∧ axis k i < k ∧ logWidth (axis k i) ≤ ρ * logWidth k)
    (hr : ∀ k ≥ cutoff, ∀ i ∈ range (countRepair k),
      0 ≤ wr k i ∧ repair k i < k)
    (hasum : ∀ k ≥ cutoff,
      (∑ i ∈ range (countAxis k), wa k i) ≤ Real.exp (a * Real.sqrt (logWidth k)))
    (hrsum : ∀ k ≥ cutoff, (∑ i ∈ range (countRepair k), wr k i) ≤ 1 / 4) :
    ∀ k, cost k ≤ M * squareRootEnvelope C k :=
  closeWithSlack Real.sqrt (fun _ h => Real.sqrt_le_sqrt h)
    (fun _ hρ _ => (Real.sqrt_mul hρ _).le)
    cost countAxis countRepair axis repair wa wr cutoff ρ a C setup M
    hρ hρ₁ hC hgain hM hsetup hbase hslack hstep ha hr hasum hrsum

open Filter in
/-- Close the repair-free ledger with a growing setup budget. Any strict
margin in each exponent suffices, because the cutoff is fixed. -/
theorem closeRepairFree
    (cost : ℕ → ℝ) (countAxis : ℕ → ℕ) (axis : ℕ → ℕ → ℕ) (weight : ℕ → ℕ → ℝ)
    (ρ setupCoeff axisCoeff C : ℝ)
    (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hsetupMargin : setupCoeff < C) (haxisMargin : axisCoeff + C * Real.sqrt ρ < C)
    (hledger : ∀ᶠ k in atTop,
      cost k ≤ squareRootEnvelope setupCoeff k +
        ∑ i ∈ range (countAxis k), weight k i * cost (axis k i) ∧
      (∀ i ∈ range (countAxis k),
        0 ≤ weight k i ∧ axis k i < k ∧ logWidth (axis k i) ≤ ρ * logWidth k) ∧
      (∑ i ∈ range (countAxis k), weight k i) ≤ squareRootEnvelope axisCoeff k) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, cost k ≤ M * squareRootEnvelope C k := by
  let δ := min (C - setupCoeff) (C - (axisCoeff + C * Real.sqrt ρ))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hsetupMargin) (sub_pos.mpr haxisMargin)
  have hs₁ : δ ≤ C - setupCoeff := min_le_left _ _
  have hs₂ : δ ≤ C - (axisCoeff + C * Real.sqrt ρ) := min_le_right _ _
  let threshold := (2 / δ) ^ 2
  have hlog : Tendsto logWidth atTop atTop := by
    have hcast : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := by
      apply tendsto_atTop_mono (fun k => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
      exact tendsto_natCast_atTop_atTop
    exact Real.tendsto_log_atTop.comp hcast
  obtain ⟨cutoff, hcut⟩ := eventually_atTop.mp (hledger.and (hlog.eventually_ge_atTop threshold))
  let M : ℝ := 1 + ∑ k ∈ range cutoff, max 0 (cost k)
  have hM : 1 ≤ M := le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_left _ _)
  have hM₀ : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 1).trans hM
  refine ⟨M, hM, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have henv : 1 ≤ squareRootEnvelope C k := by
      exact Real.one_le_exp (mul_nonneg hC (Real.sqrt_nonneg _))
    by_cases hk : k < cutoff
    · have hsum : max 0 (cost k) ≤ ∑ j ∈ range cutoff, max 0 (cost j) :=
        single_le_sum (fun j _ => le_max_left 0 (cost j)) (mem_range.mpr hk)
      exact (le_max_right 0 (cost k)).trans
        ((hsum.trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))).trans
          (le_mul_of_one_le_right hM₀ henv))
    obtain ⟨⟨hstep, hchild, hbudget⟩, hthreshold⟩ := hcut k (Nat.le_of_not_gt hk)
    let t := Real.sqrt (logWidth k)
    have ht : 0 ≤ t := Real.sqrt_nonneg _
    have hlarge : 2 ≤ δ * t := by
      have hquot : 2 / δ ≤ t := Real.le_sqrt_of_sq_le hthreshold
      linarith [(div_le_iff₀ hδ).mp hquot]
    have hquarter {s : ℝ} (hs : s ≤ C * t - 2) :
        Real.exp s ≤ squareRootEnvelope C k / 4 := by
      have he := Real.exp_le_exp.mpr hs
      rw [sub_eq_add_neg, Real.exp_add] at he
      exact he.trans (by
        change Real.exp (C * t) * Real.exp (-2) ≤ Real.exp (C * t) / 4
        linarith [mul_le_mul_of_nonneg_left exp_neg_two_le_quarter (Real.exp_nonneg (C*t))])
    have hadd : squareRootEnvelope setupCoeff k ≤ M * squareRootEnvelope C k / 4 := by
      have hs := mul_le_mul_of_nonneg_right hs₁ ht
      have h₁ := hquarter (show setupCoeff * t ≤ C * t - 2 by nlinarith only [hlarge, hs])
      change Real.exp (setupCoeff * t) ≤ _
      exact h₁.trans (div_le_div_of_nonneg_right
        (le_mul_of_one_le_left (Real.exp_nonneg _) hM) (by norm_num))
    let bound := Real.exp (C * (Real.sqrt ρ * t))
    have hcall : (∑ i ∈ range (countAxis k), weight k i * cost (axis k i)) ≤
        M * squareRootEnvelope C k / 4 := by
      calc
        _ ≤ ∑ i ∈ range (countAxis k), weight k i * (M * bound) := by
          apply sum_le_sum
          intro i hi
          obtain ⟨hw, hlt, hc⟩ := hchild i hi
          apply mul_le_mul_of_nonneg_left _ hw
          apply (ih _ hlt).trans
          apply mul_le_mul_of_nonneg_left _ hM₀
          apply Real.exp_le_exp.mpr
          have hs := Real.sqrt_le_sqrt hc
          rw [Real.sqrt_mul hρ] at hs
          exact mul_le_mul_of_nonneg_left hs hC
        _ = (∑ i ∈ range (countAxis k), weight k i) * (M * bound) := by rw [sum_mul]
        _ ≤ squareRootEnvelope axisCoeff k * (M * bound) :=
          mul_le_mul_of_nonneg_right hbudget (by positivity)
        _ = M * Real.exp ((axisCoeff + C * Real.sqrt ρ) * t) := by
          unfold squareRootEnvelope bound
          rw [show (axisCoeff + C * Real.sqrt ρ) * t =
              axisCoeff * t + C * (Real.sqrt ρ * t) by ring, Real.exp_add]
          change Real.exp (axisCoeff * t) * (M * Real.exp (C * (Real.sqrt ρ * t))) = _
          ring
        _ ≤ _ := by
          have hs := mul_le_mul_of_nonneg_right hs₂ ht
          have hq := hquarter (show (axisCoeff + C * Real.sqrt ρ) * t ≤ C * t - 2 by
            nlinarith only [hlarge, hs])
          have hm := mul_le_mul_of_nonneg_left hq hM₀
          linarith only [hm]
    exact hstep.trans (by
      have hp : 0 ≤ M * squareRootEnvelope C k := by positivity
      linarith only [hadd, hcall, hp])

/-- Rational margins for the linear-cover invoice. The allowance for the
local Walsh program stays strictly below the final all-length coefficient. -/
theorem linearMiddle_margins :
    Real.sqrt (Real.log 3 / 3) < (5/8 : ℝ) ∧
    2 * Real.sqrt (Real.log 3 / 3) < (39/32 : ℝ) ∧
    (2/3 : ℝ) < 67/100 ∧
    (39/32 : ℝ) + (27/4) * Real.sqrt (67/100) < 27/4 ∧
    (27/4 : ℝ) < 7 := by
  have hl : Real.log 3 < 11/10 := Real.log_three_lt_d9.trans (by norm_num)
  have hs : Real.sqrt (Real.log 3 / 3) < (39/64 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by linarith)
  have hρ : Real.sqrt (67/100 : ℝ) < (819/1000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  exact ⟨by linarith, by linarith, by norm_num, by linarith, by norm_num⟩

open Filter in
/-- The three rational ledger targets imply a local coefficient below
seven, with room for the all-length compiler. -/
theorem closeLinearMiddle
    (cost : ℕ → ℝ) (countAxis : ℕ → ℕ) (axis : ℕ → ℕ → ℕ) (weight : ℕ → ℕ → ℝ)
    (hledger : ∀ᶠ k in atTop,
      cost k ≤ squareRootEnvelope (5/8) k +
        ∑ i ∈ range (countAxis k), weight k i * cost (axis k i) ∧
      (∀ i ∈ range (countAxis k), 0 ≤ weight k i ∧ axis k i < k ∧
        logWidth (axis k i) ≤ (67/100) * logWidth k) ∧
      (∑ i ∈ range (countAxis k), weight k i) ≤ squareRootEnvelope (39/32) k) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, cost k ≤ M * squareRootEnvelope (27/4) k :=
  closeRepairFree cost countAxis axis weight (67/100) (5/8) (39/32) (27/4)
    (by norm_num) (by norm_num) (by norm_num) linearMiddle_margins.2.2.2.1 hledger

/-- Integer query count of the default adaptive policy. -/
def queryCount (k : ℕ) : ℕ := max 3 (2 ^ (Nat.log 2 k / 128) + 1)

/-- The packed repair width is strict whenever the reserved row consumes
at least one bit. This is independent of the repair's call-volume bound. -/
theorem repair_width_lt {k rowBits arity : ℕ} (hrow : 0 < rowBits) (hk : rowBits ≤ k) :
    arity * ((k - rowBits) / arity) < k := by
  have h := Nat.div_mul_le_self (k - rowBits) arity
  rw [mul_comm arity]
  omega

/-- Once the query count starts growing, every axis child (one packed
column direction) has a strictly contracted logarithmic width. -/
theorem axis_log_contract {k child : ℕ} (hlog : 128 ≤ Nat.log 2 k)
    (hchild : child ≤ k / (2 * queryCount k)) :
    logWidth child ≤ (255 / 256) * logWidth k := by
  let ell := Nat.log 2 k / 128
  have hk : 0 < k := (by decide : 0 < 128).trans_le (hlog.trans (Nat.log_le_self 2 k))
  have hell : 1 ≤ ell := by dsimp [ell]; omega
  have hle : ell ≤ Nat.log 2 k := by dsimp [ell]; omega
  have hm : 2 ^ ell ≤ queryCount k := by
    unfold queryCount
    exact (Nat.le_succ _).trans (le_max_right _ _)
  have hpowk : (2 : ℕ) ^ ell ≤ k :=
    (Nat.pow_le_pow_right (by decide) hle).trans
      (Nat.pow_log_le_self 2 hk.ne')
  have hklt : k + 1 ≤ 2 ^ (128 * (ell + 1)) := by
    have hloglt : Nat.log 2 k < 128 * (ell + 1) := by dsimp [ell]; omega
    exact Nat.succ_le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) hk.ne').mp hloglt)
  have hscaled : 2 ^ ell * (child + 1) ≤ k := by
    by_cases hz : child = 0
    · simpa [hz] using hpowk
    have hc := (Nat.le_div_iff_mul_le (by unfold queryCount; positivity)).mp hchild
    have h1 := Nat.mul_le_mul_right (2 * child) hm
    have h2 := Nat.mul_le_mul_left (2 ^ ell) (show child + 1 ≤ 2 * child by omega)
    exact h2.trans (h1.trans (by simpa [mul_comm, mul_left_comm, mul_assoc] using hc))
  have hrscaled : (2 : ℝ) ^ ell * ((child : ℝ) + 1) ≤ (k : ℝ) + 1 := by
    exact_mod_cast hscaled.trans (Nat.le_succ k)
  have hpowPos : 0 < (2 : ℝ) ^ ell := pow_pos (by norm_num) _
  have hcPos : 0 < (child : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hkPos : 0 < (k : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hlogscaled := Real.log_le_log (mul_pos hpowPos hcPos) hrscaled
  rw [Real.log_mul hpowPos.ne' hcPos.ne', Real.log_pow] at hlogscaled
  have hrlt : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (128 * (ell + 1)) := by exact_mod_cast hklt
  have hwidth := Real.log_le_log hkPos hrlt
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_add] at hwidth
  have hellex : (1 : ℝ) ≤ ell := by exact_mod_cast hell
  have hlog₂ : 0 ≤ Real.log 2 := by positivity
  have hd := mul_le_mul_of_nonneg_right hellex hlog₂
  unfold logWidth
  push_cast at hwidth
  nlinarith only [hlogscaled, hwidth, hd]

private noncomputable def signMoment (m : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (2 * (j : ℝ) - (m : ℝ)) ^ 2

theorem signMoment_eq (m : ℕ) : signMoment m = (m : ℝ) * 2 ^ m := by
  induction m with
  | zero => simp [signMoment]
  | succ m ih =>
    let f (j t : ℕ) : ℝ := ((j : ℝ) - (t : ℝ)) ^ 2
    have htotal : (∑ j ∈ range (m + 1), (m.choose j : ℝ)) = 2 ^ m := by
      exact_mod_cast Nat.sum_range_choose m
    calc
      signMoment (m + 1) =
          ∑ j ∈ range (m + 2), ((m + 1).choose j : ℝ) * f j (m + 1 - j) := by
        unfold signMoment
        apply sum_congr rfl
        intro j hj
        unfold f
        rw [Nat.cast_sub (show j ≤ m + 1 by have := mem_range.mp hj; omega)]
        ring
      _ = (∑ j ∈ range (m + 1), (m.choose j : ℝ) * f j (m + 1 - j)) +
          ∑ j ∈ range (m + 1), (m.choose j : ℝ) * f (j + 1) (m - j) :=
        Finset.sum_choose_succ_mul f m
      _ = 2 * signMoment m + 2 * 2 ^ m := by
        unfold signMoment
        rw [← sum_add_distrib, ← htotal, mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro j hj
        have h : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
        unfold f
        rw [Nat.cast_sub (Nat.le_succ_of_le h), Nat.cast_sub h]
        push_cast
        ring
      _ = _ := by rw [ih, pow_succ]; push_cast; ring

/-- The integer window used by the solver. -/
def radius (m : ℕ) : ℕ := Nat.sqrt (2 * m - 1) + 1

def windowLow (m : ℕ) : ℕ := m / 2 - radius m

def windowHigh (m : ℕ) : ℕ := min m ((m + 1) / 2 + radius m)

/-- The loop in the solver runs D pencils on an unrepaired bank and
two sequences of D+1 pencils when it uses the detector and correction. -/
def pencilCount (m : ℕ) (repair : Bool) : ℕ :=
  let degree := windowHigh m - windowLow m
  if repair then 2 * (degree + 1) else degree

theorem pencilCount_le (m : ℕ) (hm : 0 < m) (repair : Bool) :
    (pencilCount m repair : ℝ) ≤ 16 * Real.sqrt (m : ℝ) := by
  have hdegree : windowHigh m - windowLow m ≤ 2 * radius m + 1 := by
    unfold windowHigh windowLow
    omega
  have hcount : pencilCount m repair ≤ 4 * radius m + 4 := by
    cases repair <;> simp [pencilCount] <;> omega
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hrad : ((Nat.sqrt (2 * m - 1) : ℕ) : ℝ) ≤ Real.sqrt (2 * (m : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    have hnat := (Nat.sqrt_le' (2 * m - 1)).trans (Nat.sub_le _ _)
    exact_mod_cast hnat
  have hs : (1 : ℝ) ≤ Real.sqrt (m : ℝ) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt hm₁
  have hr : (radius m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) + 1 := by
    have h₂ : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hrad
    have h := mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg (m : ℝ))
    unfold radius
    push_cast
    linarith
  have hc : (pencilCount m repair : ℝ) ≤ 4 * (radius m : ℝ) + 4 := by
    exact_mod_cast hcount
  linarith

noncomputable def exceptionalShifts (m : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1),
    if j < windowLow m ∨ windowHigh m < j then (m.choose j : ℝ) else 0

/-- Two recursive transforms per exceptional shift fit one quarter of
the full shift-bank volume. The exact second moment suffices for this budget. -/
theorem repair_volume (m : ℕ) (hm : 0 < m) :
    2 * exceptionalShifts m ≤ (2 : ℝ) ^ m / 4 := by
  have hradNat : 2 * m ≤ radius m ^ 2 := by
    have h := Nat.lt_succ_sqrt' (2 * m - 1)
    have h' : 2 * m - 1 < radius m ^ 2 := h
    omega
  have hrad : 2 * (m : ℝ) ≤ (radius m : ℝ) ^ 2 := by exact_mod_cast hradNat
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmoment : (8 * (m : ℝ)) * exceptionalShifts m ≤ signMoment m := by
    unfold exceptionalShifts signMoment
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    by_cases he : j < windowLow m ∨ windowHigh m < j
    · rw [if_pos he, mul_comm (8 * (m : ℝ))]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hbig : 2 * j + 2 * radius m ≤ m ∨ m + 2 * radius m ≤ 2 * j := by
        have hcnt : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
        rcases he with h | h
        · unfold windowLow at h
          omega
        · unfold windowHigh at h
          omega
      rcases hbig with h | h
      · have hr : 2 * (j : ℝ) + 2 * (radius m : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
        have hb : 0 ≤ (radius m : ℝ) := Nat.cast_nonneg _
        nlinarith [sq_nonneg ((m : ℝ) - 2 * (j : ℝ) - 2 * (radius m : ℝ)),
          mul_nonneg hb (show 0 ≤ (m : ℝ) - 2 * (j : ℝ) - 2 * (radius m : ℝ) by linarith)]
      · have hr : (m : ℝ) + 2 * (radius m : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast h
        have hb : 0 ≤ (radius m : ℝ) := Nat.cast_nonneg _
        nlinarith [sq_nonneg (2 * (j : ℝ) - (m : ℝ) - 2 * (radius m : ℝ)),
          mul_nonneg hb (show 0 ≤ 2 * (j : ℝ) - (m : ℝ) - 2 * (radius m : ℝ) by linarith)]
    · simp only [if_neg he, mul_zero]
      positivity
  rw [signMoment_eq] at hmoment
  have hnormalized : (m : ℝ) * (8 * exceptionalShifts m) ≤ (m : ℝ) * 2 ^ m := by
    rw [← mul_assoc, mul_comm (m : ℝ) 8]
    exact hmoment
  have h := (mul_le_mul_iff_right₀ hmR).mp hnormalized
  linarith

/-- A complete repair batch charged at the child square-root rate.
The factor two pays for both the forward checks and the inverse lift. -/
theorem repair_normalized_weight {m child parent : ℕ} (hm : 0 < m) (hwidth : child ≤ parent)
    (banks : ℝ) (hb : 0 ≤ banks)
    (hfill : banks * (2 : ℝ) ^ m * (2 : ℝ) ^ child ≤ (2 : ℝ) ^ parent) :
    (2 * exceptionalShifts m * banks * (2 : ℝ) ^ child * Real.sqrt ((child : ℝ) + 1)) /
      ((2 : ℝ) ^ parent * Real.sqrt ((parent : ℝ) + 1)) ≤ 1 / 4 := by
  have hparent : 0 < (parent : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hden : 0 < (2 : ℝ) ^ parent * Real.sqrt ((parent : ℝ) + 1) :=
    mul_pos (by positivity) (Real.sqrt_pos_of_pos hparent)
  apply (div_le_iff₀ hden).2
  have hsqrt : Real.sqrt ((child : ℝ) + 1) ≤ Real.sqrt ((parent : ℝ) + 1) := by
    apply Real.sqrt_le_sqrt
    have hc : (child : ℝ) ≤ (parent : ℝ) := by exact_mod_cast hwidth
    linarith
  have hscaled₁ := mul_le_mul_of_nonneg_right
    (repair_volume m hm) (show 0 ≤ banks * (2 : ℝ) ^ child by positivity)
  have hscaled₂ := mul_le_mul_of_nonneg_left hfill (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hmass : 2 * exceptionalShifts m * banks * (2 : ℝ) ^ child ≤
      (1 / 4) * (2 : ℝ) ^ parent := by
    calc
      _ = (2 * exceptionalShifts m) * (banks * (2 : ℝ) ^ child) := by ring
      _ ≤ ((2 : ℝ) ^ m / 4) * (banks * (2 : ℝ) ^ child) := hscaled₁
      _ = (1 / 4) * (banks * (2 : ℝ) ^ m * (2 : ℝ) ^ child) := by ring
      _ ≤ _ := hscaled₂
  calc
    _ ≤ ((1 / 4) * (2 : ℝ) ^ parent) * Real.sqrt ((child : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hmass (Real.sqrt_nonneg _)
    _ ≤ ((1 / 4) * (2 : ℝ) ^ parent) * Real.sqrt ((parent : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = _ := by ring

/-- A sufficient order for the dyadic products within the Walsh solver. -/
def rootOrder (k : ℕ) : ℕ := if k < 32 then 1 else 2 ^ (queryCount k + 2)

theorem queryCount_le (k : ℕ) : queryCount k ≤ k + 3 := by
  by_cases hz : k = 0
  · simp [hz, queryCount]
  have he : Nat.log 2 k / 128 ≤ Nat.log 2 k := Nat.div_le_self _ _
  have hp := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) he).trans
    (Nat.pow_log_le_self 2 hz)
  unfold queryCount
  omega

theorem orderPower_le (k : ℕ) :
    2 ^ (queryCount k + 2) ≤ 32 * 2 ^ k := by
  calc
    _ ≤ 2 ^ (k + 5) :=
      Nat.pow_le_pow_right (by decide) (by have := queryCount_le k; omega)
    _ = _ := by rw [pow_add]; norm_num; ac_rfl

theorem rootOrder_le (k : ℕ) : rootOrder k ≤ 32 * 2 ^ k := by
  unfold rootOrder
  split
  · have h : 0 < (2 : ℕ) ^ k := by positivity
    omega
  · exact orderPower_le k

theorem rootOrder_dvd {j k : ℕ} (h : j ≤ k) : rootOrder j ∣ rootOrder k := by
  have hm : queryCount j ≤ queryCount k := by
    unfold queryCount
    apply max_le_max le_rfl
    exact Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.log_mono_right h))) _
  unfold rootOrder
  by_cases hj : j < 32
  · simp [hj]
  · have hk : ¬ k < 32 := fun hlt => hj (h.trans_lt hlt)
    simp only [if_neg hj, if_neg hk]
    exact pow_dvd_pow (2 : ℕ) (Nat.add_le_add_right hm 2)

def labelWidth (m : ℕ) : ℕ :=
  let bits := Nat.log 2 m + 1
  max 2 (Nat.sqrt (bits / (Nat.log 2 bits + 1)))

def labelGap (m : ℕ) : ℕ := labelWidth m - labelWidth m / 2

def alphabetBits (m : ℕ) : ℕ := (Nat.log 2 (m - 1) + 1 + labelGap m - 1) / labelGap m

def alphabetSize (m : ℕ) : ℕ := 2 ^ alphabetBits m

theorem labelWidth_le (m : ℕ) : labelWidth m ≤ m + 2 := by
  let bits := Nat.log 2 m + 1
  have hb : bits ≤ m + 1 := Nat.add_le_add_right (Nat.log_le_self 2 m) 1
  have ht : Nat.sqrt (bits / (Nat.log 2 bits + 1)) ≤ bits :=
    (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
  change max 2 (Nat.sqrt (bits / (Nat.log 2 bits + 1))) ≤ m + 2
  exact max_le (by omega) (by omega)

theorem alphabetBits_le (m : ℕ) : alphabetBits m ≤ 2 * m + 4 := by
  have hg : labelGap m ≤ m + 2 := (Nat.sub_le _ _).trans (labelWidth_le m)
  have hl : Nat.log 2 (m - 1) ≤ m := (Nat.log_le_self 2 _).trans (Nat.sub_le _ _)
  unfold alphabetBits
  apply (Nat.div_le_self _ _).trans
  omega

/-- The dyadic alphabet supplies enough label choices after the fixed
prefix of a charged rectangle is removed. -/
theorem alphabet_covers (m : ℕ) (hm : 0 < m) :
    m ≤ alphabetSize m ^ labelGap m := by
  let bits := Nat.log 2 (m - 1) + 1
  have hg : 0 < labelGap m := by
    have hw : 2 ≤ labelWidth m := le_max_left _ _
    unfold labelGap
    omega
  have hround : bits ≤ alphabetBits m * labelGap m := by
    have hj := Nat.div_add_mod (bits + labelGap m - 1) (labelGap m)
    have hs := Nat.mod_lt (bits + labelGap m - 1) hg
    change labelGap m * alphabetBits m +
      (bits + labelGap m - 1) % labelGap m = bits + labelGap m - 1 at hj
    rw [mul_comm (labelGap m)] at hj
    omega
  have hp : m ≤ 2 ^ bits := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m - 1)
    change m - 1 < 2 ^ bits at h
    omega
  rw [alphabetSize, ← pow_mul]
  exact hp.trans (Nat.pow_le_pow_right (by decide) hround)

theorem labelCount_of_width (m L : ℕ) (hm : 2 ≤ m)
    (hmin : 2 ≤ L) (hL : L ≤ Nat.log 2 m + 1) :
    let g := L - L / 2
    (2 ^ ((Nat.log 2 (m - 1) + 1 + g - 1) / g)) ^ L ≤ 8 * m ^ 3 := by
  let h := Nat.log 2 m + 1
  let a := Nat.log 2 (m - 1) + 1
  intro g
  let b := (a + g - 1) / g
  have hfloor : b * g ≤ a + g - 1 := Nat.div_mul_le_self _ _
  have hg1 : L ≤ 2 * g := by dsimp [g]; omega
  have hg2 : 2 * g ≤ L + 1 := by dsimp [g]; omega
  have hgp : 0 < g := by
    omega
  have hfold : b * L ≤ 2 * (b * g) := by
    have := Nat.mul_le_mul_left b hg1
    simpa [mul_left_comm, mul_comm, mul_assoc] using this
  have hexp : b * L ≤ a + a + h := by omega
  have hph : 2 ^ h ≤ 2 * m := by
    dsimp [h]
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have hpa : 2 ^ a ≤ 2 * m := by
    apply (Nat.pow_le_pow_right (by decide) _).trans hph
    exact Nat.add_le_add_right (Nat.log_mono_right (Nat.sub_le _ _)) 1
  rw [← pow_mul]
  calc
    _ ≤ 2 ^ (a + a + h) := Nat.pow_le_pow_right (by decide) hexp
    _ ≤ (2 * m) * (2 * m) * (2 * m) := by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul hpa hpa) hph
    _ = _ := by ring

/-- The growing parameter rule has only polynomially many labels, with
one uniform bound valid across the rounded alphabet sizes. -/
theorem labelCount_le (m : ℕ) (hm : 2 ≤ m) :
    alphabetSize m ^ labelWidth m ≤ 8 * m ^ 3 := by
  have hlog : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) (by simpa using hm)
  have hh : 2 ≤ Nat.log 2 m + 1 := by omega
  exact labelCount_of_width m (labelWidth m) hm (le_max_left _ _)
    (max_le hh ((Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)))

/-! ## The exponent paid by the rounded label parameters -/

def widthBits (m : ℕ) : ℕ := Nat.log 2 m + 1

def widthLogBits (m : ℕ) : ℕ := Nat.log 2 (widthBits m) + 1

def axisBudget (m : ℕ) : ℕ :=
  32 * (2 + labelWidth m * (alphabetSize m - 2)) *
    (2 * (1 + alphabetBits m) ^ labelWidth m + 2 ^ labelWidth m)

theorem le_from_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) :
    x ≤ y := by
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg hy] using Real.le_sqrt_of_sq_le h

/-- The axis budget derived from the rectangle census and Newton count
is subpower in the query count, with a uniform explicit constant. -/
theorem axisBudget_le (m : ℕ) (hm : 2 ≤ m) :
    (axisBudget m : ℝ) ≤
      Real.exp (32 * Real.sqrt ((widthBits m : ℝ) * (widthLogBits m : ℝ))) := by
  let x := widthBits m
  let y := widthLogBits m
  let L := labelWidth m
  let g := labelGap m
  let b := alphabetBits m
  let z := Real.sqrt ((x : ℝ) * (y : ℝ))
  have hx : 2 ≤ x := by
    have h : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) (by simpa using hm)
    change 2 ≤ Nat.log 2 m + 1
    omega
  have hy : 0 < y := Nat.succ_pos _
  have hyx : y ≤ x := by
    have h := Nat.log_lt_self 2 (show x ≠ 0 by omega)
    change Nat.log 2 x + 1 ≤ x
    omega
  have hL₂ : 2 ≤ L := le_max_left _ _
  have hLx : L ≤ x := max_le hx ((Nat.sqrt_le_self _).trans (Nat.div_le_self _ _))
  have hgL : g ≤ L := Nat.sub_le _ _
  have hLg : L ≤ 2 * g := by dsimp [g, labelGap]; omega
  have ha : Nat.log 2 (m - 1) + 1 ≤ x :=
    Nat.add_le_add_right (Nat.log_mono_right (Nat.sub_le _ _)) _
  have hbg : b * g ≤ x + g - 1 := by
    apply (Nat.div_mul_le_self (Nat.log 2 (m - 1) + 1 + g - 1) g).trans
    omega
  have hbx : 1 + b ≤ 2 * x := by
    have hb := Nat.div_le_self (Nat.log 2 (m - 1) + 1 + g - 1) g
    change b ≤ _ at hb
    omega
  have hxp : x ≤ 2 ^ y :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le
  have hp := Nat.mul_le_mul_right (2 ^ b) (show L + 2 ≤ 2 * x by omega)
  have hdim : 2 + L * (2 ^ b - 2) ≤ 2 ^ (b + y + 1) := by
    have hbase : 1 ≤ (2 : ℕ) ^ b := Nat.one_le_pow _ _ (by decide)
    calc
      _ ≤ 2 * 2 ^ b + L * 2 ^ b :=
        add_le_add (Nat.le_mul_of_pos_right 2 (by omega))
          (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ = (L + 2) * 2 ^ b := by ring
      _ ≤ (2 * x) * 2 ^ b := hp
      _ ≤ (2 * 2 ^ y) * 2 ^ b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hxp)
      _ = _ := by rw [pow_succ, pow_add]; ac_rfl
  have hterm : (1 + b) ^ L ≤ 2 ^ ((y + 1) * L) := by
    rw [pow_mul, pow_succ']
    exact Nat.pow_le_pow_left (hbx.trans (Nat.mul_le_mul_left _ hxp)) _
  have hterm' : 2 ^ L ≤ 2 ^ ((y + 1) * L) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega))
  let e := 8 + b + y + (y + 1) * L
  have hbudget : axisBudget m ≤ 2 ^ e := by
    change 32 * (2 + L * (2 ^ b - 2)) * (2 * (1 + b) ^ L + 2 ^ L) ≤ 2 ^ e
    have hsum : 2 * (1 + b) ^ L + 2 ^ L ≤ 4 * 2 ^ ((y + 1) * L) := by
      have ht := Nat.mul_le_mul_left 2 hterm
      omega
    calc
      _ ≤ 32 * 2 ^ (b + y + 1) * (4 * 2 ^ ((y + 1) * L)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hdim) hsum
      _ = _ := by dsimp [e]; simp only [pow_add]; ring
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hzsq : z ^ 2 = (x : ℝ) * (y : ℝ) := Real.sq_sqrt (by positivity)
  have hyr : (y : ℝ) ≤ z := by
    have hc : (y : ℝ) ≤ x := by exact_mod_cast hyx
    apply le_from_sq hz
    rw [hzsq, pow_two]
    exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg y)
  have hz1 : (1 : ℝ) ≤ z := le_trans (by exact_mod_cast hy) hyr
  have hLy : (L : ℝ) * (y : ℝ) ≤ 2 * z := by
    by_cases hsmall : Nat.sqrt (x / y) ≤ 2
    · have hL : L = 2 := max_eq_left hsmall
      rw [hL]
      push_cast
      linarith
    · have hL : L = Nat.sqrt (x / y) := max_eq_right (lt_of_not_ge hsmall).le
      have heq : L ^ 2 * y ≤ x := by
        rw [hL]
        exact (Nat.mul_le_mul_right y (Nat.sqrt_le' _)).trans (Nat.div_mul_le_self _ _)
      have hreal : (L : ℝ) ^ 2 * (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast heq
      have hp := mul_le_mul_of_nonneg_right hreal (Nat.cast_nonneg y)
      have hprod : (L : ℝ) * (y : ℝ) ≤ z := by
        apply le_from_sq hz
        rw [hzsq]
        nlinarith only [hp]
      linarith
  have hxL : x ≤ (L + 1) ^ 2 * y := by
    have hsqrt : Nat.sqrt (x / y) ≤ L := le_max_right _ _
    have htop : x / y + 1 ≤ (L + 1) ^ 2 :=
      (Nat.succ_le_of_lt (Nat.lt_succ_sqrt' _)).trans
        (Nat.pow_le_pow_left (Nat.add_le_add_right hsqrt 1) 2)
    have hprod := Nat.mul_le_mul_right y htop
    rw [Nat.add_mul, one_mul] at hprod
    have heq := Nat.div_add_mod x y
    rw [Nat.mul_comm y] at heq
    have hmod := Nat.mod_lt x hy
    omega
  have hxz : (x : ℝ) ≤ 2 * (L : ℝ) * z := by
    have hlr : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    have hpos : 0 ≤ (2 : ℝ) * L := by positivity
    have hxreal : (x : ℝ) ≤ ((L : ℝ) + 1) ^ 2 * (y : ℝ) := by exact_mod_cast hxL
    have hsq : ((L : ℝ) + 1) ^ 2 ≤ (2 * (L : ℝ)) ^ 2 := by
      have h := mul_le_mul (show (L : ℝ) + 1 ≤ 2 * (L : ℝ) by linarith)
        (show (L : ℝ) + 1 ≤ 2 * (L : ℝ) by linarith) (by positivity) hpos
      simpa only [pow_two] using h
    have hh := hxreal.trans (mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg y))
    have hhi := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg x)
    apply le_from_sq (mul_nonneg hpos hz)
    rw [mul_pow, hzsq]
    nlinarith only [hhi]
  have hbz : (b : ℝ) ≤ 2 + 4 * z := by
    have hmul := Nat.mul_le_mul_left b hLg
    have hnat : b * L ≤ 2 * x + 2 * L := by
      calc
        _ ≤ 2 * (b * g) := by simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
        _ ≤ _ := by omega
    have hreal : (b : ℝ) * (L : ℝ) ≤ 2 * (x : ℝ) + 2 * (L : ℝ) := by exact_mod_cast hnat
    have hcap : (b : ℝ) * (L : ℝ) ≤ (2 + 4 * z) * (L : ℝ) := by
      nlinarith only [hreal, hxz]
    exact (mul_le_mul_iff_left₀ (show (0 : ℝ) < L by exact_mod_cast (show 0 < L by omega))).mp hcap
  have hdigit : ((y : ℝ) + 1) * (L : ℝ) ≤ 4 * z := by
    have hy₁ : (1 : ℝ) ≤ y := by exact_mod_cast hy
    have h := mul_le_mul_of_nonneg_right (show (y : ℝ) + 1 ≤ 2 * (y : ℝ) by linarith)
      (Nat.cast_nonneg L)
    nlinarith only [h, hLy]
  have hexp : (e : ℝ) ≤ 32 * z := by
    dsimp only [e]
    push_cast
    linarith only [hbz, hdigit, hyr, hz1]
  have hcast : (axisBudget m : ℝ) ≤ (2 : ℝ) ^ e := by exact_mod_cast hbudget
  have hl₂ : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hcost : (e : ℝ) * Real.log 2 ≤ 32 * z := by
    exact (mul_le_of_le_one_right (Nat.cast_nonneg e) hl₂).trans hexp
  calc
    _ ≤ (2 : ℝ) ^ e := hcast
    _ = Real.exp ((e : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    _ ≤ _ := Real.exp_le_exp.mpr hcost

theorem widthBits_log (n : ℕ) (hn : 0 < n) :
    (widthBits n : ℝ) * Real.log 2 ≤ Real.log n + Real.log 2 := by
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hle := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hle
  simp only [widthBits, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  gcongr

/-- The charged axis budget fits the envelope required by `close` at
the default query count, including all integer rounding. -/
theorem query_axisBudget_le (k : ℕ) (hk : 1 ≤ logWidth k) :
    (axisBudget (queryCount k) : ℝ) ≤ envelope 512 k := by
  let m := queryCount k
  let x := logWidth k
  let l := widthBits m
  let u := widthLogBits m
  let v := Real.log (1 + x)
  have hm : 3 ≤ m := le_max_left _ _
  have hk' : 1 ≤ k := by
    by_contra! hn
    have hzero : k = 0 := by omega
    norm_num [hzero, logWidth] at hk
  have hmcap : m ≤ 2 * (k + 1) := by
    have := queryCount_le k
    omega
  have hlpos : 0 < l := Nat.succ_pos _
  have hlog_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog_hi : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hlog_m : Real.log (m : ℝ) ≤ Real.log 2 + x := by
    change Real.log (m : ℝ) ≤ Real.log 2 + Real.log ((k : ℝ) + 1)
    have hkpos : 0 < (k : ℝ) + 1 := by positivity
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hkpos.ne']
    apply Real.log_le_log (by exact_mod_cast (show 0 < m by omega))
    exact_mod_cast hmcap
  have hlcap : (l : ℝ) ≤ 6 * x := by
    have h := widthBits_log m (by omega)
    have hhalf := mul_le_mul_of_nonneg_left hlog_lo (Nat.cast_nonneg l)
    change (l : ℝ) * Real.log 2 ≤ Real.log m + Real.log 2 at h
    change 1 ≤ x at hk
    linarith only [hk, h, hhalf, hlog_m, hlog_hi]
  have hv : (1 / 2 : ℝ) ≤ v := by
    apply hlog_lo.trans
    exact Real.log_le_log (by norm_num) (by change 1 ≤ x at hk; linarith)
  have hlog_l : Real.log (l : ℝ) ≤ v + 3 := by
    have hsix : Real.log 6 ≤ 3 := by
      calc
        _ ≤ Real.log ((2 : ℝ) ^ 3) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 3 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 3 := by linarith only [hlog_hi]
    have hc := Real.log_le_log (by exact_mod_cast hlpos) hlcap
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hk
    have hxv := Real.log_le_log hxpos (show x ≤ 1 + x by linarith)
    rw [Real.log_mul (by norm_num) hxpos.ne'] at hc
    change Real.log x ≤ v at hxv
    linarith only [hc, hsix, hxv]
  have hucap : (u : ℝ) ≤ 18 * v := by
    have h := widthBits_log l hlpos
    change (u : ℝ) * Real.log 2 ≤ Real.log l + Real.log 2 at h
    have hhalf := mul_le_mul_of_nonneg_left hlog_lo (Nat.cast_nonneg u)
    linarith only [h, hhalf, hlog_l, hlog_hi, hv]
  have hx : 0 ≤ x := (zero_le_one : (0 : ℝ) ≤ 1).trans hk
  have hprod : (l : ℝ) * (u : ℝ) ≤ 108 * (x * v) := by
    calc
      _ ≤ (6 * x) * (18 * v) :=
        mul_le_mul hlcap hucap (Nat.cast_nonneg u) (by positivity)
      _ = _ := by ring
  have hs : 0 ≤ Real.sqrt (x * v) := Real.sqrt_nonneg _
  have hsqrt : Real.sqrt ((l : ℝ) * (u : ℝ)) ≤ 11 * Real.sqrt (x * v) := by
    apply le_from_sq (mul_nonneg (by norm_num) hs)
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    have hp : 0 ≤ x * v := mul_nonneg hx (by linarith only [hv])
    nlinarith only [hprod, hp]
  apply (axisBudget_le m (by omega)).trans
  apply Real.exp_le_exp.mpr
  change 32 * Real.sqrt ((l : ℝ) * (u : ℝ)) ≤ 512 * Real.sqrt (x * v)
  linarith only [hs, hsqrt]

/-- A uniform per-entry setup bound of degree sixteen in the query count
can be charged at the parent square-root rate. -/
theorem query_setup_le (k : ℕ) :
    (queryCount k : ℝ) ^ 16 ≤ 3 ^ 16 * Real.sqrt ((k : ℝ) + 1) := by
  let j := Nat.log 2 k / 128
  have hj : 1 ≤ (2 : ℕ)^j := Nat.one_le_pow _ _ (by decide)
  have hquery : queryCount k ≤ 3 * 2 ^ j := by
    change max 3 (2 ^ j + 1) ≤ 3 * 2 ^ j
    exact max_le (by omega) (by omega)
  have hwidth : (2 : ℕ) ^ (j * 32) ≤ k + 1 := by
    by_cases hk : k = 0
    · subst k
      decide
    · have hlog : j * 32 ≤ Nat.log 2 k := by dsimp [j]; omega
      exact (Nat.pow_le_pow_right (by decide) hlog).trans
        ((Nat.pow_log_le_self 2 hk).trans (Nat.le_succ _))
  have hp : queryCount k ^ 32 ≤ 3 ^ 32 * (k + 1) := by
    calc
      _ ≤ (3 * 2 ^ j) ^ 32 := Nat.pow_le_pow_left hquery _
      _ = 3 ^ 32 * 2 ^ (j * 32) := by rw [mul_pow, ← pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ hwidth
  have hc : (queryCount k : ℝ) ^ 32 ≤ 3 ^ 32 * ((k : ℝ) + 1) := by exact_mod_cast hp
  apply le_from_sq (by positivity)
  rw [mul_pow, ← pow_mul, ← pow_mul, Real.sq_sqrt (by positivity)]
  exact hc

/-! ## Weighted-cover parameters -/

def coverWidth (m : ℕ) : ℕ := max 2 (Nat.sqrt (widthBits m))
def coverGap (m : ℕ) : ℕ := coverWidth m - coverWidth m / 2
def coverBits (m : ℕ) : ℕ := (widthBits (m - 1) + coverGap m - 1) / coverGap m
def coverIncidence (b L : ℕ) : ℕ := 4 ^ L * (2 * b * L + 1)

theorem coverWidth_le (m : ℕ) : coverWidth m ≤ m + 2 := by
  have hb : widthBits m ≤ m + 1 := Nat.add_le_add_right (Nat.log_le_self 2 m) 1
  exact max_le (by omega) ((Nat.sqrt_le_self _).trans (by omega))

theorem coverBits_le (m : ℕ) : coverBits m ≤ 2 * m + 4 := by
  have hg : coverGap m ≤ m + 2 := (Nat.sub_le _ _).trans (coverWidth_le m)
  have hl : Nat.log 2 (m - 1) ≤ m := (Nat.log_le_self 2 _).trans (Nat.sub_le _ _)
  unfold coverBits widthBits
  apply (Nat.div_le_self _ _).trans
  omega

theorem coverLabelCount_le (m : ℕ) (hm : 2 ≤ m) :
    (2 ^ coverBits m) ^ coverWidth m ≤ 8 * m ^ 3 := by
  have hlog : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) (by simpa using hm)
  have hh : 2 ≤ Nat.log 2 m + 1 := by omega
  exact labelCount_of_width m (coverWidth m) hm (le_max_left _ _)
    (max_le hh (Nat.sqrt_le_self _))

theorem coverAlphabet_covers (m : ℕ) (hm : 0 < m) :
    m ≤ (2 ^ coverBits m) ^ coverGap m := by
  let g := coverGap m
  let a := widthBits (m - 1)
  have hL : 2 ≤ coverWidth m := le_max_left _ _
  have hg : 0 < g := by dsimp [g, coverGap]; omega
  have hdiv := Nat.div_add_mod (a + g - 1) g
  have hrem := Nat.mod_lt (a + g - 1) hg
  change g * coverBits m + _ = _ at hdiv
  rw [Nat.mul_comm g] at hdiv
  have hceil : a ≤ coverBits m * g := by omega
  have ha : m ≤ 2 ^ a := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m - 1)
    change m - 1 < 2 ^ a at h
    omega
  rw [← pow_mul]
  exact ha.trans (Nat.pow_le_pow_right (by decide) hceil)

def coverAxisBudget (m : ℕ) : ℕ :=
  let L := coverWidth m
  let b := coverBits m
  -- This bound covers both the explicit frames and the pinned PR 223 system.
  let d := 2 + L * 2 ^ b
  32 * d * (2 ^ L + 2 * coverIncidence b L)

theorem coverAxisBudget_le (m : ℕ) :
    (coverAxisBudget m : ℝ) ≤ Real.exp (64 * Real.sqrt (widthBits m : ℝ)) := by
  let x := widthBits m
  let L := coverWidth m
  let g := coverGap m
  let b := coverBits m
  let J := coverIncidence b L
  let d := 2 + L * 2 ^ b
  let z := Real.sqrt (x : ℝ)
  have hx : 1 ≤ x := Nat.succ_pos _
  have hL : 2 ≤ L := le_max_left _ _
  have hLg : L ≤ 2 * g := by dsimp [g, coverGap]; omega
  have hgL : g ≤ L := Nat.sub_le _ _
  have hg : 0 < g := by omega
  have hsqrt : Nat.sqrt x ≤ L := le_max_right _ _
  have hxL : x ≤ (L + 1) ^ 2 :=
    (Nat.lt_succ_sqrt' x).le.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hsqrt 1) 2)
  have ha : widthBits (m - 1) ≤ x :=
    Nat.add_le_add_right (Nat.log_mono_right (Nat.sub_le _ _)) _
  have hb : b ≤ 2 * L + 8 := by
    have hupper : widthBits (m - 1) + g - 1 < (L + 4) * L := by
      have ht := Nat.sub_le (widthBits (m - 1) + g) 1
      nlinarith only [ht, hxL, ha, hL, hgL]
    have hden : (L + 4) * L ≤ (2 * L + 8) * g := by
      calc
        _ ≤ (L + 4) * (2 * g) := Nat.mul_le_mul_left _ hLg
        _ = _ := by ring
    exact ((Nat.div_lt_iff_lt_mul hg).2 (hupper.trans_le hden)).le
  have hLpow := (Nat.lt_two_pow_self (n := L)).le
  have hbpow := (Nat.lt_two_pow_self (n := b)).le
  have hd : d ≤ 2 ^ (b + L + 2) := by
    have hbase : 1 ≤ (2 : ℕ) ^ b := Nat.one_le_pow _ _ (by decide)
    have hLbase : 1 ≤ (2 : ℕ) ^ L := Nat.one_le_pow _ _ (by decide)
    calc
      _ ≤ 2 * 2 ^ b + L * 2 ^ b := add_le_add (by omega) le_rfl
      _ = (L + 2) * 2 ^ b := by ring
      _ ≤ (4 * 2 ^ L) * 2 ^ b := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by simp only [pow_add]; ring
  have hJ : J ≤ 2 ^ (b + 3 * L + 2) := by
    have hprod := Nat.mul_le_mul hbpow hLpow
    have hbase : 1 ≤ (2 : ℕ) ^ b * 2 ^ L := by
      have h : 0 < (2 : ℕ) ^ b * 2 ^ L := by positivity
      omega
    calc
      _ ≤ 4 ^ L * (4 * (2 ^ b * 2 ^ L)) := Nat.mul_le_mul_left _ (by rw [Nat.mul_assoc]; omega)
      _ = _ := by rw [show 3 * L = L + 2 * L by omega, pow_add, pow_add, pow_add, pow_mul]; norm_num; ring
  have hbase : (2 : ℕ) ^ L ≤ 2 ^ (b + 3 * L + 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  let e := 2 * b + 4 * L + 11
  have he : coverAxisBudget m ≤ 2 ^ e := by
    change 32 * d * (2 ^ L + 2 * J) ≤ 2 ^ e
    calc
      _ ≤ 32 * 2 ^ (b + L + 2) * (4 * 2 ^ (b + 3 * L + 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) (by omega)
      _ = _ := by
        rw [show e = 5 + (b + L + 2) + (2 + (b + 3 * L + 2)) by dsimp [e]; omega]
        simp only [pow_add]
        ring
  have hz : 1 ≤ z := by
    have h : (1 : ℝ) ≤ x := by exact_mod_cast hx
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h
  have hLz : (L : ℝ) ≤ 2 * z := by
    change ((max 2 (Nat.sqrt x) : ℕ) : ℝ) ≤ 2 * z
    rw [Nat.cast_max, Nat.cast_ofNat]
    apply max_le (by linarith only [hz])
    have h : (Nat.sqrt x : ℝ) ≤ z := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast (Nat.sqrt_le' x)
    linarith only [h, hz]
  have hbz : (b : ℝ) ≤ 2 * (L : ℝ) + 8 := by exact_mod_cast hb
  have hez : (e : ℝ) ≤ 64 * z := by dsimp only [e]; push_cast; linarith only [hLz, hbz, hz]
  have hcast : (coverAxisBudget m : ℝ) ≤ (2 : ℝ) ^ e := by exact_mod_cast he
  have hlog : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  calc
    _ ≤ (2 : ℝ) ^ e := hcast
    _ = Real.exp ((e : ℝ) * Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    _ ≤ _ := Real.exp_le_exp.mpr ((mul_le_of_le_one_right (Nat.cast_nonneg e) hlog).trans hez)

theorem query_coverAxisBudget_le (k : ℕ) (hk : 1 ≤ logWidth k) :
    (coverAxisBudget (queryCount k) : ℝ) ≤ squareRootEnvelope 192 k := by
  let m := queryCount k
  let x := logWidth k
  have hm : 3 ≤ m := le_max_left _ _
  have hk' : 1 ≤ k := by
    by_contra! hn
    have hzero : k = 0 := by omega
    norm_num [hzero, logWidth] at hk
  have hmcap : m ≤ 2 * (k + 1) := by have := queryCount_le k; omega
  have hlog_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog_hi : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hlog_m : Real.log (m : ℝ) ≤ Real.log 2 + x := by
    change Real.log (m : ℝ) ≤ Real.log 2 + Real.log ((k : ℝ) + 1)
    have hpos : 0 < (k : ℝ) + 1 := by positivity
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hpos.ne']
    apply Real.log_le_log (by exact_mod_cast (show 0 < m by omega))
    exact_mod_cast hmcap
  have hbits := widthBits_log m (by omega)
  have hhalf := mul_le_mul_of_nonneg_left hlog_lo (Nat.cast_nonneg (widthBits m))
  have hcap : (widthBits m : ℝ) ≤ 9 * x := by
    change 1 ≤ x at hk
    linarith only [hk, hbits, hhalf, hlog_m, hlog_hi]
  have hs := Real.sqrt_le_sqrt hcap
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), show Real.sqrt 9 = 3 by norm_num] at hs
  apply (coverAxisBudget_le m).trans
  apply Real.exp_le_exp.mpr
  change 64 * Real.sqrt (widthBits m : ℝ) ≤ 192 * Real.sqrt x
  linarith only [hs]

/-! ## Repair-free linear-cover parameters -/

def linearQueryCount (k : ℕ) : ℕ := max 3 (2 ^ (Nat.log 2 k / 3) + 1)
def linearLabelWidth (m : ℕ) : ℕ := max 2 (Nat.sqrt (Nat.log 3 m))
def linearLabelGap (m : ℕ) : ℕ := linearLabelWidth m - linearLabelWidth m / 2
def linearAlphabetBits (m : ℕ) : ℕ :=
  (widthBits (m - 1) + linearLabelGap m - 1) / linearLabelGap m

theorem linearQueryCount_le (k : ℕ) : linearQueryCount k ≤ k + 3 := by
  by_cases hk : k = 0
  · subst k
    decide
  unfold linearQueryCount
  have h : (2 : ℕ) ^ (Nat.log 2 k / 3) ≤ k :=
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)).trans (Nat.pow_log_le_self 2 hk)
  exact max_le (by omega) (by omega)

theorem linearLabelWidth_le (m : ℕ) : linearLabelWidth m ≤ m + 2 := by
  have h := (Nat.sqrt_le_self (Nat.log 3 m)).trans (Nat.log_le_self 3 m)
  exact max_le (by omega) (by omega)

theorem linearAlphabetBits_le (m : ℕ) : linearAlphabetBits m ≤ 2 * m + 4 := by
  have hg : linearLabelGap m ≤ m + 2 := (Nat.sub_le _ _).trans (linearLabelWidth_le m)
  have hl : Nat.log 2 (m - 1) ≤ m := (Nat.log_le_self 2 _).trans (Nat.sub_le _ _)
  unfold linearAlphabetBits widthBits
  apply (Nat.div_le_self _ _).trans
  omega

theorem linearAlphabet_covers (m : ℕ) (hm : 0 < m) :
    m ≤ (2 ^ linearAlphabetBits m) ^ linearLabelGap m := by
  let g := linearLabelGap m
  let a := widthBits (m - 1)
  have hL : 2 ≤ linearLabelWidth m := le_max_left _ _
  have hg : 0 < g := by dsimp [g, linearLabelGap]; omega
  have hdiv := Nat.div_add_mod (a + g - 1) g
  have hrem := Nat.mod_lt (a + g - 1) hg
  change g * linearAlphabetBits m + _ = _ at hdiv
  rw [Nat.mul_comm g] at hdiv
  have hceil : a ≤ linearAlphabetBits m * g := by omega
  have ha : m ≤ 2 ^ a := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m - 1)
    change m - 1 < 2 ^ a at h
    omega
  rw [← pow_mul]
  exact ha.trans (Nat.pow_le_pow_right (by decide) hceil)

theorem linearLabelCount_le (m : ℕ) (hm : 2 ≤ m) :
    (2 ^ linearAlphabetBits m) ^ linearLabelWidth m ≤ 8 * m ^ 3 := by
  have hlog : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) (by simpa using hm)
  have hh : 2 ≤ Nat.log 2 m + 1 := by omega
  have hthree : Nat.log 3 m ≤ Nat.log 2 m := Nat.log_anti_left (by decide) (by decide)
  exact labelCount_of_width m (linearLabelWidth m) hm (le_max_left _ _)
    (max_le hh ((Nat.sqrt_le_self _).trans (hthree.trans (Nat.le_succ _))))

/-- Bound the two leading logarithmic charges of the rounded linear
label policy. Polynomial factors in the bit width are charged
separately by the caller. -/
theorem linearLabel_balance (m : ℕ) (hm : 2 ≤ m) :
    (linearLabelWidth m : ℝ) * Real.log 3 +
        (linearAlphabetBits m : ℝ) * Real.log 2 / 2 ≤
      2 * Real.sqrt (Real.log 3 * Real.log m) + 6 := by
  let x := Real.log (m : ℝ)
  let c := Real.log 3
  let z := Real.sqrt (x / c)
  let L := linearLabelWidth m
  let g := linearLabelGap m
  let b := linearAlphabetBits m
  let j := Nat.log 3 m
  have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hx : 0 ≤ x := Real.log_nonneg hmreal
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hzsq : z ^ 2 = x / c := Real.sq_sqrt (div_nonneg hx hc.le)
  have heq : c * z ^ 2 = x := by rw [hzsq, mul_div_cancel₀ _ hc.ne']
  have hr : c * z = Real.sqrt (c * x) := by
    rw [← heq, ← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq hc.le, Real.sqrt_sq hz]
  have hjlo : (j : ℝ) * c ≤ x := by
    have h : (3 : ℝ)^j ≤ m := by exact_mod_cast Nat.pow_log_le_self 3 (show m ≠ 0 by omega)
    simpa only [Real.log_pow] using (Real.log_le_log (by positivity) h)
  have hjhi : x ≤ ((j : ℝ) + 1) * c := by
    have h : (m : ℝ) ≤ (3 : ℝ) ^ (j + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 3) m).le
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using
      (Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) h)
  have hLmin : 2 ≤ L := le_max_left _ _
  have hLminr : (2 : ℝ) ≤ L := by exact_mod_cast hLmin
  have hLlo : z ≤ (L : ℝ) + 1 := by
    have htop : j + 1 ≤ (L + 1)^2 :=
      (Nat.lt_succ_sqrt' j).trans_le
        (Nat.pow_le_pow_left (Nat.add_le_add_right (le_max_right _ _) 1) 2)
    have hcast : (j : ℝ) + 1 ≤ ((L : ℝ) + 1)^2 := by exact_mod_cast htop
    have hk := hjhi.trans (mul_le_mul_of_nonneg_right hcast hc.le)
    apply le_from_sq (by positivity)
    rw [hzsq]
    exact (div_le_iff₀ hc).2 hk
  have hLhi : (L : ℝ) ≤ z + 2 := by
    have hfloor : (Nat.sqrt j : ℝ)^2 ≤ (j : ℝ) := by exact_mod_cast Nat.sqrt_le' j
    have hdiv : (j : ℝ) ≤ x/c := (le_div_iff₀ hc).2 hjlo
    have hroot : (Nat.sqrt j : ℝ) ≤ z := Real.le_sqrt_of_sq_le (hfloor.trans hdiv)
    change ((max 2 (Nat.sqrt j) : ℕ) : ℝ) ≤ z + 2
    rw [Nat.cast_max, Nat.cast_ofNat]
    exact max_le (by linarith) (by linarith)
  have ha : (widthBits (m - 1) : ℝ) * Real.log 2 ≤ x + Real.log 2 := by
    have h := widthBits_log (m - 1) (by omega)
    have hm' : (0 : ℝ) < (m - 1 : ℕ) := by exact_mod_cast (show 0 < m - 1 by omega)
    have hmle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have hl := Real.log_le_log hm' hmle
    linarith only [h, hl]
  have hfloor : b * g ≤ widthBits (m - 1) + g - 1 := Nat.div_mul_le_self _ _
  have hg : L ≤ 2 * g ∧ 2 * g ≤ L + 1 := by dsimp [g, linearLabelGap]; omega
  have hbL : b * L ≤ 2 * widthBits (m - 1) + L + 1 := by
    have hs := Nat.mul_le_mul_left b hg.1
    rw [show b * (2 * g) = 2 * (b * g) by ring] at hs
    omega
  have hbLr : (b : ℝ) * (L : ℝ) ≤ 2 * (widthBits (m - 1) : ℝ) + L + 1 := by
    exact_mod_cast hbL
  have h₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hbit : (b : ℝ) * Real.log 2 * L ≤ 2*x + 3 * (L : ℝ) * Real.log 2 := by
    have hmul := mul_le_mul_of_nonneg_right hbLr h₂
    have hLmul := mul_le_mul_of_nonneg_right (show (L : ℝ) + 3 ≤ 3 * (L : ℝ) by linarith) h₂
    nlinarith only [hmul, hLmul, ha]
  have hxbound : 2*x ≤ (2*c*z+3*c) * (L : ℝ) := by
    have hzL := mul_le_mul_of_nonneg_left hLlo hz
    have hzz : 2 * z ^ 2 ≤ (2 * z + 3) * (L : ℝ) := by nlinarith only [hzL, hLlo, hLminr]
    have hmul := mul_le_mul_of_nonneg_right hzz hc.le
    nlinarith only [hmul, heq]
  have hb : (b : ℝ) * Real.log 2 ≤ 2*c*z+3*c+3*Real.log 2 := by
    apply (mul_le_mul_iff_left₀ (show (0 : ℝ) < L by linarith)).1
    nlinarith only [hbit, hxbound]
  have hLbound := mul_le_mul_of_nonneg_right hLhi hc.le
  have hclimit : c ≤ 11/10 := Real.log_three_lt_d9.le.trans (by norm_num)
  have h₂limit : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  change (L : ℝ) * c + (b : ℝ) * Real.log 2 / 2 ≤ 2 * Real.sqrt (c * x) + 6
  rw [← hr]
  nlinarith only [hLbound, hb, hclimit, h₂limit]

theorem linearQueryCount_log_le (k : ℕ) :
    Real.log (linearQueryCount k : ℝ) ≤ Real.log 3 + logWidth k / 3 := by
  let j := Nat.log 2 k / 3
  have hp : 1 ≤ (2 : ℕ)^j := Nat.one_le_pow _ _ (by decide)
  have hquery : linearQueryCount k ≤ 3 * 2 ^ j := by
    change max 3 (2 ^ j + 1) ≤ 3 * 2 ^ j
    exact max_le (by omega) (by omega)
  have hcube : (2 : ℕ)^(3*j) ≤ k + 1 := by
    by_cases hk : k = 0
    · subst k
      decide
    · have hj : 3*j ≤ Nat.log 2 k := by dsimp [j]; omega
      exact (Nat.pow_le_pow_right (by decide) hj).trans
        ((Nat.pow_log_le_self 2 hk).trans (Nat.le_succ _))
  have hc : (2 : ℝ)^(3*j) ≤ (k : ℝ)+1 := by exact_mod_cast hcube
  have hj := Real.log_le_log (show 0 < (2 : ℝ)^(3*j) by positivity) hc
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hj
  have hm : 0 < linearQueryCount k := (by decide : 0 < 3).trans_le (le_max_left _ _)
  have hreal : (linearQueryCount k : ℝ) ≤ (3 : ℝ) * (2 : ℝ)^j := by exact_mod_cast hquery
  have hlog := Real.log_le_log (by exact_mod_cast hm) hreal
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
  change 3 * (j : ℝ) * Real.log 2 ≤ logWidth k at hj
  linarith only [hj, hlog]

/-- The leading terms in the logarithm of the bundled cover's axis
multiplier have the limiting coefficient used by the recurrence. -/
theorem linearQuery_label_balance (k : ℕ) :
    let m := linearQueryCount k
    (linearLabelWidth m : ℝ) * Real.log 3 +
        (linearAlphabetBits m : ℝ) * Real.log 2 / 2 ≤
      2 * Real.sqrt (Real.log 3 / 3) * Real.sqrt (logWidth k) + 9 := by
  intro m
  let c := Real.log 3
  let x := logWidth k
  have hc : 0 ≤ c := Real.log_nonneg (by norm_num)
  have hx : 0 ≤ x := logWidth_nonneg k
  have hcl : c ≤ 11/10 := Real.log_three_lt_d9.le.trans (by norm_num)
  have hm : 2 ≤ m := (by decide : 2 ≤ 3).trans (le_max_left _ _)
  have hbound := linearLabel_balance m hm
  have hlog := mul_le_mul_of_nonneg_left (linearQueryCount_log_le k) hc
  have hsub : c * Real.log m ≤ c^2 + (c/3)*x := by
    change c * Real.log m ≤ c * (c + x/3) at hlog
    nlinarith only [hlog]
  have hroot : Real.sqrt (c^2 + (c/3)*x) ≤ c + Real.sqrt ((c/3)*x) := by
    have hr : 0 ≤ (c/3)*x := mul_nonneg (by positivity) hx
    apply le_from_sq (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    have hs := Real.sq_sqrt hr
    have hp := mul_nonneg hc (Real.sqrt_nonneg ((c/3)*x))
    nlinarith only [hs, hp]
  have h := (Real.sqrt_le_sqrt hsub).trans hroot
  rw [Real.sqrt_mul (show 0 ≤ c/3 by positivity)] at h
  change _ ≤ 2 * Real.sqrt (c / 3) * Real.sqrt x + 9
  change _ ≤ 2 * Real.sqrt (c * Real.log m) + 6 at hbound
  linarith only [hbound, h, hcl]

section PolicyRAM
open OAI.PowerSaving.RAM

/-- Integer-only query selection has polynomial work in the bit width
and polynomial word peaks in the Walsh input volume. -/
theorem queryCount_ram {I : Type} {allow : Bool} {b : Bench allow I} {S k : I → ℕ}
    (hk : b.Grain S k) (hs : Small S k) (hw : Small b.size fun i => 2 ^ k i) :
    b.Grain S fun i => queryCount (k i) := by
  let ell (i : I) := Nat.log 2 (k i) / 128
  have he : ∀ i, ell i ≤ k i :=
    fun i => (Nat.div_le_self _ _).trans (Nat.log_le_self 2 _)
  have hpow := ((hk.logtwo hs).div (Bench.Grain.wc 128)).twoPow (hs.mono he)
    (hw.mono fun i => Nat.pow_le_pow_right (by decide) (he i))
  have hval := hpow.add (Bench.Grain.wc 1)
  have hchoose := (hval.cmp (Bench.Grain.wc 3)).dry.branch hval.dry (Bench.Dry.wc 3)
  refine ⟨hchoose.congr ?_, (hval.small.add (Small.const _ 3)).mono ?_⟩
  · intro i
    let x : ℕ := 2 ^ ell i + 1
    change (if (if x < 3 then (1 : ℕ) else 0) = 0 then x else 3) = max 3 x
    by_cases h : x < 3
    · simp [h, max_eq_left h.le]
    · simp [h, max_eq_right (Nat.le_of_not_gt h)]
  · intro i
    let x : ℕ := 2 ^ ell i + 1
    change max 3 x ≤ x + 3
    exact max_le (Nat.le_add_left 3 x) (Nat.le_add_right x 3)

/-- The ordinary cutoff and root power also compile to the same RAM.
The proof reuses its checked natural logarithm and doubling loops. -/
theorem rootOrder_ram {I : Type} {allow : Bool} {b : Bench allow I} {S k : I → ℕ}
    (hk : b.Grain S k) (hs : Small S k) (hw : Small b.size fun i => 2 ^ k i) :
    b.Grain S fun i => rootOrder (k i) := by
  have hm := (queryCount_ram hk hs hw).add (Bench.Grain.wc 2)
  have hsmall : Small S (fun i => queryCount (k i) + 2) :=
    (hs.add (Small.const _ 5)).mono fun i => by have := queryCount_le (k i); omega
  have hbound := ((Small.const b.size 32).mul hw).mono fun i => orderPower_le (k i)
  have hp := hm.twoPow hsmall hbound
  refine ⟨((hk.cmp (Bench.Grain.wc 32)).dry.branch hp.dry (Bench.Dry.wc 1)).congr ?_,
    ((Small.const b.size 32).mul hw).mono fun i => rootOrder_le (k i)⟩
  intro i
  simp only [rootOrder]
  split <;> simp_all

/-- A simple bounded integer square-root program for the small policy
parameters. The loop uses no extra integer primitives. -/
theorem sqrt_ram {I : Type} {allow : Bool} {b : Bench allow I} {S x : I → ℕ}
    (hx : b.Grain S x) (hs : Small S x) :
    b.Grain S fun i => Nat.sqrt (x i) := by
  open OAI.PowerSaving.RAM.Ty in
  let v (i : I) (j : ℕ) := min j (Nat.sqrt (x i))
  let D := b.climbs x OAI.PowerSaving.RAM.Ty.w v
  have hv : D.Grain (fun i => S i.i) (fun i => v i.i i.j) :=
    ⟨Bench.Dry.token (t := OAI.PowerSaving.RAM.Ty.w) b x S v,
      (hx.small.reindex During.i).mono fun i =>
      (min_le_right _ _).trans (Nat.sqrt_le_self _)⟩
  have hstep := (Bench.strideG (t := OAI.PowerSaving.RAM.Ty.w) hx v).add (Bench.Grain.wc 1)
  have hcap := hx.transfer (Bench.Instant.climbs (t := OAI.PowerSaving.RAM.Ty.w) b x v)
  have hinc := (Bench.Grain.wc 1).sub (hcap.cmp (hstep.mul hstep))
  have hmove := Bench.cycleG (t := OAI.PowerSaving.RAM.Ty.w) hx hs v
    ((Bench.Dry.wc 0).congr (fun i => by simp [v]))
    ((hv.add hinc).dry.congr fun i => by
      change v i.i i.j + (1 - (if x i.i < (i.j + 1) * (i.j + 1) then 1 else 0)) =
        v i.i (i.j + 1)
      by_cases h : i.j + 1 ≤ Nat.sqrt (x i.i)
      · have ha := Nat.le_sqrt.mp h
        simp [v, Nat.not_lt_of_ge ha, min_eq_left h, min_eq_left ((Nat.le_succ _).trans h)]
      · have ha := Nat.sqrt_lt.mp (Nat.lt_of_not_ge h)
        simp [v, ha, min_eq_right (by omega : Nat.sqrt (x i.i) ≤ i.j),
          min_eq_right (by omega : Nat.sqrt (x i.i) ≤ i.j + 1)])
  exact ⟨hmove.congr fun i => min_eq_right (Nat.sqrt_le_self _),
    hx.small.mono fun _ => Nat.sqrt_le_self _⟩

/-- Compile the exact signed-count prediction window used by Python. -/
theorem windows_ram {I : Type} {allow : Bool} {b : Bench allow I} {S m : I → ℕ}
    (hm : b.Grain S m) (hs : Small S m) :
    (b.Grain S fun i => windowLow (m i)) ∧ (b.Grain S fun i => windowHigh (m i)) := by
  have harg := ((Bench.Grain.wc 2).mul hm).sub (Bench.Grain.wc 1)
  have hsize : Small S (fun i => 2 * m i - 1) :=
    ((Small.const S 2).mul hs).sub
  have hrad := (sqrt_ram harg hsize).add (Bench.Grain.wc 1)
  refine ⟨(hm.div (Bench.Grain.wc 2)).sub hrad, ?_⟩
  have hupper := (((hm.add (Bench.Grain.wc 1)).div (Bench.Grain.wc 2)).add hrad)
  have hmin := (hupper.cmp hm).dry.branch hm.dry hupper.dry
  refine ⟨hmin.congr ?_, hm.small.mono fun _ => min_le_left _ _⟩
  intro i
  change (if (if (m i + 1) / 2 + radius (m i) < m i then (1 : ℕ) else 0) = 0
    then m i else (m i + 1) / 2 + radius (m i)) = windowHigh (m i)
  unfold windowHigh
  by_cases h : (m i + 1) / 2 + radius (m i) < m i
  · simp [h, min_eq_right h.le]
  · simp [h, min_eq_left (Nat.le_of_not_gt h)]

/-- Compile the growing label width and dyadic alphabet of the adaptive
selector, including their integer division, square root and rounded exponent. -/
theorem labels_ram {I : Type} {allow : Bool} {b : Bench allow I} {S k : I → ℕ}
    (hk : b.Grain S k) (hs : Small S k) (hw : Small b.size fun i => 2 ^ k i) :
    (b.Grain S fun i => labelWidth (queryCount (k i))) ∧
      (b.Grain S fun i => alphabetSize (queryCount (k i))) := by
  let m (i : I) := queryCount (k i)
  have hm := queryCount_ram hk hs hw
  have hms : Small S m := (hs.add (Small.const _ 3)).mono fun i => queryCount_le (k i)
  have hbits := (hm.logtwo hms).add (Bench.Grain.wc 1)
  have hbsize := (hms.add (Small.const _ 1)).mono fun i =>
    Nat.add_le_add_right (Nat.log_le_self 2 (m i)) 1
  have hden := (hbits.logtwo hbsize).add (Bench.Grain.wc 1)
  have harg := hbits.div hden
  have hasize : Small S (fun i =>
      (Nat.log 2 (m i) + 1) / (Nat.log 2 (Nat.log 2 (m i) + 1) + 1)) :=
    hbsize.mono fun _ => Nat.div_le_self _ _
  have hsqrt := sqrt_ram harg hasize
  have hmax := (hsqrt.cmp (Bench.Grain.wc 2)).dry.branch hsqrt.dry (Bench.Dry.wc 2)
  have hL : b.Grain S (fun i => labelWidth (m i)) := by
    refine ⟨hmax.congr ?_, (hm.small.add (Small.const _ 2)).mono fun i => labelWidth_le (m i)⟩
    intro i
    let bits := Nat.log 2 (m i) + 1
    let x := Nat.sqrt (bits / (Nat.log 2 bits + 1))
    change (if (if x < 2 then (1 : ℕ) else 0) = 0 then x else 2) = max 2 x
    by_cases h : x < 2
    · simp [h, max_eq_left h.le]
    · simp [h, max_eq_right (Nat.le_of_not_gt h)]
  have hg := hL.sub (hL.div (Bench.Grain.wc 2))
  have htop := ((hm.sub (Bench.Grain.wc 1)).logtwo hms.sub).add (Bench.Grain.wc 1)
  have hExp := ((htop.add hg).sub (Bench.Grain.wc 1)).div hg
  have hc : Small S (fun i => alphabetBits (m i)) :=
    (((Small.const S 2).mul hms).add (Small.const _ 4)).mono
      fun i => alphabetBits_le (m i)
  have hq : Small b.size (fun i => 2 ^ alphabetBits (m i)) :=
    ((Small.const b.size 1024).mul (hw.mul hw)).mono fun i => by
      have he : alphabetBits (m i) ≤ k i + k i + 10 := by
        have ha := alphabetBits_le (m i)
        have hmi : m i ≤ k i + 3 := queryCount_le (k i)
        omega
      calc
        _ ≤ 2 ^ (k i + k i + 10) := Nat.pow_le_pow_right (by decide) he
        _ = _ := by simp only [pow_add]; norm_num; ac_rfl
  exact ⟨hL, hExp.twoPow hc hq⟩

/-- One uniform RAM program computes the complete five-word policy record.
The caller uses the adaptive record only at and above the direct cutoff. -/
theorem parameters_ram {I : Type} {allow : Bool} {b : Bench allow I} {S k : I → ℕ}
    (hk : b.Grain S k) (hs : Small S k) (hw : Small b.size fun i => 2 ^ k i) :
    b.Dry S
      (Ty.p Ty.w (Ty.p Ty.w (Ty.p Ty.w (Ty.p Ty.w Ty.w)))) fun i =>
        let m := queryCount (k i)
        (m, alphabetSize m, labelWidth m, windowLow m, windowHigh m) := by
  have hm := queryCount_ram hk hs hw
  obtain ⟨hL, hq⟩ := labels_ram hk hs hw
  have hsmall : Small S (fun i => queryCount (k i)) :=
    (hs.add (Small.const _ 3)).mono fun i => queryCount_le (k i)
  obtain ⟨hl, hh⟩ := windows_ram hm hsmall
  exact hm.dry.pair (hq.dry.pair (hL.dry.pair (hl.dry.pair hh.dry)))

/-- Build the weighted five-word policy using the same integer query and
window planners as the baseline. -/
theorem coverParameters_ram {I : Type} {allow : Bool} {b : Bench allow I} {S k : I → ℕ}
    (hk : b.Grain S k) (hs : Small S k) (hw : Small b.size fun i => 2 ^ k i) :
    b.Dry S
      (Ty.p Ty.w (Ty.p Ty.w (Ty.p Ty.w (Ty.p Ty.w Ty.w)))) fun i =>
        let m := queryCount (k i)
        (m, 2 ^ coverBits m, coverWidth m, windowLow m, windowHigh m) := by
  let m (i : I) := queryCount (k i)
  have hm := queryCount_ram hk hs hw
  have hms : Small S m := (hs.add (Small.const _ 3)).mono fun i => queryCount_le (k i)
  have hbits := (hm.logtwo hms).add (Bench.Grain.wc 1)
  have hsmall : Small S (fun i => widthBits (m i)) :=
    (hms.add (Small.const _ 1)).mono fun i => Nat.add_le_add_right (Nat.log_le_self 2 (m i)) 1
  have hsqrt := sqrt_ram hbits hsmall
  have hL : b.Grain S (fun i => coverWidth (m i)) := by
    have hmax := (hsqrt.cmp (Bench.Grain.wc 2)).dry.branch hsqrt.dry (Bench.Dry.wc 2)
    refine ⟨hmax.congr ?_, (hm.small.add (Small.const _ 2)).mono fun i => coverWidth_le (m i)⟩
    intro i
    let x := Nat.sqrt (widthBits (m i))
    change (if (if x < 2 then (1 : ℕ) else 0) = 0 then x else 2) = max 2 x
    by_cases h : x < 2
    · simp [h, max_eq_left h.le]
    · simp [h, max_eq_right (Nat.le_of_not_gt h)]
  have hg := hL.sub (hL.div (Bench.Grain.wc 2))
  have htop := ((hm.sub (Bench.Grain.wc 1)).logtwo hms.sub).add (Bench.Grain.wc 1)
  have hexp := ((htop.add hg).sub (Bench.Grain.wc 1)).div hg
  have hc : Small S (fun i => coverBits (m i)) :=
    (((Small.const S 2).mul hms).add (Small.const _ 4)).mono fun i => coverBits_le (m i)
  have hq : Small b.size (fun i => 2 ^ coverBits (m i)) :=
    ((Small.const b.size 1024).mul (hw.mul hw)).mono fun i => by
      have he : coverBits (m i) ≤ k i + k i + 10 := by
        have ha := coverBits_le (m i)
        have hmi : m i ≤ k i + 3 := queryCount_le (k i)
        omega
      calc
        _ ≤ 2 ^ (k i + k i + 10) := Nat.pow_le_pow_right (by decide) he
        _ = _ := by simp only [pow_add]; norm_num; ac_rfl
  obtain ⟨hl, hh⟩ := windows_ram hm hms
  exact hm.dry.pair ((hexp.twoPow hc hq).dry.pair (hL.dry.pair (hl.dry.pair hh.dry)))

/-- Divide by three for a bit-width number of iterations, counting
exactly the iterations with quotient at least three. -/
theorem logThree_ram {I : Type} {allow : Bool} {b : Bench allow I} {S x : I → ℕ}
    (hx : b.Grain S x) (hs : Small S x) : b.Grain S fun i => Nat.log 3 (x i) := by
  open OAI.PowerSaving.RAM.Ty in
  let n (i : I) := Nat.log 2 (x i)
  have hn : b.Grain S n := hx.logtwo hs
  have hns : Small S n := hs.mono fun _ => Nat.log_le_self _ _
  let t := Ty.p Ty.w Ty.w
  let v (i : I) (j : ℕ) : t.T := (x i / 3 ^ j, min j (Nat.log 3 (x i)))
  let B := b.climbs n t v
  have hv := Bench.Dry.token (t := t) b n S v
  have hf : B.Grain (fun i => S i.i) (fun i => (v i.i i.j).1) :=
    ⟨hv.fst, (hx.small.reindex During.i).mono fun _ => Nat.div_le_self _ _⟩
  have hg : B.Grain (fun i => S i.i) (fun i => (v i.i i.j).2) :=
    ⟨hv.snd, (hx.small.reindex During.i).mono fun _ =>
      (min_le_right _ _).trans (Nat.log_le_self _ _)⟩
  have hnext := (hf.div (Bench.Grain.wc 3)).dry.pair
    (hg.add ((Bench.Grain.wc 1).sub (hf.cmp (Bench.Grain.wc 3)))).dry
  have hinit : b.Dry S t (fun i => v i 0) :=
    (hx.dry.pair (Bench.Dry.wc 0)).congr fun i => by simp [v]
  have hloop := Bench.cycleG (t := t) hn hns v hinit (hnext.congr fun i => by
    simp only [v]
    congr 1
    · rw [pow_succ, Nat.div_div_eq_div_mul]
    · have hlt : x i.i / 3 ^ i.j < 3 ↔ Nat.log 3 (x i.i) ≤ i.j := by
        have h := Nat.log_eq_zero_iff (b := 3) (n := x i.i / 3 ^ i.j)
        rw [Nat.log_div_base_pow, Nat.sub_eq_zero_iff_le] at h
        simpa using h.symm
      by_cases h : Nat.log 3 (x i.i) ≤ i.j
      · simp [hlt.mpr h, min_eq_right h, min_eq_right (h.trans (Nat.le_succ _))]
      · have hj : i.j + 1 ≤ Nat.log 3 (x i.i) := by omega
        simp [show ¬ x i.i / 3 ^ i.j < 3 from fun hl => h (hlt.mp hl),
          min_eq_left hj, min_eq_left (Nat.le_of_lt hj)])
  refine ⟨hloop.snd.congr ?_, hx.small.mono fun _ => Nat.log_le_self _ _⟩
  intro i
  exact min_eq_right (Nat.log_anti_left (by decide) (by decide))

theorem linearQueryCount_ram {I : Type} {allow : Bool} {b : Bench allow I} {S k : I → ℕ}
    (hk : b.Grain S k) (hs : Small S k) (hw : Small b.size fun i => 2 ^ k i) :
    b.Grain S fun i => linearQueryCount (k i) := by
  let ell (i : I) := Nat.log 2 (k i) / 3
  have he : ∀ i, ell i ≤ k i :=
    fun i => (Nat.div_le_self _ _).trans (Nat.log_le_self 2 _)
  have hpow := ((hk.logtwo hs).div (Bench.Grain.wc 3)).twoPow (hs.mono he)
    (hw.mono fun i => Nat.pow_le_pow_right (by decide) (he i))
  have hval := hpow.add (Bench.Grain.wc 1)
  have hchoose := (hval.cmp (Bench.Grain.wc 3)).dry.branch hval.dry (Bench.Dry.wc 3)
  refine ⟨hchoose.congr ?_, (hval.small.add (Small.const _ 3)).mono ?_⟩
  · intro i
    let n : ℕ := 2 ^ ell i + 1
    change (if (if n < 3 then (1 : ℕ) else 0) = 0 then n else 3) = max 3 n
    by_cases h : n < 3
    · simp [h, max_eq_left h.le]
    · simp [h, max_eq_right (Nat.le_of_not_gt h)]
  · intro i
    let n : ℕ := 2 ^ ell i + 1
    change max 3 n ≤ n + 3
    exact max_le (Nat.le_add_left 3 n) (Nat.le_add_right n 3)

/-- Compile the three integer parameters of the repair-free router. -/
theorem linearParameters_ram {I : Type} {allow : Bool} {b : Bench allow I} {S k : I → ℕ}
    (hk : b.Grain S k) (hs : Small S k) (hw : Small b.size fun i => 2 ^ k i) :
    b.Dry S (Ty.p Ty.w (Ty.p Ty.w Ty.w)) fun i =>
      let m := linearQueryCount (k i)
      (m, 2 ^ linearAlphabetBits m, linearLabelWidth m) := by
  let m (i : I) := linearQueryCount (k i)
  have hm := linearQueryCount_ram hk hs hw
  have hms : Small S m := (hs.add (Small.const _ 3)).mono fun i => linearQueryCount_le (k i)
  have hlog := logThree_ram hm hms
  have hsqrt := sqrt_ram hlog (hms.mono fun _ => Nat.log_le_self _ _)
  have hL : b.Grain S (fun i => linearLabelWidth (m i)) := by
    have hmax := (hsqrt.cmp (Bench.Grain.wc 2)).dry.branch hsqrt.dry (Bench.Dry.wc 2)
    refine ⟨hmax.congr ?_, (hm.small.add (Small.const _ 2)).mono fun i => linearLabelWidth_le (m i)⟩
    intro i
    let x := Nat.sqrt (Nat.log 3 (m i))
    change (if (if x < 2 then (1 : ℕ) else 0) = 0 then x else 2) = max 2 x
    by_cases h : x < 2
    · simp [h, max_eq_left h.le]
    · simp [h, max_eq_right (Nat.le_of_not_gt h)]
  have hg := hL.sub (hL.div (Bench.Grain.wc 2))
  have htop := ((hm.sub (Bench.Grain.wc 1)).logtwo hms.sub).add (Bench.Grain.wc 1)
  have he := ((htop.add hg).sub (Bench.Grain.wc 1)).div hg
  have hsmall : Small S (fun i => linearAlphabetBits (m i)) :=
    (((Small.const S 2).mul hms).add (Small.const _ 4)).mono fun i => linearAlphabetBits_le (m i)
  have hpow : Small b.size (fun i => 2 ^ linearAlphabetBits (m i)) :=
    ((Small.const b.size 1024).mul (hw.mul hw)).mono fun i => by
      have he : linearAlphabetBits (m i) ≤ k i + k i + 10 := by
        have ha := linearAlphabetBits_le (m i)
        have hmi : m i ≤ k i + 3 := linearQueryCount_le (k i)
        omega
      calc
        _ ≤ 2 ^ (k i + k i + 10) := Nat.pow_le_pow_right (by decide) he
        _ = _ := by simp only [pow_add]; norm_num; ac_rfl
  exact hm.dry.pair ((he.twoPow hsmall hpow).dry.pair hL.dry)

end PolicyRAM

end AdaptiveDFT.AdaptiveWalshRecurrence


