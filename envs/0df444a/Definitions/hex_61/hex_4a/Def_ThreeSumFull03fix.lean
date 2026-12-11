-- Prove2me | Definitions.hex_61.hex_4a.Def_ThreeSumFull03fix
-- name    : ThreeSumFull03fix
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:48:43.842526+00:00
-- url     : https://prove2.me/theorems/614ac90b-c156-57f1-ad92-7f6c7d6b0f4a
-- title:
--   ThreeSumFull03fix
-- statement:
--   ThreeSumFull chunk 03fix, following staged handoff under wave6/threesum/fullclosure_lane/chunk_03fix_staging (cont-3 2a57dbdf owns). Formalization note: staged fix chunk importing predecessor Def_ThreeSumFull02fix at line 1; complete sandbox build RESULT exit=0 wall=10 (build_03fix9.log, mtime after current file).
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/wave6/threesum/fullclosure_lane/chunk_03fix_staging/chunk_03fix.lean (gate run126).

import Definitions.hex_a2.hex_a4.Def_ThreeSumFull02fix
import Mathlib
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.List.MinMax
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.Embedding
import Mathlib.Combinatorics.Colex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Aesop
import Mathlib.Data.List.OfFn

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.StageBounds (from Submission/Submission/ThreeSum/StageBounds.lean) -/

/-!
# The six principal finite stage counts

This module assembles actual natural-number work quantities.  Its final
theorem is a runtime-ledger target, not a 3SUM correctness or machine-time
theorem.  The only input-dependent assumptions are four explicit finite
counting inequalities for the wanted mass and the prime-chain score.
An implementation must still connect its operation counter to these counts.
-/

namespace ThreeSum.StageBounds

open Filter Real ThreeSum.Parameters ThreeSum.Scales ThreeSum.TrimScales
  ThreeSum.BandScales ThreeSum.Switch ThreeSum.CostLedger ThreeSum.HierarchyScales
  ThreeSum.MassScales
open scoped Topology

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def tableCount (n : ℕ) : ℕ := scheduleCount n * fullOutputs n

def encoderCount (n : ℕ) : ℕ := 2 * bandCount n * scheduleCount n * fullOutputs n

def boxCount (n : ℕ) : ℕ := 3 * bandCount n ^ 2 * scheduleCount n * allPrefixBoxes n

def initialCount (W : ℕ → ℕ) (n : ℕ) : ℕ := W n * queryTerms n 0

def activeCount (H : ℕ → ℕ) (n : ℕ) : ℕ :=
  H n * representationBound n * microPartitions n * allQueryTerms n

def terminalChoices (n : ℕ) : ℕ := 2 ^ residualSize n (terminalDepth n)

def terminalCount (H : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * H n * representationBound n * terminalChoices n

def coreWork (W H : ℕ → ℕ) (n : ℕ) : ℕ :=
  tableCount n + encoderCount n + boxCount n + initialCount W n + activeCount H n + terminalCount H n

def concreteOverhead (C n : ℕ) : ℕ :=
  (localSearch C n + 1) * (primeWindow n + 1) ^ C * polynomialFactor C n

def amplifiedCoreWork (C : ℕ) (W H : ℕ → ℕ) (n : ℕ) : ℕ :=
  concreteOverhead C n * coreWork W H n

noncomputable section

/-- A proved power upper bound with arbitrarily small positive slack. -/
def PowerBound (f : ℕ → ℕ) (a : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (n : ℝ) ^ (a + d)

namespace PowerBound

theorem of_rate {f : ℕ → ℕ} {a : ℝ}
    (hf : Tendsto (fun n : ℕ => Real.log (f n : ℝ) / Real.log n) atTop (𝓝 a)) : PowerBound f a :=
  fun _ hd => eventually_le_rpow_of_log_ratio hf hd

theorem const (c : ℕ) : PowerBound (fun _ => c) 0 := of_rate (nat_log_rate_const c)

theorem mul {f g : ℕ → ℕ} {a b : ℝ} (hf : PowerBound f a) (hg : PowerBound g b) :
    PowerBound (fun n => f n * g n) (a + b) := by
  intro d hd
  filter_upwards [hf (d / 2) (by linarith), hg (d / 2) (by linarith),
    eventually_ge_atTop (1 : ℕ)] with n hfn hgn hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Nat.cast_mul]
  calc
    _ ≤ (n : ℝ) ^ (a + d / 2) * (n : ℝ) ^ (b + d / 2) :=
      mul_le_mul hfn hgn (Nat.cast_nonneg _) (Real.rpow_nonneg hnR.le _)
    _ = (n : ℝ) ^ ((a + b) + d) := by rw [← Real.rpow_add hnR]; congr 1; ring

theorem mono_exponent {f : ℕ → ℕ} {a b : ℝ} (hf : PowerBound f a) (hab : a ≤ b) :
    PowerBound f b := by
  intro d hd
  filter_upwards [hf d hd, eventually_ge_atTop (1 : ℕ)] with n hn hge
  exact hn.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hge) (by linarith))

theorem add_same {f g : ℕ → ℕ} {a : ℝ} (hf : PowerBound f a) (hg : PowerBound g a) :
    PowerBound (fun n => f n + g n) a := by
  intro d hd
  filter_upwards [hf (d / 2) (by linarith), hg (d / 2) (by linarith),
    (const 2) (d / 2) (by linarith), eventually_ge_atTop (1 : ℕ)] with n hfn hgn htwo hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  simp only [zero_add, Nat.cast_ofNat] at htwo
  rw [Nat.cast_add]
  calc
    _ ≤ 2 * (n : ℝ) ^ (a + d / 2) := by linarith
    _ ≤ (n : ℝ) ^ (d / 2) * (n : ℝ) ^ (a + d / 2) :=
      mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hnR.le _)
    _ = (n : ℝ) ^ (a + d) := by rw [← Real.rpow_add hnR]; congr 1; ring

theorem pow {f : ℕ → ℕ} {a : ℝ} (hf : PowerBound f a) (k : ℕ) :
    PowerBound (fun n => f n ^ k) ((k : ℝ) * a) := by
  induction k with
  | zero => simpa only [Nat.cast_zero, zero_mul, pow_zero] using const 1
  | succ k ih =>
      simpa only [Nat.pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using ih.mul hf

end PowerBound

theorem wanted_powerBound {W : ℕ → ℕ}
    (hW : ∀ᶠ n : ℕ in atTop, W n * radix n ≤ wantedNumerator n) :
    PowerBound W (2 - (1 / 2 + bandShift) / 5) := by
  intro d hd
  filter_upwards [hW, wantedMajorant_eventually_le hd] with n hn he
  exact (wanted_mass_le hn).trans he

theorem false_powerBound {H P H1 : ℕ → ℕ} (k : ℕ)
    (hscore : ∀ᶠ n : ℕ in atTop, P n * H n ≤ scoreLoss k n * H1 n)
    (hinit : ∀ᶠ n : ℕ in atTop, H1 n ≤ candidateCount n * rawTripleBound n)
    (hmod : ∀ᶠ n : ℕ in atTop, radix n ≤ primeLoss radix n * P n) :
    PowerBound H (2 - (1 / 2 - bandShift) / 5) := by
  intro d hd
  filter_upwards [hscore, hinit, hmod, falseMajorant_eventually_le k hd] with n hs hi hm he
  exact (false_mass_le hs hi hm).trans he

theorem table_powerBound : PowerBound tableCount (2 * epsilon * E) := by
  have hh := (PowerBound.of_rate scheduleCount_log_rate).mul
    (PowerBound.of_rate fullOutputs_log_rate)
  have heq : (0 : ℝ) + 2 * E / 5 = 2 * epsilon * E := by unfold epsilon; ring
  rw [heq] at hh
  exact hh

theorem encoder_powerBound : PowerBound encoderCount (1 + epsilon * (E - bandShift)) := by
  have hh := (((PowerBound.const 2).mul (PowerBound.of_rate bandCount_log_rate)).mul
    (PowerBound.of_rate scheduleCount_log_rate)).mul (PowerBound.of_rate fullOutputs_log_rate)
  have heq : ((0 : ℝ) + (1 - (E + bandShift) / 5) + 0) + 2 * E / 5 =
      1 + epsilon * (E - bandShift) := by unfold epsilon; ring
  rw [heq] at hh
  exact hh

theorem boxes_powerBound : PowerBound boxCount (2 - epsilon * boxSaving) := by
  have hB := PowerBound.of_rate (nat_log_rate_pow bandCount_log_rate 2)
  have hQ : PowerBound allPrefixBoxes ((2 * E + 2 * bandShift - boxSaving) / 5) :=
    fun _ hd => allPrefixBoxes_eventually_le hd
  have hh := (((PowerBound.const 3).mul hB).mul (PowerBound.of_rate scheduleCount_log_rate)).mul hQ
  have heq : ((0 : ℝ) + 2 * (1 - (E + bandShift) / 5) + 0) +
      (2 * E + 2 * bandShift - boxSaving) / 5 = 2 - epsilon * boxSaving := by unfold epsilon; ring
  norm_num only [Nat.cast_ofNat] at hh
  rw [heq] at hh
  exact hh

theorem initial_powerBound {W : ℕ → ℕ}
    (hW : ∀ᶠ n : ℕ in atTop, W n * radix n ≤ wantedNumerator n) :
    PowerBound (initialCount W) (2 - epsilon * (1 / 2 + bandShift - entropy initialTheta)) := by
  have hQ : PowerBound (fun n => queryTerms n 0) (entropy initialTheta / 5) :=
    fun _ hd => initial_query_eventually_le hd
  have hh := (wanted_powerBound hW).mul hQ
  have heq : (2 - (1 / 2 + bandShift) / 5) + entropy initialTheta / 5 =
      2 - epsilon * (1 / 2 + bandShift - entropy initialTheta) := by unfold epsilon; ring
  rw [heq] at hh
  exact hh

theorem active_powerBound {H P H1 : ℕ → ℕ} (k : ℕ)
    (hscore : ∀ᶠ n : ℕ in atTop, P n * H n ≤ scoreLoss k n * H1 n)
    (hinit : ∀ᶠ n : ℕ in atTop, H1 n ≤ candidateCount n * rawTripleBound n)
    (hmod : ∀ᶠ n : ℕ in atTop, radix n ≤ primeLoss radix n * P n) :
    PowerBound (activeCount H)
      (2 - epsilon * (1 / 2 - bandShift - kappa - entropyRatio * (1 + boxSaving - 2 * bandShift))) := by
  have hG : PowerBound microPartitions 0 := by
    intro d hd
    simpa only [zero_add] using microPartitions_subpolynomial hd
  have hQ : PowerBound allQueryTerms ((entropyRatio * (1 + boxSaving - 2 * bandShift)) / 5) :=
    fun _ hd => allQueryTerms_eventually_le hd
  have hh := (((false_powerBound k hscore hinit hmod).mul
    (PowerBound.of_rate representationBound_log_rate)).mul hG).mul hQ
  have heq : ((2 - (1 / 2 - bandShift) / 5) + kappa / 5 + 0) +
      (entropyRatio * (1 + boxSaving - 2 * bandShift)) / 5 =
      2 - epsilon * (1 / 2 - bandShift - kappa - entropyRatio * (1 + boxSaving - 2 * bandShift)) := by
    unfold epsilon
    ring
  rw [heq] at hh
  exact hh

theorem terminalChoices_log_rate :
    Tendsto (fun n : ℕ => Real.log (terminalChoices n : ℝ) / Real.log n) atTop
      (𝓝 ((1 - terminalFraction) / 5)) := by
  have hh := mu_log_ratio_tendsto.const_mul (Real.log 2 * (1 - terminalFraction))
  have heq : Real.log 2 * (1 - terminalFraction) * (1 / (5 * Real.log 2)) =
      (1 - terminalFraction) / 5 := by field_simp
  rw [heq] at hh
  apply hh.congr'
  filter_upwards [mu_tendsto_atTop.eventually (eventually_ge_atTop 1)] with n hn
  have hid := residual_real_identity (by omega : 0 < mu n)
    (j := terminalDepth n) le_rfl
  rw [terminal_fraction_exact (by omega : 0 < mu n)] at hid
  simp only [terminalChoices, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, hid]
  ring

theorem terminal_powerBound {H P H1 : ℕ → ℕ} (k : ℕ)
    (hscore : ∀ᶠ n : ℕ in atTop, P n * H n ≤ scoreLoss k n * H1 n)
    (hinit : ∀ᶠ n : ℕ in atTop, H1 n ≤ candidateCount n * rawTripleBound n)
    (hmod : ∀ᶠ n : ℕ in atTop, radix n ≤ primeLoss radix n * P n) :
    PowerBound (terminalCount H)
      (2 - epsilon * (terminalFraction - 1 / 2 - bandShift - kappa)) := by
  have hh := (((PowerBound.const 2).mul (false_powerBound k hscore hinit hmod)).mul
    (PowerBound.of_rate representationBound_log_rate)).mul (PowerBound.of_rate terminalChoices_log_rate)
  have heq : ((0 : ℝ) + (2 - (1 / 2 - bandShift) / 5) + kappa / 5) +
      (1 - terminalFraction) / 5 =
      2 - epsilon * (terminalFraction - 1 / 2 - bandShift - kappa) := by unfold epsilon; ring
  rw [heq] at hh
  exact hh

theorem coreWork_powerBound {W H P H1 : ℕ → ℕ} (k : ℕ)
    (hW : ∀ᶠ n : ℕ in atTop, W n * radix n ≤ wantedNumerator n)
    (hscore : ∀ᶠ n : ℕ in atTop, P n * H n ≤ scoreLoss k n * H1 n)
    (hinit : ∀ᶠ n : ℕ in atTop, H1 n ≤ candidateCount n * rawTripleBound n)
    (hmod : ∀ᶠ n : ℕ in atTop, radix n ≤ primeLoss radix n * P n) :
    PowerBound (coreWork W H) certificateExponent := by
  have ht := table_powerBound.mono_exponent
    (all_costs_le_certificate _ (by simp [costLedger]))
  have he := encoder_powerBound.mono_exponent
    (all_costs_le_certificate _ (by simp [costLedger]))
  have hb := boxes_powerBound.mono_exponent
    (all_costs_le_certificate _ (by simp [costLedger]))
  have hi := (initial_powerBound hW).mono_exponent
    (all_costs_le_certificate _ (by simp [costLedger]))
  have ha := (active_powerBound k hscore hinit hmod).mono_exponent
    (all_costs_le_certificate _ (by simp [costLedger]))
  have hf := (terminal_powerBound k hscore hinit hmod).mono_exponent
    (all_costs_le_certificate _ (by simp [costLedger]))
  exact ((((ht.add_same he).add_same hb).add_same hi).add_same ha).add_same hf

theorem concreteOverhead_powerBound (C : ℕ) : PowerBound (concreteOverhead C) 0 := by
  have hl : PowerBound (localSearch C) 0 := by
    intro d hd
    simpa only [zero_add] using localSearch_subpolynomial C hd
  have hp := PowerBound.of_rate (polynomialFactor_log_rate C)
  have hw := ((PowerBound.of_rate primeWindow_log_ratio_tendsto_zero).add_same (PowerBound.const 1)).pow C
  intro d hd
  have hh := (((hl.add_same (PowerBound.const 1)).mul hw).mul hp) d hd
  simpa only [concreteOverhead, mul_zero, zero_add] using hh

theorem amplifiedCoreWork_powerBound {W H P H1 : ℕ → ℕ} (C k : ℕ)
    (hW : ∀ᶠ n : ℕ in atTop, W n * radix n ≤ wantedNumerator n)
    (hscore : ∀ᶠ n : ℕ in atTop, P n * H n ≤ scoreLoss k n * H1 n)
    (hinit : ∀ᶠ n : ℕ in atTop, H1 n ≤ candidateCount n * rawTripleBound n)
    (hmod : ∀ᶠ n : ℕ in atTop, radix n ≤ primeLoss radix n * P n) :
    PowerBound (amplifiedCoreWork C W H) certificateExponent := by
  intro d hd
  have hh := ((concreteOverhead_powerBound C).mul
    (coreWork_powerBound k hW hscore hinit hmod)) d hd
  simpa only [amplifiedCoreWork, zero_add] using hh

theorem amplifiedCoreWork_eventually_target {W H P H1 : ℕ → ℕ} (C k : ℕ)
    (hW : ∀ᶠ n : ℕ in atTop, W n * radix n ≤ wantedNumerator n)
    (hscore : ∀ᶠ n : ℕ in atTop, P n * H n ≤ scoreLoss k n * H1 n)
    (hinit : ∀ᶠ n : ℕ in atTop, H1 n ≤ candidateCount n * rawTripleBound n)
    (hmod : ∀ᶠ n : ℕ in atTop, radix n ≤ primeLoss radix n * P n) :
    ∀ᶠ n : ℕ in atTop, (amplifiedCoreWork C W H n : ℝ) ≤ (n : ℝ) ^ targetExponent := by
  have hh := (amplifiedCoreWork_powerBound C k hW hscore hinit hmod)
    (targetExponent - certificateExponent) (sub_pos.mpr certificate_lt_target)
  have hid : certificateExponent + (targetExponent - certificateExponent) = targetExponent := by ring
  rw [hid] at hh
  exact hh

theorem amplifiedCoreWork_isBigO {W H P H1 : ℕ → ℕ} (C k : ℕ)
    (hW : ∀ᶠ n : ℕ in atTop, W n * radix n ≤ wantedNumerator n)
    (hscore : ∀ᶠ n : ℕ in atTop, P n * H n ≤ scoreLoss k n * H1 n)
    (hinit : ∀ᶠ n : ℕ in atTop, H1 n ≤ candidateCount n * rawTripleBound n)
    (hmod : ∀ᶠ n : ℕ in atTop, radix n ≤ primeLoss radix n * P n) :
    (fun n : ℕ => (amplifiedCoreWork C W H n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ targetExponent) := by
  apply _root_.Asymptotics.IsBigO.of_norm_eventuallyLE
  filter_upwards [amplifiedCoreWork_eventually_target C k hW hscore hinit hmod] with n hn
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (amplifiedCoreWork C W H n)),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) targetExponent)] using hn

end
end ThreeSum.StageBounds
end

section
/-! unit: Submission.ThreeSum.UniformStageBounds (from Submission/Submission/ThreeSum/UniformStageBounds.lean) -/

/-!
# A uniform size-only budget for the six principal stage counts

Both mass budgets are executable integer divisions of the concrete size
majorants.  The final bound is uniform in the input-dependent masses: the
eventual size threshold is chosen before `W`, `H`, `P`, or `H1` are quantified.
This remains a theorem about the specified finite work quantities, not a
claim that a complete machine has been proved to execute within them.
-/

namespace ThreeSum.UniformStageBounds

open Filter Real ThreeSum.Parameters ThreeSum.Scales ThreeSum.TrimScales
  ThreeSum.BandScales ThreeSum.Switch ThreeSum.CostLedger ThreeSum.HierarchyScales
  ThreeSum.MassScales ThreeSum.StageBounds
open scoped Topology

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def wantedBudget (n : ℕ) : ℕ := wantedNumerator n / radix n

def falseBudget (k n : ℕ) : ℕ := falseNumerator k n / radix n

def workBudget (C k n : ℕ) : ℕ := amplifiedCoreWork C wantedBudget (falseBudget k) n

theorem wanted_le_budget {n W : ℕ} (hW : W * radix n ≤ wantedNumerator n) :
    W ≤ wantedBudget n := (Nat.le_div_iff_mul_le (radix_pos n)).mpr hW

theorem wantedBudget_mul_le (n : ℕ) : wantedBudget n * radix n ≤ wantedNumerator n :=
  Nat.div_mul_le_self _ _

noncomputable section

theorem false_le_budget {n k P H H1 : ℕ}
    (hscore : P * H ≤ scoreLoss k n * H1)
    (hinit : H1 ≤ candidateCount n * rawTripleBound n)
    (hmod : radix n ≤ primeLoss radix n * P) : H ≤ falseBudget k n := by
  have hr := false_mass_le hscore hinit hmod
  rw [falseMajorant, le_div_iff₀ (show (0 : ℝ) < radix n by exact_mod_cast radix_pos n)] at hr
  apply (Nat.le_div_iff_mul_le (radix_pos n)).mpr
  exact_mod_cast hr

theorem wantedBudget_powerBound : PowerBound wantedBudget (2 - (1 / 2 + bandShift) / 5) :=
  wanted_powerBound (Filter.Eventually.of_forall wantedBudget_mul_le)

theorem falseBudget_powerBound (k : ℕ) : PowerBound (falseBudget k) (2 - (1 / 2 - bandShift) / 5) := by
  intro d hd
  filter_upwards [falseMajorant_eventually_le k hd] with n hn
  have hb : (falseBudget k n : ℝ) ≤ falseMajorant k n := by
    rw [falseMajorant, le_div_iff₀ (show (0 : ℝ) < radix n by exact_mod_cast radix_pos n)]
    exact_mod_cast Nat.div_mul_le_self (falseNumerator k n) (radix n)
  exact hb.trans hn

theorem budget_initial_powerBound :
    PowerBound (initialCount wantedBudget)
      (2 - epsilon * (1 / 2 + bandShift - entropy initialTheta)) :=
  initial_powerBound (Filter.Eventually.of_forall wantedBudget_mul_le)

theorem budget_active_powerBound (k : ℕ) :
    PowerBound (activeCount (falseBudget k))
      (2 - epsilon * (1 / 2 - bandShift - kappa - entropyRatio * (1 + boxSaving - 2 * bandShift))) := by
  have hG : PowerBound microPartitions 0 := by
    intro d hd
    simpa only [zero_add] using microPartitions_subpolynomial hd
  have hQ : PowerBound allQueryTerms ((entropyRatio * (1 + boxSaving - 2 * bandShift)) / 5) :=
    fun _ hd => allQueryTerms_eventually_le hd
  have hh := (((falseBudget_powerBound k).mul
    (PowerBound.of_rate representationBound_log_rate)).mul hG).mul hQ
  have heq : ((2 - (1 / 2 - bandShift) / 5) + kappa / 5 + 0) +
      (entropyRatio * (1 + boxSaving - 2 * bandShift)) / 5 =
      2 - epsilon * (1 / 2 - bandShift - kappa - entropyRatio * (1 + boxSaving - 2 * bandShift)) := by
    unfold epsilon
    ring
  rw [heq] at hh
  exact hh

theorem budget_terminal_powerBound (k : ℕ) :
    PowerBound (terminalCount (falseBudget k))
      (2 - epsilon * (terminalFraction - 1 / 2 - bandShift - kappa)) := by
  have hh := (((PowerBound.const 2).mul (falseBudget_powerBound k)).mul
    (PowerBound.of_rate representationBound_log_rate)).mul (PowerBound.of_rate terminalChoices_log_rate)
  have heq : ((0 : ℝ) + (2 - (1 / 2 - bandShift) / 5) + kappa / 5) +
      (1 - terminalFraction) / 5 =
      2 - epsilon * (terminalFraction - 1 / 2 - bandShift - kappa) := by unfold epsilon; ring
  rw [heq] at hh
  exact hh

theorem budget_core_powerBound (k : ℕ) :
    PowerBound (coreWork wantedBudget (falseBudget k)) certificateExponent := by
  have ht := table_powerBound.mono_exponent
    (all_costs_le_certificate _ (by simp [costLedger]))
  have he := encoder_powerBound.mono_exponent
    (all_costs_le_certificate _ (by simp [costLedger]))
  have hb := boxes_powerBound.mono_exponent
    (all_costs_le_certificate _ (by simp [costLedger]))
  have hi := budget_initial_powerBound.mono_exponent
    (all_costs_le_certificate _ (by simp [costLedger]))
  have ha := (budget_active_powerBound k).mono_exponent
    (all_costs_le_certificate _ (by simp [costLedger]))
  have hf := (budget_terminal_powerBound k).mono_exponent
    (all_costs_le_certificate _ (by simp [costLedger]))
  exact ((((ht.add_same he).add_same hb).add_same hi).add_same ha).add_same hf

theorem workBudget_powerBound (C k : ℕ) : PowerBound (workBudget C k) certificateExponent := by
  intro d hd
  have hh := ((concreteOverhead_powerBound C).mul (budget_core_powerBound k)) d hd
  simpa only [workBudget, amplifiedCoreWork, zero_add] using hh

theorem workBudget_eventually_target (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (workBudget C k n : ℝ) ≤ (n : ℝ) ^ targetExponent := by
  have hh := (workBudget_powerBound C k)
    (targetExponent - certificateExponent) (sub_pos.mpr certificate_lt_target)
  have hid : certificateExponent + (targetExponent - certificateExponent) = targetExponent := by ring
  rw [hid] at hh
  exact hh

theorem coreWork_mono {W W' H H' : ℕ → ℕ} {n : ℕ}
    (hW : W n ≤ W' n) (hH : H n ≤ H' n) : coreWork W H n ≤ coreWork W' H' n := by
  have hi := Nat.mul_le_mul_right (queryTerms n 0) hW
  have ha := Nat.mul_le_mul_right (allQueryTerms n)
    (Nat.mul_le_mul_right (microPartitions n) (Nat.mul_le_mul_right (representationBound n) hH))
  have ht := Nat.mul_le_mul_right (terminalChoices n)
    (Nat.mul_le_mul_right (representationBound n) (Nat.mul_le_mul_left 2 hH))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) hi) ha) ht

theorem amplified_core_le_budget {n C k W H P H1 : ℕ}
    (hW : W * radix n ≤ wantedNumerator n)
    (hscore : P * H ≤ scoreLoss k n * H1)
    (hinit : H1 ≤ candidateCount n * rawTripleBound n)
    (hmod : radix n ≤ primeLoss radix n * P) :
    amplifiedCoreWork C (fun _ => W) (fun _ => H) n ≤ workBudget C k n := by
  have hm := coreWork_mono (n := n) (W := fun _ => W) (W' := wantedBudget)
    (H := fun _ => H) (H' := falseBudget k)
    (wanted_le_budget hW) (false_le_budget hscore hinit hmod)
  exact Nat.mul_le_mul_left (concreteOverhead C n) hm

/-- The size threshold is selected before all input-dependent masses. -/
theorem uniform_amplified_core_eventually (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ W H P H1 : ℕ,
      W * radix n ≤ wantedNumerator n →
      P * H ≤ scoreLoss k n * H1 →
      H1 ≤ candidateCount n * rawTripleBound n →
      radix n ≤ primeLoss radix n * P →
      (amplifiedCoreWork C (fun _ => W) (fun _ => H) n : ℝ) ≤ (n : ℝ) ^ targetExponent := by
  filter_upwards [workBudget_eventually_target C k] with n hn
  intro W H P H1 hW hs hi hm
  have hb := amplified_core_le_budget (C := C) hW hs hi hm
  exact (show (amplifiedCoreWork C (fun _ => W) (fun _ => H) n : ℝ) ≤ workBudget C k n by
    exact_mod_cast hb).trans hn

theorem workBudget_isBigO (C k : ℕ) :
    (fun n : ℕ => (workBudget C k n : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ targetExponent) := by
  apply _root_.Asymptotics.IsBigO.of_norm_eventuallyLE
  filter_upwards [workBudget_eventually_target C k] with n hn
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (workBudget C k n)),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) targetExponent)] using hn

end
end ThreeSum.UniformStageBounds
end

section
/-! unit: Submission.ThreeSum.BudgetTime (from Submission/Submission/ThreeSum/BudgetTime.lean) -/

/-!
# The concrete work budget in the benchmark's exact time notation

The benchmark states rational time bounds using natural-number powers.  This
module converts the proved eventual real-power bound for `workBudget` to that
exact notation, absorbing the finitely many exceptional input sizes.

`compiledBudget` also permits fixed multiplicative and additive compilation
costs.  The final adapter is explicitly conditional on an actual program, its
word-size bound, its execution/correctness proof for every input, and its
eventual cost bound.  This module supplies no such program or semantic proof;
it does not discharge the full 3SUM benchmark.
-/

namespace ThreeSum.BudgetTime

open Filter Real ThreeSum.Parameters ThreeSum.StageBounds
  ThreeSum.UniformStageBounds
open scoped Topology

set_option maxHeartbeats 400000

/-- Raising a nonnegative rational power to its denominator gives the
corresponding natural-number numerator power. -/
theorem rational_rpow_power {r : ℚ} (hr : 0 ≤ r) (n : ℕ) :
    ((n : ℝ) ^ (r : ℝ)) ^ r.den = (n : ℝ) ^ r.num.toNat := by
  have hnum : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg (Rat.num_nonneg.2 hr))
  have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  have hmul : (r : ℝ) * (r.den : ℝ) = ((r.num.toNat : ℕ) : ℝ) := by
    rw [Rat.cast_def, hnum]
    field_simp
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), hmul,
    Real.rpow_natCast]

/-- A genuinely eventual estimate suffices for the benchmark's bound at
every `n ≥ 2`: the finite exceptional values enter its constant. -/
theorem endStatementBigO_of_eventually_le_rpow {r : ℚ} {T : ℕ → ℕ}
    (hr : 0 ≤ r)
    (hT : ∀ᶠ n : ℕ in atTop, (T n : ℝ) ≤ (n : ℝ) ^ (r : ℝ)) :
    EndStatement.BigO T r := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hT
  let K : ℕ := 1 + ∑ i ∈ Finset.range N, T i ^ r.den
  refine ⟨K, ?_⟩
  intro n hn
  have hK : 1 ≤ K := by dsimp [K]; omega
  by_cases hnN : N ≤ n
  · have hreal := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (T n)) (hN n hnN) r.den
    rw [rational_rpow_power hr] at hreal
    have hnat : T n ^ r.den ≤ n ^ r.num.toNat := by exact_mod_cast hreal
    exact hnat.trans (Nat.le_mul_of_pos_left _ hK)
  · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hterm : T n ^ r.den ≤ ∑ i ∈ Finset.range N, T i ^ r.den :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (T i ^ r.den)) hmem
    have hTK : T n ^ r.den ≤ K := hterm.trans (by dsimp [K]; omega)
    have hnpow : 1 ≤ n ^ r.num.toNat := Nat.one_le_pow _ _ (by omega)
    exact hTK.trans (Nat.le_mul_of_pos_right _ hnpow)

theorem workBudget_endStatementBigO (C k : ℕ) :
    EndStatement.BigO (workBudget C k) (981 / 500) := by
  apply endStatementBigO_of_eventually_le_rpow (by norm_num)
  simpa [targetExponent] using workBudget_eventually_target C k

/-- Constants depending only on a fixed compiled program. -/
def compiledBudget (a b C k n : ℕ) : ℕ := a * workBudget C k n + b

theorem compiledBudget_powerBound (a b C k : ℕ) :
    PowerBound (compiledBudget a b C k) certificateExponent := by
  have hmain := (PowerBound.const a).mul (workBudget_powerBound C k)
  have hmain' : PowerBound (fun n => a * workBudget C k n) certificateExponent := by
    simpa only [zero_add] using hmain
  have hconst : PowerBound (fun _ : ℕ => b) certificateExponent :=
    (PowerBound.const b).mono_exponent (by norm_num [certificateExponent])
  exact hmain'.add_same hconst

theorem compiledBudget_eventually_target (a b C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (compiledBudget a b C k n : ℝ) ≤ (n : ℝ) ^ targetExponent := by
  have h := compiledBudget_powerBound a b C k
    (targetExponent - certificateExponent) (sub_pos.mpr certificate_lt_target)
  have heq : certificateExponent + (targetExponent - certificateExponent) = targetExponent := by ring
  simpa only [heq] using h

theorem compiledBudget_endStatementBigO (a b C k : ℕ) :
    EndStatement.BigO (compiledBudget a b C k) (981 / 500) := by
  apply endStatementBigO_of_eventually_le_rpow (by norm_num)
  simpa [targetExponent] using compiledBudget_eventually_target a b C k

/-- This theorem requires the cost of an actual program (or another concrete
natural-valued cost) to have been bounded separately. -/
theorem time_endStatementBigO_of_eventually_le_compiledBudget
    {T : ℕ → ℕ} {a b C k : ℕ}
    (hT : ∀ᶠ n : ℕ in atTop, T n ≤ compiledBudget a b C k n) :
    EndStatement.BigO T (981 / 500) := by
  apply endStatementBigO_of_eventually_le_rpow (by norm_num)
  filter_upwards [hT, compiledBudget_eventually_target a b C k] with n hcost hbound
  have hcast : (T n : ℝ) ≤ compiledBudget a b C k n := by exact_mod_cast hcost
  simpa [targetExponent] using hcast.trans hbound

/-- An interface for the remaining program proof.  The hypothesis contains
actual machine execution and correctness at every input size and admissible
word width; only its cost comparison may be eventual.  No instance of this
hypothesis is constructed here. -/
theorem solvedInTime_of_program_contract (Q : EndStatement.Problem)
    (hprogram : ∀ κ : ℕ, ∃ (P : List EndStatement.Instr) (w : ℕ) (T : ℕ → ℕ)
      (a b C k : ℕ),
      (∀ᶠ n : ℕ in atTop, T n ≤ compiledBudget a b C k n) ∧
      ∀ (n : ℕ) (x : Q.Instance n),
        (∀ z ∈ Q.input x, z.natAbs ≤ n ^ κ) →
        ∀ W ≥ w * (Nat.log2 n + 1), Q.SolvedBy x P W (T n)) :
    Q.SolvedInTime (981 / 500) := by
  intro κ
  obtain ⟨P, w, T, a, b, C, k, hcost, hcorrect⟩ := hprogram κ
  exact ⟨P, w, T, time_endStatementBigO_of_eventually_le_compiledBudget hcost, hcorrect⟩

end ThreeSum.BudgetTime
end

section
/-! unit: Submission.ThreeSum.ArithmeticStageBounds (from Submission/Submission/ThreeSum/ArithmeticStageBounds.lean) -/

/-!
# The arithmetic and balancing work outside the six reporting stages

The finite bounds here include complete modular-counting invocations, their
signed-remainder bit cost, and the actual correlation/minimum routine. They
augment the six-stage reporting budget. The whole solver still has to charge
its actual host operations to this combined budget.
-/

namespace ThreeSum.ArithmeticStageBounds

open Filter Real Parameters Scales BandScales CostLedger HierarchyScales
  MassScales StageBounds UniformStageBounds ModuloCosts
open scoped Topology

set_option maxHeartbeats 1000000

def maxMod (n : ℕ) : ℕ := radix n * (4*primeWindow n)^2

def bitBudget (k n : ℕ) : ℕ := 2*(k+2)*primeWindow n^2+1

def perTripleBudget (k n : ℕ) : ℕ :=
  10000*(roundedPower (maxMod n) + bandSize n * bitBudget k n + 1)

def arithmeticBudget (C k n : ℕ) : ℕ :=
  concreteOverhead C n * (3*bandCount n^2 * perTripleBudget k n)

def offsetBudget (C n : ℕ) : ℕ :=
  concreteOverhead C n * (2982*roundedPower (radix n))

def normalizationBudget (C n : ℕ) : ℕ := concreteOverhead C n * n

def combinedBudget (C k n : ℕ) : ℕ :=
  workBudget C k n + arithmeticBudget C k n + offsetBudget C n + normalizationBudget C n

theorem maxMod_pos (n : ℕ) : 0 < maxMod n := by
  unfold maxMod
  exact Nat.mul_pos (radix_pos n) (Nat.pow_pos (by have := primeWindow_ge_two n; omega))

theorem bits_le_window_square (n : ℕ) : inputBits n+1 ≤ primeWindow n^2 := by
  have hroot := Nat.lt_succ_sqrt' (inputBits n)
  have hpow : Nat.sqrt (inputBits n)+1 ≤ 2^(Nat.sqrt (inputBits n)+1) :=
    (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hs := Nat.pow_le_pow_left hpow 2
  unfold primeWindow windowExponent
  simp only [Nat.succ_eq_add_one] at hroot
  omega

theorem remainder_bits_le {n : ℕ} (k : ℕ) (hn : 0 < n) :
    Nat.log 2 (n^k+1)+1 ≤ bitBudget k n := by
  have hp : 0 < n^k := Nat.pow_pos hn
  have hm := Nat.log_mono_right (b := 2) (show n^k+1 ≤ 3*n^k by omega)
  have hl := log2_difference_bound k hn
  rw [Nat.log2_eq_log_two] at hl
  have hw := Nat.mul_le_mul_left (2*(k+2)) (bits_le_window_square n)
  unfold bitBudget
  omega

theorem invocation_le_budget {n p nA nB nC : ℕ} (k : ℕ)
    (hn : 0 < n) (hp : p ≤ maxMod n)
    (ha : nA ≤ bandSize n) (hb : nB ≤ bandSize n) (hc : nC ≤ bandSize n) :
    LightModuloCounts.time p nA nB nC (n^k) ≤ perTripleBudget k n := by
  have ht := ModuloRuntime.time_mono hp nA nB nC (n^k)
  have hbnd := ModuloCosts.time_bound (maxMod n) nA nB nC (bandSize n) (n^k) ha hb hc
  have hm := Nat.mul_le_mul_left (bandSize n) (remainder_bits_le k hn)
  unfold perTripleBudget
  omega

noncomputable section

theorem powerBound_mono {f g : ℕ → ℕ} {a : ℝ} (hg : PowerBound g a)
    (hfg : ∀ᶠ n : ℕ in atTop, f n ≤ g n) : PowerBound f a := by
  intro d hd
  filter_upwards [hg d hd, hfg] with n hn hm
  exact (show (f n : ℝ) ≤ (g n : ℝ) by exact_mod_cast hm).trans hn

/-- An exact integer fifth-power estimate supplies the real exponent bound. -/
theorem powerBound_of_fifth {f g : ℕ → ℕ} {a : ℝ}
    (hg : PowerBound g a) (hfg : ∀ n, f n^5 ≤ 256*g n^8) :
    PowerBound f ((8/5)*a) := by
  intro d hd
  filter_upwards [hg (d/2) (by linarith), (PowerBound.const 256) (d/2) (by linarith),
    eventually_ge_atTop (1 : ℕ)] with n hn hconst hge
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hgeR : (1 : ℝ) ≤ n := by exact_mod_cast hge
  have hpow : (f n : ℝ)^5 ≤ ((n : ℝ)^((8/5)*a+d))^5 := by
    calc
      _ ≤ 256*(g n : ℝ)^8 := by exact_mod_cast hfg n
      _ ≤ (n : ℝ)^(d/2) * ((n : ℝ)^(a+d/2))^8 := by
        apply mul_le_mul
        · simpa only [zero_add, Nat.cast_ofNat] using hconst
        · exact pow_le_pow_left₀ (Nat.cast_nonneg _) hn 8
        · positivity
        · positivity
      _ = (n : ℝ)^(d/2+(a+d/2)*8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnR.le, ← Real.rpow_add hnR]
        norm_num
      _ ≤ (n : ℝ)^(((8/5)*a+d)*5) :=
        Real.rpow_le_rpow_of_exponent_le hgeR (by linarith)
      _ = _ := by rw [Real.rpow_mul hnR.le]; norm_num only [Real.rpow_ofNat]
  exact le_of_pow_le_pow_left₀ (by decide : (5 : ℕ) ≠ 0) (by positivity) hpow

theorem window_powerBound : PowerBound primeWindow 0 :=
  PowerBound.of_rate primeWindow_log_ratio_tendsto_zero

theorem maxMod_powerBound : PowerBound maxMod ((E+1/2)/5) := by
  change PowerBound (fun n => radix n*(4*primeWindow n)^2) ((E+1/2)/5)
  have hwindow := ((PowerBound.const 4).mul window_powerBound).pow 2
  have hh := (PowerBound.of_rate radix_log_ratio_tendsto).mul hwindow
  simpa only [zero_add, mul_zero, add_zero] using hh

theorem rounded_maxMod_powerBound :
    PowerBound (fun n => roundedPower (maxMod n)) ((8/5)*((E+1/2)/5)) := by
  apply powerBound_of_fifth maxMod_powerBound
  intro n
  simpa only [show (2 : ℕ)^8 = 256 by norm_num] using roundedPower_fifth (maxMod_pos n)

theorem bitBudget_powerBound (k : ℕ) : PowerBound (bitBudget k) 0 := by
  have hh := (PowerBound.const (2*(k+2))).mul (window_powerBound.pow 2)
  have hh' : PowerBound (fun n => 2*(k+2)*primeWindow n^2) 0 := by
    simpa only [Nat.cast_ofNat, mul_zero, add_zero] using hh
  exact hh'.add_same (PowerBound.const 1)

theorem perTriple_powerBound (k : ℕ) :
    PowerBound (perTripleBudget k) ((8/5)*((E+1/2)/5)) := by
  change PowerBound (fun n => 10000*(roundedPower (maxMod n)+bandSize n*bitBudget k n+1)) _
  have hb := (PowerBound.of_rate bandSize_log_rate_shift).mul (bitBudget_powerBound k)
  have hb' : PowerBound (fun n => bandSize n*bitBudget k n) ((E+bandShift)/5) := by
    simpa only [add_zero] using hb
  have hba : (E+bandShift)/5 ≤ (8/5)*((E+1/2)/5) := by
    have he := E_bounds.1
    unfold bandShift
    linarith
  have hzero : (0 : ℝ) ≤ (8/5)*((E+1/2)/5) := by
    have he := E_bounds.1
    linarith
  have hsum := (rounded_maxMod_powerBound.add_same (hb'.mono_exponent hba)).add_same
    ((PowerBound.const 1).mono_exponent hzero)
  have hh := (PowerBound.const 10000).mul hsum
  simpa only [zero_add] using hh

theorem arithmetic_powerBound (C k : ℕ) :
    PowerBound (arithmeticBudget C k)
      (2+epsilon*(4/5-(2/5)*E-2*bandShift)) := by
  have hm := (PowerBound.of_rate bandCount_log_rate).pow 2
  have hh := (concreteOverhead_powerBound C).mul
    (((PowerBound.const 3).mul hm).mul (perTriple_powerBound k))
  have heq : (0 : ℝ)+(0+2*(1-(E+bandShift)/5)+(8/5)*((E+1/2)/5)) =
      2+epsilon*(4/5-(2/5)*E-2*bandShift) := by unfold epsilon; ring
  norm_num only [Nat.cast_ofNat] at hh
  rw [heq] at hh
  exact hh

theorem offset_powerBound (C : ℕ) :
    PowerBound (offsetBudget C) (epsilon*(8/5)*(E+1/2)) := by
  have hrad : PowerBound (fun n => roundedPower (radix n)) ((8/5)*((E+1/2)/5)) := by
    apply powerBound_of_fifth (PowerBound.of_rate radix_log_ratio_tendsto)
    intro n
    simpa only [show (2 : ℕ)^8 = 256 by norm_num] using roundedPower_fifth (radix_pos n)
  have hh := (concreteOverhead_powerBound C).mul ((PowerBound.const 2982).mul hrad)
  have heq : (0 : ℝ)+(0+(8/5)*((E+1/2)/5)) = epsilon*(8/5)*(E+1/2) := by
    unfold epsilon
    ring
  rw [heq] at hh
  exact hh

theorem identity_powerBound : PowerBound (fun n : ℕ => n) 1 := by
  intro d hd
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_le hnR (show (1 : ℝ) ≤ 1+d by linarith))

theorem normalization_powerBound (C : ℕ) : PowerBound (normalizationBudget C) 1 := by
  change PowerBound (fun n => concreteOverhead C n*n) 1
  simpa only [zero_add] using (concreteOverhead_powerBound C).mul identity_powerBound

/-- Every term is a concrete size-only natural budget. This is not an
assertion that a complete solver already satisfies the budget. -/
theorem combined_powerBound (C k : ℕ) : PowerBound (combinedBudget C k) certificateExponent := by
  have ha := (arithmetic_powerBound C k).mono_exponent
    (all_costs_le_certificate _ (by simp [costLedger]))
  have ho := (offset_powerBound C).mono_exponent
    (all_costs_le_certificate _ (by simp [costLedger]))
  have hn := (normalization_powerBound C).mono_exponent
    (all_costs_le_certificate _ (by simp [costLedger]))
  exact (((workBudget_powerBound C k).add_same ha).add_same ho).add_same hn

theorem combined_eventually_target (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (combinedBudget C k n : ℝ) ≤ (n : ℝ)^targetExponent := by
  have hh := (combined_powerBound C k) (targetExponent-certificateExponent)
    (sub_pos.mpr certificate_lt_target)
  simpa only [add_sub_cancel] using hh

theorem combined_endStatementBigO (C k : ℕ) :
    EndStatement.BigO (combinedBudget C k) (981/500 : Rat) := by
  apply BudgetTime.endStatementBigO_of_eventually_le_rpow (by norm_num)
  simpa [targetExponent] using combined_eventually_target C k

end
end ThreeSum.ArithmeticStageBounds
end

section
/-! unit: Submission.ThreeSum.PrimeChain (from Submission/Submission/ThreeSum/PrimeChain.lean) -/

/-! # Exact deterministic contraction of the weighted modular score -/

namespace ThreeSum.PrimeChain

open Finset
open scoped BigOperators

variable {ι : Type*}

def score (T : Finset ι) (difference : ι → ℤ) (weight : ℤ → ℕ) (q : ℕ) : ℕ :=
  ∑ i ∈ T, if q ∣ (difference i).natAbs then weight (difference i) else 0

theorem score_eq_weightedFalseCount (T : Finset ι) (difference : ι → ℤ)
    (L : Finset ℤ) (q : ℕ) :
    score T difference (Arithmetic.missWeight L) q =
      Arithmetic.weightedFalseCount T difference L (q : ℤ) := by
  simp only [score, Arithmetic.weightedFalseCount, Int.natCast_dvd]

/-- A nonzero integer cannot have too many distinct prime divisors above y. -/
theorem prime_divisors_card_le_log (C : Finset ℕ) (y : ℕ) (hy : 1 < y)
    (hprime : ∀ p ∈ C, Nat.Prime p) (hmin : ∀ p ∈ C, y ≤ p)
    (z : ℤ) (hz : z ≠ 0) :
    (C.filter fun p => p ∣ z.natAbs).card ≤ Nat.log y z.natAbs := by
  let hits := C.filter fun p => p ∣ z.natAbs
  have hcop : (hits : Set ℕ).Pairwise (fun p q => IsRelPrime p q) := by
    intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hprime p (mem_filter.mp hp).1)
        (hprime q (mem_filter.mp hq).1)).mpr hne)
  have hdiv : (∏ p ∈ hits, p) ∣ z.natAbs :=
    prod_dvd_of_isRelPrime hcop (fun p hp => (mem_filter.mp hp).2)
  have hlow : y ^ hits.card ≤ ∏ p ∈ hits, p := by
    calc
      y ^ hits.card = ∏ _p ∈ hits, y := by simp
      _ ≤ ∏ p ∈ hits, p := prod_le_prod' (fun p hp => hmin p (mem_filter.mp hp).1)
  have habs : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  exact (Nat.le_log_iff_pow_le hy (by omega)).mpr
    (hlow.trans (Nat.le_of_dvd habs hdiv))

theorem sum_scores (T : Finset ι) (difference : ι → ℤ) (weight : ℤ → ℕ)
    (C : Finset ℕ) (q : ℕ) :
    (∑ p ∈ C, score T difference weight (q * p)) =
      ∑ i ∈ T, (C.filter fun p => q * p ∣ (difference i).natAbs).card *
        weight (difference i) := by
  unfold score
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  simp

/-- The finite averaging estimate is valid on YES instances too: zero
differences are removed by their zero weight. -/
theorem sum_scores_le (T : Finset ι) (difference : ι → ℤ) (weight : ℤ → ℕ)
    (hzero : weight 0 = 0) (C : Finset ℕ) (q K : ℕ)
    (hdivisors : ∀ i ∈ T, difference i ≠ 0 →
      (C.filter fun p => p ∣ (difference i).natAbs).card ≤ K) :
    (∑ p ∈ C, score T difference weight (q * p)) ≤ K * score T difference weight q := by
  rw [sum_scores, score, mul_sum]
  apply sum_le_sum
  intro i hi
  by_cases hz : difference i = 0
  · simp [hz, hzero]
  by_cases hq : q ∣ (difference i).natAbs
  · rw [if_pos hq]
    apply Nat.mul_le_mul_right
    apply le_trans (card_le_card ?_) (hdivisors i hi hz)
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,
      dvd_trans (dvd_mul_left p q) (mem_filter.mp hp).2⟩
  · rw [if_neg hq, mul_zero]
    have hempty : (C.filter fun p => q * p ∣ (difference i).natAbs) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hq (dvd_trans (dvd_mul_right q p) (mem_filter.mp hp).2)
    simp [hempty]

theorem sum_scores_le_log (T : Finset ι) (difference : ι → ℤ) (weight : ℤ → ℕ)
    (hzero : weight 0 = 0) (C : Finset ℕ) (q y M : ℕ) (hy : 1 < y)
    (hprime : ∀ p ∈ C, Nat.Prime p) (hmin : ∀ p ∈ C, y ≤ p)
    (hbound : ∀ i ∈ T, (difference i).natAbs ≤ M) :
    (∑ p ∈ C, score T difference weight (q * p)) ≤
      Nat.log y M * score T difference weight q := by
  apply sum_scores_le T difference weight hzero C q (Nat.log y M)
  intro i hi hz
  exact (prime_divisors_card_le_log C y hy hprime hmin (difference i) hz).trans
    (Nat.log_mono_right (hbound i hi))

theorem exists_contracting_prime (T : Finset ι) (difference : ι → ℤ)
    (weight : ℤ → ℕ) (C : Finset ℕ) (hC : C.Nonempty) (q K : ℕ)
    (havg : (∑ p ∈ C, score T difference weight (q * p)) ≤
      K * score T difference weight q) :
    ∃ p ∈ C, C.card * score T difference weight (q * p) ≤
      K * score T difference weight q := by
  obtain ⟨p, hp, hmin⟩ := C.exists_min_image (fun p => score T difference weight (q * p)) hC
  refine ⟨p, hp, le_trans ?_ havg⟩
  simpa [nsmul_eq_mul] using C.card_nsmul_le_sum
    (fun p => score T difference weight (q * p)) _ hmin

/-- Concrete minimum search; no random prime is sampled. -/
def selectPrime (candidates : List ℕ) (T : Finset ι) (difference : ι → ℤ)
    (weight : ℤ → ℕ) (q : ℕ) : ℕ :=
  (candidates.argmin fun p => score T difference weight (q * p)).getD 0

theorem selectPrime_mem (candidates : List ℕ) (hne : candidates ≠ [])
    (T : Finset ι) (difference : ι → ℤ) (weight : ℤ → ℕ) (q : ℕ) :
    selectPrime candidates T difference weight q ∈ candidates := by
  unfold selectPrime
  cases h : candidates.argmin (fun p => score T difference weight (q * p)) with
  | none => exact False.elim (hne (List.argmin_eq_none.mp h))
  | some p =>
    simp only [Option.getD_some]
    exact List.argmin_mem (f := fun p => score T difference weight (q * p))
      (by simpa only [Option.mem_def] using h)

theorem selectPrime_min (candidates : List ℕ) (T : Finset ι) (difference : ι → ℤ)
    (weight : ℤ → ℕ) (q : ℕ) {p : ℕ} (hp : p ∈ candidates) :
    score T difference weight (q * selectPrime candidates T difference weight q) ≤
      score T difference weight (q * p) := by
  unfold selectPrime
  cases h : candidates.argmin (fun p => score T difference weight (q * p)) with
  | none => have := List.argmin_eq_none.mp h; simp_all
  | some p =>
    simp only [Option.getD_some]
    exact List.le_of_mem_argmin (f := fun p => score T difference weight (q * p)) hp
      (by simpa only [Option.mem_def] using h)

def modulus (candidates : List ℕ) (T : Finset ι) (difference : ι → ℤ)
    (weight : ℤ → ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 =>
    let q := modulus candidates T difference weight r
    q * selectPrime candidates T difference weight q

theorem modulus_bounds (candidates : List ℕ) (hne : candidates ≠ [])
    (T : Finset ι) (difference : ι → ℤ) (weight : ℤ → ℕ) (y Y r : ℕ)
    (hlo : ∀ p ∈ candidates, y ≤ p) (hhi : ∀ p ∈ candidates, p ≤ Y) :
    y ^ r ≤ modulus candidates T difference weight r ∧
      modulus candidates T difference weight r ≤ Y ^ r := by
  induction r with
  | zero => simp [modulus]
  | succ r ih =>
    have hmem := selectPrime_mem candidates hne T difference weight
      (modulus candidates T difference weight r)
    constructor
    · simpa [modulus, pow_succ] using Nat.mul_le_mul ih.1 (hlo _ hmem)
    · simpa [modulus, pow_succ] using Nat.mul_le_mul ih.2 (hhi _ hmem)

/-- The exact iterated contraction, retaining the computed integer score. -/
theorem modulus_score_bound (candidates : List ℕ) (C : Finset ℕ)
    (hC : C.Nonempty) (hall : ∀ p ∈ C, p ∈ candidates)
    (T : Finset ι) (difference : ι → ℤ) (weight : ℤ → ℕ) (K r : ℕ)
    (havg : ∀ q, (∑ p ∈ C, score T difference weight (q * p)) ≤
      K * score T difference weight q) :
    C.card ^ r * score T difference weight (modulus candidates T difference weight r) ≤
      K ^ r * score T difference weight 1 := by
  induction r with
  | zero => simp [modulus]
  | succ r ih =>
    let q := modulus candidates T difference weight r
    obtain ⟨p, hp, hcontract⟩ := exists_contracting_prime T difference weight C hC q K (havg q)
    have hselected := selectPrime_min candidates T difference weight q (hall p hp)
    have hstep : C.card * score T difference weight (q * selectPrime candidates T difference weight q) ≤
        K * score T difference weight q :=
      (Nat.mul_le_mul_left _ hselected).trans hcontract
    calc
      C.card ^ (r + 1) * score T difference weight (modulus candidates T difference weight (r + 1)) =
          C.card ^ r * (C.card * score T difference weight
            (q * selectPrime candidates T difference weight q)) := by simp only [modulus, q]; ring
      _ ≤ C.card ^ r * (K * score T difference weight q) := Nat.mul_le_mul_left _ hstep
      _ = K * (C.card ^ r * score T difference weight q) := by ring
      _ ≤ K * (K ^ r * score T difference weight 1) := Nat.mul_le_mul_left _ ih
      _ = K ^ (r + 1) * score T difference weight 1 := by ring

end ThreeSum.PrimeChain
end

section
/-! unit: Submission.ThreeSum.Auxiliary (from Submission/Submission/ThreeSum/Auxiliary.lean) -/

/-!
# Exact auxiliary tests from the same finite prime pool

The prime pool used for deterministic contraction supplies enough distinct
primes to separate bounded nonzero differences. To use this same pool in
the weighted counting identity, the joint modulus must account for a prime
that already divides the current modulus; see `WeightedModuli.lean`.
-/

namespace ThreeSum.Auxiliary

open Finset
open scoped BigOperators

def moduli (C : Finset ℕ) : Finset ℤ := C.image (fun p : ℕ => (p : ℤ))

theorem moduli_card (C : Finset ℕ) : (moduli C).card = C.card := by
  exact card_image_of_injective C (show Function.Injective (fun p : ℕ => (p : ℤ)) from Nat.cast_injective)

theorem prime_product_lower (C : Finset ℕ) (hC : ∀ p ∈ C, Nat.Prime p) :
    2 ^ C.card ≤ ∏ p ∈ C, p := by
  calc
    2 ^ C.card = ∏ _p ∈ C, 2 := by simp
    _ ≤ ∏ p ∈ C, p := prod_le_prod' (fun p hp => (hC p hp).two_le)

theorem product_gt_of_card (C : Finset ℕ) (hC : ∀ p ∈ C, Nat.Prime p)
    (M : ℕ) (hcard : Nat.log 2 M < C.card) : M < ∏ p ∈ C, p := by
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).trans_le
    ((Nat.pow_le_pow_right (by decide : 1 ≤ 2) hcard).trans (prime_product_lower C hC))

theorem moduli_product (C : Finset ℕ) :
    (∏ p ∈ moduli C, p) = (∏ p ∈ C, p : ℕ) := by
  rw [moduli, Finset.prod_image]
  · simp
  · intro p hp q hq hpq
    exact Nat.cast_injective hpq

theorem moduli_pairwise_coprime (C : Finset ℕ) (hC : ∀ p ∈ C, Nat.Prime p) :
    (moduli C : Set ℤ).Pairwise (fun a b => IsCoprime a b) := by
  intro a ha b hb hne
  obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hb
  have hpq : p ≠ q := by intro h; subst q; exact hne rfl
  have hc : p.Coprime q := (Nat.coprime_primes (hC p hp) (hC q hq)).mpr hpq
  exact hc.isCoprime

theorem separates_nonzero (C : Finset ℕ) (hC : ∀ p ∈ C, Nat.Prime p)
    {M : ℕ} (hprod : M < ∏ p ∈ C, p)
    {z : ℤ} (hz : z ≠ 0) (hbound : z.natAbs ≤ M) :
    ∃ p ∈ moduli C, ¬p ∣ z := by
  apply Arithmetic.exists_aux_not_dvd_of_prod_bound (moduli C) z
    (moduli_pairwise_coprime C hC) hz
  rw [moduli_product, Int.natAbs_natCast]
  exact hbound.trans_lt hprod

theorem missWeight_bounds (C : Finset ℕ) (z : ℤ) :
    Arithmetic.missWeight (moduli C) z ≤ C.card := by
  unfold Arithmetic.missWeight
  calc
    _ ≤ ∑ _p ∈ moduli C, 1 := by
      apply sum_le_sum
      intro p hp
      split <;> omega
    _ = C.card := by simp [moduli_card]

theorem missWeight_positive (C : Finset ℕ) (hC : ∀ p ∈ C, Nat.Prime p)
    {M : ℕ} (hprod : M < ∏ p ∈ C, p)
    {z : ℤ} (hz : z ≠ 0) (hbound : z.natAbs ≤ M) :
    1 ≤ Arithmetic.missWeight (moduli C) z := by
  obtain ⟨p, hp, hpz⟩ := separates_nonzero C hC hprod hz hbound
  exact Arithmetic.missWeight_pos_of_witness hp hpz

theorem candidate_pool_separates (y M : ℕ)
    (hcard : Nat.log 2 M < (PrimeDensity.candidates y).card)
    {z : ℤ} (hz : z ≠ 0) (hbound : z.natAbs ≤ M) :
    ∃ p ∈ moduli (PrimeDensity.candidates y), ¬p ∣ z := by
  have hprime : ∀ p ∈ PrimeDensity.candidates y, Nat.Prime p :=
    fun p hp => (PrimeDensity.mem_candidates.mp hp).1
  exact separates_nonzero _ hprime (product_gt_of_card _ hprime M hcard) hz hbound

end ThreeSum.Auxiliary
end

section
/-! unit: Submission.ThreeSum.BinarySearch (from Submission/Submission/ThreeSum/BinarySearch.lean) -/

/-!
# Executable binary search with a comparison budget

`upperSearch` finds the first array entry strictly above a query.  Its fuel is
logarithmic, and the proof accounts for the actual branches taken.  Array
accesses here are explicit function calls; a machine realization must still
implement those calls by bounded-address loads.
-/

namespace ThreeSum.BinarySearch

def upperSearch (f : ℕ → ℤ) (x : ℤ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
      if lo < hi then
        let mid := (lo + hi) / 2
        if f mid ≤ x then upperSearch f x fuel (mid + 1) hi
        else upperSearch f x fuel lo mid
      else lo

def comparisons (f : ℕ → ℤ) (x : ℤ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, lo, hi =>
      if lo < hi then
        let mid := (lo + hi) / 2
        1 + if f mid ≤ x then comparisons f x fuel (mid + 1) hi
            else comparisons f x fuel lo mid
      else 0

theorem comparisons_le (f : ℕ → ℤ) (x : ℤ) (fuel lo hi : ℕ) :
    comparisons f x fuel lo hi ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero => simp [comparisons]
  | succ fuel ih =>
      simp only [comparisons]
      split
      · split
        · have h := ih ((lo + hi) / 2 + 1) hi
          omega
        · have h := ih lo ((lo + hi) / 2)
          omega
      · omega

def Partition (f : ℕ → ℤ) (x : ℤ) (n k : ℕ) : Prop :=
  k ≤ n ∧ (∀ i < k, f i ≤ x) ∧ (∀ i, k ≤ i → i < n → x < f i)

theorem upperSearch_correct (f : ℕ → ℤ) (x : ℤ) (n fuel lo hi : ℕ)
    (hsorted : ∀ i j, i ≤ j → j < n → f i ≤ f j)
    (hlo : lo ≤ hi) (hhi : hi ≤ n) (hwidth : hi - lo < 2 ^ fuel)
    (hlower : ∀ i < lo, f i ≤ x)
    (hupper : ∀ i, hi ≤ i → i < n → x < f i) :
    Partition f x n (upperSearch f x fuel lo hi) := by
  induction fuel generalizing lo hi with
  | zero =>
      have heq : lo = hi := by simp only [Nat.pow_zero] at hwidth; omega
      simpa only [Partition, upperSearch, heq] using And.intro hhi (And.intro (heq ▸ hlower) hupper)
  | succ fuel ih =>
      rw [upperSearch]
      split
      · rename_i hlt
        dsimp only
        let mid := (lo + hi) / 2
        have hmidlo : lo ≤ mid := by dsimp [mid]; omega
        have hmidhi : mid < hi := by dsimp [mid]; omega
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow] at hwidth
        by_cases htest : f mid ≤ x
        · rw [if_pos htest]
          apply ih (mid + 1) hi (by omega) hhi
          · dsimp [mid] at *; omega
          · intro i hi'
            exact le_trans (hsorted i mid (by omega) (by omega)) htest
          · exact hupper
        · rw [if_neg htest]
          apply ih lo mid hmidlo (by omega)
          · dsimp [mid] at *; omega
          · exact hlower
          · intro i hmi hin
            exact lt_of_lt_of_le (by omega : x < f mid) (hsorted mid i hmi hin)
      · rename_i hstop
        have heq : lo = hi := by omega
        simpa only [Partition, heq] using And.intro hhi (And.intro (heq ▸ hlower) hupper)

def upperBound (f : ℕ → ℤ) (n : ℕ) (x : ℤ) : ℕ :=
  upperSearch f x (Nat.log 2 n + 1) 0 n

theorem upperBound_correct (f : ℕ → ℤ) (n : ℕ) (x : ℤ)
    (hsorted : ∀ i j, i ≤ j → j < n → f i ≤ f j) :
    Partition f x n (upperBound f n x) := by
  apply upperSearch_correct f x n (Nat.log 2 n + 1) 0 n hsorted (by omega) (by omega)
  · simpa only [Nat.sub_zero] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  · intro i hi; omega
  · intro i hi hin; omega

theorem upperBound_comparisons (f : ℕ → ℤ) (n : ℕ) (x : ℤ) :
    comparisons f x (Nat.log 2 n + 1) 0 n ≤ Nat.log 2 n + 1 :=
  comparisons_le f x _ _ _

/-- Return the interval containing `x`, with no scan through earlier bands. -/
def locate (lo hi : ℕ → ℤ) (n : ℕ) (x : ℤ) : Option ℕ :=
  let k := upperBound lo n x
  if 0 < k then
    if x ≤ hi (k - 1) then some (k - 1) else none
  else none

theorem locate_sound (lo hi : ℕ → ℤ) (n : ℕ) (x : ℤ)
    (hsorted : ∀ i j, i ≤ j → j < n → lo i ≤ lo j)
    {i : ℕ} (h : locate lo hi n x = some i) :
    i < n ∧ lo i ≤ x ∧ x ≤ hi i := by
  have hp := upperBound_correct lo n x hsorted
  rcases hp with ⟨hkn, hpre, hpost⟩
  unfold locate at h
  dsimp only at h
  split at h
  · rename_i hk
    split at h
    · rename_i hxh
      have heq : upperBound lo n x - 1 = i := Option.some.inj h
      subst i
      exact ⟨by omega, hpre _ (by omega), hxh⟩
    · cases h
  · cases h

theorem locate_complete (lo hi : ℕ → ℤ) (n : ℕ) (x : ℤ)
    (hsorted : ∀ i j, i ≤ j → j < n → lo i ≤ lo j)
    (hseparated : ∀ i j, i < j → j < n → hi i < lo j)
    {i : ℕ} (hin : i < n) (hil : lo i ≤ x) (hih : x ≤ hi i) :
    locate lo hi n x = some i := by
  have hp := upperBound_correct lo n x hsorted
  rcases hp with ⟨hkn, hpre, hpost⟩
  have hik : i < upperBound lo n x := by
    by_contra hh
    have hh' := hpost i (by omega) hin
    omega
  have heq : upperBound lo n x = i + 1 := by
    by_contra hh
    have hnext : i + 1 < upperBound lo n x := by omega
    have hnl := hpre (i + 1) hnext
    have hnh := hseparated i (i + 1) (by omega) (by omega)
    omega
  simp [locate, heq, hih]

end ThreeSum.BinarySearch
end

section
/-! unit: Submission.ThreeSum.LightPascal (from Submission/Submission/ThreeSum/LightPascal.lean) -/

/-!
# A rectangular Pascal table in the benchmark language

Every coefficient is built once by addition from the preceding row.
The row-major representation supports one multiplication and two additions
per later lookup. No recursive binomial-coefficient evaluation is used.
-/

namespace ThreeSum.LightPascal

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

def tableSize (L : ℕ) : ℕ := (L+1)^2

def Table (μ : ℕ → ℤ) (dst L : ℕ) : Prop :=
  ∀ i ≤ L, ∀ j ≤ L, μ (dst + i*(L+1) + j) = (i.choose j : ℤ)

def rowBody (pLinear : ℕ) : Stmt :=
  (Stmt.seq (
  .call pLinear [v 0, (Expr.op Op.add ( v 0 ) ( k 1)), (Expr.op Op.add ( v 1 ) ( k 1)), v 2, k 1] 3 ) (
  .store (v 1) (k 1)
))

def rowTime (L : ℕ) : ℕ := LightArray.linearTime L + 20

theorem row_meets {pRow pLinear : ℕ}
    (hrow : P[pRow]? = some (rowBody pLinear))
    (hlinear : P[pLinear]? = some LightArray.linearBody)
    {μ : ℕ → ℤ} {src dst L i : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hsrc : src+(L+1) ≤ lim.space) (hdst : dst+(L+1) ≤ lim.space)
    (hsep : Apart src (L+1) dst (L+1)) (hi : i ≤ L)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalues : ∀ j ≤ L, μ (src+j) = (i.choose j : ℤ)) :
    Meets lim P pRow d [src,dst,L] μ (rowTime L) fun _ μ' =>
      (∀ j ≤ L, μ' (dst+j) = ((i+1).choose j : ℤ)) ∧
        SameOutside μ μ' dst (L+1) := by
  have hb (j : ℕ) : i.choose j ≤ 2^L :=
    (Nat.choose_le_two_pow i j).trans (Nat.pow_le_pow_right (by decide) hi)
  have hbound (j : ℕ) (hj : j ≤ L) : |μ (src+j)| ≤ ((2^L : ℕ) : ℤ) := by
    rw [hvalues j hj, abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast hb j
  have htwice : 2*((2^L : ℕ) : ℤ) ≤ lim.word := by
    simpa only [pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_comm] using hword
  have hcall := LightArray.linear_bounded_meets (d := d+1) (μ := μ)
    (srcA := src) (srcB := src+1) (dst := dst+1) (n := L) (U := 2^L) (c := 1)
    hlinear hw (by omega) (by omega) (by omega)
    (Or.inr (by omega)) (Or.inr (by omega)) (by norm_num) htwice (by
      intro j hj
      refine ⟨hbound j (by omega), ?_⟩
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hbound (j+1) (by omega))
  apply Meets.of_body hrow
  unfold rowBody rowTime
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro _ μ₁ ⟨hadded,hkept⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst 1 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightArray.linearTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨?_, ?_⟩
  · intro j hj
    cases j with
    | zero => simp
    | succ j =>
      change Function.update μ₁ dst 1 (dst+(j+1)) = _
      rw [Function.update_of_ne (by omega)]
      have hjL : j < L := by omega
      have hh := hadded j hjL
      rw [hvalues j (by omega), show src+1+j=src+(j+1) by omega,
        hvalues (j+1) (by omega), one_mul] at hh
      simpa only [Nat.add_assoc, Nat.add_comm 1 j, Nat.choose_succ_succ,
        Nat.cast_add] using hh
  · intro a ha
    change Function.update μ₁ dst 1 a = _
    rw [Function.update_of_ne (by omega)]
    exact hkept a (by omega)

def buildBody (pFill pRow : ℕ) : Stmt :=
  (Stmt.seq (
  .set 2 ((Expr.op Op.add (v 1 ) ( k 1))) ) (Stmt.seq (
  .call pFill [v 0,v 2,k 0] 4 ) (Stmt.seq (
  .store (v 0) (k 1) ) (
  .for 3 (v 1) (
    .call pRow [(Expr.op Op.add (v 0 ) ( (Expr.op Op.mul (v 3 ) ( v 2)))),
      (Expr.op Op.add (
      v 0 ) ( (Expr.op Op.mul (((Expr.op Op.add (v 3 ) ( k 1))) ) ( v 2)))), v 1] 4)
))))

def buildTime (L : ℕ) : ℕ := fillTime (L+1) + L*(rowTime L+100)+100

def Inv (μ : ℕ → ℤ) (dst L i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [dst,L,L+1,i,r],μ'⟩ ∧
    (∀ a ≤ i, ∀ j ≤ L, μ' (dst+a*(L+1)+j) = (a.choose j : ℤ)) ∧
      SameOutside μ μ' dst (tableSize L)

theorem build_meets {pBuild pFill pRow pLinear : ℕ}
    (hbuild : P[pBuild]? = some (buildBody pFill pRow))
    (hfill : P[pFill]? = some fillBody)
    (hrow : P[pRow]? = some (rowBody pLinear))
    (hlinear : P[pLinear]? = some LightArray.linearBody)
    {μ : ℕ → ℤ} {dst L : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hspace : dst+tableSize L ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P pBuild d [dst,L] μ (buildTime L) fun _ μ' =>
      Table μ' dst L ∧ SameOutside μ μ' dst (tableSize L) := by
  have hsize : L+1 ≤ tableSize L := by unfold tableSize; nlinarith
  have hfirst : dst+(L+1) ≤ lim.space := by omega
  apply Meets.of_body hbuild
  unfold buildBody buildTime
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (L+1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rowTime, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [rowTime, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rowTime, LightArray.linearTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((fill_meets (d := d+1) hfill (μ := μ) (dst := dst) (n := L+1) (x := 0) hw hfirst) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (fill_meets (d := d+1) hfill (μ := μ) (dst := dst) (n := L+1) (x := 0) hw hfirst) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rowTime, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [rowTime, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rowTime, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro res μ₁ ⟨hzero,hkept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst 1 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rowTime, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [rowTime, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rowTime, LightArray.linearTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  let μ₂ := Function.update μ₁ dst 1
  refine Ends.for (Inv μ dst L) L (rowTime L+50) ?start ?round ?done ?bound
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rowTime, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [rowTime, LightArray.linearTime] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨res,μ₂,?_,?_,?_⟩
    · simp [μ₂, update_frame_setLocal]
    · intro a ha j hj
      have haz : a=0 := by omega
      subst a
      simp only [Nat.zero_mul, Nat.add_zero]
      by_cases hjz : j=0
      · subst j
        simp [μ₂]
      · rw [show μ₂ (dst+j) = μ₁ (dst+j) by
          exact Function.update_of_ne (by omega) _ _]
        have hh := hzero j (by simp; omega)
        simpa only [List.getElem_replicate,
          Nat.choose_eq_zero_of_lt (show 0 < j by omega), Nat.cast_zero] using hh
    · intro a ha
      rw [show μ₂ a = μ₁ a by exact Function.update_of_ne (by omega) _ _]
      exact hkept₁ a (by omega)
  case round =>
    rintro i _ hi _ ⟨r,μ',rfl,htable,hkept⟩
    have hrowBound : (i+2)*(L+1) ≤ tableSize L := by
      have hm := Nat.mul_le_mul_right (L+1) (show i+2 ≤ L+1 by omega)
      simpa only [tableSize, pow_two] using hm
    have hlow : 0 ≤ i*(L+1) := Nat.zero_le _
    have hnext : (i+1)*(L+1) = i*(L+1)+(L+1) := by ring
    have hlast : (i+2)*(L+1) = (i+1)*(L+1)+(L+1) := by ring
    have hcastI : (i : ℤ)*((L : ℤ)+1) = ((i*(L+1) : ℕ) : ℤ) := by push_cast; rfl
    have hcastNext : ((i : ℤ)+1)*((L : ℤ)+1) = (((i+1)*(L+1) : ℕ) : ℤ) := by
      push_cast
      rfl
    have hcall := row_meets (d := d+1) (μ := μ') (src := dst+i*(L+1))
      (dst := dst+(i+1)*(L+1)) (L := L) (i := i)
      hrow hlinear hw hd (by omega) (by omega) (by left; omega) (by omega)
      hword (htable i le_rfl)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rowTime, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [rowTime, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rowTime, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro resNew μ₃ ⟨hnew,hkept₂⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp, resNew,μ₃,by simp [update_frame_setLocal],?_,?_⟩
    · intro a ha j hj
      by_cases hai : a=i+1
      · subst a
        exact hnew j hj
      · have hai' : a ≤ i := by omega
        have hmul := Nat.mul_le_mul_right (L+1) hai'
        rw [hkept₂ _ (by omega)]
        exact htable a hai' j hj
    · intro a ha
      exact (hkept₂ a (by omega)).trans (hkept a ha)
  case done =>
    rintro _ _ ⟨r,μ',rfl,htable,hkept⟩
    exact ⟨htable,hkept⟩
  case bound =>
    rintro i _ _ _ ⟨r,μ',rfl,_,_⟩
    simp

theorem buildTime_bound (L : ℕ) : buildTime L ≤ 1000*(L+1)^2 := by
  unfold buildTime rowTime LightArray.linearTime
  simp only [fillTime]
  nlinarith

end ThreeSum.LightPascal
end

section
/-! unit: Submission.ThreeSum.SubsetAddress (from Submission/Submission/ThreeSum/SubsetAddress.lean) -/

/-!
# Compact addresses for bounded-cardinality bit masks

Both ranking and enumeration recurse on the highest available bit. The
enumerator stops immediately when the requested layer is empty. In
particular, it does not enumerate the ambient Boolean cube and filter it.
-/

namespace ThreeSum.SubsetAddress

set_option maxRecDepth 4000

open Finset
open scoped BigOperators

/-- Number of selected bits among the first `L` positions, evaluated by
removing the highest available bit. Its intended domain is `m < 2^L`. -/
def weight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, m => if m < 2 ^ L then weight L m else weight L (m - 2 ^ L) + 1

def IsMask (L k m : ℕ) : Prop := m < 2 ^ L ∧ weight L m = k

instance (L k m : ℕ) : Decidable (IsMask L k m) := by
  unfold IsMask
  infer_instance

private theorem pow_two_succ (L : ℕ) : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by
  rw [pow_succ]
  omega

@[simp] theorem weight_zero (L : ℕ) : weight L 0 = 0 := by
  induction L with
  | zero => rfl
  | succ L ih => simpa [weight, Nat.two_pow_pos] using ih

theorem weight_le_width {L m : ℕ} (hm : m < 2 ^ L) : weight L m ≤ L := by
  induction L generalizing m with
  | zero => simp [weight]
  | succ L ih =>
      rw [pow_two_succ] at hm
      by_cases hc : m < 2 ^ L
      · simpa [weight, hc] using (ih hc).trans (Nat.le_succ L)
      · have hr : m - 2 ^ L < 2 ^ L := by omega
        simpa [weight, hc] using Nat.succ_le_succ (ih hr)

theorem IsMask.le_width {L k m : ℕ} (hm : IsMask L k m) : k ≤ L := by
  rw [← hm.2]
  exact weight_le_width hm.1

theorem weight_eq_zero_iff {L m : ℕ} (hm : m < 2 ^ L) :
    weight L m = 0 ↔ m = 0 := by
  induction L generalizing m with
  | zero =>
      simp only [pow_zero] at hm
      have hz : m = 0 := by omega
      simp [hz, weight]
  | succ L ih =>
      by_cases hc : m < 2 ^ L
      · simpa [weight, hc] using ih hc
      · have hp := Nat.two_pow_pos L
        have hn : m ≠ 0 := by omega
        simp [weight, hc, hn]

@[simp] theorem isMask_zero (L m : ℕ) : IsMask L 0 m ↔ m = 0 := by
  constructor
  · intro hm
    exact (weight_eq_zero_iff hm.1).mp hm.2
  · rintro rfl
    exact ⟨Nat.two_pow_pos L, weight_zero L⟩

theorem IsMask.low {L k m : ℕ} (hm : IsMask (L + 1) k m) (hc : m < 2 ^ L) :
    IsMask L k m := ⟨hc, by simpa [weight, hc] using hm.2⟩

theorem IsMask.high {L k m : ℕ} (hm : IsMask (L + 1) k m) (hc : 2 ^ L ≤ m) :
    0 < k ∧ IsMask L (k - 1) (m - 2 ^ L) := by
  have hb := hm.1
  rw [pow_two_succ] at hb
  have hw := hm.2
  simp only [weight, if_neg (Nat.not_lt.mpr hc)] at hw
  exact ⟨by omega, by constructor <;> omega⟩

theorem IsMask.succ_low {L k m : ℕ} (hm : IsMask L k m) : IsMask (L + 1) k m := by
  have hb := hm.1
  refine ⟨?_, ?_⟩
  · rw [pow_two_succ]
    omega
  · simpa [weight, hm.1] using hm.2

theorem IsMask.succ_high {L k m : ℕ} (hm : IsMask L k m) :
    IsMask (L + 1) (k + 1) (2 ^ L + m) := by
  have hb := hm.1
  refine ⟨?_, ?_⟩
  · rw [pow_two_succ]
    omega
  · have hc : ¬2 ^ L + m < 2 ^ L := by omega
    simpa [weight, hc] using hm.2

/-- Zero-based rank within a fixed-cardinality layer. The table-based
implementation below replaces each binomial coefficient by a lookup. -/
def layerRank : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | L + 1, k, m =>
      if m < 2 ^ L then layerRank L k m
      else L.choose k + layerRank L (k - 1) (m - 2 ^ L)

theorem layerRank_lt {L k m : ℕ} (hm : IsMask L k m) : layerRank L k m < L.choose k := by
  induction L generalizing k m with
  | zero =>
      have hk := hm.le_width
      have : k = 0 := by omega
      simp [this, layerRank]
  | succ L ih =>
      by_cases hc : m < 2 ^ L
      · simpa only [layerRank, if_pos hc] using
          (ih (hm.low hc)).trans_le (Nat.choose_le_succ L k)
      · obtain ⟨hk, hr⟩ := hm.high (Nat.le_of_not_gt hc)
        have hb := ih hr
        rw [layerRank, if_neg hc, Nat.choose_succ_left L k hk]
        omega

theorem layerRank_injective {L k m n : ℕ} (hm : IsMask L k m) (hn : IsMask L k n)
    (he : layerRank L k m = layerRank L k n) : m = n := by
  induction L generalizing k m n with
  | zero =>
      have hm' := hm.1
      have hn' := hn.1
      simp only [pow_zero] at hm' hn'
      omega
  | succ L ih =>
      by_cases hc : m < 2 ^ L <;> by_cases hd : n < 2 ^ L
      · apply ih (hm.low hc) (hn.low hd)
        simpa only [layerRank, if_pos hc, if_pos hd] using he
      · have hb := layerRank_lt (hm.low hc)
        simp only [layerRank, if_pos hc, if_neg hd] at he
        omega
      · have hb := layerRank_lt (hn.low hd)
        simp only [layerRank, if_neg hc, if_pos hd] at he
        omega
      · have hr := (hm.high (Nat.le_of_not_gt hc)).2
        have hs := (hn.high (Nat.le_of_not_gt hd)).2
        have hrest : layerRank L (k - 1) (m - 2 ^ L) =
            layerRank L (k - 1) (n - 2 ^ L) := by
          simpa only [layerRank, if_neg hc, if_neg hd, Nat.add_left_cancel_iff] using he
        have hi := ih hr hs hrest
        omega

/-- Construct every `k`-bit mask once, lower half before upper half. The
guard prevents recursion through empty layers. -/
def enumerateLayer : ℕ → ℕ → List ℕ
  | _, 0 => [0]
  | 0, _ + 1 => []
  | L + 1, k + 1 =>
      if k + 1 ≤ L + 1 then
        enumerateLayer L (k + 1) ++ (enumerateLayer L k).map (fun m => 2 ^ L + m)
      else []

theorem enumerateLayer_length (L k : ℕ) : (enumerateLayer L k).length = L.choose k := by
  induction L generalizing k with
  | zero => cases k <;> simp [enumerateLayer]
  | succ L ih =>
      cases k with
      | zero => simp [enumerateLayer]
      | succ k =>
          by_cases hk : k + 1 ≤ L + 1
          · simp [enumerateLayer, hk, ih, Nat.choose_succ_succ, Nat.add_comm]
          · simp [enumerateLayer, hk, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]

theorem mem_enumerateLayer (L k m : ℕ) : m ∈ enumerateLayer L k ↔ IsMask L k m := by
  induction L generalizing k m with
  | zero =>
      cases k with
      | zero => simp [enumerateLayer]
      | succ k => simp [enumerateLayer, IsMask, weight]
  | succ L ih =>
      cases k with
      | zero => simp [enumerateLayer]
      | succ k =>
          by_cases hk : k + 1 ≤ L + 1
          · simp only [enumerateLayer, if_pos hk, List.mem_append, List.mem_map, ih]
            constructor
            · rintro (hm | ⟨a, ha, rfl⟩)
              · exact hm.succ_low
              · exact ha.succ_high
            · intro hm
              by_cases hc : m < 2 ^ L
              · exact Or.inl (hm.low hc)
              · right
                refine ⟨m - 2 ^ L, ?_, by omega⟩
                simpa only [Nat.add_sub_cancel] using (hm.high (Nat.le_of_not_gt hc)).2
          · have hn : ¬IsMask (L + 1) (k + 1) m := fun hm => hk hm.le_width
            simp [enumerateLayer, hk, hn]

theorem enumerateLayer_nodup (L k : ℕ) : (enumerateLayer L k).Nodup := by
  induction L generalizing k with
  | zero => cases k <;> simp [enumerateLayer]
  | succ L ih =>
      cases k with
      | zero => simp [enumerateLayer]
      | succ k =>
          by_cases hk : k + 1 ≤ L + 1
          · rw [enumerateLayer, if_pos hk]
            apply (ih (k + 1)).append
            · exact (ih k).map (fun _ _ h => Nat.add_left_cancel h)
            · intro m hm hn
              have hb := ((mem_enumerateLayer L (k + 1) m).mp hm).1
              obtain ⟨n, _, he⟩ := List.mem_map.mp hn
              omega
          · simp [enumerateLayer, hk]

/-- The work recurrence charges each recursive invocation, every emitted
upper mask, and every cell copied by the lower-list append. Bit-mask
addition and the guards are individual arithmetic operations. -/
def enumerationWork : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 1
  | L + 1, k + 1 =>
      if k + 1 ≤ L + 1 then
        1 + enumerationWork L (k + 1) + enumerationWork L k +
          (enumerateLayer L (k + 1)).length + (enumerateLayer L k).length
      else 1

theorem enumerationWork_bound (L k : ℕ) :
    enumerationWork L k ≤ (4 * L + 1) * L.choose k + 1 := by
  induction L generalizing k with
  | zero => cases k <;> simp [enumerationWork]
  | succ L ih =>
      cases k with
      | zero => simp [enumerationWork]
      | succ k =>
          by_cases hk : k + 1 ≤ L + 1
          · have hi := ih (k + 1)
            have hj := ih k
            have hp := Nat.choose_pos hk
            rw [Nat.choose_succ_succ] at hp
            simp only [enumerationWork, if_pos hk, enumerateLayer_length,
              Nat.choose_succ_succ]
            nlinarith
          · simp [enumerationWork, hk, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]

/-- Offset of the layer of cardinality `k` within the full cardinality
ordering. -/
def layerOffset (L k : ℕ) : ℕ := ∑ r ∈ Finset.range k, L.choose r

@[simp] theorem layerOffset_zero (L : ℕ) : layerOffset L 0 = 0 := by
  simp [layerOffset]

theorem layerOffset_succ (L k : ℕ) :
    layerOffset L (k + 1) = layerOffset L k + L.choose k := by
  exact Finset.sum_range_succ _ _

theorem layerOffset_mono (L : ℕ) : Monotone (layerOffset L) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [layerOffset_succ]
  omega

def downsetCap (L cut : ℕ) : ℕ := layerOffset L (min cut L + 1)

def downsetRank (L m : ℕ) : ℕ :=
  layerOffset L (weight L m) + layerRank L (weight L m) m

theorem downsetRank_lt {L cut m : ℕ} (hm : m < 2 ^ L) (hk : weight L m ≤ cut) :
    downsetRank L m < downsetCap L cut := by
  have hmask : IsMask L (weight L m) m := ⟨hm, rfl⟩
  have hr := layerRank_lt hmask
  unfold downsetRank downsetCap
  calc
    _ < layerOffset L (weight L m) + L.choose (weight L m) := Nat.add_lt_add_left hr _
    _ = layerOffset L (weight L m + 1) := (layerOffset_succ L _).symm
    _ ≤ _ := layerOffset_mono L (Nat.succ_le_succ (le_min hk hmask.le_width))

private theorem downsetRank_lt_of_weight_lt {L m n : ℕ} (hm : m < 2 ^ L)
    (hk : weight L m < weight L n) : downsetRank L m < downsetRank L n := by
  have hr := layerRank_lt (show IsMask L (weight L m) m from ⟨hm, rfl⟩)
  have ho := layerOffset_mono L hk
  rw [layerOffset_succ] at ho
  unfold downsetRank
  omega

theorem downsetRank_injective {L m n : ℕ} (hm : m < 2 ^ L) (hn : n < 2 ^ L)
    (he : downsetRank L m = downsetRank L n) : m = n := by
  rcases lt_trichotomy (weight L m) (weight L n) with hk | hk | hk
  · have hlt := downsetRank_lt_of_weight_lt hm hk
    omega
  · have hr : layerRank L (weight L m) m = layerRank L (weight L m) n := by
      unfold downsetRank at he
      rw [← hk] at he
      omega
    exact layerRank_injective ⟨hm, rfl⟩ ⟨hn, hk.symm⟩ hr
  · have hlt := downsetRank_lt_of_weight_lt hn hk
    omega

/-- Enumerate consecutive layers by concatenation, with no ambient-cube
enumeration. The public downset enumerator caps the cutoff at the width. -/
def enumerateThrough (L : ℕ) : ℕ → List ℕ
  | 0 => enumerateLayer L 0
  | k + 1 => enumerateThrough L k ++ enumerateLayer L (k + 1)

def enumerateDownset (L cut : ℕ) : List ℕ := enumerateThrough L (min cut L)

theorem enumerateThrough_length (L k : ℕ) :
    (enumerateThrough L k).length = layerOffset L (k + 1) := by
  induction k with
  | zero => simp [enumerateThrough, enumerateLayer_length, layerOffset_succ]
  | succ k ih =>
      rw [enumerateThrough, List.length_append, ih, enumerateLayer_length,
        layerOffset_succ L (k + 1)]

theorem enumerateDownset_length (L cut : ℕ) :
    (enumerateDownset L cut).length = downsetCap L cut :=
  enumerateThrough_length L (min cut L)

theorem mem_enumerateThrough (L k m : ℕ) :
    m ∈ enumerateThrough L k ↔ m < 2 ^ L ∧ weight L m ≤ k := by
  induction k with
  | zero => simp [enumerateThrough, mem_enumerateLayer, IsMask]
  | succ k ih =>
      simp only [enumerateThrough, List.mem_append, ih, mem_enumerateLayer, IsMask]
      omega

theorem mem_enumerateDownset (L cut m : ℕ) :
    m ∈ enumerateDownset L cut ↔ m < 2 ^ L ∧ weight L m ≤ cut := by
  rw [enumerateDownset, mem_enumerateThrough]
  constructor
  · rintro ⟨hm, hk⟩
    exact ⟨hm, hk.trans (min_le_left _ _)⟩
  · rintro ⟨hm, hk⟩
    exact ⟨hm, le_min hk (weight_le_width hm)⟩

theorem enumerateThrough_nodup (L k : ℕ) : (enumerateThrough L k).Nodup := by
  induction k with
  | zero => exact enumerateLayer_nodup L 0
  | succ k ih =>
      apply ih.append (enumerateLayer_nodup L (k + 1))
      intro m hm hn
      have ht := (mem_enumerateThrough L k m).mp hm
      have hk := (mem_enumerateLayer L (k + 1) m).mp hn
      have hw := hk.2
      omega

theorem enumerateDownset_nodup (L cut : ℕ) : (enumerateDownset L cut).Nodup :=
  enumerateThrough_nodup L (min cut L)

def throughWork (L : ℕ) : ℕ → ℕ
  | 0 => enumerationWork L 0
  | k + 1 => throughWork L k + enumerationWork L (k + 1) +
      1 + (enumerateThrough L k).length

theorem throughWork_bound (L k : ℕ) :
    throughWork L k ≤ (4 * L + k + 1) * layerOffset L (k + 1) + 2 * k + 1 := by
  induction k with
  | zero => simp [throughWork, enumerationWork, layerOffset_succ]
  | succ k ih =>
      have hl := enumerationWork_bound L (k + 1)
      simp only [throughWork, enumerateThrough_length]
      rw [layerOffset_succ L (k + 1)]
      nlinarith

def downsetEnumerationWork (L cut : ℕ) : ℕ := throughWork L (min cut L)

theorem downsetEnumerationWork_bound (L cut : ℕ) :
    downsetEnumerationWork L cut ≤ (5 * L + 1) * downsetCap L cut + 2 * L + 1 := by
  have hw := throughWork_bound L (min cut L)
  have hk : min cut L ≤ L := min_le_right _ _
  unfold downsetEnumerationWork downsetCap
  nlinarith

/-- Integer bit mask of a finite set of coordinate positions. -/
def maskOf (s : Finset ℕ) : ℕ := ∑ i ∈ s, 2 ^ i

theorem maskOf_injective : Function.Injective maskOf :=
  Finset.geomSum_injective (by decide)

private theorem subset_range_pred {L : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.range (L + 1)) (hL : L ∉ s) : s ⊆ Finset.range L := by
  intro i hi
  have hb := Finset.mem_range.mp (hs hi)
  have hn : i ≠ L := by rintro rfl; exact hL hi
  exact Finset.mem_range.mpr (by omega)

theorem maskOf_isMask {L : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range L) :
    IsMask L s.card (maskOf s) := by
  induction L generalizing s with
  | zero =>
      have he : s = ∅ := by simpa using hs
      subst s
      simp [maskOf]
  | succ L ih =>
      by_cases hL : L ∈ s
      · have ht : s.erase L ⊆ Finset.range L :=
          subset_range_pred ((Finset.erase_subset L s).trans hs) (Finset.notMem_erase _ _)
        have hm := (ih ht).succ_high
        have hcard : (s.erase L).card + 1 = s.card := Finset.card_erase_add_one hL
        have he : 2 ^ L + maskOf (s.erase L) = maskOf s :=
          Finset.add_sum_erase s (fun i => 2 ^ i) hL
        simpa only [hcard, he] using hm
      · exact (ih (subset_range_pred hs hL)).succ_low

def natPositions {L : ℕ} (s : Finset (Fin L)) : Finset ℕ := s.map Fin.valEmbedding

theorem natPositions_subset {L : ℕ} (s : Finset (Fin L)) :
    natPositions s ⊆ Finset.range L := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  exact Finset.mem_range.mpr j.isLt

@[simp] theorem natPositions_card {L : ℕ} (s : Finset (Fin L)) :
    (natPositions s).card = s.card := Finset.card_map _

theorem natPositions_injective (L : ℕ) :
    Function.Injective (@natPositions L) := Finset.map_injective _

def subsetMask {L : ℕ} (s : Finset (Fin L)) : ℕ := maskOf (natPositions s)

theorem subsetMask_isMask {L : ℕ} (s : Finset (Fin L)) :
    IsMask L s.card (subsetMask s) := by
  simpa only [natPositions_card, subsetMask] using maskOf_isMask (natPositions_subset s)

theorem subsetMask_injective (L : ℕ) : Function.Injective (@subsetMask L) :=
  maskOf_injective.comp (natPositions_injective L)

def subsetRank {L : ℕ} (s : Finset (Fin L)) : ℕ := downsetRank L (subsetMask s)

theorem subsetRank_lt {L cut : ℕ} {s : Finset (Fin L)} (hs : s.card ≤ cut) :
    subsetRank s < downsetCap L cut := by
  have hm := subsetMask_isMask s
  exact downsetRank_lt hm.1 (hm.2.trans_le hs)

theorem subsetRank_injective (L : ℕ) : Function.Injective (@subsetRank L) := by
  intro s t he
  apply subsetMask_injective L
  exact downsetRank_injective (subsetMask_isMask s).1 (subsetMask_isMask t).1 he

theorem subsetMask_mem_enumeration {L cut : ℕ} {s : Finset (Fin L)} (hs : s.card ≤ cut) :
    subsetMask s ∈ enumerateDownset L cut := by
  apply (mem_enumerateDownset L cut _).mpr
  have hm := subsetMask_isMask s
  exact ⟨hm.1, hm.2.trans_le hs⟩

/-- Packing a flagged subset and a canonical free-prefix length into a
single compact table address. -/
def recordAddress {L : ℕ} (flags : Finset (Fin L)) (freeCount : ℕ) : ℕ :=
  subsetRank flags * (L + 1) + freeCount

theorem recordAddress_lt {L cut : ℕ} {flags : Finset (Fin L)} {e : ℕ}
    (hflags : flags.card ≤ cut) (he : e ≤ L) :
    recordAddress flags e < downsetCap L cut * (L + 1) := by
  have hr := subsetRank_lt hflags
  have hp := Nat.mul_le_mul_right (L + 1) hr
  unfold recordAddress
  nlinarith

theorem recordAddress_injective {L : ℕ} {s t : Finset (Fin L)} {e f : ℕ}
    (he : e ≤ L) (hf : f ≤ L) (h : recordAddress s e = recordAddress t f) :
    s = t ∧ e = f := by
  have he' : e < L + 1 := by omega
  have hf' : f < L + 1 := by omega
  have hfree : e = f := by
    have hmod := congrArg (fun x => x % (L + 1)) h
    simpa [recordAddress, Nat.add_mod, Nat.mod_eq_of_lt he', Nat.mod_eq_of_lt hf'] using hmod
  have hmul : subsetRank s * (L + 1) = subsetRank t * (L + 1) := by
    unfold recordAddress at h
    omega
  have hr : subsetRank s = subsetRank t := Nat.eq_of_mul_eq_mul_right (by omega) hmul
  exact ⟨subsetRank_injective L hr, hfree⟩

end ThreeSum.SubsetAddress
end

section
/-! unit: Submission.ThreeSumApsp.Lang.Lib.PowTable (from Submission/Submission/ThreeSumApsp/Lang/Lib/PowTable.lean) -/
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/


/-!
# Tables of powers

powTable(dst, L, b) writes 1, b, b², …, b^(L-1) into the L cells from dst and changes nothing else,
within `powTableTime L` steps (`powTable_meets`).  The list of these powers is `powList b L`.
-/


namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The pure model: the powers 1, b, …, b^(L-1). -/
def powList (b L : ℕ) : List ℤ := (List.range L).map fun j => ((b ^ j : ℕ) : ℤ)

@[simp] theorem length_powList (b L : ℕ) : (powList b L).length = L := by simp [powList]

@[simp] theorem getElem_powList {b L j : ℕ} (h : j < (powList b L).length) :
    (powList b L)[j] = ((b ^ j : ℕ) : ℤ) := by
  simp [powList]

namespace PowTable

/-- The local variables of powTable: the arguments dst, L and b, the exponent j, and the power b^j.
-/
abbrev Dest : ℕ := 0
@[inherit_doc Dest] abbrev Len : ℕ := 1
@[inherit_doc Dest] abbrev Base : ℕ := 2
@[inherit_doc Dest] abbrev Expo : ℕ := 3
@[inherit_doc Dest] abbrev Power : ℕ := 4

end PowTable

open PowTable

/-- One round: dst[j] := p; p := p * b. -/
def powTableRound : Stmt :=
  (Stmt.seq (
  .store ((Expr.op Op.add (v Dest ) ( v Expo))) (v Power) ) (
  .set Power ((Expr.op Op.mul (v Power ) ( v Base)))
))

/-- powTable(dst, L, b): p := 1; for j < L: dst[j] := p; p := p * b. -/
def powTableBody : Stmt :=
  (Stmt.seq (
  .set Power (k 1) ) (
  .for Expo (v Len) powTableRound
))

/-- The time of powTable. -/
def powTableTime (L : ℕ) : ℕ := 17 * L + 8

/-- The state before round j: p = b^j, the first j cells hold the powers up to b^(j-1), and no cell
outside the L cells from dst has changed.  The list t holds the local variables after the five of
powTable. -/
def PowTable.Filled (μ : ℕ → ℤ) (dst L b : ℕ) (t : List ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ μ' : ℕ → ℤ, σ = ⟨frame (dst :: L :: b :: j :: ((b ^ j : ℕ) : ℤ) :: t), μ'⟩ ∧
    (∀ i < j, μ' (dst + i) = ((b ^ i : ℕ) : ℤ)) ∧ SameOutside μ μ' dst L

/-- The body of powTable writes the powers of b and changes nothing else, whatever its local
variables hold apart from the three arguments. -/
theorem powTable_ends {μ : ℕ → ℤ} {dst L b : ℕ} (e p : ℤ) (t : List ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdst : dst + L ≤ lim.space)
    (hpow : ∀ j ≤ L, ((b ^ j : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d powTableBody ⟨frame (dst :: L :: b :: e :: p :: t), μ⟩ (powTableTime L) fun σ' =>
      Seg σ'.mem dst (powList b L) ∧ SameOutside μ σ'.mem dst L := by
  have h1 : (1 : ℤ) ≤ lim.word := by simpa using hpow 0 (Nat.zero_le _)
  unfold powTableBody powTableTime
  -- p := 1
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 1 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  -- for j < L
  refine Ends.for (Filled μ dst L b t) L powTableRound.blockCost ?start ?round ?done ?bound
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableRound, ]; first | omega | (ring_nf; omega)) | omega | (simp [powTableRound] <;> first | omega | (ring_nf; omega))))
  case start => exact ⟨μ, by simp [update_frame_setLocal], fun i hi => absurd hi (by omega), .refl⟩
  case bound =>
    rintro j _ - - ⟨μ', rfl, -⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case done =>
    rintro _ - ⟨μ', rfl, powers, same⟩
    exact ⟨fun i hi => by rw [getElem_powList]; exact powers i (by simpa using hi), same⟩
  case round =>
    rintro j _ hj - ⟨μ', rfl, powers, same⟩
    have hfits : (b : ℤ) ^ (j + 1) ≤ lim.word := by exact_mod_cast hpow (j + 1) (by omega)
    have hnonneg : 0 ≤ (b : ℤ) ^ (j + 1) := by positivity
    unfold powTableRound
    -- dst[j] := p
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst + j) (b ^ j : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    -- p := p * b
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (b ^ (j + 1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ← pow_succ, ]; first | omega | (ring_nf; omega)) | omega | (simp [← pow_succ] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, ← pow_succ] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp, Function.update μ' (dst + j) (b ^ j : ℕ), by simp [update_frame_setLocal],
      fun i hi => ?_, by ((try refine SameOn.cell ?_) <;> intro x hx <;> (first | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | (simp [] at hx; (repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; fail "The cell x may have changed.")))⟩
    obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
    · rw [Function.update_of_ne (by omega)]
      exact powers i hi
    · exact Function.update_self ..

/-- **powTable(dst, L, b)** writes the powers 1, b, …, b^(L-1) into the L cells from dst and changes
nothing else. -/
theorem powTable_meets {p : ℕ} (hp : P[p]? = some powTableBody) {μ : ℕ → ℤ} {dst L b : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hdst : dst + L ≤ lim.space)
    (hpow : ∀ j ≤ L, ((b ^ j : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(dst : ℤ), L, b] μ (powTableTime L) fun _ μ' =>
      Seg μ' dst (powList b L) ∧ SameOutside μ μ' dst L :=
  -- the local variables that are no arguments hold 0
  .of_body hp (frame_append_zeros [(dst : ℤ), L, b] 2 ▸ powTable_ends 0 0 [] hw hdst hpow)

end Light
end

section
/-! unit: Submission.ThreeSum.LightSubsetAddress (from Submission/Submission/ThreeSum/LightSubsetAddress.lean) -/

/-!
# Machine evaluation of compact subset addresses

The current width decreases by one in each recursive call. Its highest
power of two is read from a table, so neither division nor a loop proportional
to the numeric bit-mask value occurs. Pascal coefficients are single reads
from the constructed rectangular table.
-/

namespace ThreeSum.LightSubsetAddress

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal

variable {lim : Limits} {P : Program}

def Powers (μ : ℕ → ℤ) (base W : ℕ) : Prop :=
  ∀ i ≤ W, μ (base+i) = ((2^i : ℕ) : ℤ)

theorem powers_of_segment {μ : ℕ → ℤ} {base W : ℕ}
    (h : Seg μ base (powList 2 (W+1))) : Powers μ base W := by
  intro i hi
  have hs := h i (by simp; omega)
  simpa only [getElem_powList] using hs

theorem cell_offset_lt {W i j : ℕ} (hi : i ≤ W) (hj : j ≤ W) :
    i*(W+1)+j < tableSize W := by
  have hm := Nat.mul_le_mul_right (W+1) hi
  unfold tableSize
  nlinarith

/-- Arguments: remaining width, cardinality, mask, original width,
Pascal table, and power table. The seventh local stores the next bit index.
The return value replaces the first argument. -/
def rankBody (pSelf : ℕ) : Stmt :=
  .ite ((Cond.lt (k 0 ) ( v 0)))
    ((Stmt.seq (.set 6 ((Expr.op Op.sub (v 0 ) ( k 1))) ) (
      .ite ((Cond.lt (v 2 ) ( M ((Expr.op Op.add (v 5 ) ( v 6))))))
        (.call pSelf [v 6,v 1,v 2,v 3,v 4,v 5] 0)
        ((Stmt.seq (.call pSelf [v 6,(Expr.op Op.sub (v 1 ) ( k 1)),(Expr.op Op.sub (v 2 ) ( M ((Expr.op Op.add (v 5 ) ( v 6))))),v 3,v 4,v 5] 0 ) (
          .set 0 ((Expr.op Op.add (v 0 ) ( M ((Expr.op Op.add (Expr.op Op.add (v 4 ) ( (Expr.op Op.mul (v 6 ) ( ((Expr.op Op.add (v 3 ) ( k 1))))) )) ( v 1))))))))))))
    (.set 0 (k 0))

def rankTime (L : ℕ) : ℕ := 100*L+30

theorem rank_meets {pRank W table powers : ℕ}
    (hprog : P[pRank]? = some (rankBody pRank)) (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (htspace : table+tableSize W ≤ lim.space)
    (hpspace : powers+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (htable : Table μ table W) (hpowers : Powers μ powers W) :
    ∀ L k m : ℕ, L ≤ W → IsMask L k m →
      ∀ d, d+L ≤ lim.depth →
      Meets lim P pRank d [L,k,m,W,table,powers] μ (rankTime L)
        (fun r μ' => r = (layerRank L k m : ℤ) ∧ μ' = μ) := by
  have hpowW : ((2^W : ℕ) : ℤ) ≤ lim.word := by
    have hh : (2^W : ℕ) ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hhZ : ((2^W : ℕ) : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ) := by exact_mod_cast hh
    exact hhZ.trans hword
  have hwidth : W < lim.space := by omega
  intro L
  induction L with
  | zero =>
    intro k m hL hm d hd
    have hk : k=0 := by have := hm.le_width; omega
    have hmask : m=0 := by have := hm.1; simp only [pow_zero] at this; omega
    subst k
    subst m
    apply Meets.of_body hprog
    unfold rankBody rankTime
    refine Ends.iteLast (fun h => False.elim (by simpa using h)) (fun _ => ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,rfl⟩
  | succ L ih =>
    intro k m hL hm d hd
    have hLW : L ≤ W := by omega
    have hkW : k ≤ W := hm.le_width.trans hL
    have hpowBound : (2^L : ℕ) ≤ 2^W := Nat.pow_le_pow_right (by decide) hLW
    have hmaskBound : m < 2^W := hm.1.trans_le (Nat.pow_le_pow_right (by decide) hL)
    have hmaskZ : (m : ℤ) < ((2^W : ℕ) : ℤ) := by exact_mod_cast hmaskBound
    have hpowZ : ((2^L : ℕ) : ℤ) ≤ lim.word := by
      have hh : ((2^L : ℕ) : ℤ) ≤ ((2^W : ℕ) : ℤ) := by exact_mod_cast hpowBound
      exact hh.trans hpowW
    have hpRead := hpowers L hLW
    have hpNonneg : (0 : ℤ) ≤ μ (powers+L) := by
      rw [hpRead]
      exact Int.natCast_nonneg _
    have htRead := htable L hLW k hkW
    have haddr : table+L*(W+1)+k < lim.space := by
      have hh := cell_offset_lt hLW hkW
      omega
    have hcast : (L : ℤ)*((W : ℤ)+1) = ((L*(W+1) : ℕ) : ℤ) := by
      push_cast
      rfl
    have haddrEq : ((table : ℤ)+(L : ℤ)*((W : ℤ)+1)+(k : ℤ)).toNat =
        table+L*(W+1)+k := by
      have he : (table : ℤ)+(L : ℤ)*((W : ℤ)+1)+(k : ℤ) =
          ((table+L*(W+1)+k : ℕ) : ℤ) := by push_cast; rfl
      rw [he, Int.toNat_natCast]
    have htReadZ : μ (((table : ℤ)+(L : ℤ)*((W : ℤ)+1)+(k : ℤ)).toNat) =
        (L.choose k : ℤ) := by rw [haddrEq, htRead]
    apply Meets.of_body hprog
    unfold rankBody rankTime
    refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simpa using h))
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((m : ℤ) < μ (powers+L)) (fun hloZ => ?_) (fun hhiZ => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rankTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [rankTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rankTime] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have hlo : m < 2^L := by rw [hpRead] at hloZ; exact_mod_cast hloZ
      have hchild := ih k m hLW (hm.low hlo) (d+1) (by omega)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hchild _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hchild ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rankTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [rankTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rankTime] <;> omega)
      on_goal -1 => (rintro res μ₁ ⟨hres,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
      subst μ₁
      exact ⟨by simpa [layerRank,hlo] using hres,rfl⟩
    · have hhi : ¬m < 2^L := by
        intro hh
        apply hhiZ
        rw [hpRead]
        exact_mod_cast hh
      obtain ⟨hkpos,hchildMask⟩ := hm.high (Nat.le_of_not_gt hhi)
      have hchild := ih (k-1) (m-2^L) hLW hchildMask (d+1) (by omega)
      have hrank := (layerRank_lt hm).trans_le
        ((Nat.choose_le_two_pow (L+1) k).trans (Nat.pow_le_pow_right (by decide) hL))
      rw [layerRank, if_neg hhi] at hrank
      have hrankZ : ((L.choose k + layerRank L (k-1) (m-2^L) : ℕ) : ℤ) <
          ((2^W : ℕ) : ℤ) := by exact_mod_cast hrank
      have hchooseNonneg : (0 : ℤ) ≤ (L.choose k : ℤ) := Int.natCast_nonneg _
      have hrestNonneg : (0 : ℤ) ≤ (layerRank L (k-1) (m-2^L) : ℤ) := Int.natCast_nonneg _
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hchild _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hchild ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rankTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [rankTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rankTime] <;> omega)
      on_goal -1 => (rintro res μ₁ ⟨hres,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
      subst μ₁
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((L.choose k + layerRank L (k-1) (m-2^L) : ℕ)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hres, htReadZ, rankTime, Nat.add_comm, ]; first | omega | (ring_nf; omega)) | omega | (simp [hres, htReadZ, rankTime, Nat.add_comm] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hres, htReadZ, rankTime, Nat.add_comm] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [layerRank,hhi],rfl⟩

def rankProgram : Program := [rankBody 0]

theorem rankProgram_meets {W table powers L k m d : ℕ} (μ : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (htspace : table+tableSize W ≤ lim.space)
    (hpspace : powers+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (htable : Table μ table W) (hpowers : Powers μ powers W)
    (hL : L ≤ W) (hm : IsMask L k m) (hd : d+L ≤ lim.depth) :
    Meets lim rankProgram 0 d [L,k,m,W,table,powers] μ (rankTime L)
      (fun r μ' => r = (layerRank L k m : ℤ) ∧ μ' = μ) :=
  rank_meets rfl μ hw htspace hpspace hword htable hpowers L k m hL hm d hd

end ThreeSum.LightSubsetAddress
end

section
/-! unit: Submission.ThreeSum.LightBandLookup (from Submission/Submission/ThreeSum/LightBandLookup.lean) -/

/-!
# Division-free binary interval lookup in actual machine notation

The search descends a constructed powers-of-two table and extends a known
prefix by one power at a time. Every tested endpoint is an explicit bounded
memory load. Neither natural-number division nor a function-valued memory
oracle is a machine operation. `search_meets` identifies its returned prefix
with any valid sorted partition, and hence with `BinarySearch.upperBound`.
-/

namespace ThreeSum.LightBandLookup

open Light ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

/-- Arguments: lower-endpoint base, length, query, powers base, remaining
width, accepted prefix. Locals 6 and 7 hold the next bit and candidate. -/
def searchBody (pSelf : ℕ) : Stmt :=
  .ite ((Cond.lt (k 0 ) ( v 4)))
    ((Stmt.seq (.set 6 ((Expr.op Op.sub (v 4 ) ( k 1))) ) (Stmt.seq (
      .set 7 ((Expr.op Op.add (v 5 ) ( M ((Expr.op Op.add (v 3 ) ( v 6)))))) ) (
      .ite ((Cond.le (v 7 ) ( v 1)))
        (.ite ((Cond.lt (v 2 ) ( M ((Expr.op Op.add (v 0 ) ( (Expr.op Op.sub (v 7 ) ( k 1))))))))
          (.call pSelf [v 0,v 1,v 2,v 3,v 6,v 5] 0)
          (.call pSelf [v 0,v 1,v 2,v 3,v 6,v 7] 0))
        (.call pSelf [v 0,v 1,v 2,v 3,v 6,v 5] 0)))))
    (.set 0 (v 5))

def searchTime (L : ℕ) : ℕ := 120*L+30

theorem search_meets {pSearch a n powers W : ℕ} {x : ℤ}
    (hprog : P[pSearch]? = some (searchBody pSearch))
    (μ : ℕ → ℤ) (f : ℕ → ℤ) (K : ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+n ≤ lim.space) (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((n+2^(W+1)+16 : ℕ) : ℤ) ≤ lim.word)
    (hread : ∀ i < n, μ (a+i) = f i)
    (hpowers : Powers μ powers W)
    (hpart : BinarySearch.Partition f x n K) :
    ∀ L k : ℕ, L ≤ W → k ≤ K → K < k+2^L →
      ∀ d, d+L ≤ lim.depth →
      Meets lim P pSearch d [a,n,x,powers,L,k] μ (searchTime L)
        (fun r μ' => r = (K : ℤ) ∧ μ' = μ) := by
  obtain ⟨hKn,hpre,hpost⟩ := hpart
  have hnWord : (n : ℤ) ≤ lim.word := by
    exact (Int.ofNat_le.mpr (by omega : n ≤ lim.space)).trans hw
  intro L
  induction L with
  | zero =>
      intro k hL hk hgap d hd
      have heq : k = K := by simp only [Nat.pow_zero] at hgap; omega
      apply Meets.of_body hprog
      unfold searchBody searchTime
      refine Ends.iteLast (fun h => False.elim (by simp at h)) (fun _ => ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [heq],rfl⟩
  | succ L ih =>
      intro k hL hk hgap d hd
      have hLW : L ≤ W := by omega
      have hpower := hpowers L hLW
      have hpPos : 0 < (2 : ℕ)^L := Nat.two_pow_pos _
      have hpLe : 2^L ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmidWord : ((k+2^L : ℕ) : ℤ) ≤ lim.word := by
        exact (Int.ofNat_le.mpr (by omega : k+2^L ≤ n+2^(W+1)+16)).trans hword
      have hmidCast : (k : ℤ)+μ (powers+L) = ((k+2^L : ℕ) : ℤ) := by
        rw [hpower]
        push_cast
        rfl
      have hpowerNonneg : (0 : ℤ) ≤ μ (powers+L) := by
        rw [hpower]
        exact Int.natCast_nonneg _
      have hpowerWord : μ (powers+L) ≤ lim.word := by
        rw [hpower]
        exact (Int.ofNat_le.mpr (by omega : 2^L ≤ n+2^(W+1)+16)).trans hword
      have hmidNonneg : (0 : ℤ) ≤ (k : ℤ)+μ (powers+L) := by omega
      have hmidBound : (k : ℤ)+μ (powers+L) ≤ lim.word := by
        rw [hmidCast]
        exact hmidWord
      have hpowerIntNonneg : (0 : ℤ) ≤ (2 : ℤ)^L := by positivity
      have hmidIntBound : (k : ℤ)+(2 : ℤ)^L ≤ lim.word := by exact_mod_cast hmidWord
      have hdouble : 2^(L+1) = 2^L+2^L := by ring
      rw [hdouble] at hgap
      apply Meets.of_body hprog
      unfold searchBody searchTime
      refine Ends.iteLast (fun _ => ?_) (fun h => False.elim (by simp at h))
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, searchTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (k+2^L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmidCast, searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmidCast, searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmidCast, searchTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen (((k+2^L : ℕ) : ℤ) ≤ (n : ℤ)) (fun hmnZ => ?_) (fun hmnZ => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, searchTime] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      · have hmn : k+2^L ≤ n := by exact_mod_cast hmnZ
        have hmRead := hread (k+2^L-1) (by omega)
        have hmAddr : (a : ℤ)+((k+2^L : ℕ) : ℤ)-1 =
            ((a+(k+2^L-1) : ℕ) : ℤ) := by omega
        have hmNat : ((a : ℤ)+((k+2^L : ℕ) : ℤ)-1).toNat =
            a+(k+2^L-1) := by rw [hmAddr,Int.toNat_natCast]
        have hmNat' : ((a : ℤ)+((k : ℤ)+(2 : ℤ)^L)-1).toNat =
            a+(k+2^L-1) := by simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using hmNat
        have hmIntBound : (a : ℤ)+((k : ℤ)+(2 : ℤ)^L) ≤ lim.word := by
          have hn : a+(k+2^L) ≤ lim.space := by omega
          exact (by exact_mod_cast hn : (a : ℤ)+((k : ℤ)+(2 : ℤ)^L) ≤ (lim.space : ℤ)).trans hw
        have hmIntLower : 1 ≤ (a : ℤ)+((k : ℤ)+(2 : ℤ)^L) := by
          have hp : 0 < (2 : ℤ)^L := by positivity
          omega
        have hmIntSpace : (a : ℤ)+((k : ℤ)+(2 : ℤ)^L) ≤ (lim.space : ℤ) := by
          exact_mod_cast (show a+(k+2^L) ≤ lim.space by omega)
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen (x < f (k+2^L-1)) (fun htest => ?_) (fun htest => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmNat', hmRead, searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmNat', hmRead, searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); (try simp [Limits.Addr, abs_le, -abs_mul, searchTime]) <;> ((try (simp only [show ((a : ℤ) + ((k : ℤ)+(2 : ℤ)^L - 1)) = (((a : ℤ) + ((k : ℤ)+(2 : ℤ)^L)) - 1) from by ring, hmNat', hmRead, searchTime]; constructor <;> constructor <;> omega)) <;> try omega))
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
        · have hkm : K < k+2^L := by
            by_contra h
            have hh := hpre (k+2^L-1) (by omega)
            omega
          (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((ih k hLW hk hkm (d+1) (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (ih k hLW hk hkm (d+1) (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, searchTime] <;> omega)
      on_goal -1 => (rintro r μ' ⟨hr,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
          exact ⟨hr,hmem⟩
        · have hmk : k+2^L ≤ K := by
            by_contra h
            exact htest (hpost (k+2^L-1) (by omega) (by omega))
          (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((ih (k+2^L) hLW hmk (by omega) (d+1) (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (ih (k+2^L) hLW hmk (by omega) (d+1) (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, searchTime] <;> omega)
      on_goal -1 => (rintro r μ' ⟨hr,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
          exact ⟨hr,hmem⟩
      · have hkm : K < k+2^L := by omega
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((ih k hLW hk hkm (d+1) (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (ih k hLW hk hkm (d+1) (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, searchTime] <;> omega)
      on_goal -1 => (rintro r μ' ⟨hr,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
        exact ⟨hr,hmem⟩

/-- `0` represents a miss; `i+1` represents interval number `i`. -/
def result (lo hi : ℕ → ℤ) (n : ℕ) (x : ℤ) : ℕ :=
  ((BinarySearch.locate lo hi n x).map Nat.succ).getD 0

theorem result_le (lo hi : ℕ → ℤ) (n : ℕ) (x : ℤ)
    (hsorted : ∀ i j, i ≤ j → j < n → lo i ≤ lo j) : result lo hi n x ≤ n := by
  unfold result
  cases h : BinarySearch.locate lo hi n x with
  | none => simp
  | some i =>
      have hh := BinarySearch.locate_sound lo hi n x hsorted h
      simp only [Option.map_some,Option.getD_some]
      omega

/-- Arguments: lower base, upper base, size, query, powers base, width. -/
def body (pSearch : ℕ) : Stmt :=
  (Stmt.seq (
  .call pSearch [v 0,v 2,v 3,v 4,v 5,k 0] 6 ) (
  .ite ((Cond.lt (k 0 ) ( v 6)))
    (.ite ((Cond.lt (M ((Expr.op Op.add (v 1 ) ( (Expr.op Op.sub (v 6 ) ( k 1))))) ) ( v 3)))
      (.set 0 (k 0)) (.set 0 (v 6)))
    (.set 0 (k 0))
))

def time (L : ℕ) : ℕ := searchTime L+100

theorem meets {pMain pSearch a b n powers W L d : ℕ} {x : ℤ}
    (hmain : P[pMain]? = some (body pSearch))
    (hsearch : P[pSearch]? = some (searchBody pSearch))
    (μ : ℕ → ℤ) (lo hi : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+n ≤ lim.space) (hb : b+n ≤ lim.space)
    (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((n+2^(W+1)+16 : ℕ) : ℤ) ≤ lim.word)
    (hreadLo : ∀ i < n, μ (a+i) = lo i)
    (hreadHi : ∀ i < n, μ (b+i) = hi i)
    (hpowers : Powers μ powers W)
    (hsorted : ∀ i j, i ≤ j → j < n → lo i ≤ lo j)
    (hL : L ≤ W) (hn : n < 2^L) (hd : d+L+1 ≤ lim.depth) :
    Meets lim P pMain d [a,b,n,x,powers,L] μ (time L)
      (fun r μ' => r = (result lo hi n x : ℤ) ∧ μ' = μ) := by
  have hpart := BinarySearch.upperBound_correct lo n x hsorted
  have hkn := hpart.1
  have hcall := search_meets hsearch μ lo (BinarySearch.upperBound lo n x)
    hw ha hspace hword hreadLo hpowers hpart L 0 hL (by omega) (by omega)
    (d+1) (by omega)
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, searchTime] <;> omega)
      on_goal -1 => (rintro count μ' ⟨hcount,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ'
  subst count
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((0 : ℤ) < (BinarySearch.upperBound lo n x : ℤ)) (fun hkZ => ?_) (fun hkZ => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, searchTime] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
  · have hk : 0 < BinarySearch.upperBound lo n x := by exact_mod_cast hkZ
    have hread := hreadHi (BinarySearch.upperBound lo n x-1) (by omega)
    have haddr : (b : ℤ)+(BinarySearch.upperBound lo n x : ℤ)-1 =
        ((b+(BinarySearch.upperBound lo n x-1) : ℕ) : ℤ) := by omega
    have hnat : ((b : ℤ)+(BinarySearch.upperBound lo n x : ℤ)-1).toNat =
        b+(BinarySearch.upperBound lo n x-1) := by rw [haddr,Int.toNat_natCast]
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen (hi (BinarySearch.upperBound lo n x-1) < x) (fun hh => ?_) (fun hh => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hnat, hread, searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hnat, hread, searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); (try simp [Limits.Addr, abs_le, -abs_mul, searchTime]) <;> ((try (simp only [show ((b : ℤ) + ((BinarySearch.upperBound lo n x : ℤ) - 1)) = ((b : ℤ) + (BinarySearch.upperBound lo n x : ℤ) - 1) from by ring, hnat, hread, searchTime]; constructor <;> constructor <;> omega)) <;> try omega))
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, searchTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [result,BinarySearch.locate,hk,not_le.mpr hh],rfl⟩
    · (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (BinarySearch.upperBound lo n x : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, searchTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨?_,rfl⟩
      simp [result,BinarySearch.locate,hk,le_of_not_gt hh]
  · have hk : ¬0 < BinarySearch.upperBound lo n x := by exact_mod_cast hkZ
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, searchTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp [result,BinarySearch.locate,hk],rfl⟩

def program : Program := [body 1,searchBody 1]

theorem program_meets {a b n powers W L d : ℕ} {x : ℤ}
    (μ : ℕ → ℤ) (lo hi : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+n ≤ lim.space) (hb : b+n ≤ lim.space)
    (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((n+2^(W+1)+16 : ℕ) : ℤ) ≤ lim.word)
    (hreadLo : ∀ i < n, μ (a+i) = lo i)
    (hreadHi : ∀ i < n, μ (b+i) = hi i)
    (hpowers : Powers μ powers W)
    (hsorted : ∀ i j, i ≤ j → j < n → lo i ≤ lo j)
    (hL : L ≤ W) (hn : n < 2^L) (hd : d+L+1 ≤ lim.depth) :
    Meets lim program 0 d [a,b,n,x,powers,L] μ (time L)
      (fun r μ' => r = (result lo hi n x : ℤ) ∧ μ' = μ) :=
  meets rfl rfl μ lo hi hw ha hb hspace hword hreadLo hreadHi hpowers hsorted hL hn hd

end ThreeSum.LightBandLookup
end

section
/-! unit: Submission.ThreeSum.LightBandTable (from Submission/Submission/ThreeSum/LightBandTable.lean) -/

/-!
# Actual rectangular tables of band-owner lookups

Each output cell is a real call to the division-free interval lookup.
The two fixed outer counters identify the owner coordinates; the cell stores
zero for a miss or the third coordinate plus one. Keeping harmless candidate
duplicates is sufficient for the quadratic work bound and avoids any cubic
triple filtering operation.
-/

namespace ThreeSum.LightBandTable

open Light ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def rowValue (lo hi : ℕ → ℤ) (n : ℕ) (x s : ℤ) (f : ℕ → ℤ) (j : ℕ) : ℕ :=
  LightBandLookup.result lo hi n (s*x+f j)

/-- Arguments: left value, right base, target endpoints, right length,
target length, output, powers, width, left sign. -/
def rowBody (pLookup : ℕ) : Stmt :=
  .for 10 (v 4) (
    (Stmt.seq (
    .call pLookup [v 2,v 3,v 5,(Expr.op Op.add ((Expr.op Op.mul (v 9 ) ( v 0)) ) ( M ((Expr.op Op.add (v 1 ) ( v 10))))),v 7,v 8] 11 ) (
    .store ((Expr.op Op.add (v 6 ) ( v 10))) (v 11))))

def rowTime (n W : ℕ) : ℕ := n*(LightBandLookup.time W+60)+6

theorem row_meets {pRow pLookup pSearch b loBase hiBase n m dst powers W d U : ℕ}
    {x s : ℤ} (hrow : P[pRow]? = some (rowBody pLookup))
    (hlookup : P[pLookup]? = some (LightBandLookup.body pSearch))
    (hsearch : P[pSearch]? = some (LightBandLookup.searchBody pSearch))
    (μ : ℕ → ℤ) (f lo hi : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hb : b+n ≤ dst) (hlo : loBase+m ≤ dst) (hhi : hiBase+m ≤ dst)
    (hdst : dst+n ≤ powers) (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((m+2^(W+1)+16 : ℕ) : ℤ) ≤ lim.word)
    (hqueryWord : 2*(U : ℤ) ≤ lim.word)
    (hread : ∀ j < n, μ (b+j) = f j)
    (hreadLo : ∀ j < m, μ (loBase+j) = lo j)
    (hreadHi : ∀ j < m, μ (hiBase+j) = hi j)
    (hpowers : Powers μ powers W)
    (hsorted : ∀ i j, i ≤ j → j < m → lo i ≤ lo j)
    (hm : m < 2^W) (hs : |s| ≤ 1) (hx : |x| ≤ U)
    (hf : ∀ j < n, |f j| ≤ U) (hd : d+W+2 ≤ lim.depth) :
    Meets lim P pRow d [x,b,loBase,hiBase,n,m,dst,powers,W,s] μ (rowTime n W)
      (fun _ μ' =>
        (∀ j < n, μ' (dst+j) = (rowValue lo hi m x s f j : ℤ)) ∧
        SameOutside μ μ' dst n) := by
  let F := fun j => (rowValue lo hi m x s f j : ℤ)
  have hsx : |s*x| ≤ (U : ℤ) := by
    rw [abs_mul]
    exact (mul_le_mul hs hx (abs_nonneg _) (by omega)).trans (by simp)
  have hsxBounds := abs_le.mp hsx
  have hquery (j : ℕ) (hj : j < n) : |s*x+f j| ≤ 2*(U : ℤ) := by
    exact (abs_add_le _ _).trans (by have := hf j hj; omega)
  apply Meets.of_body hrow
  unfold rowBody rowTime
  refine Ends.for
    (fun j σ => ∃ r : ℤ,
      σ = ⟨frame [x,b,loBase,hiBase,n,m,dst,powers,W,s,j,r],wrote μ dst F j⟩)
    n (LightBandLookup.time W+52) ?start ?round ?done ?bound
  case start =>
    refine ⟨0,?_⟩
    simp [update_frame_setLocal,wrote_zero]
    simpa using (frame_append_zeros [x,b,loBase,hiBase,n,m,dst,powers,W,s,0] 1).symm
  case round =>
    rintro j _ hj _ ⟨r,rfl⟩
    have hread' : ∀ k < n, wrote μ dst F j (b+k) = f k := by
      intro k hk
      rw [wrote_rest (by omega)]
      exact hread k hk
    have hlo' : ∀ k < m, wrote μ dst F j (loBase+k) = lo k := by
      intro k hk
      rw [wrote_rest (by omega)]
      exact hreadLo k hk
    have hhi' : ∀ k < m, wrote μ dst F j (hiBase+k) = hi k := by
      intro k hk
      rw [wrote_rest (by omega)]
      exact hreadHi k hk
    have hpowers' : Powers (wrote μ dst F j) powers W := by
      intro k hk
      rw [wrote_rest (by omega)]
      exact hpowers k hk
    have hr := hread' j hj
    have hfBounds := abs_le.mp (hf j hj)
    have hqueryBounds := abs_le.mp (hquery j hj)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightBandLookup.meets (d := d+1) (L := W) (x := s*x+f j) hlookup hsearch (wrote μ dst F j) lo hi hw (by omega) (by omega) hspace hword hlo' hhi' hpowers' hsorted le_rfl hm (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightBandLookup.meets (d := d+1) (L := W) (x := s*x+f j) hlookup hsearch (wrote μ dst F j) lo hi hw (by omega) (by omega) hspace hword hlo' hhi' hpowers' hsorted le_rfl hm (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr, LightBandLookup.time, LightBandLookup.searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hr, LightBandLookup.time, LightBandLookup.searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hr, LightBandLookup.time, LightBandLookup.searchTime] <;> omega)
      on_goal -1 => (rintro result μ' ⟨hresult,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
    subst μ'
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+j) (F j) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, F, rowValue, hresult, LightBandLookup.time, LightBandLookup.searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [F, rowValue, hresult, LightBandLookup.time, LightBandLookup.searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, F, rowValue, hresult, LightBandLookup.time, LightBandLookup.searchTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,result,?_⟩
    simp [update_frame_setLocal,wrote_succ]
  case done =>
    rintro _ _ ⟨r,rfl⟩
    exact ⟨fun j hj => wrote_done (μ := μ) (dst := dst) (f := F) hj,by ((try refine SameOn.cell ?_) <;> intro x hx <;> (first | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | (simp [] at hx; (repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; fail "The cell x may have changed.")))⟩
  case bound =>
    rintro j _ _ _ ⟨r,rfl⟩
    simp

/-- Arguments: the two query-endpoint bases, target endpoint bases, both
owner dimensions, target size, output, powers, width, left sign. -/
def body (pRow : ℕ) : Stmt :=
  .for 11 (v 4) (
    .call pRow [M ((Expr.op Op.add (v 0 ) ( v 11))),v 1,v 2,v 3,v 5,v 6,
      (Expr.op Op.add (
      v 7 ) ( (Expr.op Op.mul (v 11 ) ( v 5)))),v 8,v 9,v 10] 12)

def time (nX nY W : ℕ) : ℕ := nX*(rowTime nY W+70)+6

theorem meets {pMain pRow pLookup pSearch a b loBase hiBase nX nY m dst powers W d U : ℕ}
    {s : ℤ} (hmain : P[pMain]? = some (body pRow))
    (hrow : P[pRow]? = some (rowBody pLookup))
    (hlookup : P[pLookup]? = some (LightBandLookup.body pSearch))
    (hsearch : P[pSearch]? = some (LightBandLookup.searchBody pSearch))
    (μ : ℕ → ℤ) (f g lo hi : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+nX ≤ dst) (hb : b+nY ≤ dst)
    (hlo : loBase+m ≤ dst) (hhi : hiBase+m ≤ dst)
    (hdst : dst+nX*nY ≤ powers) (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((m+2^(W+1)+16 : ℕ) : ℤ) ≤ lim.word)
    (hqueryWord : 2*(U : ℤ) ≤ lim.word)
    (hreadA : ∀ i < nX, μ (a+i) = f i)
    (hreadB : ∀ j < nY, μ (b+j) = g j)
    (hreadLo : ∀ j < m, μ (loBase+j) = lo j)
    (hreadHi : ∀ j < m, μ (hiBase+j) = hi j)
    (hpowers : Powers μ powers W)
    (hsorted : ∀ i j, i ≤ j → j < m → lo i ≤ lo j)
    (hm : m < 2^W) (hs : |s| ≤ 1)
    (hf : ∀ i < nX, |f i| ≤ U) (hg : ∀ j < nY, |g j| ≤ U)
    (hd : d+W+3 ≤ lim.depth) :
    Meets lim P pMain d [a,b,loBase,hiBase,nX,nY,m,dst,powers,W,s] μ (time nX nY W)
      (fun _ μ' =>
        (∀ i < nX, ∀ j < nY,
          μ' (dst+i*nY+j) = (rowValue lo hi m (f i) s g j : ℤ)) ∧
        SameOutside μ μ' dst (nX*nY)) := by
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for
    (fun i σ => ∃ (r : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame [a,b,loBase,hiBase,nX,nY,m,dst,powers,W,s,i,r],μ'⟩ ∧
      (∀ j < i, ∀ k < nY,
        μ' (dst+j*nY+k) = (rowValue lo hi m (f j) s g k : ℤ)) ∧
      SameOutside μ μ' dst (nX*nY))
    nX (rowTime nY W+62) ?start ?round ?done ?bound
  case start =>
    refine ⟨0,μ,?_,?_,SameOutside.refl⟩
    · simp [update_frame_setLocal]
      simpa using (frame_append_zeros [a,b,loBase,hiBase,nX,nY,m,dst,powers,W,s,0] 1).symm
    · intro j hj
      omega
  case round =>
    rintro i _ hin _ ⟨r,μ',rfl,written,kept⟩
    have hiMul : i*nY+nY ≤ nX*nY := by
      have hh := Nat.mul_le_mul_right nY (show i+1 ≤ nX by omega)
      simpa [Nat.add_mul] using hh
    have hiMulLe : i*nY ≤ nX*nY := by omega
    have hiMulNZ : (0 : ℤ) ≤ (i : ℤ)*(nY : ℤ) := by positivity
    have hiAddrWord : (dst : ℤ)+(i : ℤ)*(nY : ℤ) ≤ lim.word := by
      have hz : (dst : ℤ)+(i : ℤ)*(nY : ℤ) ≤ (lim.space : ℤ) := by
        exact_mod_cast (show dst+i*nY ≤ lim.space by omega)
      exact hz.trans hw
    have hrA : μ' (a+i) = f i :=
      (kept (a+i) (Or.inl (by omega))).trans (hreadA i hin)
    have hrB : ∀ j < nY, μ' (b+j) = g j := by
      intro j hj
      exact (kept (b+j) (Or.inl (by omega))).trans (hreadB j hj)
    have hrLo : ∀ j < m, μ' (loBase+j) = lo j := by
      intro j hj
      exact (kept (loBase+j) (Or.inl (by omega))).trans (hreadLo j hj)
    have hrHi : ∀ j < m, μ' (hiBase+j) = hi j := by
      intro j hj
      exact (kept (hiBase+j) (Or.inl (by omega))).trans (hreadHi j hj)
    have hpowers' : Powers μ' powers W := by
      intro j hj
      rw [kept (powers+j) (Or.inr (by omega))]
      exact hpowers j hj
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((row_meets (d := d+1) (x := f i) (s := s) (dst := dst+i*nY) hrow hlookup hsearch μ' g lo hi hw (by omega) (by omega) (by omega) (by omega) hspace hword hqueryWord hrB hrLo hrHi hpowers' hsorted hm hs (hf i hin) hg (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (row_meets (d := d+1) (x := f i) (s := s) (dst := dst+i*nY) hrow hlookup hsearch μ' g lo hi hw (by omega) (by omega) (by omega) (by omega) hspace hword hqueryWord hrB hrLo hrHi hpowers' hsorted hm hs (hf i hin) hg (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrA, rowTime, LightBandLookup.time, LightBandLookup.searchTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hrA, rowTime, LightBandLookup.time, LightBandLookup.searchTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrA, rowTime, LightBandLookup.time, LightBandLookup.searchTime] <;> omega)
      on_goal -1 => (rintro returned μ'' ⟨rowWritten,rowKept⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,returned,μ'',by simp [update_frame_setLocal],?_,?_⟩
    · intro j hj k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · have hji : j*nY+nY ≤ i*nY := by
          have hh := Nat.mul_le_mul_right nY (show j+1 ≤ i by omega)
          simpa [Nat.add_mul] using hh
        rw [rowKept (dst+j*nY+k) (Or.inl (by omega))]
        exact written j hj k hk
      · exact rowWritten k hk
    · intro addr haddr
      rw [rowKept addr (by omega)]
      exact kept addr haddr
  case done =>
    rintro _ _ ⟨r,μ',rfl,written,kept⟩
    exact ⟨written,kept⟩
  case bound =>
    rintro i _ _ _ ⟨r,μ',rfl,written,kept⟩
    simp

def program : Program :=
  [body 1,rowBody 2,LightBandLookup.body 3,LightBandLookup.searchBody 3]

end ThreeSum.LightBandTable
end

section
/-! unit: Submission.ThreeSum.Bands (from Submission/Submission/ThreeSum/Bands.lean) -/

/-!
# The quadratic cardinal bound for relevant sorted-band triples

The proof is an explicit injection.  A relevant A interval either contains
the lower endpoint of a B/C difference interval, or its own lower endpoint
cuts that rectangle.  For a fixed cut, interval intersections inject into
the endpoints of the two families.

This file proves the combinatorial output bound and solution coverage.
It does not assign that bound to a cubic filtering implementation.
-/

namespace ThreeSum.Bands

variable {I J K : Type*}

def Separated (lo hi : I → ℤ) : Prop :=
  ∀ i j, i ≠ j → hi i < lo j ∨ hi j < lo i

theorem interval_unique {lo hi : I → ℤ} (hs : Separated lo hi)
    {i j : I} {x : ℤ} (hi0 : lo i ≤ x) (hi1 : x ≤ hi i)
    (hj0 : lo j ≤ x) (hj1 : x ≤ hi j) : i = j := by
  by_contra hne
  rcases hs i j hne with h | h <;> omega

theorem separated_shift {lo hi : I → ℤ} (hs : Separated lo hi) (t : ℤ) :
    Separated (fun i => t + lo i) (fun i => t + hi i) := by
  intro i j hne
  change t + hi i < t + lo j ∨ t + hi j < t + lo i
  rcases hs i j hne with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

def Overlap (alo ahi : I → ℤ) (blo bhi : J → ℤ) (p : I × J) : Prop :=
  alo p.1 ≤ bhi p.2 ∧ blo p.2 ≤ ahi p.1

instance (alo ahi : I → ℤ) (blo bhi : J → ℤ) (p : I × J) :
    Decidable (Overlap alo ahi blo bhi p) :=
  inferInstanceAs (Decidable (alo p.1 ≤ bhi p.2 ∧ blo p.2 ≤ ahi p.1))

def overlapOwner (alo : I → ℤ) (blo : J → ℤ) (p : I × J) : I ⊕ J :=
  if alo p.1 ≤ blo p.2 then Sum.inr p.2 else Sum.inl p.1

theorem overlapOwner_injective {alo ahi : I → ℤ} {blo bhi : J → ℤ}
    (hA : Separated alo ahi) (hB : Separated blo bhi)
    {p q : I × J} (hp : Overlap alo ahi blo bhi p) (hq : Overlap alo ahi blo bhi q)
    (heq : overlapOwner alo blo p = overlapOwner alo blo q) : p = q := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  unfold overlapOwner at heq
  dsimp only at heq
  change alo i ≤ bhi j ∧ blo j ≤ ahi i at hp
  change alo k ≤ bhi l ∧ blo l ≤ ahi k at hq
  by_cases h : alo i ≤ blo j
  · by_cases h' : alo k ≤ blo l
    · simp only [if_pos h, if_pos h'] at heq
      have hj : j = l := Sum.inr.inj heq
      subst l
      have hi : i = k := interval_unique hA h hp.2 h' hq.2
      subst k
      rfl
    · simp [h, h'] at heq
  · by_cases h' : alo k ≤ blo l
    · simp [h, h'] at heq
    · simp only [if_neg h, if_neg h'] at heq
      have hi : i = k := Sum.inl.inj heq
      subst k
      have hj : j = l := interval_unique hB (by omega) hp.1 (by omega) hq.1
      subst l
      rfl

theorem overlap_card_le [Fintype I] [Fintype J]
    {alo ahi : I → ℤ} {blo bhi : J → ℤ}
    (hA : Separated alo ahi) (hB : Separated blo bhi) :
    Fintype.card {p : I × J // Overlap alo ahi blo bhi p} ≤
      Fintype.card I + Fintype.card J := by
  let f : {p : I × J // Overlap alo ahi blo bhi p} → I ⊕ J :=
    fun p => overlapOwner alo blo p.val
  have hinj : Function.Injective f := by
    intro p q h
    exact Subtype.ext (overlapOwner_injective hA hB p.property q.property h)
  simpa only [Fintype.card_sum] using Fintype.card_le_of_injective f hinj

def Relevant (alo ahi : I → ℤ) (blo bhi : J → ℤ) (clo chi : K → ℤ)
    (p : I × (J × K)) : Prop :=
  alo p.1 ≤ chi p.2.2 - blo p.2.1 ∧ clo p.2.2 - bhi p.2.1 ≤ ahi p.1

instance (alo ahi : I → ℤ) (blo bhi : J → ℤ) (clo chi : K → ℤ)
    (p : I × (J × K)) : Decidable (Relevant alo ahi blo bhi clo chi p) :=
  inferInstanceAs (Decidable
    (alo p.1 ≤ chi p.2.2 - blo p.2.1 ∧ clo p.2.2 - bhi p.2.1 ≤ ahi p.1))

def tripleOwner (alo : I → ℤ) (blo bhi : J → ℤ) (clo : K → ℤ)
    (p : I × (J × K)) : (J × K) ⊕ (I × (J ⊕ K)) :=
  if alo p.1 < clo p.2.2 - bhi p.2.1 then Sum.inl p.2
  else Sum.inr (p.1, overlapOwner (fun j => alo p.1 + blo j) clo p.2)

theorem tripleOwner_injective
    {alo ahi : I → ℤ} {blo bhi : J → ℤ} {clo chi : K → ℤ}
    (hA : Separated alo ahi) (hB : Separated blo bhi) (hC : Separated clo chi)
    {p q : I × (J × K)} (hp : Relevant alo ahi blo bhi clo chi p)
    (hq : Relevant alo ahi blo bhi clo chi q)
    (heq : tripleOwner alo blo bhi clo p = tripleOwner alo blo bhi clo q) : p = q := by
  rcases p with ⟨i, j, k⟩
  rcases q with ⟨i', j', k'⟩
  change alo i ≤ chi k - blo j ∧ clo k - bhi j ≤ ahi i at hp
  change alo i' ≤ chi k' - blo j' ∧ clo k' - bhi j' ≤ ahi i' at hq
  unfold tripleOwner at heq
  dsimp only at heq
  by_cases h : alo i < clo k - bhi j
  · by_cases h' : alo i' < clo k' - bhi j'
    · simp only [if_pos h, if_pos h'] at heq
      have hjk : (j, k) = (j', k') := Sum.inl.inj heq
      have hj := congrArg Prod.fst hjk
      have hk := congrArg Prod.snd hjk
      dsimp only at hj hk
      subst j'
      subst k'
      have hi : i = i' := interval_unique hA (by omega) hp.2 (by omega) hq.2
      subst i'
      rfl
    · simp [h, h'] at heq
  · by_cases h' : alo i' < clo k' - bhi j'
    · simp [h, h'] at heq
    · simp only [if_neg h, if_neg h'] at heq
      have he := Sum.inr.inj heq
      have hi := congrArg Prod.fst he
      dsimp only at hi
      subst i'
      have ho := congrArg Prod.snd he
      dsimp only at ho
      have hOverlap : Overlap (fun j => alo i + blo j) (fun j => alo i + bhi j) clo chi (j, k) := by
        constructor <;> dsimp only <;> omega
      have hOverlap' : Overlap (fun j => alo i + blo j) (fun j => alo i + bhi j) clo chi (j', k') := by
        constructor <;> dsimp only <;> omega
      have hjk := overlapOwner_injective (separated_shift hB (alo i)) hC hOverlap hOverlap' ho
      cases hjk
      rfl

/-- Exact O(m²) bound, allowing different numbers of bands on each side. -/
theorem relevant_card_le [Fintype I] [Fintype J] [Fintype K]
    {alo ahi : I → ℤ} {blo bhi : J → ℤ} {clo chi : K → ℤ}
    (hA : Separated alo ahi) (hB : Separated blo bhi) (hC : Separated clo chi) :
    Fintype.card {p : I × (J × K) // Relevant alo ahi blo bhi clo chi p} ≤
      Fintype.card J * Fintype.card K +
        Fintype.card I * (Fintype.card J + Fintype.card K) := by
  let f : {p : I × (J × K) // Relevant alo ahi blo bhi clo chi p} →
      (J × K) ⊕ (I × (J ⊕ K)) := fun p => tripleOwner alo blo bhi clo p.val
  have hinj : Function.Injective f := by
    intro p q h
    exact Subtype.ext (tripleOwner_injective hA hB hC p.property q.property h)
  simpa only [Fintype.card_sum, Fintype.card_prod] using Fintype.card_le_of_injective f hinj

/-- Every exact equation in the input interval hulls survives band filtering. -/
theorem exact_equation_relevant
    {alo ahi : I → ℤ} {blo bhi : J → ℤ} {clo chi : K → ℤ}
    {i : I} {j : J} {k : K} {a b c : ℤ}
    (ha : alo i ≤ a ∧ a ≤ ahi i) (hb : blo j ≤ b ∧ b ≤ bhi j)
    (hc : clo k ≤ c ∧ c ≤ chi k) (heq : a + b = c) :
    Relevant alo ahi blo bhi clo chi (i, j, k) := by
  constructor <;> dsimp only <;> omega

end ThreeSum.Bands
end

section
/-! unit: Submission.ThreeSum.BandEnumeration (from Submission/Submission/ThreeSum/BandEnumeration.lean) -/

/-!
# Enumeration of sorted-band triples through their quadratic owner set

Each owner is inverted with one binary interval lookup.  A final constant-size
test checks relevance and ownership.  No cubic list of triples is formed.
-/

namespace ThreeSum.BandEnumeration

structure Family where
  size : ℕ
  lower : ℕ → ℤ
  upper : ℕ → ℤ
  nonempty : ∀ i < size, lower i ≤ upper i
  sorted : ∀ i j, i ≤ j → j < size → lower i ≤ lower j
  separated : ∀ i j, i < j → j < size → upper i < lower j

namespace Family

abbrev Index (A : Family) := Fin A.size

def lo (A : Family) (i : A.Index) : ℤ := A.lower i
def hi (A : Family) (i : A.Index) : ℤ := A.upper i

def lookup (A : Family) (x : ℤ) : Option A.Index := do
  let i ← BinarySearch.locate A.lower A.upper A.size x
  if h : i < A.size then some ⟨i, h⟩ else none

theorem lookup_complete (A : Family) (x : ℤ) (i : A.Index)
    (hl : A.lo i ≤ x) (hh : x ≤ A.hi i) : A.lookup x = some i := by
  have hlc := BinarySearch.locate_complete A.lower A.upper A.size x
    A.sorted A.separated i.isLt hl hh
  simp [lookup, hlc]

theorem lookup_sound (A : Family) (x : ℤ) (i : A.Index)
    (h : A.lookup x = some i) : A.lo i ≤ x ∧ x ≤ A.hi i := by
  unfold lookup at h
  cases he : BinarySearch.locate A.lower A.upper A.size x with
  | none => simp [he] at h
  | some j =>
      simp only [he] at h
      dsimp only [Bind.bind, Option.bind] at h
      split at h
      · have hij : (⟨j, ‹j < A.size›⟩ : A.Index) = i := Option.some.inj h
        subst i
        exact (BinarySearch.locate_sound A.lower A.upper A.size x A.sorted he).2
      · cases h

end Family

open Family

abbrev Triple (A B C : Family) := A.Index × (B.Index × C.Index)
abbrev Owner (A B C : Family) := (B.Index × C.Index) ⊕ (A.Index × (B.Index ⊕ C.Index))

def relevant (A B C : Family) (t : Triple A B C) : Prop :=
  Bands.Relevant A.lo A.hi B.lo B.hi C.lo C.hi t

instance (A B C : Family) (t : Triple A B C) : Decidable (relevant A B C t) :=
  inferInstanceAs (Decidable (Bands.Relevant A.lo A.hi B.lo B.hi C.lo C.hi t))

def owner (A B C : Family) (t : Triple A B C) : Owner A B C :=
  Bands.tripleOwner A.lo B.lo B.hi C.lo t

/-- Exactly one interval lookup for every candidate owner. -/
def candidate (A B C : Family) : Owner A B C → Option (Triple A B C)
  | .inl (j, k) => (A.lookup (C.lo k - B.hi j)).map fun i => (i, j, k)
  | .inr (i, .inl j) => (C.lookup (A.lo i + B.lo j)).map fun k => (i, j, k)
  | .inr (i, .inr k) => (B.lookup (C.lo k - A.lo i)).map fun j => (i, j, k)

theorem candidate_owner (A B C : Family) (t : Triple A B C)
    (ht : relevant A B C t) : candidate A B C (owner A B C t) = some t := by
  rcases t with ⟨i, j, k⟩
  change A.lo i ≤ C.hi k - B.lo j ∧ C.lo k - B.hi j ≤ A.hi i at ht
  unfold owner Bands.tripleOwner
  dsimp only
  by_cases hfirst : A.lo i < C.lo k - B.hi j
  · rw [if_pos hfirst]
    simp only [candidate]
    rw [lookup_complete A _ i (by omega) ht.2]
    rfl
  · rw [if_neg hfirst]
    unfold Bands.overlapOwner
    dsimp only
    by_cases hsecond : A.lo i + B.lo j ≤ C.lo k
    · rw [if_pos hsecond]
      simp only [candidate]
      rw [lookup_complete B _ j (by omega) (by omega)]
      rfl
    · rw [if_neg hsecond]
      simp only [candidate]
      rw [lookup_complete C _ k (by omega) (by omega)]
      rfl

def checkedCandidate (A B C : Family) (o : Owner A B C) : Option (Triple A B C) := do
  let t ← candidate A B C o
  if relevant A B C t ∧ owner A B C t = o then some t else none

theorem checkedCandidate_sound (A B C : Family) (o : Owner A B C)
    {t : Triple A B C} (h : checkedCandidate A B C o = some t) :
    relevant A B C t ∧ owner A B C t = o := by
  unfold checkedCandidate at h
  cases hc : candidate A B C o with
  | none => simp [hc] at h
  | some u =>
      simp only [hc] at h
      dsimp only [Bind.bind, Option.bind] at h
      split at h
      · rename_i hu
        have heq := Option.some.inj h
        subst u
        exact hu
      · cases h

theorem checkedCandidate_complete (A B C : Family) (t : Triple A B C)
    (ht : relevant A B C t) : checkedCandidate A B C (owner A B C t) = some t := by
  simp [checkedCandidate, candidate_owner A B C t ht, ht]

def owners (A B C : Family) : List (Owner A B C) :=
  (List.finRange B.size ×ˢ List.finRange C.size).map
    (fun p => (Sum.inl p : Owner A B C)) ++
  (List.finRange A.size ×ˢ
    ((List.finRange B.size).map (fun j => (Sum.inl j : B.Index ⊕ C.Index)) ++
      (List.finRange C.size).map Sum.inr)).map (fun p => (Sum.inr p : Owner A B C))

theorem mem_owners (A B C : Family) (o : Owner A B C) : o ∈ owners A B C := by
  rcases o with ⟨j, k⟩ | ⟨i, j | k⟩ <;> simp [owners]

theorem owners_length (A B C : Family) :
    (owners A B C).length = B.size * C.size + A.size * (B.size + C.size) := by
  simp [owners, List.length_product]

theorem owners_nodup (A B C : Family) : (owners A B C).Nodup := by
  have hinner : (((List.finRange B.size).map (fun j => (Sum.inl j : B.Index ⊕ C.Index))) ++
      (List.finRange C.size).map Sum.inr).Nodup := by
    apply ((List.nodup_finRange _).map Sum.inl_injective).append
      ((List.nodup_finRange _).map Sum.inr_injective)
    apply List.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, heq⟩ := List.mem_map.mp hy
    cases heq
  unfold owners
  apply (((List.nodup_finRange _).product (List.nodup_finRange _)).map
    Sum.inl_injective).append
    (((List.nodup_finRange _).product hinner).map Sum.inr_injective)
  apply List.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, _, heq⟩ := List.mem_map.mp hy
  cases heq

def enumerate (A B C : Family) : List (Triple A B C) :=
  (owners A B C).filterMap (checkedCandidate A B C)

theorem mem_enumerate_iff (A B C : Family) (t : Triple A B C) :
    t ∈ enumerate A B C ↔ relevant A B C t := by
  constructor
  · intro h
    obtain ⟨o, _, heq⟩ := List.mem_filterMap.mp h
    exact (checkedCandidate_sound A B C o heq).1
  · intro h
    exact List.mem_filterMap.mpr ⟨owner A B C t, mem_owners A B C _,
      checkedCandidate_complete A B C t h⟩

theorem enumerate_length_le (A B C : Family) :
    (enumerate A B C).length ≤ B.size * C.size + A.size * (B.size + C.size) := by
  rw [← owners_length A B C]
  exact List.length_filterMap_le _ _

theorem enumerate_nodup (A B C : Family) : (enumerate A B C).Nodup := by
  apply List.Nodup.filterMap _ (owners_nodup A B C)
  intro o o' t ho ho'
  have h := checkedCandidate_sound A B C o (by simpa only [Option.mem_def] using ho)
  have h' := checkedCandidate_sound A B C o' (by simpa only [Option.mem_def] using ho')
  exact h.2.symm.trans h'.2

/-- Every candidate performs one binary lookup of at most this many comparisons. -/
def lookupComparisons (A B C : Family) : Owner A B C → ℕ
  | .inl (j, k) => BinarySearch.comparisons A.lower (C.lo k - B.hi j)
      (Nat.log 2 A.size + 1) 0 A.size
  | .inr (i, .inl j) => BinarySearch.comparisons C.lower (A.lo i + B.lo j)
      (Nat.log 2 C.size + 1) 0 C.size
  | .inr (i, .inr k) => BinarySearch.comparisons B.lower (C.lo k - A.lo i)
      (Nat.log 2 B.size + 1) 0 B.size

theorem lookupComparisons_le (A B C : Family) (o : Owner A B C) :
    lookupComparisons A B C o ≤
      Nat.log 2 A.size + Nat.log 2 B.size + Nat.log 2 C.size + 1 := by
  rcases o with ⟨j, k⟩ | ⟨i, j | k⟩
  · exact (BinarySearch.comparisons_le _ _ _ _ _).trans (by omega)
  · exact (BinarySearch.comparisons_le _ _ _ _ _).trans (by omega)
  · exact (BinarySearch.comparisons_le _ _ _ _ _).trans (by omega)

/-- The actual lookups over the enumerated owners take O(m² log m)
comparisons.  Constant-size candidate tests add only O(m²) operations. -/
theorem total_lookupComparisons_le (A B C : Family) :
    ((owners A B C).map (lookupComparisons A B C)).sum ≤
      (B.size * C.size + A.size * (B.size + C.size)) *
        (Nat.log 2 A.size + Nat.log 2 B.size + Nat.log 2 C.size + 1) := by
  let budget := Nat.log 2 A.size + Nat.log 2 B.size + Nat.log 2 C.size + 1
  have hlist : ∀ os : List (Owner A B C),
      (os.map (lookupComparisons A B C)).sum ≤ os.length * budget := by
    intro os
    induction os with
    | nil => simp
    | cons o os ih =>
        have ho := lookupComparisons_le A B C o
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add ho ih |>.trans (by omega)
  simpa only [owners_length, budget] using hlist (owners A B C)

end ThreeSum.BandEnumeration
end

section
/-! unit: Submission.ThreeSum.LightBandEnumeration (from Submission/Submission/ThreeSum/LightBandEnumeration.lean) -/

/-!
# A closed machine program listing all relevant sorted-band candidates

The program computes its own binary width and power table, then executes
exactly the three rectangular owner tables. Every table cell contains an
interval lookup result (index plus one, zero for a miss). The source arrays
remain intact. The coverage theorem below connects these actual memory cells
to every relevant triple, and hence to every exact equation in the bands.
-/

namespace ThreeSum.LightBandEnumeration

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

open Light ThreeSum.BandEnumeration ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def At (μ : ℕ → ℤ) (lo hi : ℕ) (A : Family) : Prop :=
  (∀ i < A.size, μ (lo+i) = A.lower i) ∧
  (∀ i < A.size, μ (hi+i) = A.upper i)

def Bounded (A : Family) (U : ℕ) : Prop :=
  ∀ i < A.size, |A.lower i| ≤ (U : ℤ) ∧ |A.upper i| ≤ (U : ℤ)

theorem At.keep {μ μ' : ℕ → ℤ} {lo hi bound : ℕ} {A : Family}
    (h : At μ lo hi A) (hk : Kept μ μ' bound)
    (hlo : lo+A.size ≤ bound) (hhi : hi+A.size ≤ bound) : At μ' lo hi A := by
  constructor
  · intro i hi
    rw [hk (lo+i) (by omega)]
    exact h.1 i hi
  · intro i hi'
    rw [hk (hi+i) (by omega)]
    exact h.2 i hi'

def count (nA nB nC : ℕ) : ℕ := nB*nC+nA*nB+nA*nC
def width (nA nB nC : ℕ) : ℕ := Nat.clog 2 (nA+nB+nC+1)
def space (dst nA nB nC : ℕ) : ℕ := dst+count nA nB nC+width nA nB nC+1
def word (nA nB nC U : ℕ) : ℕ := 8*(nA+nB+nC+U+1)+32

def Tables (μ : ℕ → ℤ) (dst : ℕ) (A B C : Family) : Prop :=
  (∀ j < B.size, ∀ k < C.size,
    μ (dst+j*C.size+k) =
      (LightBandLookup.result A.lower A.upper A.size (C.lower k-B.upper j) : ℤ)) ∧
  (∀ i < A.size, ∀ j < B.size,
    μ (dst+B.size*C.size+i*B.size+j) =
      (LightBandLookup.result C.lower C.upper C.size (A.lower i+B.lower j) : ℤ)) ∧
  (∀ i < A.size, ∀ k < C.size,
    μ (dst+B.size*C.size+A.size*B.size+i*C.size+k) =
      (LightBandLookup.result B.lower B.upper B.size (C.lower k-A.lower i) : ℤ))

/-- Arguments: six endpoint pointers, three band counts, output base. -/
def body (pClog pPowers pTable : ℕ) : Stmt :=
  (Stmt.seq (
  .set 10 ((Expr.op Op.add (Expr.op Op.add (v 6 ) ( v 7 )) ( v 8))) ) (Stmt.seq (
  .set 11 ((Expr.op Op.mul (v 7 ) ( v 8))) ) (Stmt.seq (
  .set 12 ((Expr.op Op.mul (v 6 ) ( v 7))) ) (Stmt.seq (
  .set 13 ((Expr.op Op.mul (v 6 ) ( v 8))) ) (Stmt.seq (
  .set 14 ((Expr.op Op.add (v 9 ) ( v 11))) ) (Stmt.seq (
  .set 15 ((Expr.op Op.add (v 14 ) ( v 12))) ) (Stmt.seq (
  .set 16 ((Expr.op Op.add (v 15 ) ( v 13))) ) (Stmt.seq (
  .call pClog [(Expr.op Op.add (v 10 ) ( k 1))] 17 ) (Stmt.seq (
  .call pPowers [v 16,(Expr.op Op.add (v 17 ) ( k 1)),k 2] 18 ) (Stmt.seq (
  .call pTable [v 3,v 4,v 0,v 1,v 7,v 8,v 6,v 9,v 16,v 17,(Expr.op Op.sub (k 0 ) ( k 1))] 18 ) (Stmt.seq (
  .call pTable [v 0,v 2,v 4,v 5,v 6,v 7,v 8,v 14,v 16,v 17,k 1] 18 ) (Stmt.seq (
  .call pTable [v 0,v 4,v 2,v 3,v 6,v 8,v 7,v 15,v 16,v 17,(Expr.op Op.sub (k 0 ) ( k 1))] 18 ) (
  .set 0 ((Expr.op Op.add (Expr.op Op.add (v 11 ) ( v 12 )) ( v 13)))
)))))))))))))

def time (nA nB nC : ℕ) : ℕ :=
  clog2Time (nA+nB+nC+1)+powTableTime (width nA nB nC+1)+
    LightBandTable.time nB nC (width nA nB nC)+
    LightBandTable.time nA nB (width nA nB nC)+
    LightBandTable.time nA nC (width nA nB nC)+500

structure Procs (P : Program) (pMain : ℕ) where
  pClog : ℕ
  pPowers : ℕ
  pTable : ℕ
  pRow : ℕ
  pLookup : ℕ
  pSearch : ℕ
  main : P[pMain]? = some (body pClog pPowers pTable)
  clog : P[pClog]? = some clog2Body
  powers : P[pPowers]? = some powTableBody
  table : P[pTable]? = some (LightBandTable.body pRow)
  row : P[pRow]? = some (LightBandTable.rowBody pLookup)
  lookup : P[pLookup]? = some (LightBandLookup.body pSearch)
  search : P[pSearch]? = some (LightBandLookup.searchBody pSearch)

theorem Procs.meets {pMain al ah bl bh cl ch dst U d : ℕ} {μ : ℕ → ℤ}
    (R : Procs P pMain) (A B C : Family)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hal : al+A.size ≤ dst) (hah : ah+A.size ≤ dst)
    (hbl : bl+B.size ≤ dst) (hbh : bh+B.size ≤ dst)
    (hcl : cl+C.size ≤ dst) (hch : ch+C.size ≤ dst)
    (hspace : space dst A.size B.size C.size ≤ lim.space)
    (hword : (word A.size B.size C.size U : ℤ) ≤ lim.word)
    (hd : d+width A.size B.size C.size+4 ≤ lim.depth)
    (hA : At μ al ah A) (hB : At μ bl bh B) (hC : At μ cl ch C)
    (hAU : Bounded A U) (hBU : Bounded B U) (hCU : Bounded C U) :
    Meets lim P pMain d [al,ah,bl,bh,cl,ch,A.size,B.size,C.size,dst] μ
      (time A.size B.size C.size)
      (fun r μ' => r = (count A.size B.size C.size : ℤ) ∧
        Tables μ' dst A B C ∧ Kept μ μ' dst) := by
  let N := A.size+B.size+C.size
  let W := width A.size B.size C.size
  let bc := B.size*C.size
  let ab := A.size*B.size
  let ac := A.size*C.size
  let outAB := dst+bc
  let outAC := outAB+ab
  let powers := outAC+ac
  have hNdef : N = A.size+B.size+C.size := rfl
  have hWdef : W = Nat.clog 2 (N+1) := rfl
  have hspace' : powers+(W+1) ≤ lim.space := by
    simpa [powers,outAC,outAB,bc,ab,ac,W,space,count,Nat.add_assoc] using hspace
  have hWWord : ((width A.size B.size C.size+1 : ℕ) : ℤ) ≤ lim.word := by
    exact (Int.ofNat_le.mpr (by change W+1 ≤ lim.space; omega)).trans hw
  have hwidthN : Nat.clog 2 (N+1) = width A.size B.size C.size := rfl
  have hcapacity : 2^W < 2*(N+1) := by
    exact KaratsubaInterface.capacity_lt_twice (p := N+1) (by omega)
  have hpow : 2^(W+1) < 4*(N+1) := by rw [pow_succ]; omega
  have hN : N < 2^W := by
    have hp : N+1 ≤ 2^W := Nat.le_pow_clog (by decide) _
    omega
  have hlookupWord : ((N+2^(W+1)+16 : ℕ) : ℤ) ≤ lim.word := by
    have hn : N+2^(W+1)+16 ≤ word A.size B.size C.size U := by
      unfold word N at *
      omega
    exact (Int.ofNat_le.mpr hn).trans hword
  have hwordA : ((A.size+2^(W+1)+16 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by dsimp [N]; omega)).trans hlookupWord
  have hwordB : ((B.size+2^(W+1)+16 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by dsimp [N]; omega)).trans hlookupWord
  have hwordC : ((C.size+2^(W+1)+16 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by dsimp [N]; omega)).trans hlookupWord
  have hqueryWord : 2*(U : ℤ) ≤ lim.word := by
    have hh : 2*U ≤ word A.size B.size C.size U := by unfold word; omega
    exact (by exact_mod_cast hh : 2*(U : ℤ) ≤ (word A.size B.size C.size U : ℤ)).trans hword
  have hlogWord : ((2*(N+1)+1 : ℕ) : ℤ) ≤ lim.word := by
    have hh : 2*(N+1)+1 ≤ word A.size B.size C.size U := by unfold word N; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hpowWord (j : ℕ) (hj : j ≤ W+1) : ((2^j : ℕ) : ℤ) ≤ lim.word := by
    have hh : 2^j ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) hj
    exact (Int.ofNat_le.mpr (by omega : 2^j ≤ N+2^(W+1)+16)).trans hlookupWord
  have hbcNonneg : (0 : ℤ) ≤ (B.size : ℤ)*(C.size : ℤ) := by positivity
  have habNonneg : (0 : ℤ) ≤ (A.size : ℤ)*(B.size : ℤ) := by positivity
  have hacNonneg : (0 : ℤ) ≤ (A.size : ℤ)*(C.size : ℤ) := by positivity
  have hbcWord : (B.size : ℤ)*(C.size : ℤ) ≤ lim.word := by
    exact (by exact_mod_cast (show bc ≤ lim.space by omega) :
      (B.size : ℤ)*(C.size : ℤ) ≤ (lim.space : ℤ)).trans hw
  have habWord : (A.size : ℤ)*(B.size : ℤ) ≤ lim.word := by
    exact (by exact_mod_cast (show ab ≤ lim.space by omega) :
      (A.size : ℤ)*(B.size : ℤ) ≤ (lim.space : ℤ)).trans hw
  have hacWord : (A.size : ℤ)*(C.size : ℤ) ≤ lim.word := by
    exact (by exact_mod_cast (show ac ≤ lim.space by omega) :
      (A.size : ℤ)*(C.size : ℤ) ≤ (lim.space : ℤ)).trans hw
  apply Meets.of_body R.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (N : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (bc : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bc, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [bc, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, bc, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (ab : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ab, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [ab, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, ab, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (ac : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ac, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [ac, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, ac, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (outAB : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, outAB, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [outAB, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, outAB, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (outAC : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, outAC, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [outAC, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, outAC, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (powers : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powers, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [powers, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, powers, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((clog2_meets (d := d+1) (x := N+1) R.clog μ hlogWord) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (clog2_meets (d := d+1) (x := N+1) R.clog μ hlogWord) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> omega)
      on_goal -1 => (rintro wid μ₀ ⟨hwid,hmem₀⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₀
  rw [← hWdef] at hwid
  subst wid
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((powTable_meets (d := d+1) (dst := powers) (L := W+1) (b := 2) R.powers hw hspace' hpowWord) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (powTable_meets (d := d+1) (dst := powers) (L := W+1) (b := 2) R.powers hw hspace' hpowWord) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> omega)
      on_goal -1 => (rintro unused μ₁ ⟨hpowersSeg,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hkept₁ : Kept μ μ₁ dst := fun a ha => hkeep₁ a (Or.inl (by omega))
  have hA₁ := hA.keep hkept₁ hal hah
  have hB₁ := hB.keep hkept₁ hbl hbh
  have hC₁ := hC.keep hkept₁ hcl hch
  have hpowers₁ := powers_of_segment hpowersSeg
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightBandTable.meets (d := d+1) (dst := dst) (s := -1) R.table R.row R.lookup R.search μ₁ B.upper C.lower A.lower A.upper hw hbh hcl hal hah (by omega) hspace' hwordA hqueryWord hB₁.2 hC₁.1 hA₁.1 hA₁.2 hpowers₁ A.sorted (by dsimp [N] at hN; omega) (by norm_num) (fun i hi => (hBU i hi).2) (fun i hi => (hCU i hi).1) (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightBandTable.meets (d := d+1) (dst := dst) (s := -1) R.table R.row R.lookup R.search μ₁ B.upper C.lower A.lower A.upper hw hbh hcl hal hah (by omega) hspace' hwordA hqueryWord hB₁.2 hC₁.1 hA₁.1 hA₁.2 hpowers₁ A.sorted (by dsimp [N] at hN; omega) (by norm_num) (fun i hi => (hBU i hi).2) (fun i hi => (hCU i hi).1) (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, width, ← hNdef, ← hWdef, bc, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [width, ← hNdef, ← hWdef, bc, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, width, ← hNdef, ← hWdef, bc, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> omega)
      on_goal -1 => (rintro unused μ₂ ⟨hBC,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have hkept₂ : Kept μ μ₂ dst := fun a ha =>
    (hkeep₂ a (Or.inl ha)).trans (hkept₁ a ha)
  have hA₂ := hA.keep hkept₂ hal hah
  have hB₂ := hB.keep hkept₂ hbl hbh
  have hC₂ := hC.keep hkept₂ hcl hch
  have hpowers₂ : Powers μ₂ powers W := by
    intro i hi
    rw [hkeep₂ (powers+i) (Or.inr (by omega))]
    exact hpowers₁ i hi
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightBandTable.meets (d := d+1) (dst := outAB) (s := 1) R.table R.row R.lookup R.search μ₂ A.lower B.lower C.lower C.upper hw (by omega) (by omega) (by omega) (by omega) (by omega) hspace' hwordC hqueryWord hA₂.1 hB₂.1 hC₂.1 hC₂.2 hpowers₂ C.sorted (by dsimp [N] at hN; omega) (by norm_num) (fun i hi => (hAU i hi).1) (fun i hi => (hBU i hi).1) (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightBandTable.meets (d := d+1) (dst := outAB) (s := 1) R.table R.row R.lookup R.search μ₂ A.lower B.lower C.lower C.upper hw (by omega) (by omega) (by omega) (by omega) (by omega) hspace' hwordC hqueryWord hA₂.1 hB₂.1 hC₂.1 hC₂.2 hpowers₂ C.sorted (by dsimp [N] at hN; omega) (by norm_num) (fun i hi => (hAU i hi).1) (fun i hi => (hBU i hi).1) (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, width, ← hNdef, ← hWdef, bc, ab, outAB, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [width, ← hNdef, ← hWdef, bc, ab, outAB, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, width, ← hNdef, ← hWdef, bc, ab, outAB, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> omega)
      on_goal -1 => (rintro unused μ₃ ⟨hAB,hkeep₃⟩; try with_unfolding_none refine Ends.skip ?_))
  have hkept₃ : Kept μ μ₃ dst := fun a ha =>
    (hkeep₃ a (Or.inl (by omega))).trans (hkept₂ a ha)
  have hA₃ := hA.keep hkept₃ hal hah
  have hB₃ := hB.keep hkept₃ hbl hbh
  have hC₃ := hC.keep hkept₃ hcl hch
  have hpowers₃ : Powers μ₃ powers W := by
    intro i hi
    rw [hkeep₃ (powers+i) (Or.inr (by omega))]
    exact hpowers₂ i hi
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightBandTable.meets (d := d+1) (dst := outAC) (s := -1) R.table R.row R.lookup R.search μ₃ A.lower C.lower B.lower B.upper hw (by omega) (by omega) (by omega) (by omega) (by omega) hspace' hwordB hqueryWord hA₃.1 hC₃.1 hB₃.1 hB₃.2 hpowers₃ B.sorted (by dsimp [N] at hN; omega) (by norm_num) (fun i hi => (hAU i hi).1) (fun i hi => (hCU i hi).1) (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightBandTable.meets (d := d+1) (dst := outAC) (s := -1) R.table R.row R.lookup R.search μ₃ A.lower C.lower B.lower B.upper hw (by omega) (by omega) (by omega) (by omega) (by omega) hspace' hwordB hqueryWord hA₃.1 hC₃.1 hB₃.1 hB₃.2 hpowers₃ B.sorted (by dsimp [N] at hN; omega) (by norm_num) (fun i hi => (hAU i hi).1) (fun i hi => (hCU i hi).1) (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, width, ← hNdef, ← hWdef, bc, ab, ac, outAB, outAC, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [width, ← hNdef, ← hWdef, bc, ab, ac, outAB, outAC, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, width, ← hNdef, ← hWdef, bc, ab, ac, outAB, outAC, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> omega)
      on_goal -1 => (rintro unused μ₄ ⟨hAC,hkeep₄⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (count A.size B.size C.size : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, count, bc, ab, ac, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [count, bc, ab, ac, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, count, bc, ab, ac, width, ← hNdef, ← hWdef, LightBandTable.time, LightBandTable.rowTime, LightBandLookup.time, LightBandLookup.searchTime, powTableTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,⟨?_,?_,?_⟩,?_⟩
  · intro j hj k hk
    have hoff : j*C.size+k < bc := by
      have hh := Nat.mul_le_mul_right C.size (show j+1 ≤ B.size by omega)
      dsimp [bc]
      nlinarith
    change μ₄ (dst+j*C.size+k) = _
    rw [hkeep₄ _ (Or.inl (by omega)),hkeep₃ _ (Or.inl (by omega))]
    simpa [LightBandTable.rowValue,sub_eq_add_neg,add_comm] using hBC j hj k hk
  · intro i hi j hj
    have hoff : i*B.size+j < ab := by
      have hh := Nat.mul_le_mul_right B.size (show i+1 ≤ A.size by omega)
      dsimp [ab]
      nlinarith
    change μ₄ (dst+bc+i*B.size+j) = _
    rw [hkeep₄ _ (Or.inl (by omega))]
    simpa [LightBandTable.rowValue,outAB] using hAB i hi j hj
  · intro i hi k hk
    simpa [LightBandTable.rowValue,outAC,outAB,bc,ab,sub_eq_add_neg,add_comm] using hAC i hi k hk
  · intro a ha
    change μ₄ a = μ a
    exact (hkeep₄ a (Or.inl (by omega))).trans (hkept₃ a ha)

def program : Program :=
  [body 1 2 3,clog2Body,powTableBody,LightBandTable.body 4,
    LightBandTable.rowBody 5,LightBandLookup.body 6,LightBandLookup.searchBody 6]

def program_procs : Procs program 0 := ⟨1,2,3,4,5,6,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets {al ah bl bh cl ch dst U d : ℕ} {μ : ℕ → ℤ}
    (A B C : Family) (hw : (lim.space : ℤ) ≤ lim.word)
    (hal : al+A.size ≤ dst) (hah : ah+A.size ≤ dst)
    (hbl : bl+B.size ≤ dst) (hbh : bh+B.size ≤ dst)
    (hcl : cl+C.size ≤ dst) (hch : ch+C.size ≤ dst)
    (hspace : space dst A.size B.size C.size ≤ lim.space)
    (hword : (word A.size B.size C.size U : ℤ) ≤ lim.word)
    (hd : d+width A.size B.size C.size+4 ≤ lim.depth)
    (hA : At μ al ah A) (hB : At μ bl bh B) (hC : At μ cl ch C)
    (hAU : Bounded A U) (hBU : Bounded B U) (hCU : Bounded C U) :
    Meets lim program 0 d [al,ah,bl,bh,cl,ch,A.size,B.size,C.size,dst] μ
      (time A.size B.size C.size)
      (fun r μ' => r = (count A.size B.size C.size : ℤ) ∧
        Tables μ' dst A B C ∧ Kept μ μ' dst) :=
  program_procs.meets A B C hw hal hah hbl hbh hcl hch hspace hword hd hA hB hC hAU hBU hCU

theorem lookup_complete (A : Family) {i : ℕ} {x : ℤ} (hi : i < A.size)
    (hl : A.lower i ≤ x) (hh : x ≤ A.upper i) :
    LightBandLookup.result A.lower A.upper A.size x = i+1 := by
  have h := BinarySearch.locate_complete A.lower A.upper A.size x
    A.sorted A.separated hi hl hh
  simp [LightBandLookup.result,h]

theorem lookup_sound (A : Family) {i : ℕ} {x : ℤ}
    (hr : LightBandLookup.result A.lower A.upper A.size x = i+1) :
    i < A.size ∧ A.lower i ≤ x ∧ x ≤ A.upper i := by
  unfold LightBandLookup.result at hr
  cases h : BinarySearch.locate A.lower A.upper A.size x with
  | none => simp [h] at hr
  | some j =>
      simp only [h,Option.map_some,Option.getD_some] at hr
      have heq : j = i := by omega
      subst j
      exact BinarySearch.locate_sound A.lower A.upper A.size x A.sorted h

theorem Tables.sound_bc {μ : ℕ → ℤ} {dst i j k : ℕ} {A B C : Family}
    (ht : Tables μ dst A B C) (hj : j < B.size) (hk : k < C.size)
    (hr : μ (dst+j*C.size+k) = (i+1 : ℕ)) :
    i < A.size ∧ Bands.Relevant A.lower A.upper B.lower B.upper C.lower C.upper (i,j,k) := by
  rw [ht.1 j hj k hk] at hr
  have hs := lookup_sound A (i := i) (by exact_mod_cast hr)
  have hB := B.nonempty j hj
  have hC := C.nonempty k hk
  refine ⟨hs.1,?_⟩
  constructor <;> dsimp only <;> omega

theorem Tables.sound_ab {μ : ℕ → ℤ} {dst i j k : ℕ} {A B C : Family}
    (ht : Tables μ dst A B C) (hi : i < A.size) (hj : j < B.size)
    (hr : μ (dst+B.size*C.size+i*B.size+j) = (k+1 : ℕ)) :
    k < C.size ∧ Bands.Relevant A.lower A.upper B.lower B.upper C.lower C.upper (i,j,k) := by
  rw [ht.2.1 i hi j hj] at hr
  have hs := lookup_sound C (i := k) (by exact_mod_cast hr)
  have hA := A.nonempty i hi
  have hB := B.nonempty j hj
  refine ⟨hs.1,?_⟩
  constructor <;> dsimp only <;> omega

theorem Tables.sound_ac {μ : ℕ → ℤ} {dst i j k : ℕ} {A B C : Family}
    (ht : Tables μ dst A B C) (hi : i < A.size) (hk : k < C.size)
    (hr : μ (dst+B.size*C.size+A.size*B.size+i*C.size+k) = (j+1 : ℕ)) :
    j < B.size ∧ Bands.Relevant A.lower A.upper B.lower B.upper C.lower C.upper (i,j,k) := by
  rw [ht.2.2 i hi k hk] at hr
  have hs := lookup_sound B (i := j) (by exact_mod_cast hr)
  have hA := A.nonempty i hi
  have hC := C.nonempty k hk
  refine ⟨hs.1,?_⟩
  constructor <;> dsimp only <;> omega

/-- The actual emitted owner tables cover every relevant triple. -/
theorem Tables.covers {μ : ℕ → ℤ} {dst : ℕ} {A B C : Family}
    (ht : Tables μ dst A B C) (i : A.Index) (j : B.Index) (k : C.Index)
    (hr : relevant A B C (i,j,k)) :
    μ (dst+j.val*C.size+k.val) = (i.val+1 : ℕ) ∨
      μ (dst+B.size*C.size+i.val*B.size+j.val) = (k.val+1 : ℕ) ∨
      μ (dst+B.size*C.size+A.size*B.size+i.val*C.size+k.val) = (j.val+1 : ℕ) := by
  change A.lower i ≤ C.upper k-B.lower j ∧ C.lower k-B.upper j ≤ A.upper i at hr
  by_cases hfirst : A.lower i < C.lower k-B.upper j
  · left
    rw [ht.1 j j.isLt k k.isLt,lookup_complete A i.isLt (by omega) hr.2]
  · by_cases hsecond : A.lower i+B.lower j ≤ C.lower k
    · right; right
      rw [ht.2.2 i i.isLt k k.isLt,lookup_complete B j.isLt (by omega) (by omega)]
    · right; left
      rw [ht.2.1 i i.isLt j j.isLt,lookup_complete C k.isLt (by omega) (by omega)]

theorem count_eq_owner_count (A B C : Family) :
    count A.size B.size C.size = (owners A B C).length := by
  rw [owners_length]
  unfold count
  ring

theorem time_bound (nA nB nC : ℕ) :
    time nA nB nC ≤ 1000*(count nA nB nC+nA+nB+nC+1)*(width nA nB nC+1) := by
  have heq : time nA nB nC = count nA nB nC*(120*width nA nB nC+190)+
      76*(nB+2*nA)+29*width nA nB nC+553 := by
    unfold time clog2Time powTableTime LightBandTable.time LightBandTable.rowTime
      LightBandLookup.time LightBandLookup.searchTime count width
    ring
  rw [heq]
  generalize count nA nB nC = D
  generalize width nA nB nC = W
  nlinarith [Nat.zero_le (D*W),Nat.zero_le (nA*W),Nat.zero_le (nB*W),Nat.zero_le (nC*W)]

theorem count_mono {a b c a' b' c' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    count a b c ≤ count a' b' c' := by
  unfold count
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hb hc) (Nat.mul_le_mul ha hb))
    (Nat.mul_le_mul ha hc)

theorem width_mono {a b c a' b' c' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    width a b c ≤ width a' b' c' := Nat.clog_mono_right 2 (by omega)

theorem time_mono {a b c a' b' c' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    time a b c ≤ time a' b' c' := by
  have hw := width_mono ha hb hc
  have hlog := Nat.clog_mono_right 2 (show a+b+c+1 ≤ a'+b'+c'+1 by omega)
  unfold time clog2Time powTableTime LightBandTable.time LightBandTable.rowTime
    LightBandLookup.time LightBandLookup.searchTime
  gcongr

end ThreeSum.LightBandEnumeration
end

section
/-! unit: Submission.ThreeSum.Radix (from Submission/Submission/ThreeSum/Radix.lean) -/

/-!
# Exact radix composition of finite local covers

The recursion enumerates only representations of one supplied target pair.
The coverage and multiplicity proofs quantify over arbitrary integer targets;
no enumeration of the square of the global modulus is used in the definition.
-/

namespace ThreeSum.Radix

open Finset
open scoped BigOperators

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

def localFiber (p : ℤ) (left right : Ω → ℤ) (a b : ℤ) : Finset Ω :=
  univ.filter fun ω => p ∣ a - left ω ∧ p ∣ b - right ω

/-- The value of a positional hash, starting with its low digit. -/
def positionalHash (p : ℤ) (raw : Ω → ℤ) : List Ω → ℤ
  | [] => 0
  | ω :: rest => raw ω + p * positionalHash p raw rest

/-- Exact candidate recursion.  Each local choice determines the next pair
of quotient targets, so carries do not create an independent branching factor. -/
def representations (p : ℤ) (left right : Ω → ℤ) : ℕ → ℤ → ℤ → Finset (List Ω)
  | 0, _, _ => {[]}
  | j + 1, a, b =>
    (localFiber p left right a b).biUnion fun ω =>
      (representations p left right j ((a - left ω) / p) ((b - right ω) / p)).image
        (List.cons ω)

/-- Divisibility through one radix digit. -/
theorem radix_divisibility (p a h t : ℤ) (hp : p ≠ 0) (j : ℕ) :
    p ^ (j + 1) ∣ a - (h + p * t) ↔
      p ∣ a - h ∧ p ^ j ∣ (a - h) / p - t := by
  constructor
  · intro hd
    have hd₁ : p ∣ a - h := by
      have hpow : p ∣ p ^ (j + 1) := dvd_pow_self _ (by omega)
      have hm : p ∣ p * t := dvd_mul_right _ _
      have hs := Int.dvd_add (dvd_trans hpow hd) hm
      convert hs using 1 <;> ring
    refine ⟨hd₁, ?_⟩
    have heq := Int.mul_ediv_cancel' hd₁
    have hrew : a - (h + p * t) = p * ((a - h) / p - t) := by
      nlinarith
    rw [hrew, pow_succ', mul_dvd_mul_iff_left hp] at hd
    exact hd
  · rintro ⟨hd₁, hd₂⟩
    have heq := Int.mul_ediv_cancel' hd₁
    have hrew : a - (h + p * t) = p * ((a - h) / p - t) := by
      nlinarith
    rw [hrew, pow_succ', mul_dvd_mul_iff_left hp]
    exact hd₂

/-- The recursive family contains exactly all positional representations,
including their distinct schedules and local edge choices. -/
theorem mem_representations (p : ℤ) (hp : p ≠ 0) (left right : Ω → ℤ)
    (j : ℕ) (a b : ℤ) (xs : List Ω) :
    xs ∈ representations p left right j a b ↔
      xs.length = j ∧ p ^ j ∣ a - positionalHash p left xs ∧
        p ^ j ∣ b - positionalHash p right xs := by
  induction j generalizing a b xs with
  | zero =>
    cases xs <;> simp [representations, positionalHash]
  | succ j ih =>
    cases xs with
    | nil => simp [representations, positionalHash]
    | cons ω xs =>
      have hm : ω :: xs ∈ representations p left right (j + 1) a b ↔
          ω ∈ localFiber p left right a b ∧
            xs ∈ representations p left right j ((a - left ω) / p) ((b - right ω) / p) := by
        simp [representations]
      rw [hm, ih]
      simp only [localFiber, mem_filter, mem_univ, true_and, List.length_cons,
        Nat.add_right_cancel_iff, positionalHash, radix_divisibility p _ _ _ hp]
      tauto

/-- Every pair is globally covered if every local pair has a choice. -/
theorem representations_nonempty (p : ℤ) (left right : Ω → ℤ)
    (hcover : ∀ a b, (localFiber p left right a b).Nonempty)
    (j : ℕ) (a b : ℤ) : (representations p left right j a b).Nonempty := by
  induction j generalizing a b with
  | zero => exact singleton_nonempty _
  | succ j ih =>
    obtain ⟨ω, hω⟩ := hcover a b
    obtain ⟨xs, hxs⟩ := ih ((a - left ω) / p) ((b - right ω) / p)
    refine ⟨ω :: xs, ?_⟩
    exact mem_biUnion.mpr ⟨ω, hω, mem_image.mpr ⟨xs, hxs, rfl⟩⟩

/-- Multiplicity compounds once per local choice; there is no extra carry
factor in the global bound. -/
theorem representations_card_le (p : ℤ) (left right : Ω → ℤ) (B : ℕ)
    (hcap : ∀ a b, (localFiber p left right a b).card ≤ B)
    (j : ℕ) (a b : ℤ) : (representations p left right j a b).card ≤ B ^ j := by
  induction j generalizing a b with
  | zero => simp [representations]
  | succ j ih =>
    calc
      (representations p left right (j + 1) a b).card ≤
          ∑ ω ∈ localFiber p left right a b,
            ((representations p left right j ((a - left ω) / p)
              ((b - right ω) / p)).image (List.cons ω)).card := card_biUnion_le
      _ ≤ ∑ _ω ∈ localFiber p left right a b, B ^ j := by
        apply sum_le_sum
        intro ω _
        exact card_image_le.trans (ih _ _)
      _ = (localFiber p left right a b).card * B ^ j := by simp
      _ ≤ B * B ^ j := Nat.mul_le_mul_right _ (hcap a b)
      _ = B ^ (j + 1) := by ring

/-- A single combined finite theorem exposes both parts needed by the caller. -/
theorem radix_cover_and_cap (p : ℤ) (hp : p ≠ 0) (left right : Ω → ℤ) (B : ℕ)
    (hcover : ∀ a b, (localFiber p left right a b).Nonempty)
    (hcap : ∀ a b, (localFiber p left right a b).card ≤ B)
    (j : ℕ) (a b : ℤ) :
    (∃ xs, xs.length = j ∧ p ^ j ∣ a - positionalHash p left xs ∧
      p ^ j ∣ b - positionalHash p right xs) ∧
    (representations p left right j a b).card ≤ B ^ j := by
  obtain ⟨xs, hxs⟩ := representations_nonempty p left right hcover j a b
  exact ⟨⟨xs, (mem_representations p hp left right j a b xs).mp hxs⟩,
    representations_card_le p left right B hcap j a b⟩

end ThreeSum.Radix
end

section
/-! unit: Submission.ThreeSum.GlobalEncoding (from Submission/Submission/ThreeSum/GlobalEncoding.lean) -/

/-!
# Concrete retained choices and the global radix encoding

The local choice type retains the occurrence of a map in the deterministic
schedule.  Repeated chosen maps therefore keep their representation
multiplicity.  Canonical integer lifts of their one-hot coefficients feed
the radix recursion, whose coverage and cap are instantiated here with no
local-cover assumptions.
-/

namespace ThreeSum.GlobalEncoding

set_option maxRecDepth 8000

open Finset
open scoped BigOperators
open LocalGraph LocalCoverBounds LocalHashMoments

def scheduleSize (h : ℕ) : ℕ := scheduleLength h (localPrime h)

theorem scheduleSize_eq_length (h : ℕ) : scheduleSize h = (localSchedule h).length := by
  rw [localSchedule_length]
  rfl

abbrev Occurrence (h : ℕ) := Fin (scheduleSize h)

def mapAt (h : ℕ) (i : Occurrence h) : Weight (512 * h) (LocalField h) :=
  (localSchedule h).get (Fin.cast (scheduleSize_eq_length h) i)

private theorem exists_list_index {α : Type*} (xs : List α) {n : ℕ}
    (hn : n = xs.length) (x : α) (hx : x ∈ xs) :
    ∃ i : Fin n, xs.get (Fin.cast hn i) = x := by
  subst n
  simpa only [Fin.cast_refl, id_eq] using List.mem_iff_get.mp hx

theorem mapAt_exists {h : ℕ} {w : Weight (512 * h) (LocalField h)}
    (hw : w ∈ localSchedule h) : ∃ i : Occurrence h, mapAt h i = w := by
  exact exists_list_index (localSchedule h) (scheduleSize_eq_length h) w hw

def Survives (h : ℕ) (i : Occurrence h) (e : Edge (512 * h) h) : Prop :=
  HashFamily.bucketSize (leftVertices (512 * h) h) (mapAt h i)
      (HashFamily.hashValue (mapAt h i) (left e)) ≤ localBucketCap h ∧
    HashFamily.bucketSize (rightVertices (512 * h) h) (mapAt h i)
      (HashFamily.hashValue (mapAt h i) (right e)) ≤ localBucketCap h

instance (h : ℕ) (i : Occurrence h) (e : Edge (512 * h) h) :
    Decidable (Survives h i e) := by unfold Survives; infer_instance

/-- A choice includes its schedule occurrence as well as its retained edge. -/
abbrev RetainedChoice (h : ℕ) :=
  {p : Occurrence h × Edge (512 * h) h // Survives h p.1 p.2}

def occurrence {h : ℕ} (c : RetainedChoice h) : Occurrence h := c.val.1
def edge {h : ℕ} (c : RetainedChoice h) : Edge (512 * h) h := c.val.2

theorem retained_survives {h : ℕ} (c : RetainedChoice h) :
    Survives h (occurrence c) (edge c) := c.property

/-- Sum of the canonical integer representatives of the selected symbol
weights. This is the raw integer sum before reduction modulo the prime. -/
def rawHash {h L : ℕ} (w : Weight L (LocalField h)) (s : Fin L → Bool) : ℤ :=
  ∑ i, ((w (i, s i)).val : ℤ)

theorem rawHash_cast {h L : ℕ} (w : Weight L (LocalField h)) (s : Fin L → Bool) :
    (rawHash w s : LocalField h) = HashFamily.hashValue w s := by
  simp [rawHash, HashFamily.hashValue]

theorem rawHash_nonnegative {h L : ℕ} (w : Weight L (LocalField h)) (s : Fin L → Bool) :
    0 ≤ rawHash w s := Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)

theorem rawHash_upper {h L : ℕ} (w : Weight L (LocalField h)) (s : Fin L → Bool) :
    rawHash w s ≤ (L : ℤ) * (localPrime h - 1) := by
  calc
    rawHash w s ≤ ∑ _i : Fin L, ((localPrime h : ℤ) - 1) := by
      unfold rawHash
      apply Finset.sum_le_sum
      intro i _
      have hi : ((w (i, s i)).val : ℤ) < (localPrime h : ℤ) := by
        exact_mod_cast (w (i, s i)).val_lt
      omega
    _ = _ := by simp [mul_sub]

theorem dvd_sub_rawHash_iff {h L : ℕ} (a : ℤ)
    (w : Weight L (LocalField h)) (s : Fin L → Bool) :
    (localPrime h : ℤ) ∣ a - rawHash w s ↔
      HashFamily.hashValue w s = (a : LocalField h) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, rawHash_cast, sub_eq_zero]
  exact eq_comm

def rawLeft {h : ℕ} (c : RetainedChoice h) : ℤ :=
  rawHash (mapAt h (occurrence c)) (left (edge c))

def rawRight {h : ℕ} (c : RetainedChoice h) : ℤ :=
  rawHash (mapAt h (occurrence c)) (right (edge c))

theorem mem_localFiber {h : ℕ} (a b : ℤ) (c : RetainedChoice h) :
    c ∈ Radix.localFiber (localPrime h) rawLeft rawRight a b ↔
      HashFamily.hashValue (mapAt h (occurrence c)) (left (edge c)) = (a : LocalField h) ∧
      HashFamily.hashValue (mapAt h (occurrence c)) (right (edge c)) = (b : LocalField h) := by
  simp only [Radix.localFiber, Finset.mem_filter, Finset.mem_univ, true_and,
    rawLeft, rawRight, dvd_sub_rawHash_iff]

theorem localFiber_nonempty {h : ℕ} (hh : 0 < h) (a b : ℤ) :
    (Radix.localFiber (localPrime h) rawLeft rawRight a b : Finset (RetainedChoice h)).Nonempty := by
  obtain ⟨w, hw, e, ha, hb, hL, hR⟩ :=
    localSchedule_represents hh (a : LocalField h) (b : LocalField h)
  obtain ⟨i, hmap⟩ := mapAt_exists hw
  have hs : Survives h i e := by
    unfold Survives
    rw [hmap, ha, hb]
    exact ⟨hL, hR⟩
  refine ⟨⟨(i, e), hs⟩, (mem_localFiber a b _).mpr ?_⟩
  change HashFamily.hashValue (mapAt h i) (left e) = (a : LocalField h) ∧
    HashFamily.hashValue (mapAt h i) (right e) = (b : LocalField h)
  rw [hmap]
  exact ⟨ha, hb⟩

set_option maxHeartbeats 1000000 in
private theorem occurrence_fiber_bound (h : ℕ) (a b : ℤ) (i : Occurrence h) :
    ((Radix.localFiber (localPrime h) rawLeft rawRight a b : Finset (RetainedChoice h)).filter
      (fun c => occurrence c = i)).card ≤ localBucketCap h ^ 2 := by
  let hits : Finset (Edge (512 * h) h) := Finset.univ.filter fun e =>
    mapAt h i ∈ HashFamily.trimmedPairEvent (left e) (right e)
      (a : LocalField h) (b : LocalField h)
      (leftVertices (512 * h) h) (rightVertices (512 * h) h) (localBucketCap h)
  have hcount : ((Radix.localFiber (localPrime h) rawLeft rawRight a b :
      Finset (RetainedChoice h)).filter (fun c => occurrence c = i)).card ≤ hits.card := by
    apply Finset.card_le_card_of_injOn edge
    · intro c hc
      obtain ⟨hc, hi⟩ := Finset.mem_filter.mp hc
      obtain ⟨ha, hb⟩ := (mem_localFiber a b c).mp hc
      simp only [hi] at ha hb
      have hs := retained_survives c
      simp only [Survives, hi, ha, hb] at hs
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      apply Finset.mem_filter.mpr
      refine ⟨?_, hs⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simpa only [hi] using And.intro ha hb⟩
    · intro c hc d hd he
      apply Subtype.ext
      apply Prod.ext
      · exact (Finset.mem_filter.mp hc).2.trans (Finset.mem_filter.mp hd).2.symm
      · exact he
  exact hcount.trans (local_representation_cap h (mapAt h i) (a, b))

/-- The exact local cap counts map occurrences separately, including
repetitions in the chosen greedy schedule. -/
theorem localFiber_card_bound (h : ℕ) (a b : ℤ) :
    (Radix.localFiber (localPrime h) rawLeft rawRight a b : Finset (RetainedChoice h)).card ≤
      scheduleSize h * localBucketCap h ^ 2 := by
  calc
    _ = ∑ i : Occurrence h,
        ((Radix.localFiber (localPrime h) rawLeft rawRight a b : Finset (RetainedChoice h)).filter
          (fun c => occurrence c = i)).card := by
      exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _i : Occurrence h, localBucketCap h ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact occurrence_fiber_bound h a b i
    _ = _ := by simp [Occurrence]

def representations (h J : ℕ) (a b : ℤ) : Finset (List (RetainedChoice h)) :=
  Radix.representations (localPrime h) rawLeft rawRight J a b

def globalModulus (h J : ℕ) : ℤ := (localPrime h : ℤ) ^ J

def representationCap (h J : ℕ) : ℕ :=
  (scheduleSize h * localBucketCap h ^ 2) ^ J

theorem mem_representations (h J : ℕ) (a b : ℤ) (xs : List (RetainedChoice h)) :
    xs ∈ representations h J a b ↔ xs.length = J ∧
      globalModulus h J ∣ a - Radix.positionalHash (localPrime h) rawLeft xs ∧
      globalModulus h J ∣ b - Radix.positionalHash (localPrime h) rawRight xs := by
  exact Radix.mem_representations (localPrime h)
    (by exact_mod_cast (localPrime_pos h).ne') rawLeft rawRight J a b xs

theorem representations_nonempty {h : ℕ} (hh : 0 < h) (J : ℕ) (a b : ℤ) :
    (representations h J a b).Nonempty :=
  Radix.representations_nonempty (localPrime h) rawLeft rawRight
    (localFiber_nonempty hh) J a b

theorem representations_card_bound (h J : ℕ) (a b : ℤ) :
    (representations h J a b).card ≤ representationCap h J :=
  Radix.representations_card_le (localPrime h) rawLeft rawRight
    (scheduleSize h * localBucketCap h ^ 2) (localFiber_card_bound h) J a b

/-- Actual global coverage and multiplicity, with no probabilistic, graph,
prime, or local-cover assumptions. -/
theorem global_cover_and_cap {h : ℕ} (hh : 0 < h) (J : ℕ) (a b : ℤ) :
    (∃ xs : List (RetainedChoice h), xs.length = J ∧
      globalModulus h J ∣ a - Radix.positionalHash (localPrime h) rawLeft xs ∧
      globalModulus h J ∣ b - Radix.positionalHash (localPrime h) rawRight xs) ∧
      (representations h J a b).card ≤ representationCap h J := by
  obtain ⟨xs, hxs⟩ := representations_nonempty hh J a b
  exact ⟨⟨xs, (mem_representations h J a b xs).mp hxs⟩,
    representations_card_bound h J a b⟩

/-- The integer difference contribution is determined by the equality
positions alone. Positions in the output subset contribute zero. -/
def rawOutput {h L : ℕ} (w : Weight L (LocalField h)) (Q : Finset (Fin L)) : ℤ :=
  ∑ i, if i ∈ Q then 0 else ((w (i, true)).val : ℤ) - ((w (i, false)).val : ℤ)

theorem rawHash_difference {h L k : ℕ} (w : Weight L (LocalField h))
    (e : Edge L k) :
    rawHash w (right e) - rawHash w (left e) = rawOutput w (output e) := by
  unfold rawHash rawOutput
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hd := Finset.disjoint_left.mp (edge_data e).2.2
  by_cases hs : i ∈ e.val.1 <;> by_cases hv : i ∈ e.val.2 <;>
    simp_all [left, right, leftWord, rightWord, output]

/-- An output record retains the chosen-map occurrence and the union of the
two disjoint endpoint subsets. It forgets the internal partition. -/
abbrev OutputBlock (h : ℕ) :=
  Occurrence h × {Q // Q ∈ LayerCounts.vertices (512 * h) (2 * h)}

def blockOfChoice {h : ℕ} (c : RetainedChoice h) : OutputBlock h :=
  (occurrence c, ⟨output (edge c), LayerCounts.mem_vertices.mpr (output_card (edge c))⟩)

def blockKey {h : ℕ} (b : OutputBlock h) : ℤ := rawOutput (mapAt h b.1) b.2.val

theorem blockKey_choice {h : ℕ} (c : RetainedChoice h) :
    blockKey (blockOfChoice c) = rawRight c - rawLeft c :=
  (rawHash_difference (mapAt h (occurrence c)) (edge c)).symm

theorem outputBlock_card (h : ℕ) :
    Fintype.card (OutputBlock h) = scheduleSize h * outputCount (512 * h) h := by
  simp only [OutputBlock, Fintype.card_prod, Occurrence, Fintype.card_fin,
    Fintype.card_coe, LayerCounts.vertices_card, outputCount]

abbrev GlobalOutput (h J : ℕ) := Fin J → OutputBlock h

theorem globalOutput_card (h J : ℕ) :
    Fintype.card (GlobalOutput h J) =
      scheduleSize h ^ J * outputCount (512 * h) h ^ J := by
  simp only [GlobalOutput, Fintype.card_fun, Fintype.card_fin, outputBlock_card, mul_pow]

def globalKey {h J : ℕ} (q : GlobalOutput h J) : ℤ :=
  Radix.positionalHash (localPrime h) blockKey (List.ofFn q)

theorem positionalHash_difference {h : ℕ} (xs : List (RetainedChoice h)) :
    Radix.positionalHash (localPrime h) rawRight xs -
      Radix.positionalHash (localPrime h) rawLeft xs =
        Radix.positionalHash (localPrime h) blockKey (xs.map blockOfChoice) := by
  induction xs with
  | nil => simp [Radix.positionalHash]
  | cons c xs ih =>
      simp only [List.map_cons, Radix.positionalHash, blockKey_choice]
      rw [← ih]
      ring

def outputOfChoices {h J : ℕ} (xs : List (RetainedChoice h)) (hlen : xs.length = J) :
    GlobalOutput h J :=
  fun i => blockOfChoice (xs.get (Fin.cast hlen.symm i))

theorem ofFn_outputOfChoices {h J : ℕ} (xs : List (RetainedChoice h))
    (hlen : xs.length = J) :
    List.ofFn (outputOfChoices xs hlen) = xs.map blockOfChoice := by
  subst J
  exact List.ofFn_getElem_eq_map xs blockOfChoice

/-- The exact, unreduced global hash difference depends only on the
occurrence/output tuple, and hence is independent of every internal split. -/
theorem globalKey_outputOfChoices {h J : ℕ} (xs : List (RetainedChoice h))
    (hlen : xs.length = J) :
    globalKey (outputOfChoices xs hlen) =
      Radix.positionalHash (localPrime h) rawRight xs -
        Radix.positionalHash (localPrime h) rawLeft xs := by
  rw [globalKey, ofFn_outputOfChoices, positionalHash_difference]

theorem output_key_congruence {h J : ℕ} {a b : ℤ}
    {xs : List (RetainedChoice h)} (hxs : xs ∈ representations h J a b) :
    globalModulus h J ∣ (b - a) -
      globalKey (outputOfChoices xs ((mem_representations h J a b xs).mp hxs).1) := by
  obtain ⟨hlen, ha, hb⟩ := (mem_representations h J a b xs).mp hxs
  rw [globalKey_outputOfChoices]
  have he : (b - a) -
      (Radix.positionalHash (localPrime h) rawRight xs -
        Radix.positionalHash (localPrime h) rawLeft xs) =
      (b - Radix.positionalHash (localPrime h) rawRight xs) -
        (a - Radix.positionalHash (localPrime h) rawLeft xs) := by ring
  rw [he]
  exact dvd_sub hb ha

/-- For every integer target pair there is a retained representation whose
output belongs to the explicitly bounded occurrence/output product and
whose output key is the target difference modulo the global modulus. -/
theorem global_output_cover {h : ℕ} (hh : 0 < h) (J : ℕ) (a b : ℤ) :
    ∃ xs ∈ representations h J a b, ∃ q : GlobalOutput h J,
      globalKey q = Radix.positionalHash (localPrime h) rawRight xs -
        Radix.positionalHash (localPrime h) rawLeft xs ∧
      globalModulus h J ∣ (b - a) - globalKey q := by
  obtain ⟨xs, hxs⟩ := representations_nonempty hh J a b
  let hlen := ((mem_representations h J a b xs).mp hxs).1
  exact ⟨xs, hxs, outputOfChoices xs hlen, globalKey_outputOfChoices xs hlen,
    output_key_congruence hxs⟩

end ThreeSum.GlobalEncoding
end


