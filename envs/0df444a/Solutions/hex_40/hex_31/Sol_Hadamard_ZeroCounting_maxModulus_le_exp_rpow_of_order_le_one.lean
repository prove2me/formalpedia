-- Prove2me | solution 1 for Hadamard.ZeroCounting.maxModulus_le_exp_rpow_of_order_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:03:12.06817+00:00
-- url     : https://prove2.me/submissions/a9309baa-b004-48a2-aa33-68865032282d

import Mathlib.Analysis.Complex.JensenFormula
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_9e.hex_4c.Def_Hadamard_ZeroCounting
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_ea.hex_c3.Thm_Hadamard_maxModulus_le_of_forall_norm_le
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


section
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators
namespace Hadamard
namespace ZeroCounting
open Metric MeromorphicOn
private lemma isBoundedUnder_orderAux_of_hasFiniteOrder (f : ℂ → ℂ) (hf : hasFiniteOrder f) :
    IsBoundedUnder (· ≤ ·) atTop (orderAux f) := by
  classical
  obtain ⟨hf_diff, ρ₀, R₀, hf_bound⟩ := hf
  refine isBoundedUnder_of_eventually_le (u := orderAux f) (a := max ρ₀ 0) ?_
  refine (eventually_atTop.2 ⟨max R₀ 2, ?_⟩)
  intro r hr
  have hr_ge_R0 : R₀ ≤ r := le_trans (le_max_left _ _) hr
  have hr_ge2 : (2 : ℝ) ≤ r := le_trans (le_max_right _ _) hr
  have hr_pos : 0 < r := by linarith
  have hr_gt1 : 1 < r := by linarith
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt1
  by_cases hM : maxModulus f r > 1
  · have hM_le : maxModulus f r ≤ Real.exp (r ^ ρ₀) := by
      refine maxModulus_le_of_forall_norm_le f hf_diff.continuous (le_of_lt hr_pos) ?_
      intro z hz
      have hRz : R₀ ≤ ‖z‖ := by simpa [hz] using hr_ge_R0
      exact le_of_lt (by simpa [hz] using hf_bound z hRz)
    have hlogM_le : Real.log (maxModulus f r) ≤ r ^ ρ₀ := by
      have hM_pos : 0 < maxModulus f r := lt_trans (by linarith) hM
      have := Real.log_le_log hM_pos hM_le
      simpa [Real.log_exp] using this
    have hlogM_pos : 0 < Real.log (maxModulus f r) := Real.log_pos hM
    have hloglog_le :
        Real.log (Real.log (maxModulus f r)) ≤ Real.log (r ^ ρ₀) :=
      Real.log_le_log hlogM_pos hlogM_le
    have hratio_le : Real.log (Real.log (maxModulus f r)) / Real.log r ≤ ρ₀ := by
      have hlogrpow : Real.log (r ^ ρ₀) = ρ₀ * Real.log r := Real.log_rpow hr_pos ρ₀
      have : Real.log (Real.log (maxModulus f r)) ≤ ρ₀ * Real.log r :=
        le_trans hloglog_le (by rw [hlogrpow])
      exact (div_le_iff₀ hlogr_pos).2 this
    have hcond : r > 0 ∧ maxModulus f r > 1 := ⟨hr_pos, hM⟩
    have : orderAux f r ≤ ρ₀ := by simpa [orderAux, hcond] using hratio_le
    exact le_trans this (le_max_left _ _)
  · have hcond : ¬(r > 0 ∧ maxModulus f r > 1) := by
      intro hcond
      exact hM hcond.2
    simp [orderAux, hcond, le_max_right _ _]
end ZeroCounting
end Hadamard
end

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators
open Hadamard
open Hadamard.ZeroCounting
open Metric MeromorphicOn
namespace Hadamard.ZeroCounting
theorem _root_.solution (f : ℂ → ℂ)
    (hf_finite : hasFiniteOrder f) (hf_order_le : order f ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ r : ℝ, R₀ ≤ r → maxModulus f r ≤ Real.exp (r ^ (1 + ε)) := by
  classical
  intro ε hε
  have hu_bdd : IsBoundedUnder (· ≤ ·) atTop (orderAux f) :=
    isBoundedUnder_orderAux_of_hasFiniteOrder f hf_finite
  have h_limsup_le : Filter.limsup (orderAux f) atTop ≤ (1 : ℝ) := hf_order_le
  have hu_event : ∀ᶠ r : ℝ in atTop, orderAux f r < (1 : ℝ) + ε :=
    eventually_lt_add_pos_of_limsup_le (by simpa using hu_bdd) h_limsup_le hε
  -- also ensure `2 ≤ r` so `log r > 0`
  have hge2 : ∀ᶠ r : ℝ in atTop, (2 : ℝ) ≤ r := Filter.eventually_ge_atTop 2
  rcases (Filter.eventually_atTop.1 (hu_event.and hge2)) with ⟨R₀, hR₀⟩
  refine ⟨R₀, ?_⟩
  intro r hr
  have hr' := hR₀ r hr
  have haux_lt : orderAux f r < (1 : ℝ) + ε := hr'.1
  have hr_ge2 : (2 : ℝ) ≤ r := hr'.2
  have hr_pos : 0 < r := by linarith
  by_cases hM : maxModulus f r > 1
  · have hr_gt1 : 1 < r := by linarith
    have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt1
    have hcond : r > 0 ∧ maxModulus f r > 1 := ⟨hr_pos, hM⟩
    have hmain :
        Real.log (Real.log (maxModulus f r)) / Real.log r < (1 : ℝ) + ε := by
      simpa [orderAux, hcond] using haux_lt
    have hloglog :
        Real.log (Real.log (maxModulus f r)) < ((1 : ℝ) + ε) * Real.log r :=
      (div_lt_iff₀ hlogr_pos).1 hmain
    have hlogM_pos : 0 < Real.log (maxModulus f r) := Real.log_pos hM
    have hlogM : Real.log (maxModulus f r) < Real.exp (((1 : ℝ) + ε) * Real.log r) := by
      have hexp :
          Real.exp (Real.log (Real.log (maxModulus f r))) < Real.exp (((1 : ℝ) + ε) * Real.log r) :=
        (Real.exp_lt_exp).2 hloglog
      simpa [Real.exp_log hlogM_pos] using hexp
    have hexp_eq : Real.exp (((1 : ℝ) + ε) * Real.log r) = r ^ ((1 : ℝ) + ε) := by
      calc
        Real.exp (((1 : ℝ) + ε) * Real.log r) = Real.exp (Real.log r * ((1 : ℝ) + ε)) := by ring_nf
        _ = Real.exp (Real.log r) ^ ((1 : ℝ) + ε) := by simp [Real.exp_mul]
        _ = r ^ ((1 : ℝ) + ε) := by simp [Real.exp_log hr_pos]
    have hlogM' : Real.log (maxModulus f r) < r ^ ((1 : ℝ) + ε) := by
      simpa [hexp_eq] using hlogM
    have hM_pos : 0 < maxModulus f r := lt_trans (by linarith) hM
    have hM_lt : maxModulus f r < Real.exp (r ^ ((1 : ℝ) + ε)) := by
      have hexp : Real.exp (Real.log (maxModulus f r)) < Real.exp (r ^ ((1 : ℝ) + ε)) :=
        (Real.exp_lt_exp).2 hlogM'
      simpa [Real.exp_log hM_pos] using hexp
    exact le_of_lt hM_lt
  · -- If `M ≤ 1`, the bound is trivial since `exp(r^(1+ε)) ≥ 1`.
    have hM_le : maxModulus f r ≤ 1 := le_of_not_gt hM
    have hexp_ge : (1 : ℝ) ≤ Real.exp (r ^ ((1 : ℝ) + ε)) := by
      have : 0 ≤ r ^ ((1 : ℝ) + ε) := by
        exact Real.rpow_nonneg (le_of_lt hr_pos) _
      simpa using (Real.one_le_exp this)
    exact le_trans hM_le hexp_ge
end Hadamard.ZeroCounting
