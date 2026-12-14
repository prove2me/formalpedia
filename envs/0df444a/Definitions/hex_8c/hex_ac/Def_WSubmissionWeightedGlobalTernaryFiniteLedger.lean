-- Prove2me | Definitions.hex_8c.hex_ac.Def_WSubmissionWeightedGlobalTernaryFiniteLedger
-- name    : WSubmissionWeightedGlobalTernaryFiniteLedger
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:33:24.651616+00:00
-- url     : https://prove2.me/theorems/8cac962a-efd7-595e-ad58-88a40b80d3a2
-- title:
--   W module Submission.Weighted.Global.TernaryFiniteLedger
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_10.hex_ee.Def_WSubmissionWeightedGlobalTernaryEntropyRates
import Definitions.hex_96.hex_c2.Def_WSubmissionWeightedGlobalDimensionBounds
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! Finite principal dimension charges from actual typed tables and prime.
No program runtime contract is inferred from this dimension certificate. -/
noncomputable section
namespace ThreeSum.WeightedGlobalFiniteLedger
open Filter Real WeightedGlobalParameters WeightedGlobalEntropyRates WeightedGlobalCoverScale
open scoped Topology

def bankCharge (m : ℕ) : ℝ := 2*bankEntropy/outputRate m
def queryCharge (m : ℕ) : ℝ := 1+2*(outputRate m-primeRate m+queryEntropy)/outputRate m
def endpointCharge (m : ℕ) : ℝ := 2*endpointRate m/outputRate m
def histogramCharge (m : ℕ) : ℝ := 2*primeRate m/outputRate m
def incidenceCharge (m : ℕ) : ℝ := 1+2*(outputRate m-primeRate m)/outputRate m

theorem bank_charge_tendsto :
    Tendsto bankCharge atTop (𝓝 (2*bankEntropy/Hpi)) :=
  tendsto_const_nhds.div actual_output_rate Hpi_pos.ne'

theorem query_charge_tendsto :
    Tendsto queryCharge atTop (𝓝 (2-partitionEntropy/Hpi+2*queryEntropy/Hpi)) := by
  have h := (((actual_output_rate.sub actual_prime_rate).add_const queryEntropy).const_mul 2).div
    actual_output_rate Hpi_pos.ne'
  have hh := h.const_add 1
  convert hh using 1
  · rfl
  · field_simp [Hpi_pos.ne']
    ring

theorem endpoint_charge_tendsto :
    Tendsto endpointCharge atTop (𝓝 (2*Halpha/Hpi)) :=
  (actual_endpoint_rate.const_mul 2).div actual_output_rate Hpi_pos.ne'

theorem histogram_charge_tendsto :
    Tendsto histogramCharge atTop (𝓝 (1+partitionEntropy/Hpi)) := by
  have h := (actual_prime_rate.const_mul 2).div actual_output_rate Hpi_pos.ne'
  convert h using 1
  · rfl
  · field_simp [Hpi_pos.ne']

theorem incidence_charge_tendsto :
    Tendsto incidenceCharge atTop (𝓝 (2-partitionEntropy/Hpi)) := by
  have h := ((actual_output_rate.sub actual_prime_rate).const_mul 2).div
    actual_output_rate Hpi_pos.ne'
  have hh := h.const_add 1
  convert hh using 1
  · rfl
  · field_simp [Hpi_pos.ne']
    ring

def GoodBlock (m : ℕ) : Prop :=
  0 < m ∧ bankCharge m<certificateExponent ∧ queryCharge m<certificateExponent ∧
    endpointCharge m<certificateExponent ∧ histogramCharge m<certificateExponent ∧
    incidenceCharge m<certificateExponent

theorem goodBlock_eventually : ∀ᶠ m : ℕ in atTop, GoodBlock m := by
  have h := ledger_individual_bounds
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    bank_charge_tendsto.eventually (gt_mem_nhds h.1),
    query_charge_tendsto.eventually (gt_mem_nhds h.2.1),
    endpoint_charge_tendsto.eventually (gt_mem_nhds h.2.2.1),
    histogram_charge_tendsto.eventually (gt_mem_nhds h.2.2.2.1),
    incidence_charge_tendsto.eventually (gt_mem_nhds h.2.2.2.2)] with m hm hB hQ hA hP hI
  exact ⟨hm,hB,hQ,hA,hP,hI⟩

theorem positive_slopes_eventually :
    ∀ᶠ m : ℕ in atTop, 0 < outputRate m ∧ primeRate m < outputRate m := by
  have hh := actual_output_rate.eventually (lt_mem_nhds Hpi_pos)
  have hlim : 0 < Hpi-(Hpi+partitionEntropy)/2 := by
    linarith [analytic_admissibility.2.2.1]
  have hs := (actual_output_rate.sub actual_prime_rate).eventually (lt_mem_nhds hlim)
  filter_upwards [hh,hs] with m hm hs
  exact ⟨hm,by linarith⟩

theorem scale_ge_coefficient (C c d : ℕ) : c ≤ scale C c d := by
  have hc : c ≤ scaleAux C c d := by unfold scaleAux; omega
  have ht : scaleAux C c d ≤ 2*scaleAux C c d := by omega
  have hp : 2*scaleAux C c d ≤ 2^(2*scaleAux C c d) :=
    (Nat.lt_pow_self (by decide : 1 < (2 : ℕ))).le
  exact hc.trans (ht.trans hp)

/-- One exact fixed block satisfies the actual finite ledger and the
representation cap. Enlarging the carry envelope selects arbitrarily large
members of the already verified explicit scale family. -/
theorem simultaneous_fixed_block (C c d : ℕ) :
    ∃ c' : ℕ, c ≤ c' ∧ GoodBlock (scale C c' d) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp goodBlock_eventually
  refine ⟨max c N,le_max_left _ _,hN _ ?_⟩
  exact (le_max_right c N).trans (scale_ge_coefficient _ _ _)

theorem simultaneous_fixed_cost_block (C c d : ℕ) :
    ∃ c' : ℕ, c ≤ c' ∧ GoodBlock (scale C c' d) ∧
      0 < outputRate (scale C c' d) ∧ primeRate (scale C c' d) < outputRate (scale C c' d) := by
  have hgood : ∀ᶠ m : ℕ in atTop, GoodBlock m ∧ 0 < outputRate m ∧ primeRate m < outputRate m := by
    filter_upwards [goodBlock_eventually,positive_slopes_eventually] with m hg hp
    exact ⟨hg,hp⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hgood
  refine ⟨max c N,le_max_left _ _,hN _ ?_⟩
  exact (le_max_right c N).trans (scale_ge_coefficient _ _ _)

theorem simultaneous_representation_and_ledger (c d : ℕ) :
    ∃ c' : ℕ, c ≤ c' ∧ GoodBlock (scale 40000000000 c' d) ∧
      ∀ᶠ n : ℕ in atTop,
        ((localFactor 40000000000 c' d)^
          (radixLength (scale 40000000000 c' d) n) : ℝ) ≤
            (n : ℝ)^(1/10000000000 : ℝ) := by
  obtain ⟨c',hc',hg⟩ := simultaneous_fixed_block 40000000000 c d
  exact ⟨c',hc',hg,fixed_representation_eventually c' d⟩

end ThreeSum.WeightedGlobalFiniteLedger
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


