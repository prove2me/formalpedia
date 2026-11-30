-- Prove2me | solution 1 for ActuarialValuation.netLevelPremium_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-09T07:09:12.339031+00:00
-- url     : https://prove2.me/submissions/b86f635f-f74d-48a4-85ae-a57a1bef67b1

import Mathlib
import Definitions.hex_d5.hex_1a.Def_actuarial_termAssurancePV
import Definitions.hex_aa.hex_e3.Def_actuarial_premiumDuePV
import Definitions.hex_72.hex_88.Def_actuarial_termPolicyLossPV
import Definitions.hex_f5.hex_31.Def_actuarial_netLevelPremium
import Theorems.hex_89.hex_c4.Thm_ActuarialValuation_deathYearEvent_measurable
import Theorems.hex_e9.hex_45.Thm_ActuarialValuation_presentValue_memLp_two
import Theorems.hex_2d.hex_a5.Thm_ActuarialValuation_premiumDuePV_integrable
import Theorems.hex_4e.hex_7a.Thm_ActuarialValuation_premiumDuePV_expectation_positive
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory
open ActuarialValuation

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Ω → ℕ) (hK : Measurable K)
    (v : ℝ) (n : ℕ) (b : ℝ) (hn : 0 < n) (hv : 0 ≤ v)
    : (∫ ω, termPolicyLossPV K v n b
        (netLevelPremium P K v n b) ω ∂P) = 0 := by
  have htrig : ∀ k ∈ Finset.range n,
      MeasurableSet (deathYearEvent K k) := by
    intro k hk
    exact deathYearEvent_measurable K hK k
  have hL2 : MemLp (termAssurancePV K v n) 2 P := by
    unfold termAssurancePV
    exact presentValue_memLp_two P (Finset.range n)
      (fun k : ℕ => k + 1) (fun t : ℕ => v ^ t)
      (fun _ : ℕ => (1 : ℝ)) (deathYearEvent K) htrig
  have hA : Integrable (termAssurancePV K v n) P :=
    hL2.integrable (by norm_num)
  have hY : Integrable (premiumDuePV K v n) P :=
    premiumDuePV_integrable P K hK v n
  have hlin (q : ℝ) :
      (∫ ω, termPolicyLossPV K v n b q ω ∂P) =
      b * (∫ ω, termAssurancePV K v n ω ∂P) -
      q * (∫ ω, premiumDuePV K v n ω ∂P) := by
    change (∫ ω, b * termAssurancePV K v n ω -
        q * premiumDuePV K v n ω ∂P) = _
    rw [integral_sub (hA.const_mul b) (hY.const_mul q)]
    simp only [integral_const_mul]
  have hpos : 0 < ∫ ω, premiumDuePV K v n ω ∂P :=
    premiumDuePV_expectation_positive P K hK v n hn hv
  have hne : (∫ ω, premiumDuePV K v n ω ∂P) ≠ 0 := ne_of_gt hpos
  rw [hlin (netLevelPremium P K v n b)]
  unfold netLevelPremium
  field_simp [hne]
  ring
