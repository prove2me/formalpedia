-- Prove2me | solution 1 for Kyprianou.Ch05.killedPassageMarkedDiscountKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:25:51.335406+00:00
-- url     : https://prove2.me/submissions/4afb280d-dec7-4480-98fa-d04c54cbfb0f

import Theorems.hex_3d.hex_13.Thm_Kyprianou_Ch05_killedPathRandomClockSurvivalV1
import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

/-- Independent exponential survival and the universal measurable right evaluation give the discounted distribution of the stopped value at a strict passage clock, including exact creeping. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (T : ℝ × (NNReal → ℝ) → ENNReal) (hTm : Measurable T)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t}))
    (E : (NNReal → ℝ) × NNReal → ℝ) (hEm : Measurable E)
    (hE : ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
      ∀ t, E (f,t) = f t)
    (x : ℝ) (hx : 0 < x) (B : Set ℝ) (hB : MeasurableSet B) :
    P {w | PassageFinite Y death x w ∧ Y (passageFiniteTime Y death x w) w ∈ B} =
      ∫⁻ f, if E (f,(T (x,f)).toNNReal) ∈ B ∧ T (x,f) ≠ ⊤ then
        ENNReal.ofReal (Real.exp (-eta * (T (x,f)).toReal)) else 0
        ∂(P.map (fun w t => Y t w)) := by
  classical
  let Tx : (NNReal → ℝ) → ENNReal := fun f => T (x,f)
  have hTx : Measurable Tx := hTm.comp (measurable_const.prodMk measurable_id)
  let C : Set (NNReal → ℝ) := {f | E (f,(Tx f).toNNReal) ∈ B}
  have hC : MeasurableSet C := hB.preimage (hEm.comp
    (measurable_id.prodMk (ENNReal.measurable_toNNReal.comp hTx)))
  have hEq : {w | PassageFinite Y death x w ∧ Y (passageFiniteTime Y death x w) w ∈ B} =ᵐ[P]
      {w | (fun t => Y t w) ∈ C ∧ Tx (fun t => Y t w) < (death w : ENNReal)} := by
    filter_upwards [hKilled.1.2,hKilled.1.1.cadlag_ae] with w hm hc
    let f : NNReal → ℝ := fun t => Y t w
    have hz : f 0 = 0 := congrFun hKilled.1.1.start_zero w
    have hclock := strictKilledClockFromUnkilledV1 Y death x w (Tx f) (hT x f hx hm hz)
    apply propext
    change (PassageFinite Y death x w ∧ Y (passageFiniteTime Y death x w) w ∈ B) ↔
      (E (f,(Tx f).toNNReal) ∈ B ∧ Tx f < (death w : ENNReal))
    by_cases hd : Tx f < (death w : ENNReal)
    · rw [if_pos hd] at hclock
      have hf : PassageFinite Y death x w := by
        intro ht
        rw [ht] at hclock
        exact (ne_of_lt (hd.trans_le le_top)) hclock.symm
      have ht : passageFiniteTime Y death x w = (Tx f).toNNReal :=
        congrArg ENNReal.toNNReal hclock
      rw [ht,hE f (fun t => (hc t).1)]
      exact ⟨fun h => ⟨h.2,hd⟩,fun h => ⟨hf,h.1⟩⟩
    · rw [if_neg hd] at hclock
      exact ⟨fun h => False.elim (h.1 hclock),fun h => False.elim (hd h.2)⟩
  rw [measure_congr hEq]
  exact killedPathRandomClockSurvivalV1 P Y death eta hKilled Tx hTx C hC
