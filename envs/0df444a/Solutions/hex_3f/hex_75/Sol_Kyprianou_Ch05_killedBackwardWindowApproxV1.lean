-- Prove2me | solution 1 for Kyprianou.Ch05.killedBackwardWindowApproxV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:44:21.599728+00:00
-- url     : https://prove2.me/submissions/cfb2c07b-540f-4a2c-ac65-9e3b3a24c366

import Theorems.hex_c4.hex_7b.Thm_Kyprianou_Ch05_backwardWindowCofinalSequenceV1
import Theorems.hex_69.hex_09.Thm_Kyprianou_Ch05_jointMonotonePassageClockBorelV1
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_a0.hex_0a.Thm_Kyprianou_Ch05_killedMarkedEventNullMeasurableV1
import Theorems.hex_cc.hex_4e.Thm_Kyprianou_Ch05_killedBackwardWindowMarkedAEV1
import Theorems.hex_ee.hex_80.Thm_Kyprianou_Ch05_killedBackwardWindowIntersectionSubsetV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- The countable decreasing backward-window events are null measurable, and their intersection is almost surely contained in exact creeping. Continuity from above gives a window with probability below any strict upper bound on the creeping probability. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hInfinite : Pi (Set.Ioi (0 : Real)) = ⊤)
    (x c : ℝ) (hx : 0 < x) (hc : creepingProbability P Y death x < c) :
    ∃ r : ℝ, 0 < r ∧ r < x ∧
      (P {w | ∃ s : NNReal, (s : WithTop NNReal) < death w ∧ r ≤ Y s w ∧ Y s w < x}).toReal < c := by
  let W : ℝ → Set Omega := fun r => {w | ∃ s : NNReal,
    (s : WithTop NNReal) < death w ∧ r ≤ Y s w ∧ Y s w < x}
  obtain ⟨r,hrmono,hr,hcof⟩ := backwardWindowCofinalSequenceV1 x hx
  have hmono : Antitone (fun n => W (r n)) := by
    intro n m hnm w hw
    obtain ⟨s,hs,hsr,hsx⟩ := hw
    exact ⟨s,hs,(hrmono hnm).trans hsr,hsx⟩
  obtain ⟨T,hTm,hT⟩ := jointMonotonePassageClockBorelV1
  obtain ⟨E,hEm,hE⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  have hm (n : ℕ) : NullMeasurableSet (W (r n)) P := by
    have h := killedMarkedEventNullMeasurableV1 P Y death eta hKilled T hTm hT E hEm hE
      (r n) (hr n).1 (Iio x) measurableSet_Iio
    exact h.congr (killedBackwardWindowMarkedAEV1 P Y Yleft death eta d Pi Phi
      hKilled hTriplet hLaplaceLaw hLeft hInfinite (r n) x (hr n).1).symm
  have he := measure_iInter_of_ae_antitone
    (Filter.Eventually.of_forall fun w n m hnm hm => hmono hnm hm)
    hm ⟨0,measure_ne_top P _⟩
  have hsub : ∀ᵐ w ∂P, w ∈ (⋂ n, W (r n)) →
      w ∈ {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0} := by
    filter_upwards [killedBackwardWindowIntersectionSubsetV1 P Y Yleft death eta d Pi Phi
      hKilled hTriplet hLaplaceLaw hLeft hInfinite x hx] with w hw
    intro h
    apply hw
    intro y hy hyx
    obtain ⟨n,hn⟩ := hcof y hyx
    obtain ⟨s,hs,hsr,hsx⟩ := Set.mem_iInter.mp h n
    exact ⟨s,hs,hn.le.trans hsr,hsx⟩
  have hle : P (⋂ n, W (r n)) ≤ P {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0} := measure_mono_ae hsub
  rw [he] at hle
  have hcn : 0 ≤ creepingProbability P Y death x := ENNReal.toReal_nonneg
  have hcpos : 0 < c := hcn.trans_lt hc
  have hc' : P {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0} <
      ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact (ENNReal.ofReal_lt_ofReal_iff hcpos).mpr hc
  have hi : (⨅ n, P (W (r n))) < ENNReal.ofReal c := hle.trans_lt hc'
  obtain ⟨n,hn⟩ := iInf_lt_iff.mp hi
  refine ⟨r n,(hr n).1,(hr n).2,?_⟩
  exact (ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mpr hn |>.trans_eq (ENNReal.toReal_ofReal hcpos.le)
