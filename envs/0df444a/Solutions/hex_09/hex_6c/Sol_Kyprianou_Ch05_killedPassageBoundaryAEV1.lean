-- Prove2me | solution 1 for Kyprianou.Ch05.killedPassageBoundaryAEV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:02:21.676345+00:00
-- url     : https://prove2.me/submissions/815defa8-3f81-42ea-be51-aef1505944ab

import Theorems.hex_69.hex_09.Thm_Kyprianou_Ch05_jointMonotonePassageClockBorelV1
import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Theorems.hex_b1.hex_8f.Thm_Kyprianou_Ch05_monotoneStrictPassageBoundaryV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- The finite killed clock equals the finite un-killed clock before death. Right continuity and the left-limit version give nonnegative overshoot and an undershoot in the feasible interval. -/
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
    (x : ℝ) (hx : 0 < x) :
    ∀ᵐ w ∂P, PassageFinite Y death x w →
      0 ≤ passageOvershoot Y death x w ∧ passageUndershoot Y Yleft death x w ∈ Icc 0 x := by
  obtain ⟨T,hTm,hT⟩ := jointMonotonePassageClockBorelV1
  filter_upwards [hKilled.1.2,hKilled.1.1.cadlag_ae,hLeft] with w hm hc hl
  intro hf
  let f : NNReal → ℝ := fun t => Y t w
  have hz : f 0 = 0 := congrFun hKilled.1.1.start_zero w
  have ht := hT x f hx hm hz
  have hclock := strictKilledClockFromUnkilledV1 Y death x w (T (x,f)) ht
  have hd : T (x,f) < (death w : ENNReal) := by
    by_contra hd
    rw [if_neg hd] at hclock
    exact hf hclock
  rw [if_pos hd] at hclock
  have hfin : T (x,f) ≠ ⊤ := ne_of_lt (hd.trans_le le_top)
  have htime : passageFiniteTime Y death x w = (T (x,f)).toNNReal :=
    congrArg ENNReal.toNNReal hclock
  obtain ⟨hpos,hpost,hpre⟩ := monotoneStrictPassageBoundaryV1 f hm hz
    (fun t => (hc t).1) x hx (T (x,f)) ht hfin
  let t := (T (x,f)).toNNReal
  letI : (nhdsWithin t (Iio t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hpos⟩
  have hleft : Yleft t w = Function.leftLim f t :=
    tendsto_nhds_unique (hl t hpos) (hm.tendsto_leftLim t)
  unfold passageOvershoot passageUndershoot
  rw [htime,hleft]
  exact ⟨sub_nonneg.mpr hpost,⟨sub_nonneg.mpr hpre.2,sub_le_self x hpre.1⟩⟩
