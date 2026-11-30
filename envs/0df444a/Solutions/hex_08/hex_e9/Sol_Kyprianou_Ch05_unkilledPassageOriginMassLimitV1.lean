-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledPassageOriginMassLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:32:43.628221+00:00
-- url     : https://prove2.me/submissions/f60ddd3d-1e47-4060-9ce0-b2be998b3ef0

import Theorems.hex_21.hex_a1.Thm_Kyprianou_Ch05_unkilledPassageAlmostSureV1
import Theorems.hex_53.hex_04.Thm_Kyprianou_Ch05_unkilledPassagePairAEMeasurablePositiveV1
import Theorems.hex_c3.hex_1e.Thm_Kyprianou_Ch05_unkilledFinitePassageBoundaryAEV1
import Theorems.hex_7f.hex_3e.Thm_Kyprianou_Ch05_finiteMeanCreepingProbabilityLimit
import Theorems.hex_c4.hex_67.Thm_Kyprianou_Ch05_noLandingByJumpPositiveDriftV1
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.Order.LiminfLimsup
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory Filter ProbabilityTheory Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Squeeze the origin atom in zero drift and identify it in positive drift. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (U : Real → Measure Real) (hPotential : IsKilledPotentialFamily P Y death U)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ w, Y 1 w ∂P)
    (hNonLattice : NonLatticeMeasure (U 0)) :
    Tendsto (fun x : Real => ((Measure.map (fun w =>
      (passageOvershoot Y death x w, passageUndershoot Y Yleft death x w)) P)
        {(0,0)}).toReal) atTop (nhds (d / (∫ w, Y 1 w ∂P))) := by
  classical
  let Z := fun (x : Real) (w : Omega) =>
    (passageOvershoot Y death x w, passageUndershoot Y Yleft death x w)
  let A := fun x : Real => Z x ⁻¹' ({(0,0)} : Set (Real × Real))
  let B := fun x : Real => {w | PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0}
  let C := fun x : Real => {w | PassageFinite Y death x w ∧
    passageOvershoot Y death x w = 0 ∧ 0 < passageUndershoot Y Yleft death x w}
  have hm (x : Real) (hx : 0 < x) :
      (Measure.map (Z x) P) {(0,0)} = P (A x) :=
    Measure.map_apply_of_aemeasurable
      (unkilledPassagePairAEMeasurablePositiveV1 P Y Yleft death hKilled hLeft
        hFiniteMean hPositiveMean x hx) (measurableSet_singleton _)
  have hAB (x : Real) : P (A x) ≤ P (B x) := by
    apply measure_mono_ae
    filter_upwards [unkilledPassageAlmostSureV1 P Y death hKilled hFiniteMean hPositiveMean x]
      with w hw h
    exact ⟨hw,congrArg Prod.fst (show Z x w = (0,0) from h)⟩
  have hlim := finiteMeanCreepingProbabilityLimit P Y Yleft death d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft U hPotential hFiniteMean hPositiveMean hNonLattice
  change Tendsto (fun x => ((Measure.map (Z x) P) {(0,0)}).toReal) atTop _
  by_cases hd : d = 0
  · rw [hd,zero_div] at hlim ⊢
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall fun _ => ENNReal.toReal_nonneg
    · filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
      rw [hm x hx]
      exact ENNReal.toReal_mono (measure_ne_top P _) (hAB x)
  · have hdpos : 0 < d := lt_of_le_of_ne hTriplet.2.1 (Ne.symm hd)
    have hc (x : Real) (hx : 0 < x) : P (C x) = 0 :=
      noLandingByJumpPositiveDriftV1 P Y Yleft death 0 d Pi Phi hKilled hTriplet
        (by simpa only [sub_zero] using hLaplaceLaw) hLeft hdpos x hx
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
    rw [hm x hx]
    change (P (B x)).toReal = (P (A x)).toReal
    congr 1
    apply le_antisymm _ (hAB x)
    calc
      P (B x) ≤ P (A x ∪ C x) := by
        apply measure_mono_ae
        filter_upwards [unkilledFinitePassageBoundaryAEV1 P Y Yleft death hKilled hLeft x hx]
          with w hw hb
        have hu : 0 ≤ passageUndershoot Y Yleft death x w :=
          sub_nonneg.mpr (hw hb.1).2.2.2
        rcases eq_or_lt_of_le hu with hz | hz
        · exact Or.inl (show Z x w = (0,0) from Prod.ext hb.2 hz.symm)
        · exact Or.inr ⟨hb.1,hb.2,hz⟩
      _ ≤ P (A x) + P (C x) := measure_union_le _ _
      _ = P (A x) := by rw [hc x hx,add_zero]
