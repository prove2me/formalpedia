-- Prove2me | solution 1 for Kyprianou.Ch05.killedPathWeightedRandomClockSurvivalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:54:11.687958+00:00
-- url     : https://prove2.me/submissions/6ff27008-189f-417f-8471-70fc89cc92d3

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (T : (NNReal → ℝ) → ENNReal) (hT : Measurable T)
    (H : (NNReal → ℝ) → ENNReal) (hH : Measurable H) :
    (∫⁻ w, if T (fun t => Y t w) < (death w : ENNReal)
      then H (fun t => Y t w) else 0 ∂P) =
      ∫⁻ f, if T f ≠ ⊤ then H f *
        ENNReal.ofReal (Real.exp (-eta * (T f).toReal)) else 0
        ∂(P.map (fun w t => Y t w)) := by
  classical
  let W : Omega → (NNReal → ℝ) := fun w t => Y t w
  have hW : AEMeasurable W P :=
    Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y hKilled.1.1.cadlag_ae
      (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1)
  have hd : Measurable death := hKilled.2.2.1
  have : IsProbabilityMeasure (P.map death) :=
    Measure.isProbabilityMeasure_map hd.aemeasurable
  have hi : IndepFun death W P := hKilled.2.2.2.2.2
  have hmap := hi.symm.map_prod_eq_prod_map_map hW hd.aemeasurable
  let G : (NNReal → ℝ) × WithTop NNReal → ENNReal :=
    fun z => if T z.1 < (z.2 : ENNReal) then H z.1 else 0
  have hG : Measurable G := by
    apply Measurable.ite
    · exact measurableSet_lt (hT.comp measurable_fst) measurable_snd
    · exact hH.comp measurable_fst
    · exact measurable_const
  calc
    _ = ∫⁻ z, G z ∂(P.map (fun w => (W w,death w))) :=
      (lintegral_map' hG.aemeasurable (hW.prodMk hd.aemeasurable)).symm
    _ = ∫⁻ f, ∫⁻ e, G (f,e) ∂(P.map death) ∂(P.map W) := by
      rw [hmap, lintegral_prod G hG.aemeasurable]
    _ = _ := by
      apply lintegral_congr
      intro f
      by_cases ht : T f = ⊤
      · have hz (e : WithTop NNReal) : G (f,e) = 0 := by
          change (if T f < (e : ENNReal) then H f else 0) = 0
          rw [ht]
          split_ifs with hh
          · exact (not_lt_of_ge le_top hh).elim
          · rfl
        simp_rw [hz]
        simp [ht]
      · let u : NNReal := (T f).toNNReal
        have hcoe : (u : ENNReal) = T f := ENNReal.coe_toNNReal ht
        have he (e : WithTop NNReal) : G (f,e) =
            (Ioi (u : WithTop NNReal)).indicator (fun _ => H f) e := by
          change (if T f < (e : ENNReal) then H f else 0) = _
          rw [← hcoe]
          by_cases he' : (u : WithTop NNReal) < e
          · have he'' : (u : ENNReal) < (e : ENNReal) := he'
            rw [if_pos he'', Set.indicator_of_mem (show e ∈ Ioi (u : WithTop NNReal) from he')]
          · have he'' : ¬ (u : ENNReal) < (e : ENNReal) := he'
            rw [if_neg he'', Set.indicator_of_notMem (show e ∉ Ioi (u : WithTop NNReal) from he')]
        simp_rw [he]
        rw [lintegral_indicator_const measurableSet_Ioi,
          Measure.map_apply hd measurableSet_Ioi, if_pos ht]
        exact congrArg (H f * ·) (hKilled.2.2.2.2.1 u)
