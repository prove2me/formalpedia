-- Prove2me | solution 1 for Kyprianou.Ch05.isLevyProcessLiftProductFstAEV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:57:54.531704+00:00
-- url     : https://prove2.me/submissions/99ab68a8-f803-4714-bfc9-0c1c4ca87b60

import Theorems.hex_d6.hex_8f.Thm_Kyprianou_Ch05_iIndepFunLiftProductFstAEV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega Lambda : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    (P : Measure Omega) (Q : Measure Lambda)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Y : NNReal → Omega → ℝ) (hY : IsLevyProcess Y P) :
    IsLevyProcess (fun t (p : Omega × Lambda) => Y t p.1) (P.prod Q)  := by
  have hp : MeasurePreserving Prod.fst (P.prod Q) P := measurePreserving_fst
  have hmap (f : Omega → ℝ) (hf : AEMeasurable f P) :
      (P.prod Q).map (fun p : Omega × Lambda => f p.1) = P.map f := by
    change (P.prod Q).map (f ∘ Prod.fst) = P.map f
    rw [← AEMeasurable.map_map_of_aemeasurable _ measurable_fst.aemeasurable, hp.map_eq]
    rw [hp.map_eq]
    exact hf
  have hlaw (f : Omega → ℝ) (hf : AEMeasurable f P) :
      HasLaw (fun p : Omega × Lambda => f p.1) (P.map f) (P.prod Q) :=
    ⟨hf.comp_quasiMeasurePreserving hp.quasiMeasurePreserving,hmap f hf⟩
  have hYm := Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hY
  refine ⟨?_,?_,?_,?_⟩
  · funext p
    exact congrFun hY.start_zero p.1
  · intro n t ht
    have hm : ∀ k : Fin n, AEMeasurable (increment Y (t k.castSucc) (t k.succ)) P :=
      fun k => (hYm (t k.succ)).sub (hYm (t k.castSucc))
    exact iIndepFunLiftProductFstAEV1 P Q _ hm (hY.indep_increments n t ht)
  · intro s u
    have hstat := hY.stationary_increments s u
    have ha := hlaw (increment Y s (s+u)) hstat.aemeasurable_fst
    have hb := hlaw (increment Y 0 u) hstat.aemeasurable_snd
    rw [hstat.map_eq] at ha
    exact ha.identDistrib hb
  · have hOrig : ∀ᵐ w ∂((P.prod Q).map Prod.fst), IsCadlag (fun t => Y t w) := by
      simpa only [hp.map_eq] using hY.cadlag_ae
    exact ae_of_ae_map measurable_fst.aemeasurable hOrig
