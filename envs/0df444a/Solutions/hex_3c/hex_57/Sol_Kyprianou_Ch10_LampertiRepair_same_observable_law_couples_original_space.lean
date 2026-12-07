-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.same_observable_law_couples_original_space
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T01:45:14.41564+00:00
-- url     : https://prove2.me/submissions/c51b4a8b-4eee-4d70-bf36-619387f83022

import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {Ω D S : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D]
    [Nonempty D] [MeasurableSpace S] [MeasurableEq S]
    (P : Measure Ω) (R : Measure D) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (f : Ω → S) (g : D → S) (hf : Measurable f) (hg : Measurable g)
    (hMarg : P.map f = R.map g) :
    ∃ Q : Measure (Ω × D), IsProbabilityMeasure Q ∧ Q.map Prod.fst = P ∧
      Q.map Prod.snd = R ∧ ∀ᵐ w ∂Q, f w.1 = g w.2 := by
  let G : D → S × D := fun d => (g d,d)
  let F : Ω × D → S × D := fun w => (f w.1,w.2)
  have hG : Measurable G := hg.prodMk measurable_id
  have hF : Measurable F := (hf.comp measurable_fst).prodMk measurable_snd
  let ρ := R.map G
  letI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hG.aemeasurable
  let k := ρ.condKernel
  let Q := P ⊗ₘ k.comap f hf
  have hρfst : ρ.fst = R.map g := by
    change (R.map G).map Prod.fst = _
    rw [Measure.map_map measurable_fst hG]
    rfl
  have hρsnd : ρ.map Prod.snd = R := by
    change (R.map G).map Prod.snd = _
    rw [Measure.map_map measurable_snd hG]
    exact Measure.map_id
  have hQ : Q.map F = ρ := by
    calc
      _ = (P.map f) ⊗ₘ k := by
        ext A hA
        rw [Measure.map_apply hF hA, Measure.compProd_apply hA,
          Measure.compProd_apply (hF hA),
          lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hf]
        rfl
      _ = ρ.fst ⊗ₘ k := by rw [hρfst,hMarg]
      _ = ρ := Measure.disintegrate _ _
  refine ⟨Q,inferInstance,Measure.fst_compProd P _,?_,?_⟩
  · rw [← hρsnd,← hQ,Measure.map_map measurable_snd hF]
    rfl
  · have hSet : MeasurableSet {w : S × D | w.1 = g w.2} :=
      measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
    change ∀ᵐ w ∂Q, (F w).1 = g (F w).2
    rw [← ae_map_iff hF.aemeasurable hSet,hQ]
    change ∀ᵐ w ∂R.map G, w.1 = g w.2
    rw [ae_map_iff hG.aemeasurable hSet]
    exact Filter.Eventually.of_forall fun _ => rfl
