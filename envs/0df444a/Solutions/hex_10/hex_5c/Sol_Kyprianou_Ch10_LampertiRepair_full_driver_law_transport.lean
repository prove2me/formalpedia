-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.full_driver_law_transport
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T14:24:29.896654+00:00
-- url     : https://prove2.me/submissions/e62b919a-3192-4d97-bc75-962273421d3e

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {D Ω : Type} [MeasurableSpace D] [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (R : Levy.PositiveJumpPaths D)
    (ζ : Ω → Mass) (κ : D → Mass) (T : Mechanism.Parameters)
    (hζ : Measurable ζ) (hκ : Measurable κ)
    (hLaw : Levy.HasLevyLaw R) (hInd : IndependentKilling R κ)
    (hLap : HasKilledLaplaceExponent R κ T)
    (hClock : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (R.law (x : ℝ)) κ T.killing)
    (hRight : ∀ w t, ContinuousWithinAt (fun s => X.path s w) (Ici t) t)
    (hSame : ∀ x : ℝ, (X.law x).map (fun w => (ζ w,fun t => X.path t w)) =
      (R.law x).map (fun w => (κ w,fun t => R.path t w))) :
    Levy.HasLevyLaw X ∧ IndependentKilling X ζ ∧ HasKilledLaplaceExponent X ζ T ∧
    ∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) ζ T.killing := by
  let f (w : Ω) (t : Time) := X.path t w
  let g (w : D) (t : Time) := R.path t w
  have hf : Measurable f := measurable_pi_lambda _ X.coordinate_measurable
  have hg : Measurable g := measurable_pi_lambda _ R.coordinate_measurable
  have hζf : Measurable (fun w => (ζ w,f w)) := hζ.prodMk hf
  have hκg : Measurable (fun w => (κ w,g w)) := hκ.prodMk hg
  have hObs {E : Type} [MeasurableSpace E] (x : ℝ)
      (K : Mass × (Time → ℝ) → E) (hK : Measurable K) :
      (X.law x).map (fun w => K (ζ w,f w)) = (R.law x).map (fun w => K (κ w,g w)) := by
    change (X.law x).map (K ∘ (fun w => (ζ w,f w))) =
      (R.law x).map (K ∘ (fun w => (κ w,g w)))
    rw [← Measure.map_map hK hζf,← Measure.map_map hK hκg,hSame x]
  have hKlaw (x : ℝ) : (X.law x).map ζ = (R.law x).map κ := hObs x Prod.fst measurable_fst
  have hPath (x : ℝ) : (X.law x).map f = (R.law x).map g := hObs x Prod.snd measurable_snd
  refine ⟨⟨hRight,?_,?_⟩,?_,?_,?_⟩
  · intro x s t
    let J (u : Mass × (Time → ℝ)) := u.2 (s+t) - u.2 s
    have hJ : Measurable J := ((measurable_pi_apply (s+t)).comp measurable_snd).sub
      ((measurable_pi_apply s).comp measurable_snd)
    have hCoord := hObs 0 (fun u : Mass × (Time → ℝ) => u.2 t)
      ((measurable_pi_apply t).comp measurable_snd)
    exact (hObs x J hJ).trans ((hLaw.2.1 x s t).trans hCoord.symm)
  · intro x s t
    letI := X.probability x
    letI := R.probability x
    let B := {r : Time // r ≤ s}
    let A (p : Time → ℝ) (r : B) := p r.1
    let J (p : Time → ℝ) := p (s+t) - p s
    have hA : Measurable A := measurable_pi_lambda _ fun r => measurable_pi_apply r.1
    have hJ : Measurable J := (measurable_pi_apply (s+t)).sub (measurable_pi_apply s)
    have hDistinct : IndepFun (fun w => A (g w)) (fun w => J (g w)) (R.law x) :=
      hLaw.2.2 x s t
    change IndepFun (fun w => A (f w)) (fun w => J (f w)) (X.law x)
    apply (indepFun_iff_map_prod_eq_prod_map_map (hA.comp hf).aemeasurable (hJ.comp hf).aemeasurable).mpr
    have ht := hDistinct.map_prod_eq_prod_map_map (hA.comp hg).aemeasurable (hJ.comp hg).aemeasurable
    change (R.law x).map ((fun p => (A p,J p)) ∘ g) =
      ((R.law x).map (A ∘ g)).prod ((R.law x).map (J ∘ g)) at ht
    change (X.law x).map ((fun p => (A p,J p)) ∘ f) =
      ((X.law x).map (A ∘ f)).prod ((X.law x).map (J ∘ f))
    rw [← Measure.map_map (hA.prodMk hJ) hf,← Measure.map_map hA hf,← Measure.map_map hJ hf,hPath,
      Measure.map_map (hA.prodMk hJ) hg,Measure.map_map hA hg,Measure.map_map hJ hg]
    exact ht
  · intro x
    letI := X.probability x
    letI := R.probability x
    change IndepFun ζ f (X.law x)
    apply (indepFun_iff_map_prod_eq_prod_map_map hζ.aemeasurable hf.aemeasurable).mpr
    rw [hSame x,hKlaw,hPath]
    exact (show IndepFun κ g (R.law x) from hInd x).map_prod_eq_prod_map_map
      hκ.aemeasurable hg.aemeasurable
  · intro x t q
    let J (u : Mass × (Time → ℝ)) : Mass := if (t : Mass) < u.1 then
      ENNReal.ofReal (Real.exp (-((q : ℝ)*(u.2 t-x)))) else 0
    have hAt : Measurable (fun u : Mass × (Time → ℝ) => u.2 t) :=
      (measurable_pi_apply t).comp measurable_snd
    have hArg₁ : Measurable (fun u : Mass × (Time → ℝ) => u.2 t-x) :=
      hAt.sub_const x
    have hArg₂ : Measurable (fun u : Mass × (Time → ℝ) => (q : ℝ)*(u.2 t-x)) :=
      hArg₁.const_mul (q : ℝ)
    have hArg : Measurable (fun u : Mass × (Time → ℝ) => -((q : ℝ)*(u.2 t-x))) :=
      hArg₂.neg
    have hJ : Measurable J :=
      ((Real.measurable_exp.comp hArg).ennreal_ofReal).piecewise
        (measurableSet_lt measurable_const measurable_fst) measurable_const
    calc
      _ = ∫⁻ u, J u ∂(X.law x).map (fun w => (ζ w,f w)) := (lintegral_map hJ hζf).symm
      _ = ∫⁻ u, J u ∂(R.law x).map (fun w => (κ w,g w)) := by rw [hSame x]
      _ = _ := (lintegral_map hJ hκg).trans (hLap x t q)
  · intro x hx t
    let U : Set Mass := Ioi (t : Mass)
    have hU : MeasurableSet U := measurableSet_Ioi
    have H := congrArg (fun m : Measure Mass => m U) (hKlaw (x : ℝ))
    rw [Measure.map_apply hζ hU,Measure.map_apply hκ hU] at H
    exact H.trans (hClock x hx t)
