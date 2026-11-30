-- Prove2me | solution 1 for HansonWright.measure_map_prod_map_of_aemeasurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:38:33.972814+00:00
-- url     : https://prove2.me/submissions/fc41d4b4-d373-4c80-aa84-727ba6c1e54a

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → γ} {g : β → δ} (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) :
    (μ.map f).prod (ν.map g) =
      (μ.prod ν).map (fun p : α × β => (f p.1, g p.2)) := by
  let f' := hf.mk f
  let g' := hg.mk g
  have hf_map : μ.map f = μ.map f' := Measure.map_congr hf.ae_eq_mk
  have hg_map : ν.map g = ν.map g' := Measure.map_congr hg.ae_eq_mk
  have hpair :
      (fun p : α × β => (f p.1, g p.2)) =ᵐ[μ.prod ν]
        Prod.map f' g' := by
    exact
      ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae_eq_comp hf.ae_eq_mk).prodMk
        ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae_eq_comp hg.ae_eq_mk)
  calc
    (μ.map f).prod (ν.map g)
        = (μ.map f').prod (ν.map g') := by rw [hf_map, hg_map]
    _ = (μ.prod ν).map (Prod.map f' g') :=
        Measure.map_prod_map μ ν hf.measurable_mk hg.measurable_mk
    _ = (μ.prod ν).map (fun p : α × β => (f p.1, g p.2)) :=
        Measure.map_congr hpair.symm
end HansonWright
