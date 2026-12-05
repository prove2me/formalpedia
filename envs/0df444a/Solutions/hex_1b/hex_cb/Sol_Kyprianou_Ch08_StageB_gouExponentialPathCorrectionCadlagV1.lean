-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.gouExponentialPathCorrectionCadlagV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:14:57.669064+00:00
-- url     : https://prove2.me/submissions/4edde482-9729-4e3c-9c89-f6a4ae6bbf0d

import Theorems.hex_40.hex_d3.Thm_EthierKurtz_K2aux_intervalIntegrable_path
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal
set_option autoImplicit false

theorem solution (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (c : ℝ) :
    (∀ a b : ℝ, IntervalIntegrable
      (fun s : ℝ => c * Real.exp (c * (s.toNNReal : ℝ)) * f s.toNNReal) volume a b) ∧
    IsCadlag (fun t : ℝ≥0 => Real.exp (c * (t : ℝ)) * f t -
      ∫ s in (0 : ℝ)..(t : ℝ), c * Real.exp (c * (s.toNNReal : ℝ)) * f s.toNNReal) := by
  let Y : ℝ≥0 → ℝ × ℝ := fun t => ((t : ℝ), f t)
  have hYr (t : ℝ≥0) : ContinuousWithinAt Y (Ici t) t :=
    NNReal.continuous_coe.continuousWithinAt.prodMk (hf t).1
  have hYl (t : ℝ≥0) (_ : 0 < t) :
      ∃ z, Tendsto Y (𝓝[<] t) (𝓝 z) := by
    obtain ⟨z, hz⟩ := (hf t).2
    exact ⟨((t : ℝ), z),
      (NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hz⟩
  have hg : Continuous (fun z : ℝ × ℝ => c * Real.exp (c * z.1) * z.2) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul continuous_snd
  let W : ℝ → ℝ := fun s => c * Real.exp (c * (s.toNNReal : ℝ)) * f s.toNNReal
  have hWi (a b : ℝ) : IntervalIntegrable W volume a b :=
    EthierKurtz.K2aux.intervalIntegrable_path hYr hYl hg a b
  refine ⟨hWi, ?_⟩
  have hJ : Continuous (fun t : ℝ≥0 => ∫ s in (0 : ℝ)..(t : ℝ), W s) :=
    (intervalIntegral.continuous_primitive hWi 0).comp NNReal.continuous_coe
  have hE : Continuous (fun t : ℝ≥0 => Real.exp (c * (t : ℝ))) :=
    Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
  intro t
  refine ⟨(hE.continuousWithinAt.mul (hf t).1).sub hJ.continuousWithinAt, ?_⟩
  obtain ⟨v, hv⟩ := (hf t).2
  refine ⟨Real.exp (c * (t : ℝ)) * v - ∫ s in (0 : ℝ)..(t : ℝ), W s, ?_⟩
  exact ((hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul hv).sub
    (hJ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
