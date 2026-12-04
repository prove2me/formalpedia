-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_one_closure_of_uniformContinuousOn_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T10:50:57.715224+00:00
-- url     : https://prove2.me/submissions/c582c8a1-52c3-47c5-a010-4a9d2ad25e99

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Topology.ExtendFrom



namespace FiniteEnergyPlane

open Filter Topology Set
open scoped ContDiff Uniformity

theorem contDiffOn_one_closure_of_uniformContinuousOn_fderiv_aux {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} {f : E → F} (hconv : Convex ℝ s) (hopen : IsOpen s)
    (hf : DifferentiableOn ℝ f s) (hcont : ∀ y ∈ closure s, ContinuousWithinAt f s y)
    (hu : UniformContinuousOn (fderiv ℝ f) s) :
    ContDiffOn ℝ 1 f (closure s) := by
  have hlim : ∀ x ∈ closure s, ∃ L, Tendsto (fderiv ℝ f) (𝓝[s] x) (𝓝 L) := by
    intro x hx
    haveI : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    have hC : Cauchy ((𝓝[s] x).map (fderiv ℝ f)) := by
      refine ⟨inferInstance, ?_⟩
      rw [Filter.prod_map_map_eq']
      have hle : 𝓝[s] x ×ˢ 𝓝[s] x ≤ 𝓤 E ⊓ 𝓟 (s ×ˢ s) := by
        refine le_inf ?_ ?_
        · exact (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds).trans
            (cauchy_nhds (a := x)).2
        · exact le_principal_iff.2 (prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin)
      exact (hu.mono_left hle)
    exact cauchy_map_iff_exists_tendsto.1 hC
  set G := extendFrom s (fderiv ℝ f) with hGdef
  have hG : ∀ x ∈ closure s, HasFDerivWithinAt f (G x) (closure s) x := fun x hx =>
    hasFDerivWithinAt_closure_of_tendsto_fderiv hf hconv hopen hcont
      (tendsto_extendFrom (hlim x hx))
  have hGc : ContinuousOn G (closure s) := continuousOn_extendFrom subset_rfl hlim
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  intro x hx
  refine ⟨closure s, ?_, fun h => by simp at h, G, fun y hy => hG y hy, contDiffOn_zero.2 hGc⟩
  rw [insert_eq_of_mem hx]
  exact self_mem_nhdsWithin

end FiniteEnergyPlane

open FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

theorem solution {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s : Set E} {f : E → F} (hconv : Convex ℝ s) (hopen : IsOpen s)
    (hf : DifferentiableOn ℝ f s) (hcont : ∀ y ∈ closure s, ContinuousWithinAt f s y)
    (hu : UniformContinuousOn (fderiv ℝ f) s) :
    ContDiffOn ℝ 1 f (closure s) :=
  contDiffOn_one_closure_of_uniformContinuousOn_fderiv_aux hconv hopen hf hcont hu
