-- Prove2me | solution 1 for FiniteEnergyPlane.isJHolomorphicOn_tangent_of_family
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-10T09:36:16.27672+00:00
-- url     : https://prove2.me/submissions/dfc0e344-ec53-4ff6-8c6e-7e49703fd25a

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.CompMul



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem isJHolomorphicOn_tangent_of_family_aux {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (Ω : Set ℂ) (u : ℝ × ℂ → E) (ξ : ℂ → E) (τ₀ : ℝ)
    (hhol : ∀ᶠ τ in 𝓝 τ₀, JHolomorphic.IsJHolomorphicOn J Ω (fun z => u (τ, z)))
    (hmaps : ∀ z ∈ Ω, u (τ₀, z) ∈ O) (hξ : ∀ z ∈ Ω, DifferentiableAt ℝ ξ z)
    (hder : ∀ z ∈ Ω, HasDerivAt (fun τ => u (τ, z)) (ξ z) τ₀)
    (hder' : ∀ z ∈ Ω, HasDerivAt (fun τ => fderiv ℝ (fun z => u (τ, z)) z) (fderiv ℝ ξ z) τ₀) :
    JHolomorphic.IsJHolomorphicOn
      (fun x : E × E => ((J x.1).comp (ContinuousLinearMap.fst ℝ E E)).prod
        ((J x.1).comp (ContinuousLinearMap.snd ℝ E E) +
          (fderiv ℝ J x.1 x.2).comp (ContinuousLinearMap.fst ℝ E E)))
      Ω (fun z => (u (τ₀, z), ξ z)) := by
  intro z hz
  obtain ⟨hd, h0⟩ := hhol.self_of_nhds z hz
  have hfd : fderiv ℝ (fun z => (u (τ₀, z), ξ z)) z =
      (fderiv ℝ (fun z => u (τ₀, z)) z).prod (fderiv ℝ ξ z) :=
    (hd.hasFDerivAt.prodMk (hξ z hz).hasFDerivAt).fderiv
  refine ⟨hd.prodMk (hξ z hz), ?_⟩
  unfold JHolomorphic.dbarJ at h0 ⊢
  rw [hfd]
  have hJd : HasFDerivAt J (fderiv ℝ J (u (τ₀, z))) (u (τ₀, z)) :=
    ((hJ.2.1.contDiffAt (hJ.1.mem_nhds (hmaps z hz))).differentiableAt (by simp)).hasFDerivAt
  have hJu : HasDerivAt (fun τ => J (u (τ, z))) (fderiv ℝ J (u (τ₀, z)) (ξ z)) τ₀ :=
    hJd.comp_hasDerivAt τ₀ (hder z hz)
  have ha : ∀ e : ℂ, HasDerivAt (fun τ => fderiv ℝ (fun z => u (τ, z)) z e) (fderiv ℝ ξ z e) τ₀ :=
    fun e => (ContinuousLinearMap.apply ℝ E e).hasFDerivAt.comp_hasDerivAt τ₀ (hder' z hz)
  have hs := (ha 1).add (hJu.clm_apply (ha Complex.I))
  have hz0 : (fun τ => fderiv ℝ (fun z => u (τ, z)) z 1 +
      J (u (τ, z)) (fderiv ℝ (fun z => u (τ, z)) z Complex.I)) =ᶠ[𝓝 τ₀] fun _ => (0 : E) := by
    filter_upwards [hhol] with τ hτ using (hτ z hz).2
  have h1 := hs.unique ((hasDerivAt_const τ₀ (0 : E)).congr_of_eventuallyEq hz0)
  refine Prod.ext ?_ ?_
  · simpa using h0
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Prod.snd_add, Prod.snd_zero]
    rw [← h1]; abel

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (J : E → E →L[ℝ] E) (O : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (Ω : Set ℂ) (u : ℝ × ℂ → E) (ξ : ℂ → E) (τ₀ : ℝ)
    (hhol : ∀ᶠ τ in 𝓝 τ₀, JHolomorphic.IsJHolomorphicOn J Ω (fun z => u (τ, z)))
    (hmaps : ∀ z ∈ Ω, u (τ₀, z) ∈ O) (hξ : ∀ z ∈ Ω, DifferentiableAt ℝ ξ z)
    (hder : ∀ z ∈ Ω, HasDerivAt (fun τ => u (τ, z)) (ξ z) τ₀)
    (hder' : ∀ z ∈ Ω, HasDerivAt (fun τ => fderiv ℝ (fun z => u (τ, z)) z) (fderiv ℝ ξ z) τ₀) :
    JHolomorphic.IsJHolomorphicOn
      (fun x : E × E => ((J x.1).comp (ContinuousLinearMap.fst ℝ E E)).prod
        ((J x.1).comp (ContinuousLinearMap.snd ℝ E E) +
          (fderiv ℝ J x.1 x.2).comp (ContinuousLinearMap.fst ℝ E E)))
      Ω (fun z => (u (τ₀, z), ξ z)) :=
  isJHolomorphicOn_tangent_of_family_aux J O hJ Ω u ξ τ₀ hhol hmaps hξ hder hder'
