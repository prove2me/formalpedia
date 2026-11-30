-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_NormLemmaProof_differentiableAt_comp_section_40a04fd45d76
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:46:20.075158+00:00
-- url     : https://prove2.me/submissions/2aac3e0a-b3e9-47c7-afd6-55beb07233da

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNormLemmaX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Filter Topology Metric Set
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
variable {n : ℕ} {MS : Type} [TopologicalSpace MS]
namespace GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
theorem _root_.solution {z : MS → (Fin n → ℂ)} {u : MS → ℂ}
    (hu : HolomorphicAlong z u) {σ : (Fin n → ℂ) → MS} {x₀ : Fin n → ℂ}
    (hc : ContinuousAt σ x₀) (hz : ∀ᶠ y in 𝓝 x₀, z (σ y) = y) :
    DifferentiableAt ℂ (u ∘ σ) x₀ := by
  obtain ⟨e, hp, hze, han⟩ := hu (σ x₀)
  have hx₀ : z (σ x₀) = x₀ := hz.self_of_nhds
  have ht : x₀ ∈ e.target := by
    have h1 := e.map_source hp
    rwa [← hze _ hp, hx₀] at h1
  have hsrc : ∀ᶠ y in 𝓝 x₀, σ y ∈ e.source := hc.preimage_mem_nhds (e.open_source.mem_nhds hp)
  have heq : u ∘ σ =ᶠ[𝓝 x₀] u ∘ e.symm := by
    filter_upwards [hsrc, hz] with y h1 h2
    show u (σ y) = u (e.symm y)
    congr 1
    calc σ y = e.symm (e (σ y)) := (e.left_inv h1).symm
      _ = e.symm y := by rw [← hze _ h1, h2]
  exact (han x₀ ht).differentiableAt.congr_of_eventuallyEq heq
end GroundTheory.Heights₂.Heights.EffectiveHS.NormLemmaProof
