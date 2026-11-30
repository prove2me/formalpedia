-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_eq_zero_of_eventually_46611d218b16
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:50:16.792295+00:00
-- url     : https://prove2.me/submissions/c7a67e5f-7d75-497f-9510-040ee6225fe9

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_73.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShareCore
import Theorems.hex_d6.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_analyticOnNhd_fe215d648f2c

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
open Filter Topology
noncomputable section
variable {n : ℕ} {MS : Type} [TopologicalSpace MS]
namespace GroundTheory.Heights₂.Heights.EffectiveHS
namespace HolomorphicAlong
theorem _root_.solution [ConnectedSpace MS] {z : MS → (Fin n → ℂ)}
    {u : MS → ℂ} (hu : HolomorphicAlong z u) {p₀ : MS} (h₀ : u =ᶠ[𝓝 p₀] 0) : u = 0 := by
  set A : Set MS := {p | u =ᶠ[𝓝 p] 0} with hA
  have hAo : IsOpen A := isOpen_setOfPred_eventually_nhds
  have hAc : IsClosed A := by
    refine isClosed_of_closure_subset fun p hp => ?_
    obtain ⟨e, hpe, hz, -⟩ := hu p
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target (e p) (e.map_source hpe)
    have hV : e.source ∩ e ⁻¹' Metric.ball (e p) ε ∈ 𝓝 p :=
      inter_mem (e.open_source.mem_nhds hpe)
        ((e.continuousAt hpe).preimage_mem_nhds (Metric.ball_mem_nhds _ hε))
    obtain ⟨q, ⟨hqs, hqb⟩, hqA⟩ := mem_closure_iff_nhds.1 hp _ hV
    have han : AnalyticOnNhd ℂ (u ∘ e.symm) (Metric.ball (e p) ε) :=
      (hu.analyticOnNhd e hz).mono hball
    have hev : (u ∘ e.symm) =ᶠ[𝓝 (e q)] 0 := by
      have ht : Tendsto e.symm (𝓝 (e q)) (𝓝 q) := by
        have := (e.continuousAt_symm (e.map_source hqs)).tendsto
        rwa [e.left_inv hqs] at this
      exact ht.eventually hqA
    have hzero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (e p) ε).isPreconnected hqb hev
    show u =ᶠ[𝓝 p] 0
    filter_upwards [hV] with q' ⟨hq's, hq'b⟩
    have := hzero hq'b
    simpa [e.left_inv hq's] using this
  have huniv : A = Set.univ := IsClopen.eq_univ ⟨hAc, hAo⟩ ⟨p₀, h₀⟩
  funext p
  have hp : p ∈ A := huniv ▸ Set.mem_univ p
  exact hp.self_of_nhds
end HolomorphicAlong
end GroundTheory.Heights₂.Heights.EffectiveHS
