-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_eq_zero_of_mul_eq_zero_29f958a0b3f2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:57:46.043129+00:00
-- url     : https://prove2.me/submissions/7ce2c704-5b6c-43d5-be19-4bfd7581d4dd

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_73.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShareCore
import Theorems.hex_7e.hex_46.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_continuous_a45416bcb04d
import Theorems.hex_19.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_eq_zero_of_eventually_46611d218b16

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
    {g h : MS → ℂ} (hg : HolomorphicAlong z g) (hh : HolomorphicAlong z h)
    (hgh : ∀ p, g p * h p = 0) (hg0 : g ≠ 0) : h = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, g p ≠ 0 := by
    by_contra H
    exact hg0 (funext fun p => by_contra fun hp => H ⟨p, hp⟩)
  have hne : ∀ᶠ q in 𝓝 p, g q ≠ 0 := hg.continuous.continuousAt.eventually_ne hp
  refine hh.eq_zero_of_eventually (p₀ := p) ?_
  filter_upwards [hne] with q hq
  exact (mul_eq_zero.1 (hgh q)).resolve_left hq
end HolomorphicAlong
end GroundTheory.Heights₂.Heights.EffectiveHS
