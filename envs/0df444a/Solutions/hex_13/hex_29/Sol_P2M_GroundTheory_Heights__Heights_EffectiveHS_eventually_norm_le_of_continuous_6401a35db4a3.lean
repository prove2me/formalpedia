-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_eventually_norm_le_of_continuous_6401a35db4a3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:42:31.402117+00:00
-- url     : https://prove2.me/submissions/afa151d6-fb5e-45e8-a1cd-3d3e51459f11

import Mathlib
import Definitions.hex_6c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShare
import Definitions.hex_73.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PShareCore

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
theorem _root_.solution {u : MS → ℂ} (hu : Continuous u) (p : MS) :
    ∀ᶠ q in 𝓝 p, ‖u q‖ ≤ ‖u p‖ + 1 := by
  have : ∀ᶠ q in 𝓝 p, ‖u q‖ < ‖u p‖ + 1 :=
    hu.norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _))
  filter_upwards [this] with q hq using hq.le
end GroundTheory.Heights₂.Heights.EffectiveHS
