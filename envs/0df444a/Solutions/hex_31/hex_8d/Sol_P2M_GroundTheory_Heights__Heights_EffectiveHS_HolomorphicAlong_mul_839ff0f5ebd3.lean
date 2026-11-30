-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_HolomorphicAlong_mul_839ff0f5ebd3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:50:26.978677+00:00
-- url     : https://prove2.me/submissions/b705eef4-8b07-4616-b368-258e0839ef10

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
theorem _root_.solution {z : MS → (Fin n → ℂ)} {u v : MS → ℂ}
    (hu : HolomorphicAlong z u) (hv : HolomorphicAlong z v) :
    HolomorphicAlong z (fun p => u p * v p) := by
  intro p
  obtain ⟨e, hp, hz, -⟩ := hu p
  exact ⟨e, hp, hz, (hu.analyticOnNhd e hz).mul (hv.analyticOnNhd e hz)⟩
end HolomorphicAlong
end GroundTheory.Heights₂.Heights.EffectiveHS
