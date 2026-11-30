-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_IsWeilCell_inv_mem_iff_e577f0817fc9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:55.675547+00:00
-- url     : https://prove2.me/submissions/0e8b8cc9-ab44-4b04-8499-0e4ad7e73e4a

import Mathlib
import Definitions.hex_34.hex_5c.Def_GroundTheory_HeightsAndTheta_Theta_Weil_Birational

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open scoped Pointwise
open GroundTheory.Heights₂.Theta.IsWeilCell
variable {G : Type*} [Group G] {Ω : Set G}
namespace GroundTheory.Heights₂.Theta.IsWeilCell
theorem _root_.solution (hΩ : IsWeilCell Ω) {x : G} : x⁻¹ ∈ Ω ↔ x ∈ Ω :=
  ⟨fun h => by simpa using hΩ.inv_mem _ h, hΩ.inv_mem x⟩
end GroundTheory.Heights₂.Theta.IsWeilCell
