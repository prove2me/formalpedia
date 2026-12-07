-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_summable_norm_term_0f3799b4a5b6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:19:11.800022+00:00
-- url     : https://prove2.me/submissions/89d9bb04-54da-4411-80e7-74a5362af74b

import Mathlib
import Definitions.hex_fd.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_LevelOneQExpansion
import Definitions.hex_20.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_JQExpansion
import Definitions.hex_47.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PLevelOneQExpansion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open UpperHalfPlane ModularForm GroundTheory.Global.Elliptic Polynomial Filter Topology
open scoped Real MatrixGroups Manifold
local notation "𝕢" => Function.Periodic.qParam
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.LevelOneQExpansion
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg.LevelOneQExpansion
theorem _root_.solution {a : PowerSeries ℤ} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ (z : ℂ) (n : ℕ), ‖term a z n‖ ≤ M * (‖z‖ / r) ^ n) {z : ℂ} (hz : ‖z‖ < r) :
    Summable fun n ↦ ‖term a z n‖ := by
  have hρ : ‖z‖ / r < 1 := (div_lt_one hr).2 hz
  exact Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (hM z)
    ((summable_geometric_of_lt_one (by positivity) hρ).mul_left M)
end GroundTheory.Heights₂.Heights.ChowlaSelberg.LevelOneQExpansion
