-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__Ur_max_eq_3d9af3868f7f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:32:44.625576+00:00
-- url     : https://prove2.me/submissions/8937d2eb-da9b-4229-9a3e-e80461b30400

import Mathlib
import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing
import Theorems.hex_e3.hex_c6.Thm_P2M_Formalism_BasicNotions_Examples__Ur_mem_max_50fcbf5845d8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.Ur
open Polynomial IsLocalRing
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
variable (M : Subfield C)
variable {M} {π : C} (hπ : π ∈ M) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (hD : Disc M π)
include h0 hD
namespace Formalism.BasicNotions.Examples₂.Ur
theorem _root_.solution : maximalIdeal (ball M) = Ideal.span {(⟨π, hπ, h1.le⟩ : ball M)} := by
  ext a
  rw [mem_max, Ideal.mem_span_singleton, dvd_iff]
  refine ⟨fun h => ?_, fun h => h.trans_lt h1⟩
  by_cases ha : (a : C) = 0
  · rw [ha, norm_zero]; exact norm_nonneg _
  obtain ⟨n, hn⟩ := hD a a.2.1 ha
  have hp : 0 < ‖π‖ := norm_pos_iff.mpr h0
  rw [hn] at h ⊢
  have : 0 < n := (zpow_lt_one_iff_right_of_lt_one₀ hp h1).mp h
  exact (zpow_le_zpow_right_of_le_one₀ hp h1.le (show 1 ≤ n by omega)).trans (zpow_one _).le
end Formalism.BasicNotions.Examples₂.Ur
