-- Prove2me | solution 1 for GroundTheory.PAdicHodge.maximalIdeal_eq_span_gal_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:16:47.287164+00:00
-- url     : https://prove2.me/submissions/865267f5-498a-4c8e-a628-f9160d14a2d4

import Mathlib
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_9c.hex_11.Def_GroundTheory_PAdicHodge_BdRField
import Theorems.hex_e8.hex_89.Thm_GroundTheory_PAdicHodge_map_galBdR_maximalIdeal_pow
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Ideal WittVector IsLocalRing
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge
theorem _root_.solution (σ : Gal(PadicAlgCl p/L)) {π : 𝔹}
    (hπ : maximalIdeal 𝔹 = span {π}) : maximalIdeal 𝔹 = span {σ • π} := by
  calc maximalIdeal 𝔹 = (maximalIdeal 𝔹).map (galBdR σ) := by
        simpa using (map_galBdR_maximalIdeal_pow σ 1).symm
    _ = span {σ • π} := by
        rw [hπ, Ideal.map_span, Set.image_singleton]
        rfl
end GroundTheory.PAdicHodge
