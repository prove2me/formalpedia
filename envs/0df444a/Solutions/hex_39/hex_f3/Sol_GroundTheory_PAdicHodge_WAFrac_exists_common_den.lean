-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.exists_common_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:35:47.876517+00:00
-- url     : https://prove2.me/submissions/45c6158d-f400-4e71-94dd-adaf1884a057

import Mathlib
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
import Definitions.hex_b0.hex_70.Def_GroundTheory_PAdicHodge_WAFracGeneric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open ACris
open GroundTheory.PAdicHodge.WAFrac
variable {p : ℕ} [hp : Fact p.Prime]
variable {G R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (t : R) [IsLocalization.Away t S] (x y : S) : ∃ (n : ℕ) (α β : R),
    x * algebraMap R S (t ^ n) = algebraMap R S α ∧ y * algebraMap R S (t ^ n) = algebraMap R S β := by
  obtain ⟨n₁, α₁, h₁⟩ := IsLocalization.Away.surj t x
  obtain ⟨n₂, β₂, h₂⟩ := IsLocalization.Away.surj t y
  refine ⟨n₁ + n₂, α₁ * t ^ n₂, β₂ * t ^ n₁, ?_, ?_⟩
  · rw [pow_add, map_mul, ← mul_assoc, map_pow, h₁, map_mul]
  · rw [pow_add, mul_comm (t ^ n₁), map_mul, ← mul_assoc, map_pow, h₂, map_mul]
end GroundTheory.PAdicHodge.WAFrac
