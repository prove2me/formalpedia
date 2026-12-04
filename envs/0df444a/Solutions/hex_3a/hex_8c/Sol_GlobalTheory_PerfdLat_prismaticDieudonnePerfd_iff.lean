-- Prove2me | solution 1 for GlobalTheory.PerfdLat.prismaticDieudonnePerfd_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:09:16.278677+00:00
-- url     : https://prove2.me/submissions/a2819052-051a-46b8-b9c4-598cb2bed16e

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Theorems.hex_ea.hex_d4.Thm_GlobalTheory_PerfdLat_PrismData_nonempty
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d8.hex_f7.Thm_GlobalTheory_Published_CycPerfd_nonempty
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal
open GlobalTheory GlobalTheory.PerfdLat
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
attribute [instance] PrismData.projective PrismData.finite
namespace GlobalTheory.PerfdLat
theorem _root_.solution :
    PrismaticDieudonnePerfd ↔ ∀ (p : ℕ) [Fact p.Prime], Nonempty (PrismData p) :=
  ⟨PrismData.nonempty, fun h p _ => (h p).elim fun D => ⟨D.M, D.map, D.φ, D.lie, D.du, D.l, D.e,
    fun S G => ⟨D.projective S G, D.finite S G, D.rank_eq S G, D.exists_φ_eq S G, D.lie_projective S G,
      D.lie_finite S G, D.lie_surjective S G, D.lie_eq_zero_iff S G, D.map_id S G⟩, D.map_comp,
    fun S G H f m => ⟨D.map_φ S G H f m, D.lie_map S G H f m, D.du_map S G H f m⟩,
    fun S => ⟨D.l_bijective S, D.e_bijective S, D.φ_l S, D.φ_e S, D.map_eps S, D.du_e_l S⟩, D.baseChange⟩⟩
end GlobalTheory.PerfdLat
