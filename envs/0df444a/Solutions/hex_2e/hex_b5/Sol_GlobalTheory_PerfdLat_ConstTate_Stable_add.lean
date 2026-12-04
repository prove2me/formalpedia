-- Prove2me | solution 1 for GlobalTheory.PerfdLat.ConstTate.Stable.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:40:37.717083+00:00
-- url     : https://prove2.me/submissions/18bac9dd-bac0-4323-a9dd-763f2c64f6ec

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_ab.hex_88.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PadicActionConstInjective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Theorems.hex_98.hex_ec.Thm_GlobalTheory_PerfdLat_ConstTate_stable_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal
open GlobalTheory GlobalTheory.PerfdLat
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
attribute [instance] PrismData.projective PrismData.finite
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]
open GlobalTheory.PerfdLat.ConstTate
variable {ε : (PDivGroup.mu p O).Tate} {G : PDivGroup p O}
variable (c : ConstTate ε G)
namespace GlobalTheory.PerfdLat.ConstTate
namespace Stable
theorem _root_.solution {c : ConstTate ε G} {f g : End G} {ρ σ : Matrix (Fin G.height) (Fin G.height) ℤ_[p]}
    (hf : c.Stable f ρ) (hg : c.Stable g σ) : c.Stable (f + g) (ρ + σ) :=
  (c.stable_iff _ _).2 fun x => by
    rw [Matrix.add_mulVec, map_add c.toTate, ← (c.stable_iff _ _).1 hf, ← (c.stable_iff _ _).1 hg]
    exact LinearMap.congr_fun (map_add (tateEnd G O) f g) _
end Stable
end GlobalTheory.PerfdLat.ConstTate
