-- Prove2me | solution 1 for CrystallineSemistableComparison.CechClassBoundaries.dH_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:09:39.20407+00:00
-- url     : https://prove2.me/submissions/747c5f7e-baa1-4c27-ad7f-fb349c346541

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison.CechClassBoundaries
open CrystallineSemistableComparison CrystallineSemistableComparison.CechClassBoundaries
variable {R : Type} [CommRing R]
variable {K : Cx.{w} R} {L : Cx.{w'} R} {M : Cx.{w''} R}
namespace CrystallineSemistableComparison.CechClassBoundaries
theorem _root_.solution (f : Cx.Hom K L (RingHom.id R)) (g : Cx.Hom L M (RingHom.id R))
    (hf : ∀ n, Function.Injective (f.f n)) (hfg : ∀ n, Function.Exact (f.f n) (g.f n))
    (hg : ∀ n, Function.Surjective (g.f n)) (n : ℕ) (y : L.X n) (x : K.X (n + 1)) (hz : M.d n (g.f n y) = 0)
    (hx : K.d (n + 1) x = 0) (h : f.f (n + 1) x = L.d n y) :
    dH f g hf hfg hg n (M.cls (g.f n y) hz) = K.cls x hx :=
  dfun_spec f g hf hfg hg _ hz y x hx rfl h
end CrystallineSemistableComparison.CechClassBoundaries
