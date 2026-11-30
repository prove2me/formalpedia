-- Prove2me | solution 1 for LateralTheory.E.GlueRelPf.GlueRel_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:00:12.470448+00:00
-- url     : https://prove2.me/submissions/5c31c65c-7b1d-497d-81f2-87407f00fbb3

import Definitions.hex_5a.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_LocGlueEtPf
import Definitions.hex_ae.hex_41.Def_Development_EtaleCohomology_EtaleSheaves_GlueRelPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.LeafLocStalkPf LateralTheory.E.LocSurjPf
  LateralTheory.E.LocGlueEtPf CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.GlueRelPf
namespace LateralTheory.E.GlueRelPf
theorem _root_.solution (hC : ConeExact) (hE : EdgeInj) : GlueRel := by
  intro h q _ n i Y X f hb m hm y hy
  obtain ⟨V, v, hv, hs, z, hz⟩ := hy
  have h1 : obs q (cechAug (pullback.snd f v)) i m (pull (ZMod q) (bcMap f v) (tw q i) m y) = 0 := by
    rw [← hz]
    exact (hC (ZMod q) ((chains (ZMod q)).map (cechAug (pullback.snd f v))) (tw q i) m).apply_apply_eq_zero z
  have h2 := hE h q n i f hb V v hv hs m hm y h1
  exact (hC (ZMod q) ((chains (ZMod q)).map (cechAug f)) (tw q i) m y).1 h2
end LateralTheory.E.GlueRelPf
