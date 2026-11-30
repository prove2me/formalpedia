-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.ChainsBasicPf.chains_map_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:48:42.406511+00:00
-- url     : https://prove2.me/submissions/00a03af9-5abe-4c57-a248-78ff29209ea3

import Definitions.hex_f2.hex_29.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialChainsFreeDescription
import Definitions.hex_0d.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialChainsBasicPropertiesHold

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ChainsBasicPf
variable (R : Type) [CommRing R]
namespace LateralTheory.EtaleFoundations.ChainsBasicPf
theorem _root_.solution {E E' : Spc} (f : E ⟶ E') (p : ℕ) :
    ((chains R).map f).f (-(p : ℤ)) =
      (chainsXIso R E p).hom ≫ (free R).map (f.app (op (SimplexCategory.mk p))) ≫ (chainsXIso R E' p).inv :=
  HomologicalComplex.extendMap_f _ _ rfl
end LateralTheory.EtaleFoundations.ChainsBasicPf
