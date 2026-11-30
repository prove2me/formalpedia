-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.ResBasicPf.resMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:51:52.523419+00:00
-- url     : https://prove2.me/submissions/e9226d65-753d-4f62-a129-56bc3a7c14b6

import Definitions.hex_98.hex_a5.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionBasicProperties
import Definitions.hex_d1.hex_9e.Def_Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionPropertiesOfMathlib

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ResBasicPf
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.ResBasicPf
theorem _root_.solution {F G : Shv R} (φ : F ⟶ G) : resMap R φ = (descH φ).hom' := rfl
end LateralTheory.EtaleFoundations.ResBasicPf
