-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.ResBasicPf.ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:53:10.639318+00:00
-- url     : https://prove2.me/submissions/e32c0b35-2fbe-4f6e-b995-300c19febc91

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
theorem _root_.solution (F : Shv R) : (res R F).IsStrictlyGE 0 :=
  inferInstanceAs ((injectiveResolution F).cochainComplex.IsStrictlyGE 0)
end LateralTheory.EtaleFoundations.ResBasicPf
