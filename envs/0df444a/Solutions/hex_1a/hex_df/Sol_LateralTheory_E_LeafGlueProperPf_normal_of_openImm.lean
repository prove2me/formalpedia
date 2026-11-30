-- Prove2me | solution 1 for LateralTheory.E.LeafGlueProperPf.normal_of_openImm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:14:18.319132+00:00
-- url     : https://prove2.me/submissions/25517595-5444-40c1-947c-b8dfee65b978

import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
import Definitions.hex_0a.hex_2c.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueProperPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueProperPf
namespace LateralTheory.E.LeafGlueProperPf
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f] (x : X)
    (h : IsIntegrallyClosed (X.presheaf.stalk x)) : IsIntegrallyClosed (Y.presheaf.stalk (f.base x)) :=
  IsIntegrallyClosed.of_equiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv.symm
end LateralTheory.E.LeafGlueProperPf
