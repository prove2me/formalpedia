-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.formalGroup_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:33:17.769208+00:00
-- url     : https://prove2.me/submissions/307e6720-eb5e-404d-9175-35d9ce21672c

import Mathlib
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Definitions.hex_29.hex_5d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupLaw
import Theorems.hex_4c.hex_61.Thm_GroundTheory_Arith_Abelian_map_addSeries
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {S : Type*} [CommRing S] (f : R →+* S) :
    (formalGroup W).map f = formalGroup (W.map f) := by
  ext1
  simp [map_addSeries]
end GroundTheory.Arith.Abelian
