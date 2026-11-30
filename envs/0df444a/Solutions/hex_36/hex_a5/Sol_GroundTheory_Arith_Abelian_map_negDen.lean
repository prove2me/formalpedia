-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.map_negDen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:37:42.894836+00:00
-- url     : https://prove2.me/submissions/02600ee8-4f0b-499c-9e85-21a1fe14d8de

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_a1.hex_80.Thm_GroundTheory_Arith_Abelian_map_thirdZ
import Theorems.hex_98.hex_30.Thm_GroundTheory_Arith_Abelian_map_thirdW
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
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {S : Type*} [CommRing S] (f : R →+* S)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution : MvPowerSeries.map f (negDen W) = negDen (W.map f) := by
  simp [negDen, map_thirdZ, map_thirdW, MvPowerSeries.map_C]
end GroundTheory.Arith.Abelian
