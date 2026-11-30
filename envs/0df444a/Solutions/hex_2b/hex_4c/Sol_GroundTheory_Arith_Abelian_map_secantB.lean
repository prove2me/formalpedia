-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.map_secantB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:04:12.497903+00:00
-- url     : https://prove2.me/submissions/ca375f45-5e05-45be-b1a2-49316810b0a2

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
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
variable {A : Type*} [CommRing A] (V : WeierstrassCurve A)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {B : Type*} [CommRing B] (f : A →+* B) (l : A) :
    f (secantB V l) = secantB (V.map f) (f l) := by simp [secantB]
end GroundTheory.Arith.Abelian
