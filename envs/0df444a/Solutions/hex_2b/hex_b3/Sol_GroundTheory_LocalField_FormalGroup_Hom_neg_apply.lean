-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.Hom.neg_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:43:39.044388+00:00
-- url     : https://prove2.me/submissions/f8b089c1-99d6-4f37-886c-32efffe743ca

import Mathlib
import Definitions.hex_e0.hex_ce.Def_GroundTheory_LocalFields_FormalGroups_Inverse
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open MvPowerSeries
variable {R : Type*} [CommRing R]
variable {F G H : FormalGroup R}
open GroundTheory.LocalField.FormalGroup.Hom
variable [G.IsComm]
namespace GroundTheory.LocalField.FormalGroup.Hom
theorem _root_.solution (f : Hom F G) {σ : Type*} (x : F.Point σ) : (-f).apply x = -f.apply x :=
  substPoint_inv_subst f.constantCoeff_eq_zero _ x
end GroundTheory.LocalField.FormalGroup.Hom
