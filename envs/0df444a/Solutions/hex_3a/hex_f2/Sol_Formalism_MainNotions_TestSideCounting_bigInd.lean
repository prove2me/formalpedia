-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.bigInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:40:06.260547+00:00
-- url     : https://prove2.me/submissions/b56c9dc9-e5fc-4c6b-af26-fc566b43dacc

import Definitions.hex_42.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DgFalseDiag
import Definitions.hex_56.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ThAllMonomial
import Theorems.hex_e7.hex_19.Thm_Formalism_MainNotions_TestSideCounting_big_core
import Theorems.hex_47.hex_a0.Thm_Formalism_MainNotions_TestSideCounting_posInd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
open Formalism.L2.G.Model (Nv)
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution : BigInd := by
  intro F _ n' m hm top vec d ν htop hν b hb J Q hQ hsum
  exact big_core F n' m vec d b
    (fun s => posInd F m hm (top s) (vec s) (d s) (ν s) (htop s) (hν s) (b s) (hb s)) J Q hQ hsum
end Formalism.MainNotions.TestSideCounting
