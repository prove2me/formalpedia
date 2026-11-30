-- Prove2me | solution 1 for LateralTheory.E.LeafHalf1Pf.pb_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:04:15.806449+00:00
-- url     : https://prove2.me/submissions/c93a4781-cb2b-4e49-a928-10553851fd46

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne
import Theorems.hex_33.hex_54.Thm_LateralTheory_E_LeafHalf1Pf_pbSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafHalf1Pf
namespace LateralTheory.E.LeafHalf1Pf
theorem _root_.solution {A B C : Spc} {f : A ⟶ C} {g : B ⟶ C} {n : ℕ} {X : Scheme.{0}} {z w : Sx (pullback f g) n X}
    (h1 : ((pullback.fst f g).app _).app _ z = ((pullback.fst f g).app _).app _ w)
    (h2 : ((pullback.snd f g).app _).app _ z = ((pullback.snd f g).app _).app _ w) : z = w :=
  Types.ext_of_isPullback (pbSq f g n X) h1 h2
end LateralTheory.E.LeafHalf1Pf
