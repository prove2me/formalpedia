-- Prove2me | solution 1 for LateralTheory.E.LeafHalf1Pf.pb_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:04:12.795563+00:00
-- url     : https://prove2.me/submissions/44697cf1-983d-42b4-8fa5-8184d934476d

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
theorem _root_.solution {A B C : Spc} (f : A ⟶ C) (g : B ⟶ C) {n : ℕ} {X : Scheme.{0}} (a : Sx A n X) (b : Sx B n X)
    (h : (f.app _).app _ a = (g.app _).app _ b) :
    ∃ z : Sx (pullback f g) n X, ((pullback.fst f g).app _).app _ z = a ∧ ((pullback.snd f g).app _).app _ z = b :=
  Types.exists_of_isPullback (pbSq f g n X) a b h
end LateralTheory.E.LeafHalf1Pf
