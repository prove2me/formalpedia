-- Prove2me | solution 1 for LateralTheory.E.LeafHalf1Pf.rhoP_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:02:40.928911+00:00
-- url     : https://prove2.me/submissions/17603d70-b5b2-464a-a4e8-2de508fdb0b7

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne
import Theorems.hex_02.hex_a6.Thm_LateralTheory_E_LeafHalf1Pf_ofCatMap_comp
import Theorems.hex_d6.hex_5e.Thm_LateralTheory_E_LeafHalf1Pf_e_line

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
theorem _root_.solution (a b : ℕ) : rhoP a b ≫ PGL.line a = sigP a b ≫ PGL.line (a + b) :=
  (ofCatMap_comp _ _).symm.trans ((congrArg ofCatMap (e_line a b)).trans (ofCatMap_comp _ _))
end LateralTheory.E.LeafHalf1Pf
