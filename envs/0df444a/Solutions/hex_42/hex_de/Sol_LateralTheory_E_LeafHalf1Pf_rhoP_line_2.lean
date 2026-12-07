-- Prove2me | solution 2 for LateralTheory.E.LeafHalf1Pf.rhoP_line
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:36.332357+00:00
-- url     : https://prove2.me/submissions/83b82ce5-cd24-4acd-b155-ef6c0ef05e9b

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne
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
theorem solution (a b : ℕ) : rhoP a b ≫ PGL.line a = sigP a b ≫ PGL.line (a + b) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
