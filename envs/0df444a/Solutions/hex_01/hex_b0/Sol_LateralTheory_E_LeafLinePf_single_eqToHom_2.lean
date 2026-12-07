-- Prove2me | solution 2 for LateralTheory.E.LeafLinePf.single_eqToHom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:09:02.990406+00:00
-- url     : https://prove2.me/submissions/911c4408-80e5-4d84-9b6b-8ec50b1428b5

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_3e.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_LeafLinePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafLinePf
theorem solution {M : Type} [Monoid M] {x y : SingleObj M} (h : x = y) : (eqToHom h : x ⟶ y) = (1 : M) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
