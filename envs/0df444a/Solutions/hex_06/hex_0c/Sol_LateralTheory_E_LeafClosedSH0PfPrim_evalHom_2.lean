-- Prove2me | solution 2 for LateralTheory.E.LeafClosedSH0PfPrim.evalHom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:27:55.054203+00:00
-- url     : https://prove2.me/submissions/b66ea14c-93a8-42da-8bd5-cb3b88a87d0f

import Definitions.hex_07.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_A9OfA0A1EigenbasisA6
import Definitions.hex_92.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_DerivUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.EtC Polynomial IsLocalRing
open LateralTheory LateralTheory.E LateralTheory.E.LeafClosedSH0PfPrim
open LateralTheory.E.E4 LateralTheory.E.LeafClosedSH0Pf
theorem solution {B C : Type} [CommRing B] [CommRing C] (f : B →+* C) (p : B[X]) (x : B) :
    f (p.eval x) = (p.map f).eval (f x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
