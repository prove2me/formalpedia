-- Prove2me | solution 1 for LateralTheory.E.LeafClosedSH0PfPrim.evalHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:02:22.971138+00:00
-- url     : https://prove2.me/submissions/5ac9cbd5-bad1-4cf9-9c75-437801873dbc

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
namespace LateralTheory.E.LeafClosedSH0PfPrim
theorem _root_.solution {B C : Type} [CommRing B] [CommRing C] (f : B →+* C) (p : B[X]) (x : B) :
    f (p.eval x) = (p.map f).eval (f x) := by
  rw [Polynomial.eval_map, eval₂_at_apply]
end LateralTheory.E.LeafClosedSH0PfPrim
