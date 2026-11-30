-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.GeoPf.eqToHom_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:49.465572+00:00
-- url     : https://prove2.me/submissions/15f9a5fc-1910-42d8-a251-2e11e69dd221

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_67.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGeoPf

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.GeoPf
namespace LateralTheory.CohomologicalPurity.Thom.GeoPf
theorem _root_.solution {N k : ℕ} {U : Scheme.{0}} {a b : Vec N k U} (e : a = b) : (eqToHom e).1 = 1 := by
  subst e; rfl
end LateralTheory.CohomologicalPurity.Thom.GeoPf
