-- Prove2me | solution 2 for Formalism.MainNotions.Pf14.cc_p
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:08:05.674244+00:00
-- url     : https://prove2.me/submissions/722e3e93-1e79-45ff-a217-e4d3b5825663

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G
variable {p n' : ℕ} [Fact p.Prime] {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}
theorem solution : WittVector.constantCoeff ((p : ℕ) : WF p n') = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
