-- Prove2me | solution 1 for Formalism.L2.G.Model.det_invT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:39:53.568552+00:00
-- url     : https://prove2.me/submissions/af6dd845-a945-4f75-b458-ca02c4b7fcd8

import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_78.hex_e7.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideEdge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems Formalism.MainNotions.Pf14
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}
namespace Formalism.L2.G.Model
theorem _root_.solution (g : Matrix (Fin k) (Fin k) Qq) (hg : IsUnit g.det) : IsUnit ((g⁻¹).transpose).det := by
  rw [Matrix.det_transpose]
  exact (Matrix.isUnit_nonsing_inv_det_iff).2 hg
end Formalism.L2.G.Model
