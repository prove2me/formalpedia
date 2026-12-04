-- Prove2me | solution 1 for Formalism.L2.G.Model.modelSandwichG_of_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:07:30.779957+00:00
-- url     : https://prove2.me/submissions/1cc0130d-e4fe-4495-8bb2-8a41eb1edce6

import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_13.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExistsHypothesesNonempty
import Definitions.hex_5f.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Sandwich
import Theorems.hex_7d.hex_68.Thm_Formalism_L2_G_Model_sandwich

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
namespace Formalism.L2.G.Model
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hpos : Formalism.MainNotions.G.Inhab.GatHasPlaces D) :
    Formalism.MainNotions.G.Joints.ModelSandwichG D := by
  intro u w hg m lam hlam
  exact sandwich D ((D.gat u w hg).P.setting ⟨0, hpos u w hg⟩) m lam hlam
end Formalism.L2.G.Model
