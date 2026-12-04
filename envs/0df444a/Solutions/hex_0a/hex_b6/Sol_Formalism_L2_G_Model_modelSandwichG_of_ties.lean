-- Prove2me | solution 1 for Formalism.L2.G.Model.modelSandwichG_of_ties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:18:01.192387+00:00
-- url     : https://prove2.me/submissions/f8816f2c-e354-4e0e-becd-c0c61e279c66

import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_13.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExistsHypothesesNonempty
import Definitions.hex_5f.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Sandwich
import Theorems.hex_41.hex_16.Thm_Formalism_L2_G_Model_modelSandwichG_of_places
import Theorems.hex_77.hex_68.Thm_Formalism_MainNotions_G_Inhab_gatHasPlaces_of_ties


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hT : Formalism.BasicNotions.GatTies D) :
    Formalism.MainNotions.G.Joints.ModelSandwichG D := by
  exact modelSandwichG_of_places D (Formalism.MainNotions.G.Inhab.gatHasPlaces_of_ties hT)
end Formalism.L2.G.Model
