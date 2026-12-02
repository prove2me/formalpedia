-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_isNonsplitAt_iff_869347f4d01a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T14:22:21.656338+00:00
-- url     : https://prove2.me/submissions/7c063590-6144-46a6-9414-e7e9df729d5b

import Mathlib
import Definitions.hex_2b.hex_86.Def_GroundTheory_HeightsAndTheta_Theta_RealSignature
import Definitions.hex_86.hex_1e.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups
import Definitions.hex_bf.hex_10.Def_GroundTheory_AutomorphicForms_HermitianLocalForms
import Definitions.hex_92.hex_7b.Def_GroundTheory_HeightsAndTheta_Theta_RealPlace
import Theorems.hex_a8.hex_99.Thm_P2M_GroundTheory_Heights__Theta_isNonsplitAt_of_algEquiv_a6bf6004f3f9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open Matrix GroundTheory.Automorphic NumberField NumberField.InfinitePlace.Completion TensorProduct
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {w : InfinitePlace K} (hw : w.IsReal)
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution : IsNonsplitAt E w ↔ realPlaceD (E := E) hw < 0 :=
  ⟨realPlaceD_neg hw, isNonsplitAt_of_algEquiv hw (quadPsi K E w)⟩
end GroundTheory.Heights₂.Theta
