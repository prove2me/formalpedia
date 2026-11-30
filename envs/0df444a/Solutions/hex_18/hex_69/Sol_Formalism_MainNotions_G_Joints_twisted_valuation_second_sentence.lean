-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.twisted_valuation_second_sentence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:00:32.330629+00:00
-- url     : https://prove2.me/submissions/5ba0a44d-90df-414a-9b6a-a3baaeb88c74

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_51.hex_91.Thm_Formalism_MainNotions_G_Joints_twisted_valuation_second_sentence_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.PlaneGramData.adm2b D :=
  fun _ O _ _ _ _ _ => twisted_valuation_second_sentence_at O
end Formalism.MainNotions.G.Joints
