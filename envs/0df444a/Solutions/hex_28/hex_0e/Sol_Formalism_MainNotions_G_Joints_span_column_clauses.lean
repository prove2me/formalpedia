-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.span_column_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:18:35.565803+00:00
-- url     : https://prove2.me/submissions/9191c294-b562-461d-82e8-6489049c7a1e

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_dc.hex_94.Thm_Formalism_MainNotions_G_Joints_span_column_clauses_at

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.PlaneGramData.IntegralityRemainder D :=
  fun _ O _ _ _ _ _ => span_column_clauses_at O
end Formalism.MainNotions.G.Joints
