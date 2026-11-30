-- Prove2me | solution 1 for Formalism.MainNotions.J.normSq_le_exp_of_level_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:50:43.768726+00:00
-- url     : https://prove2.me/submissions/41f23f8c-d893-49a8-bea5-7098ad9bf329

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_8c.hex_12.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLk
import Theorems.hex_c3.hex_6f.Thm_Formalism_MainNotions_J_pSq_le_ptB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV NumberField
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution {C : ℝ} (h6 : ∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion6 D u) (hS : PtBSize D L C) :
    ∀ u (h : (D.fm u).PRat) s, Formalism.MainNotions.LocalQuadraticParts.pSq D u h s ≤ Real.exp (SZbP D L C u) := by
  intro u h s
  exact (pSq_le_ptB D u (h6 u) h s).trans (hS u)
end Formalism.MainNotions.J
