-- Prove2me | solution 1 for Formalism.MainNotions.J.size_bounds_of_kernels_and_norms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:32:44.049755+00:00
-- url     : https://prove2.me/submissions/b994eab2-7d77-4921-b97d-ad4fa28e42e4

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_8c.hex_12.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLk
import Theorems.hex_29.hex_82.Thm_Formalism_MainNotions_J_normSq_le_exp_of_level_norm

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
theorem _root_.solution {C : ℝ} (h1 : SZKer D L C) (h3 : APlusShape D L) (h6 : ∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion6 D u)
    (hS : PtBSize D L C) : Formalism.MainNotions.LocalQuadraticParts.adm7 D L C := by
  unfold Formalism.MainNotions.LocalQuadraticParts.adm7
  exact ⟨h1, normSq_le_exp_of_level_norm h6 hS, h3⟩
end Formalism.MainNotions.J
