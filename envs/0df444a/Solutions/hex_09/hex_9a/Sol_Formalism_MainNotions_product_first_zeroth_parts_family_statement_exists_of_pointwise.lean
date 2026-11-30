-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.family_statement_exists_of_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:51:01.221288+00:00
-- url     : https://prove2.me/submissions/ee2a44ea-b0fb-480b-9f77-5a37a31ca5bb

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Theorems.hex_e3.hex_47.Thm_Formalism_MainNotions_product_first_zeroth_parts_family_statement_of_pointwise_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
variable (D : D7) (u : D.what₂.Word)
variable {D u}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (h : ShareFamilyAtConstant Fm) : ExistsConstFamilyConclusionsOfHypotheses Fm := by
  obtain ⟨C, hC⟩ := h
  intro hA
  exact ⟨C, family_statement_of_pointwise_const Fm C hC hA⟩
end Formalism.MainNotions.product_first_zeroth_parts
