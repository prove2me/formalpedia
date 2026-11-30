-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.twist_family_statement_of_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:57:06.788199+00:00
-- url     : https://prove2.me/submissions/bc840036-e959-4c0a-bc12-ad5a842f709b

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
import Theorems.hex_4d.hex_3c.Thm_Formalism_MainNotions_product_first_zeroth_parts_twisted_conclusion_of_statement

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
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (C : ℝ) (h : TwistPointwiseFamilyConst Fm C) : TwistFamilyStatement Fm C := by
  obtain ⟨x0, h⟩ := h
  rintro ⟨x1, hA⟩
  exact ⟨max x0 x1, fun x hx hx0 i u hS =>
    twisted_conclusion_of_statement _ _ u C (h x hx (le_trans (le_max_left _ _) hx0) i u) hS
      (hA x hx (le_trans (le_max_right _ _) hx0) i u)⟩
end Formalism.MainNotions.product_first_zeroth_parts
