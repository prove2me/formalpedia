-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.twistedBounds_of_twistedBoundsAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:35:18.824161+00:00
-- url     : https://prove2.me/submissions/3825d774-ea49-423e-bb22-78cffda2c167

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
import Theorems.hex_e5.hex_26.Thm_Formalism_MainNotions_product_first_zeroth_parts_sharp_t5_twist_of_each_tuple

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
variable (D : D7)
variable {D}
variable (D)
variable {D}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution (Dx : DivX D) (T : TwForms D) (u : D.what₂.Word) (C : ℝ)
    (h : ∀ μ, UnrT D Dx u μ → TwistedBoundsAt T u μ C) : TwistedBounds Dx T u C :=
  ⟨fun μ hμ => (h μ hμ).1, fun μ hμ => (h μ hμ).2.1, fun μ hμ => (h μ hμ).2.2.1, fun μ hμ => (h μ hμ).2.2.2.1,
    sharp_t5_twist_of_each_tuple Dx T u fun μ hμ => (h μ hμ).2.2.2.2⟩
end Formalism.MainNotions.product_first_zeroth_parts
