-- Prove2me | solution 2 for Formalism.MainNotions.product_first_zeroth_parts.general_t3_of_forms_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:06:12.685208+00:00
-- url     : https://prove2.me/submissions/23cc54b8-702a-477c-93c9-5baf762db003

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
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
theorem solution (Cc : ℝ) : gT3withWeights (D.fm u) (tops D) (Wt D u) Cc ↔ PointsLemma D u Cc := by 
  exact Iff.rfl
