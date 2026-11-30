-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.col_heq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:15:28.014818+00:00
-- url     : https://prove2.me/submissions/e70973f2-a07c-4e59-b0dc-feab87efde99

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
open Formalism.BasicNotions.DV
variable {D : D7}
namespace Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution {R : Ranks} {Tau : Type} [Fintype Tau] {hc : Tau → HCParam R} {C C' : ColumnChain R Tau hc} (h : C' = C)
    (a : ℂ) (φ' : C'.cls 0 → C'.Y 0 → ℂ) (φ : C.cls 0 → C.Y 0 → ℂ) (hφ : HEq φ' φ) :
    HEq (a • C'.col φ') (a • C.col φ) := by
  subst h; rw [eq_of_heq hφ]
end Formalism.MainNotions.product_first_zeroth_parts
