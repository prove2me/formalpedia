-- Prove2me | solution 1 for GlobalTheory.LvT.TwTie.Nlam_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:11:59.328132+00:00
-- url     : https://prove2.me/submissions/e8a57aae-a667-4fe2-86c0-6402eb5e64b5

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Theorems.hex_d6.hex_02.Thm_GlobalTheory_LvT_SharedBy_Nlam_iff
import Theorems.hex_5a.hex_c0.Thm_GlobalTheory_LvT_TwTie_Nlam_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
variable {D : D7} {u : D.what₂.Word} (X : Ch D u)
variable {X}
namespace GlobalTheory.LvT
namespace TwTie
theorem _root_.solution {Tw : TwForms D} {μ : D.what₂.Tup} (h : TwTie Tw u μ) (hU : UComm (own D u))
    {w : D.what₂.places.Pl} (hw : Formalism.MainNotions.product_first_zeroth_parts.OverT D u w) :
    Nlam (tw Tw u μ) w = (LT.Nlam D u w).map ((Tw.e0 u μ).toLinearMap.restrictScalars (Ow D w)) := by
  ext y
  obtain ⟨x, rfl⟩ := (Tw.e0 u μ).surjective y
  rw [h.Nlam_iff hU hw x]
  constructor
  · exact fun hx => ⟨x, hx, rfl⟩
  · rintro ⟨z, hz, e⟩
    obtain rfl : z = x := (Tw.e0 u μ).injective e
    exact hz
end TwTie
end GlobalTheory.LvT
