-- Prove2me | solution 1 for GlobalTheory.LvT.TwTie.of_copy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:12:01.918334+00:00
-- url     : https://prove2.me/submissions/7140f44e-332c-4483-b0a7-f58a1dfed9be

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Theorems.hex_b1.hex_a8.Thm_GlobalTheory_LvT_Shared_of_eq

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
theorem _root_.solution (Tw : TwForms D) (μ : D.what₂.Tup) (h : tw Tw u μ = own D u)
    (he : ∀ φ, HEq (D.e0Tw u μ φ) φ) : TwTie Tw u μ :=
  Shared.of_eq h _ _ he (Tw.embed_mul_block_embedding u μ)
end TwTie
end GlobalTheory.LvT
