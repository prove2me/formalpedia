-- Prove2me | Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:30:39.251105+00:00
-- url     : https://prove2.me/theorems/4f9b1765-7e08-5635-b53f-95c8bb0da501
-- title:
--   Level Chain Sharp Column Valuation Of Point Kernel Lift L
-- statement:
--   Definitions and structural lemmas for Level Chain Sharp Column Valuation Of Point Kernel Lift L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelChainSharpColumnValuationOfPointKernelLiftL.lean

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_07.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FormsStableOfTgtEq
import Definitions.hex_de.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainUOperatorCommutationOfPointPairLaw
import Definitions.hex_4f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExtInOfValIn
import Definitions.hex_fb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfStability
import Definitions.hex_60.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TupleChainSharpColumnValuationOfTwisted
import Definitions.hex_12.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WtBoundsOfNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
noncomputable section
namespace GlobalTheory.LvT.TwColumn
variable {D : D7} {u : D.what₂.Word}
def WtSigns (X : Ch D u) : Prop :=
  (∀ τ ∈ tops D, 0 ≤ X.fm.bTop τ) ∧ ∀ i, i < D.R.m → ∀ τ, 0 ≤ X.C.sDiv i τ
end GlobalTheory.LvT.TwColumn


