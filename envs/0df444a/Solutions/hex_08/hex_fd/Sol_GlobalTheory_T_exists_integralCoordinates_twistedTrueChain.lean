-- Prove2me | solution 1 for GlobalTheory.T.exists_integralCoordinates_twistedTrueChain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:02:50.759678+00:00
-- url     : https://prove2.me/submissions/fdcc86f6-9c15-4526-b821-118a369e7c7b

import Mathlib
import Definitions.hex_91.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralCoordinatesTwistedTrueChain
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_ed.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralCoordinatesTwistedTrueChainStatement
import Theorems.hex_7f.hex_eb.Thm_GlobalTheory_PerQ_Co_pendTw_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (l0 : I.Law0 l) (u : B.Word) (a : I.ι), ∃ P : GlobalTheory.PerQ.PendTw (I.rec7 l Z) (I.tw l l0 Z) u a, ∀ τ, P.br τ = brOne ℂ (Formalism.MainNotions.product_first_zeroth_parts.Nm_succ (I.rec7 l Z).R).symm (Formalism.MainNotions.product_first_zeroth_parts.lamTr (I.rec7 l Z) u τ) (Formalism.MainNotions.product_first_zeroth_parts.sgTr (I.rec7 l Z) u τ) := by
  first | exact @GlobalTheory.PerQ.Co.pendTw_exists | exact GlobalTheory.PerQ.Co.pendTw_exists | (intros; apply GlobalTheory.PerQ.Co.pendTw_exists <;> assumption)
end _root_.GlobalTheory.T
