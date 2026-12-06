-- Prove2me | solution 1 for GlobalTheory.T.trueWeights_eq_descentShiftedWeights_interlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:46:33.834135+00:00
-- url     : https://prove2.me/submissions/27c149f8-2ec4-49f2-93ed-e2dd3bb6bc1e

import Mathlib
import Definitions.hex_22.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueWeightsEqDescentShiftedWeightsInterlace
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_90.hex_37.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueWeightsEqDescentShiftedWeightsInterlaceStatement
import Theorems.hex_10.hex_91.Thm_GlobalTheory_PerQ_trueWeights_built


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
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (u : B.Word) (a : I.ι) (τ : B.fields.Tau), Formalism.MainNotions.product_first_zeroth_parts.lamTr (I.rec7 l Z) u τ = GlobalTheory.Mem.Col2.lamT (B.hcW u) B.R.m τ ∧ Formalism.MainNotions.product_first_zeroth_parts.sgTr (I.rec7 l Z) u τ = (I.perIn u a).sgT τ ∧ Br.Interlace (N_m_succ B.R) (GlobalTheory.Mem.Col2.lamT (B.hcW u) B.R.m τ) ((I.perIn u a).sgT τ) ∧ Br.SameShift (GlobalTheory.Mem.Col2.lamT (B.hcW u) B.R.m τ) ((I.perIn u a).sgT τ) ∧ ((I.rec7 l Z).fm u).SgInterlace := by
  first | exact @GlobalTheory.PerQ.trueWeights_built | exact GlobalTheory.PerQ.trueWeights_built | (intros; apply GlobalTheory.PerQ.trueWeights_built <;> assumption)
end _root_.GlobalTheory.T
