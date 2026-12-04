-- Prove2me | solution 1 for GlobalTheory.Chain.ItPairCompare.mem_lamT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:32:50.233159+00:00
-- url     : https://prove2.me/submissions/55c373b9-9fe5-4501-a68c-04ad86a46300

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_0d.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilSignShift
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
import Theorems.hex_0f.hex_d2.Thm_GlobalTheory_Chain_ItPairCompare_mem_shiftPar
import Theorems.hex_aa.hex_4e.Thm_GlobalTheory_Chain_ItPairCompare_mem_parA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilSignShift (NcGapGt NcGapGe minSig shiftPar alV alW lamS lamT StepGap StepWeil VacVec fockOf)
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.ItPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Chain.ItPairCompare
theorem _root_.solution (k : Fin D.R.m) (τ : D.what₂.Tau) (x : ℚ) (s : Bool) :
    (x, s) ∈ lamT D k τ ↔ ∃ y : Idx D.R (k + 1), val (D.hc τ) _ y + (D.hc τ).e k = x ∧ sgn D.R _ y = s := by
  rw [lamT, mem_shiftPar, mem_parA]
  refine exists_congr fun y => and_congr_left' ?_
  unfold alV
  split_ifs <;> constructor <;> intro h <;> linarith
end GlobalTheory.Chain.ItPairCompare
