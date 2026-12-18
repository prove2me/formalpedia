-- Prove2me | Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AllRows
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AllRows
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:02:37.638309+00:00
-- url     : https://prove2.me/theorems/9edd9331-e15e-52f6-a0ae-fa1d7af0a186
-- title:
--   All Rows
-- statement:
--   Definitions and structural lemmas for All Rows, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/AllRows.lean

import Mathlib
import Definitions.hex_b5.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_EventuallyAllScaleContextsAndOfBoth
import Definitions.hex_75.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ClassCountBoundAtConstructedPoints
import Definitions.hex_5c.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DivisionSecondComplementAtConstructedPoints
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelPrimeColumnValuationsAtBundlePoints
import Definitions.hex_dc.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ReferenceChainEvaluationAtBundlePoints
import Definitions.hex_09.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_CountsIrreducibilityConstants
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
namespace GlobalTheory.Fc
def Lg1 (KP : ∀ B : GlobalTheory.Mem.Base, Fr B.toPre → Prop) (Q Q' : V4.Slot) (r : V4.Slot → Prop) : Prop :=
  ∃ R : V4.Slot, LargeBaseCondition KP Q R ∧ r (sAnd Q' R)
structure AllRows (KP : ∀ B : GlobalTheory.Mem.Base, Fr B.toPre → Prop) (Q Q' : V4.Slot) (Lk : LkT Bundle) (N : FamClass → Prop)
    (DR : R1.DefT) : Prop where
  hn4 : Lg1 KP Q Q' fun S => R0.ClassCountBoundAtConstructedPoints S Lk
  jOn : Lg1 KP Q Q' fun S => R0.JInvariantConditionAtConstructedPoints S Lk
  hInstR : Lg1 KP Q Q' fun S => ClassTwoEntries.InstanceRankAtConstructedPoints S Lk
  aC2 : Lg1 KP Q Q' fun S => ClassTwoEntries.DivisionSecondComplementAtConstructedPoints S Lk
  aP10 : Lg1 KP Q Q' fun S => AllBundlePointProperties.LevelPrimeColumnValuationsAtBundlePoints S Lk
  aAtG : Lg1 KP Q Q' fun S => AllBundlePointProperties.ArithmeticConditionAtBundlePoints S Lk
  aPt0 : Lg1 KP Q Q' fun S => PeriodEntriesOverColumns.ReferenceChainEvaluationAtBundlePoints S Lk
  aPtTw : Lg1 KP Q Q' fun S => PeriodEntriesOverColumns.TwistedPointAtBundlePoints S Lk
  aPer0 : Lg1 KP Q Q' fun S => PeriodEntriesOverColumns.PeriodAtZeroAtBundlePoints S Lk
  aPerTw : Lg1 KP Q Q' fun S => PeriodEntriesOverColumns.TwistedPeriodAtBundlePoints S Lk
  tie : Lg1 KP Q Q' fun S => PeriodEntriesOverColumns.Row_tie S Lk
  hRB : Lg1 KP Q Q' fun S => R1.RankBoundAtBundlePoints S Lk
  hTw : Lg1 KP Q Q' fun S => R1.TwistConditionAtBundlePoints S Lk
  hPA : Lg1 KP Q Q' fun S => R1.PeriodAdmissibilityAtBundlePoints S Lk
  hLamP : Lg1 KP Q Q' fun S => R1.LambdaPositivityAtBundlePoints S Lk
  hDivG : Lg1 KP Q Q' fun S => R1.DivisorConditionAtBundlePoints S Lk
  hDcPtG : Lg1 KP Q Q' fun S => R1.DecompositionConditionAtBundlePoints S Lk
  selJ : Lg1 KP Q Q' fun S => R1.JSelectionAtBundlePoints S Lk
  sLp : Lg1 KP Q Q' fun S => R1.LpSelectionAtBundlePoints S Lk
  sO : Lg1 KP Q Q' fun S => R1.IntegralSelectionAtBundlePoints S Lk
  hServ : Lg1 KP Q Q' fun S => R1.SerreConditionAtBundlePoints S Lk
  zL : Lg1 KP Q Q' fun S => R1.LZeroConditionAtBundlePoints S Lk
  hTF : Lg1 KP Q Q' fun S => R1.TorsionFreenessAtBundlePoints S Lk
  c30 : Lg1 KP Q Q' fun S => R1.CountsIrreducibilityConstants S Lk
  rRows : Lg1 KP Q Q' fun S => R1.RestRowsConditionAtBundlePoints DR S Lk
  nRest : Lg1 KP Q Q' fun S => R1.PredicateAtBundlePoints S Lk N
end GlobalTheory.Fc
end


