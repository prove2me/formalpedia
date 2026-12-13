-- Prove2me | solution 1 for DynApproxIdx.Main.native_concrete_published_plan_rows
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T02:40:33.82261+00:00
-- url     : https://prove2.me/submissions/de92b2e5-4553-4acb-9cfc-7d21d4255650

import Definitions.hex_92.hex_5e.Def_DynApproxIdx_Main_NativeConcretePublishedPlanRows
import Theorems.hex_3a.hex_99.Thm_DynApproxIdx_Main_native_concrete_plan_rows_realize_patch

open DynApproxIdx.Main
open NativeConcretePublishedPlanRows NativeConcretePlanRowsRealizePatch
open NativeExecuteEditLayer NativeFinishEditPatch NativeReplacementTree
open NativeFaithfulExtend NumericParsePass

theorem solution : NativeConcretePublishedPlanRows.Spec := by
  intro bits p so sn wo wn root Lmid Lnew s d holdTarget hnewTarget hEmitted
  rcases hEmitted with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hspellOld,hspellNew,_,_,_,_⟩
  have hspellOld' : spells Lmid
      (pack p.dictionary (p.left.rows p.edges p.current.sides)).1 p.patch.old := by
    simpa [NativeExecuteEditLayer.Plan.relay, NativeFinishEditPatch.RelayData.oldIDs] using hspellOld
  have hspellNew' : spells Lnew
      (pack p.middleTable (p.right.rows p.edges p.current.sides)).1 p.patch.new := by
    simpa [NativeExecuteEditLayer.Plan.relay, NativeFinishEditPatch.RelayData.newTable,
      NativeFinishEditPatch.RelayData.newIDs, NativeExecuteEditLayer.Plan.middleTable] using hspellNew
  exact native_concrete_plan_rows_realize_patch p Lmid Lnew holdTarget hnewTarget hspellOld' hspellNew'

