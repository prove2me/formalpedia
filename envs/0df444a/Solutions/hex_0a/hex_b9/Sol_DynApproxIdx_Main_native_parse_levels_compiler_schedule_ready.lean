-- Prove2me | solution 1 for DynApproxIdx.Main.native_parse_levels_compiler_schedule_ready
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T21:28:42.453515+00:00
-- url     : https://prove2.me/submissions/d885d5e9-43b2-443f-be52-3444fbbe1a78

import Definitions.hex_3d.hex_03.Def_DynApproxIdx_Main_NativeParseLevelsCompilerScheduleReady
import Theorems.hex_9b.hex_47.Thm_DynApproxIdx_Main_native_parse_levels_compiler_plan_origin_ready
import Theorems.hex_e1.hex_a1.Thm_DynApproxIdx_Main_native_edit_layer_origin_ready_stable

open DynApproxIdx.Main
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair NativeParseLevels
open NativeParseLevelsSoundAdvance NativeParseLevelsCompilerInput NativeParseLevelsPlanSeed
open NativeEditDirectoryStep NativeExecuteEditLayer NativeExecuteEditLayerOrigin NativeEditDirectoryStepOrigin
open NativeParseLevelsCompilerPlanOriginReady NativeEditLayerOriginReadyStable NativeFinishEditPatch
open NativeNumericFormation NativeAdvanceEditPatchHeader DualPatchFringes NativePrepareEditPatchBuffers
open NativeExecutePatchPair NativeExecutePatchPairOrigin NativePermanentSideArguments NativeLazyParseSide
open RangeTree.RAM NativeMeasuredSplice MeasuredParseEndpoints

theorem solution : NativeParseLevelsCompilerScheduleReady.Spec := by
  intro w σ N base W cache ω ops arenas D H top U rows xs dones decs names j op a q bitBase row x i n
    width side rs old c radix root bank decode name oldMiddle newMiddle before after beforeTokens afterTokens
    dictionary vocabulary edit u image hj hop ha hrow hx hold hdecode hcontrol hhigh hjobs hbit hcompiled
    hcut hbeforeTokens hafterTokens hbeforeLen hn hrows hR hbank hw h2j h2H hcursor hmode hbankWidth
    hpatch plan hfringe hhalf hdegree hword hprepared hfinish hframe
  have hpreparedAtC : ∀ (z : DynBrooks.Config w), NativeParseLevelsCompilerScheduleReady.PreparedReady σ plan u z :=
    hprepared c (by intro k hk; rfl) rfl u hframe
  have hnormal : ∀ (z : DynBrooks.Config w),
      NativePrepareEditPatchBuffers.Result plan.op plan.current.U plan.current.cut plan.oldMiddle
        plan.newMiddle plan.current.original plan.decode plan.name plan.before plan.after
        plan.current.widths plan.current.sides (TemporarySideJournal.observe u)
        (TemporarySideJournal.observe z) →
      NativeExecutePatchPair.Ready σ plan.radix plan.current.top plan.root .old plan.edges plan.left
        plan.current.widths plan.current.sides plan.dictionary plan.vocabulary z ∧
      NativeExecutePatchPair.ReadyAfterOld σ plan.radix plan.current.top plan.edges plan.left plan.right
        plan.current.widths plan.current.sides plan.dictionary plan.vocabulary z := by
    intro z hz
    rcases hpreparedAtC z hz with ⟨hready, hnormalOld, _, _⟩
    exact ⟨hready, hnormalOld⟩
  have horigin : ∀ (z : DynBrooks.Config w),
      NativePrepareEditPatchBuffers.Result plan.op plan.current.U plan.current.cut plan.oldMiddle
        plan.newMiddle plan.current.original plan.decode plan.name plan.before plan.after
        plan.current.widths plan.current.sides (TemporarySideJournal.observe u)
        (TemporarySideJournal.observe z) →
      NativeExecutePatchPairOrigin.ReadyAfterOld σ plan.radix plan.current.top plan.root plan.edges
        plan.left plan.right plan.current.widths plan.current.sides plan.dictionary plan.vocabulary z ∧
      (∀i∈SignatureProvenance.optional ((SignatureArena.observe z).put 50 plan.root)
        50 plan.dictionary,160 ≤ i) := by
    intro z hz
    rcases hpreparedAtC z hz with ⟨_, _, horiginReady, hfloor⟩
    exact ⟨horiginReady, hfloor⟩
  obtain ⟨p, hp, haligned, hguard, hbankReady, _⟩ :=
    native_parse_levels_compiler_plan_origin_ready σ ops arenas D H top U rows xs dones decs names
      j op a q bitBase row x i n width side rs old c radix root bank decode name oldMiddle newMiddle
      before after beforeTokens afterTokens dictionary vocabulary edit image hj hop ha hrow hx hold hdecode
      hcontrol hhigh hjobs hbit hcompiled hcut hbeforeTokens hafterTokens hbeforeLen hn hrows hR hbank
      hw h2j h2H hcursor hmode hbankWidth hpatch u hfringe hdegree hword hnormal horigin hframe
  subst p
  have hpreparedForSchedule :
      ∀ (d : DynBrooks.Config w), (∀ k,128 ≤ k → d.mem k=c.mem k) → d.coinPos=c.coinPos →
      ∀ (v : DynBrooks.Config w), NativeExecuteEditLayer.BankFrame plan d v →
      ∀ (z : DynBrooks.Config w),
        NativePrepareEditPatchBuffers.Result plan.op plan.current.U plan.current.cut plan.oldMiddle
          plan.newMiddle plan.current.original plan.decode plan.name plan.before plan.after
          plan.current.widths plan.current.sides (TemporarySideJournal.observe v)
          (TemporarySideJournal.observe z) →
        NativeExecutePatchPair.Ready σ plan.radix plan.current.top plan.root .old plan.edges plan.left
          plan.current.widths plan.current.sides plan.dictionary plan.vocabulary z ∧
        NativeExecutePatchPairOrigin.ReadyAfterOld σ plan.radix plan.current.top plan.root plan.edges
          plan.left plan.right plan.current.widths plan.current.sides plan.dictionary plan.vocabulary z ∧
        (∀i∈SignatureProvenance.optional ((SignatureArena.observe z).put 50 plan.root)
          50 plan.dictionary,160 ≤ i) := by
    intro d hstable hcoin v hv z hz
    rcases hprepared d hstable hcoin v hv z hz with ⟨hready, _, horiginReady, hfloor⟩
    exact ⟨hready, horiginReady, hfloor⟩
  have hready : NativeEditDirectoryStepOrigin.Ready σ N base plan W cache ω c :=
    native_edit_layer_origin_ready_stable σ N base plan W cache ω c hguard
    (by rw [show plan.current.pass = j by rfl, show plan.current.layers = H by rfl]; exact hj)
    hhalf hbankReady hfringe hhigh hdegree hword hpreparedForSchedule hfinish
  exact ⟨plan, rfl, haligned, hready⟩

