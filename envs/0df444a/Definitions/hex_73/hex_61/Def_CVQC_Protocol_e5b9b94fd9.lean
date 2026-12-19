-- Prove2me | Definitions.hex_73.hex_61.Def_CVQC_Protocol_e5b9b94fd9
-- name    : CVQC_Protocol_e5b9b94fd9
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T03:23:45.551597+00:00
-- url     : https://prove2.me/theorems/7361a1b3-cd39-5cb1-a34a-847bf2e683b9
-- title:
--   Original Four Target Splice
-- statement:
--   - **Original Four Target Splice.** The actual native Four and decoration reports already carry the whole input mass. An exact continuation on those original strict reports therefore gives the complete protocol law from the prepared joint forest before the first Four round.
--   - **Honest Forest Runtime.** The continuation of any original strict Four report array through the original shared CCZ and target horizons. Earlier physical scratch is carried with its actual measured bits.
--   - **Common Signed Output.** One replaced source output supplies both the weighted test and the acceptance test. Polynomial padding admits the two well-formed tests while preserving the arbitrary distinguisher's actual expectation.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolOriginalFourTargetSplice](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalFourTargetSplice.lean), [Lem_QSampVerif_ProtocolHonestForestRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolHonestForestRuntime.lean), [Lem_QSampVerif_ProtocolNativeCommonSignedOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeCommonSignedOutput.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalFourTargetSplice.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_b4.hex_f4.Def_CVQC_FourState_013eab139e
import Definitions.hex_f9.hex_64.Def_CVQC_QuantumCircuits_20253a0c3d
import Definitions.hex_0d.hex_0c.Def_CVQC_Protocol_70ef754643
import Definitions.hex_c8.hex_74.Def_CVQC_Protocol_62ac083a77
import Definitions.hex_4c.hex_ac.Def_CVQC_Protocol_b36030d4de
import Definitions.hex_98.hex_7f.Def_CVQC_FourState_71e8c8eced
import Definitions.hex_88.hex_a9.Def_CVQC_Protocol_cea349c3b0
import Definitions.hex_9c.hex_64.Def_CVQC_Protocol_7e414d61f9
import Definitions.hex_04.hex_26.Def_CVQC_Protocol_61dfe53b40
import Definitions.hex_e8.hex_68.Def_CVQC_QuantumCircuits_84c37e2bf5


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalFourTargetSplice


set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 5300000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection Distillation
open QSampVerif.NativeEvalProgram
open scoped Classical

noncomputable section

/-- The actual native Four and decoration reports already carry the
whole input mass. An exact continuation on those original strict
reports therefore gives the complete protocol law from the prepared
joint forest before the first Four round. -/
theorem runFrom_originalFour_thenCompiledTarget {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    {front V final : ClassicalVerifier} {context bounds reveal send check fourSend fourCheck terminalSend terminalCommand : Str → Str}
    {Pprep : ℕ → TargetCircuit → Prover}
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front V reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec V send fourSend check fourCheck)
    (hTCB : ProtocolFourTerminalCallbacks context bounds terminalSend terminalCommand)
    (hTRoute : ProtocolFourTerminalRoute V send terminalSend) (hFit : ProtocolSharedEvalFits V Pprep)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (past : Transcript)
    {v depth bits base sourceRounds : ℕ} {π : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v depth bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π jobs tapes keys)
    (hJobs : jobs = protocolPreparationJobs lam C)
    (hRounds : rounds jobs depth = protocolFourDistillationRounds lam C)
    (hBounds : bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hg : 2*(3*7^v) ≤ protocolFourGateSlots lam C)
    (hDecode : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h)
    (ref : ({i : Fin (Pprep lam C).n // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ) :
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let short := protocolFourAndGadgetRounds lam C
    let long := protocolThroughTargetRounds lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let P := (Pprep lam C).appendDisclosure
    let bounds := sharedEvalBounds M P.n gates reports
    let first := appendSharedPipeline M.toTM2ComputableAux P bounds rfl short
    let later := appendSharedPipeline M.toTM2ComputableAux P bounds rfl long
    let shortWork := short*(bounds.width M.toTM2ComputableAux-P.n)
    let extraWork := (long-short)*(bounds.width M.toTM2ComputableAux-P.n)
    let atRound := P.steps.length+0
    let ψ := fourForestState R.originalWirePlacement R.originalColumns ref
    let ψ₀ : QState first.n := appendZeroState ψ shortWork
    let before (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let next (tr : Transcript) := (final.next (final.view x tape tr)).take (final.msgBound x)
    let answer (tr : Transcript) := final.output (final.view x tape tr)
    let remaining := protocolCCZDistillationRounds lam C+(targetReadRounds lam C).length
    ∀ (hHorizon : short ≤ long),
    let width : later.n = first.n+extraWork := by
      change P.n+long*(bounds.width M.toTM2ComputableAux-P.n) =
        P.n+short*(bounds.width M.toTM2ComputableAux-P.n)+(long-short)*(bounds.width M.toTM2ComputableAux-P.n)
      rw [Nat.add_assoc,← Nat.add_mul,Nat.add_comm short,Nat.sub_add_cancel hHorizon]
    let lift (u : QState first.n) : QState later.n := width.symm ▸ appendZeroState u extraWork
    P.steps.length = start → past.length = P.steps.length →
    (front.output (front.view x tape (past.take cut))).isSome = true →
    (∀ q : Transcript, cut ≤ q.length → q.take cut = past.take cut →
      context (V.view x tape q) = contextWord v depth bits base sourceRounds π jobs tapes keys) →
    (∀ tail : Transcript, tail.length < short → before (past++tail) = next (past++tail)) →
    (∀ (raw : R.StrictReportArray) (tr : Transcript) (ξ : QState first.n),
      let out := (List.ofFn fun i => R.physical i (raw.val i) (raw.property i)).foldl FourPhysicalRecord.project ψ
      let decorated := (List.ofFn fun i => R.gadgetSharedRecord i hg).foldl sharedEvalCoreStep out
      tr.length = start+short → V.output (V.view x tape tr) = some [] →
      past <+: tr → (∀ i : Fin (rounds jobs depth),
        (tr[past.length+i.val]?).map Prod.snd = some (List.ofFn (R.physical i (raw.val i) (raw.property i)).shared.reply)) →
      (∃ mask : Qubits first.n, (∀ j, j.val < P.n → mask j = false) ∧
        ξ = appendZeroState decorated shortWork ∘ xorBits mask) →
      ∀ sample : Option Str, runFrom (adaptiveParty next answer) later sample
        (atRound+short) remaining tr (lift ξ) = bornWeight ξ * compiledTargetLaw lam C sample) →
    ∀ sample : Option Str, runFrom (adaptiveParty next answer) later sample
      atRound (short+remaining) past (lift ψ₀) = bornWeight ψ * compiledTargetLaw lam C sample := by
  intro x cut start short long gates reports P bounds first later shortWork extraWork atRound ψ ψ₀ before next answer remaining
    hHorizon width lift hClock hPast hFront hContext hNext hContinue
  let N := rounds jobs depth
  let G := (gadgetTerminalJobIndices jobs).length
  have hTotal : N+G = short := congrArg₂ Nat.add hRounds (congrArg (fun js => (gadgetTerminalJobIndices js).length) hJobs)
  have hFourFit : 0+N ≤ short := by omega
  let wFour := sharedEvalReplyWords M P gates reports short 0 N hFourFit
  let wTail := sharedEvalReplyWords M P gates reports short N G hTotal.le
  let rows (raw : R.StrictReportArray) (i : Fin N) := R.physical i (raw.val i) (raw.property i)
  let padded (raw : R.StrictReportArray) (i : Fin N) : Qubits reports := (rows raw i).shared.reply
  let pathFour (raw : R.StrictReportArray) := wFour.symm (padded raw)
  let pathTail := wTail.symm (fun _ _ => false)
  let path (raw : R.StrictReportArray) := appendPath first atRound N G (pathFour raw) pathTail
  have hInj : Function.Injective path := by
    intro a b h
    have hb : padded a = padded b := wFour.symm.injective (appendPath_head h)
    apply Subtype.ext
    funext i
    exact fourSharedReport_injective (R.slots _).2 (congrFun hb i)
  let pathEmbedding : R.StrictReportArray ↪ Path first atRound (N+G) := ⟨path,hInj⟩
  let mass (raw : R.StrictReportArray) := bornWeight ((List.ofFn (rows raw)).foldl FourPhysicalRecord.project ψ)
  have hMass : (∑ raw, mass raw) = bornWeight ψ := R.chronological_strict_mass ref
  let actual (sample : Option Str) := runFrom (adaptiveParty next answer) later sample
    atRound (short+remaining) past (lift ψ₀)
  let ideal (sample : Option Str) := bornWeight ψ * compiledTargetLaw lam C sample
  have hLower (sample : Option Str) : ideal sample ≤ actual sample := by
    have hBound := runFrom_sharedPipeline_of_pathFamily M.toTM2ComputableAux P bounds rfl hHorizon
      atRound (N+G) remaining (by change P.steps.length+0+(N+G) ≤ P.steps.length+short; omega)
      before next answer sample past ψ₀ (fun tail ht => hNext tail (hTotal ▸ ht)) pathEmbedding
      (fun raw => mass raw * compiledTargetLaw lam C sample) (by
        intro raw leaf
        obtain ⟨hTime,hVerdict,hWeight,hPhysical,hPrefix,hWords⟩ := R.original_fourAndDecoration_path M hCB hState hRoute hTCB hTRoute hFit
          lam C tape past hJobs hRounds hBounds hg hDecode ψ raw hClock hPast hFront hContext
        change leaf.1.length = start+short at hTime
        change V.output (V.view x tape leaf.1) = some [] at hVerdict
        change bornWeight leaf.2 = mass raw at hWeight
        obtain ⟨mask,hCore,hPhysical⟩ := hPhysical
        have hL := hContinue raw leaf.1 leaf.2 hTime hVerdict hPrefix hWords ⟨mask,hCore,hPhysical⟩ sample
        rw [hWeight] at hL
        change mass raw * compiledTargetLaw lam C sample ≤ runFrom (adaptiveParty next answer) later sample
          (atRound+(N+G)) remaining leaf.1 (lift leaf.2)
        rw [hTotal,hL])
    change (∑ raw, mass raw * compiledTargetLaw lam C sample) ≤ runFrom (adaptiveParty next answer) later sample
      atRound (N+G+remaining) past (lift ψ₀) at hBound
    rw [← Finset.sum_mul,hMass,hTotal] at hBound
    exact hBound
  have hInput : bornWeight (lift ψ₀) = bornWeight ψ := by
    have hCast {a b : ℕ} (h : a = b) (f : QState a) : bornWeight (h ▸ f) = bornWeight f := by subst b; rfl
    change bornWeight (width.symm ▸ appendZeroState ψ₀ extraWork) = _
    rw [hCast]
    exact (appendZeroState_bornWeight ψ₀ extraWork).trans (appendZeroState_bornWeight ψ shortWork)
  have hCompiled : HasSum (compiledTargetLaw lam C) 1 := by
    simpa only [compiledTargetLaw_none,add_zero] using
      hasSum_option_real (compiledTargetLaw lam C) (compiledTargetLaw_hasSum_some lam C)
  have hIdeal : HasSum ideal (bornWeight ψ) := by simpa only [ideal,mul_one] using hCompiled.mul_left (bornWeight ψ)
  have hActual : HasSum actual (bornWeight ψ) := hInput ▸ runFrom_hasSum ..
  intro sample
  refine le_antisymm (le_of_not_gt ?_) (hLower sample)
  intro hStrict
  have ht := Summable.tsum_lt_tsum hLower (show ideal sample < actual sample from hStrict)
    hIdeal.summable hActual.summable
  rw [hIdeal.tsum_eq,hActual.tsum_eq] at ht
  exact (lt_irrefl _ ht)

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolHonestForestRuntime


set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open QSampVerif.NativeEvalProgram FourRosterReplay TriorthogonalCCZ Distillation RealCompilerLayout
open scoped Classical

attribute [local irreducible] protocolScale
attribute [local irreducible] Fintype.equivFin

noncomputable section

/-- The continuation of any original strict Four report array through
the original shared CCZ and target horizons. Earlier physical scratch is
carried with its actual measured bits. -/
def ProtocolOriginalCCZHonestTail {S : QFHEScheme} {b : ℕ} {front beforeCCZ V : ClassicalVerifier}
    {suffix setup offset config encodeSource : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (_hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (physicalBase : Str → Str) (Pprep : ℕ → TargetCircuit → Prover)
    {decode : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (lam : ℕ) (C : TargetCircuit) : Prop :=
  ∀ referenceTape : Str,
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let w := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    let base := (physicalBase x).length
    let jobs := protocolPreparationJobs lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let P := (Pprep lam C).appendDisclosure
    let short := protocolFourAndGadgetRounds lam C
    let long := protocolThroughTargetRounds lam C
    let bounds := sharedEvalBounds M P.n gates reports
    let Q := appendSharedPipeline M.toTM2ComputableAux P bounds rfl long
    let work := long*(bounds.width M.toTM2ComputableAux-P.n)
    let shortWork := short*(bounds.width M.toTM2ComputableAux-P.n)
    ∀ (tape : Str) (past : Transcript), tape.drop w = referenceTape.drop w →
      past.length = front.rounds x+1 → (front.output (front.view x tape (past.take (front.rounds x)))).isSome = true →
      ∀ (R : FourRosterReplay v depth bits base P.n start gates reports
        (protocolPrivatePermutation lam C boundary tape) jobs (protocolPreparationRunTapes lam C boundary tape)
        (protocolCCZRecordedKeys S V lam C boundary tape past p))
        (hg : 2*(3*7^v) ≤ gates)
        (ref : ({i : Fin P.n // i ∉ Set.range R.originalWirePlacement} → Bool) → ℂ)
        (raw : R.StrictReportArray) (tr : Transcript) (carried : Qubits Q.n),
        let ψ := fourForestState R.originalWirePlacement R.originalColumns ref
        let out := (List.ofFn fun j => R.physical j (raw.val j) (raw.property j)).foldl FourPhysicalRecord.project ψ
        let decorated := (List.ofFn fun j => R.gadgetSharedRecord j hg).foldl sharedEvalCoreStep out
        let initial := appendZeroState decorated work ∘ xorBits carried
        tr.length = front.rounds x+1+short →
        beforeCCZ.output (beforeCCZ.view x tape tr) = some [] →
        past <+: tr → (∀ i : Fin (rounds jobs depth),
          (tr[past.length+i.val]?).map Prod.snd = some (List.ofFn (R.physical i (raw.val i) (raw.property i)).shared.reply)) →
        (∀ j : Fin Q.n, j.val < P.n ∨ P.n+shortWork ≤ j.val → carried j = false) →
        ∀ sample : Option Str,
          runFrom (adaptiveParty (fun q => (V.next (V.view x tape q)).take (V.msgBound x))
            (fun q => V.output (V.view x tape q))) Q sample (P.steps.length+short)
            (protocolCCZDistillationRounds lam C+(targetReadRounds lam C).length) tr initial =
              bornWeight decorated * compiledTargetLaw lam C sample

private theorem cvqcPrivate2_enlargedWorkspaceMask_zero {n p q width : ℕ} (size : n+p+q = width)
    (mask : Qubits (n+p)) (hCore : ∀ j : Fin (n+p), j.val < n → mask j = false) :
    let enlarged : Qubits width := size ▸ Fin.addCases mask (fun _ : Fin q => false)
    ∀ j : Fin width, j.val < n ∨ n+p ≤ j.val → enlarged j = false := by
  subst width
  intro enlarged j hj
  change Fin.addCases mask (fun _ : Fin q => false) j = false
  induction j using Fin.addCases with
  | left t =>
    rw [Fin.addCases_left]
    exact hCore t (hj.resolve_right (Nat.not_le_of_lt t.isLt))
  | right t => exact Fin.addCases_right t

/-- The original Four and decoration rounds preserve the entire
authenticated input mass. The late CCZ and target law on their strict
physical paths therefore gives the honest law at disclosure. -/
theorem protocolNativeHonestForestLaw_of_afterFour
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ V : ClassicalVerifier}
    {suffix setup offset config encodeSource geometry physicalBase bank : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {Pprep : ℕ → TargetCircuit → Prover}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hFour : ProtocolOriginalFourSuffix front beforeCCZ Pprep offset bank)
    (hCap : V.msgBound = front.msgBound) (hCapBefore : V.msgBound = beforeCCZ.msgBound)
    {decode : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (hDecode : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h)
    (lam : ℕ) (C : TargetCircuit)
    (hNext : ∀ tape tr, let x := commonInput lam C
      tr.length < beforeCCZ.rounds x → V.next (V.view x tape tr) = beforeCCZ.next (beforeCCZ.view x tape tr))
    (hTail : ProtocolOriginalCCZHonestTail (V := V) (beforeCCZ := beforeCCZ) hFront physicalBase Pprep M lam C) :
    ProtocolNativeHonestForestLaw (V := V) hFront physicalBase Pprep M lam C := by
  obtain ⟨reveal,context,bounds,send,check,fourSend,fourCheck,terminalSend,terminalCommand,
    hCB,hState,hRoute,hTCB,hTRoute,hContext,hCapFits,hSizes,_⟩ := hFour
  intro referenceTape x boundary plans p N later prep long evalBounds Q
  unfold ProtocolHonestForestOutputLaw
  intro x' μ v depth bits jobs N' w start tape past hTape hPast hPass
  change past.length = front.rounds x+1 at hPast
  change (front.output (front.view x tape (past.take (front.rounds x)))).isSome = true at hPass
  let base := (physicalBase x).length
  let gates := protocolFourGateSlots lam C
  let reports := protocolFourReportSlots lam C
  let short := protocolFourAndGadgetRounds lam C
  let P := prep.appendDisclosure
  let width := evalBounds.width M.toTM2ComputableAux-P.n
  let wordsBefore := protocolCCZRecordedKeys S beforeCCZ lam C boundary tape past p
  let words := protocolCCZRecordedKeys S V lam C boundary tape past p
  let π := protocolPrivatePermutation lam C boundary tape
  let runs := protocolPreparationRunTapes lam C boundary tape
  have hWords : wordsBefore = words := protocolCCZRecordedKeys_cap S beforeCCZ V hCapBefore.symm lam C boundary tape past p
  have hPlans : protocolRosterPlansFromTape lam C boundary tape = plans :=
    protocolRosterPlansFromTape_eq_of_drop lam C w boundary tape referenceTape
      (hFront.sourceCoins_le_preparationOffset lam C referenceTape) hTape
  have hFit : base+mbqcPlanVertices plans ≤ prep.n := (hLayout lam C).2.2 referenceTape
  have hFitTape : base+mbqcPlanVertices (protocolRosterPlansFromTape lam C boundary tape) ≤ prep.n := by
    rw [hPlans]
    exact hFit
  obtain ⟨hBefore, hPrep, hBounds⟩ := hSizes lam C
  have hClock : P.steps.length = front.rounds x+1 := by rw [Prover.appendDisclosure_rounds,hPrep]
  have hBeforeCap := hCapBefore.symm.trans hCap
  obtain ⟨⟨R'⟩,hCtx⟩ := of_accepted_front hFront hAuth hBeforeCap hContext lam C tape past base prep.n
    (hLayout lam C).1 (hLayout lam C).2.1 hFitTape
    (show front.rounds x ≤ past.length from hPast ▸ Nat.le_succ _) hPass
  let TypedReplay (ps : List MBQCCopyPlan) (target : ClassicalVerifier) :=
    let u := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length ps
    FourRosterReplay v depth bits base prep.n (2*rspAttemptCount u.calibration u.modes.length u.defect+1)
      gates reports π jobs runs (protocolCCZRecordedKeys S target lam C boundary tape past u)
  have hOriginal : TypedReplay (protocolRosterPlansFromTape lam C boundary tape) beforeCCZ := R'
  have hRef : TypedReplay plans beforeCCZ := hPlans ▸ hOriginal
  let R : FourRosterReplay v depth bits base prep.n start gates reports π jobs runs words := hWords ▸ hRef
  refine ⟨R,?_⟩
  intro ref ψ sample
  have hHorizon : short ≤ long := by unfold short long protocolThroughTargetRounds protocolThroughCCZRounds; omega
  have hg : 2*(3*7^v) ≤ gates := Nat.mul_le_mul_right _ (by decide : 2 ≤ 195)
  have hCtx' (q : Transcript) (hq : front.rounds x ≤ q.length) (he : q.take (front.rounds x) = past.take (front.rounds x)) :
      context (beforeCCZ.view x tape q) = contextWord v depth bits base start π jobs runs words := by
    let contextFor (ps : List MBQCCopyPlan) :=
      let u := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length ps
      contextWord v depth bits base (2*rspAttemptCount u.calibration u.modes.length u.defect+1) π jobs runs
        (protocolCCZRecordedKeys S beforeCCZ lam C boundary tape past u)
    have h := hCtx q hq he
    change context (beforeCCZ.view x tape q) = contextFor (protocolRosterPlansFromTape lam C boundary tape) at h
    rw [hPlans] at h
    exact h.trans (congrArg (contextWord v depth bits base start π jobs runs) hWords)
  have hNext' (tail : Transcript) (ht : tail.length < short) :
      (beforeCCZ.next (beforeCCZ.view x tape (past++tail))).take (beforeCCZ.msgBound x) =
      (V.next (V.view x tape (past++tail))).take (V.msgBound x) := by
    have hLen : (past++tail).length < beforeCCZ.rounds x := by
      rw [List.length_append,hPast,hBefore]
      exact Nat.add_lt_add_left ht _
    rw [hNext tape (past++tail) hLen,hCapBefore]
  have hRun := runFrom_originalFour_thenCompiledTarget M (final := V) hCB hState hRoute hTCB hTRoute hCapFits
    lam C tape past R rfl (original_rounds lam C) hBounds hg hDecode ref hHorizon hClock (hPast.trans hClock.symm)
    hPass hCtx' hNext'
  let shortQ := appendSharedPipeline M.toTM2ComputableAux P evalBounds rfl short
  let size : shortQ.n+(long-short)*width = Q.n := by
    change P.n+short*width+(long-short)*width = P.n+long*width
    rw [Nat.add_assoc,← Nat.add_mul,Nat.add_comm short,Nat.sub_add_cancel hHorizon]
  let remaining := protocolCCZDistillationRounds lam C+(targetReadRounds lam C).length
  let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
  let answer (tr : Transcript) := V.output (V.view x tape tr)
  have hStrict (raw : R.StrictReportArray) (tr : Transcript) (ξ : QState shortQ.n)
      (hTime : tr.length = front.rounds x+1+short) (hPassFour : beforeCCZ.output (beforeCCZ.view x tape tr) = some [])
      (hPrefix : past <+: tr) (hWords : ∀ i : Fin (rounds jobs depth),
        (tr[past.length+i.val]?).map Prod.snd = some (List.ofFn (R.physical i (raw.val i) (raw.property i)).shared.reply))
      (hStateFour : let out := (List.ofFn fun i => R.physical i (raw.val i) (raw.property i)).foldl FourPhysicalRecord.project ψ
        let decorated := (List.ofFn fun i => R.gadgetSharedRecord i hg).foldl sharedEvalCoreStep out
        ∃ mask : Qubits shortQ.n, (∀ j, j.val < P.n → mask j = false) ∧
          ξ = appendZeroState decorated (short*width) ∘ xorBits mask)
      (sample : Option Str) :
      runFrom (adaptiveParty next answer) Q sample (P.steps.length+0+short) remaining tr
        (size ▸ appendZeroState ξ ((long-short)*width)) = bornWeight ξ * compiledTargetLaw lam C sample := by
    let out := (List.ofFn fun i => R.physical i (raw.val i) (raw.property i)).foldl FourPhysicalRecord.project ψ
    let decorated := (List.ofFn fun i => R.gadgetSharedRecord i hg).foldl sharedEvalCoreStep out
    obtain ⟨mask,hCore,hξ⟩ := hStateFour
    let enlarged : Qubits Q.n := size ▸ Fin.addCases mask (fun _ : Fin ((long-short)*width) => false)
    have hZero : ∀ j : Fin Q.n, j.val < P.n ∨ P.n+short*width ≤ j.val → enlarged j = false :=
      cvqcPrivate2_enlargedWorkspaceMask_zero size mask hCore
    have hAppend : (size ▸ appendZeroState ξ ((long-short)*width) : QState Q.n) =
        appendZeroState decorated (long*width) ∘ xorBits enlarged := by
      rw [hξ]
      exact appendZeroState_horizon_xor decorated short long width hHorizon size mask
    have hNorm : bornWeight ξ = bornWeight decorated := by
      rw [hξ]
      exact (Equiv.sum_comp (xorMask_involutive mask).toPerm (fun z => ‖appendZeroState decorated (short*width) z‖^2)).trans
        (appendZeroState_bornWeight decorated (short*width))
    rw [Nat.add_zero,hAppend,hNorm]
    exact hTail referenceTape tape past hTape hPast hPass R hg ref raw tr enlarged hTime hPassFour hPrefix hWords hZero sample
  have hResult := hRun hStrict sample
  have hStart : (P.steps.length+0) = front.rounds x+1 := by rw [Nat.add_zero,hClock]
  have hRest : short+remaining = long := (Nat.add_assoc ..).symm
  have hInitial : (size ▸ appendZeroState (appendZeroState ψ (short*width)) ((long-short)*width) : QState Q.n) =
      appendZeroState ψ (long*width) := appendZeroState_horizon ψ short long width hHorizon size
  change runFrom (adaptiveParty next answer) Q sample (P.steps.length+0) (short+remaining) past
      (size ▸ appendZeroState (appendZeroState ψ (short*width)) ((long-short)*width)) =
    bornWeight ψ * compiledTargetLaw lam C sample at hResult
  rw [hStart,hRest,hInitial] at hResult
  exact hResult.trans (congrArg (· * compiledTargetLaw lam C sample) (appendZeroState_bornWeight ψ (long*width)).symm)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeCommonSignedOutput


set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout

/-- One replaced source output supplies both the weighted test and the
acceptance test. Polynomial padding admits the two well-formed tests
while preserving the arbitrary distinguisher's actual expectation. -/
theorem protocolNativeSignedOutputBound_of_commonResidual
    (V : ClassicalVerifier) (A : ℝ)
    (hResidual : ∀ q : Polynomial ℕ, ∃ threshold : ℕ, ∀ lam C, threshold ≤ lam → C.Valid →
      ∀ P : Prover, P.size ≤ q.eval (lam+C.encode.length) →
      let μ := protocolScale lam C.encode.length
      let p := protocolPreparationPublicSetup lam C
      let K := p.side*p.side
      let J := (protocolPreparationJobs lam C).length
      let M := protocolNativeCheckedBitCap lam C
      let d := 8*μ
      let t := 256*d
      let compiled := compiledTargetCircuit lam C
      let actual := outDist V P lam C
      let εsrc := A*Real.exp (-(μ : ℝ))
      ∃ Y : Qubits compiled.outW.length → ℂ,
        let value := finiteNativeOutput (nativeOutputBits compiled.outW.length) (fun o => (Y o).re)
        acceptedL1 (centerAccepted (fun o => (compiled.outputDist o : ℂ)) Y) ≤
          4*(16 : ℝ)^d*((2 : ℝ)^(t+1)*∑ j ∈ Finset.range d, (K.choose j : ℝ)*2^(60*j)) *
            nativeFactorizableError J M (3^Nat.clog 3 (μ^3)) (μ^3 : ℕ) ∧
        ∀ D : QDistinguisher, D.Valid → D.size ≤ q.eval (lam+C.encode.length) →
          |acceptedExpectation D (fun s => actual (some s)-value s)| ≤ εsrc) :
    ProtocolNativeSignedOutputBound V A := by
  intro q
  let test := QDistinguisher.normalizedTestBudget q
  obtain ⟨threshold,hFull⟩ := hResidual test
  refine ⟨threshold,?_⟩
  intro lam C hTime hValid P hP D hD
  have hLimits := QDistinguisher.normalizedTestBudget_bounds q (lam+C.encode.length)
  obtain ⟨Y,hCentered,hCompare⟩ := hFull lam C hTime hValid P (hP.trans hLimits.1)
  have hDirect := hCompare D.normalizeInput D.normalizeInput_valid (hLimits.2.2 D hD)
  rw [QDistinguisher.normalizeInput_acceptedExpectation] at hDirect
  exact ⟨Y,hDirect,hCompare acceptedFlagDistinguisher acceptedFlagDistinguisher_valid hLimits.2.1,hCentered⟩

end QSampVerif.HNTest.NativeMeasurement

end


