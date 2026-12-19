-- Prove2me | Definitions.hex_1c.hex_96.Def_CVQC_TargetCircuit_2b8f8c9846
-- name    : CVQC_TargetCircuit_2b8f8c9846
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:13:46.116843+00:00
-- url     : https://prove2.me/theorems/1c96a3ab-f1d7-5b9b-b135-8f6fa70cdfba
-- title:
--   Target Front Context
-- statement:
--   - **Target Front Context.** The target front context records the original accepted roster and the literal prefix clock.
--   - **Target View Runtime.** Assemble the native Section 11 pair from the accepted Section 10 prefix and its actual state callback. The target callbacks use the original view and retained CCZ state, with no fresh private tape.
--   - **Target Boundary Programs.** Connect the native H and terminal Z commands to the same original front context, compiled instruction slots, and live packet table.
--   - **Target CCZ Controlled Post Keys.** The current pads for the four controlled-CNOT output endpoints come from the original selected member. The fifth row is the existing working pad on the disjoint packet receiving the next virtual correction.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolTargetFrontContext](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetFrontContext.lean), [Lem_QSampVerif_ProtocolTargetViewRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetViewRuntime.lean), [Lem_QSampVerif_ProtocolTargetBoundaryPrograms](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetBoundaryPrograms.lean), [Lem_QSampVerif_ProtocolTargetCCZControlledPostKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZControlledPostKeys.lean), [Lem_QSampVerif_ProtocolTargetCCZHadamardPostKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZHadamardPostKeys.lean), [Lem_QSampVerif_ProtocolTargetCCZPreludeWorking](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZPreludeWorking.lean), [Lem_QSampVerif_ProtocolTargetCompiledPadTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCompiledPadTape.lean), [Lem_QSampVerif_ProtocolTargetReplayFromView](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetReplayFromView.lean), [Lem_QSampVerif_ProtocolTargetBoundaryCertification](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetBoundaryCertification.lean), [Lem_QSampVerif_ProtocolTargetCCZHonestControlledStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZHonestControlledStep.lean), [Lem_QSampVerif_ProtocolTargetCCZHonestDirectStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZHonestDirectStep.lean), [Lem_QSampVerif_ProtocolTargetCCZHonestHadamardStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZHonestHadamardStep.lean), [Lem_QSampVerif_ProtocolTargetFrontReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetFrontReplay.lean), [Lem_QSampVerif_ProtocolTargetOutputWidth](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOutputWidth.lean), [Lem_QSampVerif_ProtocolTargetCCZGateAdvance](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZGateAdvance.lean), [Lem_QSampVerif_ProtocolTargetCCZHonestReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZHonestReplay.lean), [Lem_QSampVerif_ProtocolTargetCCZTranscriptCommand](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZTranscriptCommand.lean), [Lem_QSampVerif_ProtocolTargetFromRetained](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetFromRetained.lean), [Lem_QSampVerif_ProtocolTargetCCZHonestPhysical](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZHonestPhysical.lean), [Lem_QSampVerif_ProtocolTargetCCZViewRuntime](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZViewRuntime.lean), [Lem_QSampVerif_ProtocolTargetCCZHonestOrdered](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZHonestOrdered.lean), [Lem_QSampVerif_ProtocolTargetPrefixStable](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetPrefixStable.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetFrontContext.lean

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

import Definitions.hex_b7.hex_86.Def_CVQC_TargetCircuit_e12906e8ac
import Definitions.hex_52.hex_e3.Def_CVQC_TargetCircuit_dbf5398667
import Definitions.hex_be.hex_63.Def_CVQC_TargetCircuit_3e7c6d6bbd
import Definitions.hex_ba.hex_ea.Def_CVQC_Protocol_c597aab93d
import Definitions.hex_3c.hex_c5.Def_CVQC_TargetCircuit_c63114bac8
import Definitions.hex_61.hex_a9.Def_CVQC_CCZ_7fe4c759c7
import Definitions.hex_af.hex_9e.Def_CVQC_CCZ_045fc34999
import Definitions.hex_bf.hex_10.Def_CVQC_CCZ_7ae02d90e7
import Definitions.hex_8d.hex_fc.Def_CVQC_CCZ_320db217f8


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetFrontContext


set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout TrapCode Distillation

attribute [local irreducible] protocolScale

private theorem cvqcPrivate1_identityWord_polytime : PolyTimeComputable (id : Str → Str) := by
  have h : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
    funext w
    simp [StringTransducers.rewriteBits,List.flatMap_singleton']
  exact h ▸ StringTransducers.rewriteBits_polytime ..

theorem targetLogicalWidth_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C, f (commonInput lam C) = unary (ambientWidth C.n (targetTicketBits lam C)) := by
  obtain ⟨compiled,hCompiled,hc⟩ := compiledTargetCircuit_polytime
  obtain ⟨width,hWidth,hw⟩ := TupleFieldEmitter.extractField_polytime 0
  refine ⟨width ∘ compiled,hWidth.comp hCompiled,?_⟩
  intro lam C
  change width (compiled (commonInput lam C)) = _
  rw [hc]
  exact hw [] rfl (unary (ambientWidth C.n (targetTicketBits lam C))) _

/-- The target front context records the original accepted roster and the literal prefix clock. -/
def TargetFrontContextSpec (start : Str → ℕ) (bank f : Str → Str) : Prop :=
  ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (perm : Str) (roster : List Str),
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let view := V.view x tape tr
    bank view = tup [perm,tup roster] →
    f view = tup [view,unary (7^v),unary (3*7^v),unary (4^depth),perm,tup roster,unary (start x)]

/-- Target readouts reuse the actual verifier's view, shared mask
permutation, and ordered roster from the accepted front. -/
theorem targetFrontContext_polytime {start : Str → ℕ} {bank : Str → Str}
    (hStart : PolyTimeComputable (fun x => unary (start x))) (hBank : PolyTimeComputable bank) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ TargetFrontContextSpec start bank f := by
  obtain ⟨head,hHead,hh⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  choose part hPart hP using (fun j : Fin 4 => tupField_polytime j)
  choose pair hPair hT using (fun j : Fin 2 => tupField_polytime j)
  let block := part 0 ∘ head ∘ common
  let count := part 2 ∘ head ∘ common
  have hBlock : PolyTimeComputable block := (hPart 0).comp (hHead.comp hCommon)
  have hCount : PolyTimeComputable count := (hPart 2).comp (hHead.comp hCommon)
  let packet (w : Str) := block w ++ block w ++ block w
  have hPacket : PolyTimeComputable packet := (hBlock.append hBlock).append hBlock
  let fs := [id,block,packet,count,pair 0 ∘ bank,pair 1 ∘ bank,fun w => unary (start (common w))]
  refine ⟨fun w => tup (fs.map fun fn => fn w),tuple_polytime fs ?_,?_⟩
  · intro fn hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cvqcPrivate1_identityWord_polytime
    · exact hBlock
    · exact hPacket
    · exact hCount
    · exact (hPair 0).comp hBank
    · exact (hPair 1).comp hBank
    · exact hStart.comp hCommon
  intro V lam C tape tr perm roster x μ v depth view hb
  let clipped := tup (tr.flatMap fun r => [r.1.take (V.msgBound x),r.2.take (V.msgBound x)])
  have hX : common view = x := hc ![x,tape,clipped]
  have hAt : head (common view) = preparationTapeHeader μ :=
    (congrArg head hX).trans (hh lam C)
  let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
  have hv : block view = unary (7^v) := by
    change part 0 (head (common view)) = _
    rw [hAt]
    exact hP 0 ![unary (7^v),unary bits,unary (4^depth),unary (14^depth)]
  have hd : count view = unary (4^depth) := by
    change part 2 (head (common view)) = _
    rw [hAt]
    exact hP 2 ![unary (7^v),unary bits,unary (4^depth),unary (14^depth)]
  have hp : packet view = unary (3*7^v) := by
    rw [show packet view = block view ++ block view ++ block view from rfl,hv]
    simp only [unary,← List.replicate_add]
    congr 1
    omega
  change tup [view,block view,packet view,count view,pair 0 (bank view),pair 1 (bank view),unary (start (common view))] = _
  rw [hv,hp,hd,hb,hX,show pair 0 (tup [perm,tup roster]) = perm from hT 0 ![perm,tup roster],
    show pair 1 (tup [perm,tup roster]) = tup roster from hT 1 ![perm,tup roster]]

/-- The initial byte table uses the first selected zero packet of each original roster job. -/
def TargetInitialFromViewSpec (context f : Str → Str) : Prop :=
  ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str))
    (block depth width start : ℕ) (perm : Str) (roster : List Str),
    let view := V.view (commonInput lam C) tape tr
    context view = tup [view,unary block,unary width,unary (4^depth),perm,tup roster,unary start] →
    (∀ {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
        (L : Fin (ambientWidth C.n (targetTicketBits lam C)) → PreparationLeafPlacement .zero v base ambient sourceRounds plans)
        (keys : List Str) (hLeaf : ∀ i, 0 < (L i).selected.length),
        width = 3*7^v →
        (∀ i, 4^depth ≤ (L i).selected.length) →
        (∀ i (j : Fin (L i).selected.length), mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
          ((L i).copyIndex j).val 0+PreparationTreeKind.zero.resourceRows v ≤ keys.length) →
        (∀ w ∈ keys, w.length ≤ 2) →
        (∀ i, roster[i.val]? = some (distillationKeyRecords ((L i).distillationBank keys))) →
        f view = tup (List.ofFn fun i => targetPreparedPacketRecord (L i) keys depth (hLeaf i) ⟨0,by decide⟩))

/-- Generate the initializer request from the original view and the
same public widths used by the target command stream. -/
theorem targetInitialFromView_polytime {context : Str → Str} (hContext : PolyTimeComputable context) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ TargetInitialFromViewSpec context f := by
  obtain ⟨initial,hInitial,hi⟩ := targetInitialLiveRows_polytime
  obtain ⟨logical,hLogical,hn⟩ := targetLogicalWidth_polytime
  obtain ⟨common,hCommon,hc⟩ := tupField_polytime (0 : Fin 3)
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  let fieldAt (j : Fin 7) := field j ∘ context
  have hAt (j : Fin 7) : PolyTimeComputable (fieldAt j) := (hField j).comp hContext
  let fields := [fieldAt 2,fieldAt 3,fieldAt 5]
  let header (w : Str) := tup (fields.map fun fn => fn w)
  have hHeader : PolyTimeComputable header := by
    apply tuple_polytime fields
    intro fn hf
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals exact hAt _
  refine ⟨fun w => initial (tup [header w,logical (common w)]),
    hInitial.comp (hHeader.tup2 (hLogical.comp hCommon)),?_⟩
  intro V lam C tape tr block depth width start perm roster view hv
  let x := commonInput lam C
  let log := tup (tr.flatMap fun r => [r.1.take (V.msgBound x),r.2.take (V.msgBound x)])
  have hCommon' : common view = x := hc ![x,tape,log]
  let a : Fin 7 → Str := ![view,unary block,unary width,unary (4^depth),perm,tup roster,unary start]
  have hArg (i : Fin 7) : fieldAt i view = a i := (congrArg (field i) hv).trans (hF i a)
  have he : initial (tup [header view,logical (common view)]) =
      initial (tup [tup [unary width,unary (4^depth),tup roster],unary (ambientWidth C.n (targetTicketBits lam C))]) := by
    change initial (tup [tup [fieldAt 2 view,fieldAt 3 view,fieldAt 5 view],logical (common view)]) = _
    rw [hArg,hArg,hArg,hCommon',hn]
    rfl
  intro v base ambient sourceRounds plans L keys hLeaf hw hFit hRows hDigits hRoster
  apply he.trans
  simpa only [hw] using hi lam C L keys roster depth hLeaf hFit hRows hDigits hRoster

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetViewRuntime


set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Turing NativeEvalProgram HonestSourceEval UnaryTupleArithmetic

/-- Assemble the native Section 11 pair from the accepted Section 10
prefix and its actual state callback. The target callbacks use the
original view and retained CCZ state, with no fresh private tape. -/
theorem protocolAppendTargetViewRuntime {prior : ClassicalVerifier} (Pprep : ℕ → TargetCircuit → Prover)
    (hPrefix : prior.IsPPT) (hPrep : IsQPTProver Pprep) {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    {bounds retained replay hadamard ccz terminal output : Str → Str}
    (hBounds : PolyTimeComputable bounds) (hRetained : PolyTimeComputable retained)
    (hReplay : PolyTimeComputable replay) (hHadamard : PolyTimeComputable hadamard)
    (hCCZ : PolyTimeComputable ccz) (hTerminal : PolyTimeComputable terminal) (hOutput : PolyTimeComputable output)
    (hBoundsAt : ∀ lam C, bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hPrefixRounds : ∀ lam C, prior.rounds (commonInput lam C) =
      (Pprep lam C).steps.length+1+protocolThroughCCZRounds lam C) :
    ∃ (V : ClassicalVerifier) (P : ℕ → TargetCircuit → Prover),
      V.IsPPT ∧ IsQPTProver P ∧ V.msgBound = prior.msgBound ∧ V.coinLen = prior.coinLen ∧
      (∀ lam C, let x := commonInput lam C
        V.rounds x = prior.rounds x+(targetReadRounds lam C).length ∧
        (P lam C).steps.length = V.rounds x ∧
        P lam C = appendSharedPipeline M.toTM2ComputableAux (Pprep lam C).appendDisclosure
          (sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
          (protocolThroughTargetRounds lam C)) ∧
      ∀ lam C tape tr,
        let x := commonInput lam C
        let view := V.view x tape tr
        let live := targetVerifierOption (replay (tup [view,retained view]))
        let accepted := (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome
        V.output view = (if accepted then live.bind (fun s => targetVerifierOption (output (tup [view,s]))) else none) ∧
        (tr.length < prior.rounds x → V.next view = prior.next (prior.view x tape tr)) ∧
        ∀ (i : Fin (targetReadRounds lam C).length), prior.rounds x+i.val = tr.length →
          V.next view = if accepted then (live.map fun s =>
            TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[i] (tup [view,s])).getD [] else [] := by
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have h : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact h ▸ StringTransducers.rewriteBits_polytime ..
  let live (w : Str) := targetVerifierOption (replay (tup [w,retained w]))
  have hLive : PolyTimeComputable (fun w => encOpt (live w)) :=
    targetVerifierOption_polytime.comp (hReplay.comp (hIdentity.tup2 hRetained))
  let decoded (view state : Str) := targetVerifierOption (output (tup [view,state]))
  let finish (w : Str) := (live w).bind (decoded w)
  have hFinish : PolyTimeComputable (fun w => encOpt (finish w)) :=
    targetFinishFromView_polytime hLive ⟨_,targetVerifierOption_polytime.comp hOutput,fun _ _ => rfl⟩
  obtain ⟨next,hNext,hN⟩ := targetNextFromView_polytime (start := prior.rounds) hPrefix.2.2.1 hLive hHadamard hCCZ hTerminal
  obtain ⟨V,P,hV,hP,hMsg,hCoin,hRounds,hAt⟩ := protocolAppendTargetRuntimePair Pprep hPrefix hPrep M hBounds
    hBoundsAt hPrefixRounds hNext hFinish
  refine ⟨V,P,hV,hP,hMsg,hCoin,hRounds,?_⟩
  intro lam C tape tr x view active accepted
  obtain ⟨hNextAt,hFinishAt⟩ := hAt x tape tr
  refine ⟨hFinishAt,?_,?_⟩
  · intro hBefore
    rw [hNextAt,if_pos hBefore]
  · intro i hIndex
    have hAfter : prior.rounds x ≤ tr.length := by omega
    have hIndex' : i.val = tr.length-prior.rounds x := by omega
    rw [hNextAt,if_neg (Nat.not_lt_of_ge hAfter),hN V lam C tape tr i hIndex']

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetBoundaryPrograms


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout TrapCode Distillation TriorthogonalCCZ

/-- Connect the native H and terminal Z commands to the same original
front context, compiled instruction slots, and live packet table. -/
theorem targetHZProgramsFromView_polytime {context bounds prepared emitH emitZ : Str → Str}
    (hContext : PolyTimeComputable context) (hBounds : PolyTimeComputable bounds)
    (hPrepared : PolyTimeComputable prepared) (hH : PolyTimeComputable emitH) (hZ : PolyTimeComputable emitZ) :
    ∃ H Z : Str → Str, PolyTimeComputable H ∧ PolyTimeComputable Z ∧
      ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (i : ℕ) (live perm : Str)
        (block width leaves start ambient gates reports : ℕ) (roster : List Str),
        let x := commonInput lam C
        let view := V.view x tape tr
        context view = tup [view,unary block,unary width,unary leaves,perm,tup roster,unary start] →
        bounds x = tup [unary ambient,unary gates,unary reports] →
        let args := tup [unary i,unary 0,tup [view,live]]
        let request := tup [tup [x,unary i],live]
        H args = emitH (tup [unary ambient,unary gates,unary reports,unary width,request,
          prepared (tup [x,unary i,unary width,unary leaves,tup roster])]) ∧
        Z args = emitZ (tup [unary ambient,unary gates,unary reports,unary width,request]) := by
  choose unaryField hUnaryField hU using (fun j : Fin 3 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  let view := pair 0 ∘ unaryField 2
  let live := pair 1 ∘ unaryField 2
  let x := unaryField 0 ∘ view
  have hView : PolyTimeComputable view := (hPair 0).comp (hUnaryField 2)
  have hLive : PolyTimeComputable live := (hPair 1).comp (hUnaryField 2)
  have hX : PolyTimeComputable x := (hUnaryField 0).comp hView
  let ctx (j : Fin 7) := field j ∘ context ∘ view
  have hCtx (j : Fin 7) : PolyTimeComputable (ctx j) := (hField j).comp (hContext.comp hView)
  let size (j : Fin 3) := unaryField j ∘ bounds ∘ x
  have hSize (j : Fin 3) : PolyTimeComputable (size j) := (hUnaryField j).comp (hBounds.comp hX)
  let req (w : Str) := tup [tup [x w,unaryField 0 w],live w]
  have hReq : PolyTimeComputable req := (hX.tup2 (hUnaryField 0)).tup2 hLive
  let res (w : Str) := prepared (tup [x w,unaryField 0 w,ctx 2 w,ctx 3 w,ctx 5 w])
  have hRes : PolyTimeComputable res := by
    apply hPrepared.comp
    apply tuple_polytime [x,unaryField 0,ctx 2,ctx 3,ctx 5]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hX | exact hUnaryField _ | exact hCtx _
  let fs := [size 0,size 1,size 2,ctx 2,req]
  have hFs : ∀ fn ∈ fs, PolyTimeComputable fn := by
    intro fn hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hSize _ | exact hCtx _ | exact hReq
  refine ⟨fun w => emitH (tup ((fs++[res]).map fun fn => fn w)),
    fun w => emitZ (tup (fs.map fun fn => fn w)),hH.comp (tuple_polytime _ ?_),
    hZ.comp (tuple_polytime fs hFs),?_⟩
  · intro fn hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hFs fn hf
    · obtain rfl := List.mem_singleton.mp hf
      exact hRes
  intro V lam C tape tr i l perm block width leaves start ambient gates reports roster common original hc hb w request
  let a : Fin 3 → Str := ![unary i,unary 0,tup [original,l]]
  let log := tup (tr.flatMap fun r => [r.1.take (V.msgBound common),r.2.take (V.msgBound common)])
  have hI : unaryField 0 w = unary i := hU 0 a
  have hArgs : unaryField 2 w = tup [original,l] := hU 2 a
  have hV : view w = original := (congrArg (pair 0) hArgs).trans (hP 0 ![original,l])
  have hL : live w = l := (congrArg (pair 1) hArgs).trans (hP 1 ![original,l])
  have hCommon : x w = common := (congrArg (unaryField 0) hV).trans (hU 0 ![common,tape,log])
  let c : Fin 7 → Str := ![original,unary block,unary width,unary leaves,perm,tup roster,unary start]
  have hPart (j : Fin 7) : ctx j w = c j := by
    change field j (context (view w)) = _
    rw [hV,hc]
    exact hF j c
  let b : Fin 3 → Str := ![unary ambient,unary gates,unary reports]
  have hBound (j : Fin 3) : size j w = b j := by
    change unaryField j (bounds (x w)) = _
    rw [hCommon,hb]
    exact hU j b
  have hReq' : req w = request := by
    change tup [tup [x w,unaryField 0 w],live w] = _
    rw [hCommon,hI,hL]
  have hRes' : res w = prepared (tup [common,unary i,unary width,unary leaves,tup roster]) := by
    change prepared (tup [x w,unaryField 0 w,ctx 2 w,ctx 3 w,ctx 5 w]) = _
    rw [hCommon,hI,hPart,hPart,hPart]
    rfl
  constructor
  · change emitH (tup [size 0 w,size 1 w,size 2 w,ctx 2 w,req w,res w]) = _
    rw [hBound,hBound,hBound,hPart,hReq',hRes']
    rfl
  · change emitZ (tup [size 0 w,size 1 w,size 2 w,ctx 2 w,req w]) = _
    rw [hBound,hBound,hBound,hPart,hReq']
    rfl

/-- Terminal readout uses the actual authenticated live table and the
absolute transcript start from the preparation and CCZ prefix. -/
theorem targetTerminalFromView_polytime {context : Str → Str} (hContext : PolyTimeComputable context) :
    ∃ output : Str → Str, PolyTimeComputable output ∧
    ∀ {v ambient : ℕ} (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (start : ℕ) (π : Equiv.Perm (Positions v))
      (live : List Str) (place : Fin (targetTerminalWires lam C).length → Fin (3*7^v) → Fin ambient)
      (key : Fin (targetTerminalWires lam C).length → Pad (Positions v)) (leaves : ℕ) (roster : List Str)
      (hLive : ∀ i : Fin (targetTerminalWires lam C).length, ((targetTerminalWires lam C)[i]).val < live.length)
      (hRounds : protocolTargetTerminalStart start lam C+(targetTerminalWires lam C).length ≤ tr.length),
      (∀ i : Fin (targetTerminalWires lam C).length,
        live[((targetTerminalWires lam C)[i]).val]'(hLive i) = targetLivePacket (place i) (key i)) →
      let view := V.view (commonInput lam C) tape tr
      let perm := wireList (List.ofFn (flatTrapPermutation π))
      context view = tup [view,unary (7^v),unary (3*7^v),unary leaves,perm,tup roster,unary start] →
      let raw (i : Fin (targetTerminalWires lam C).length) :=
        (tr[protocolTargetTerminalStart start lam C+i.val]'(by have := i.isLt; omega)).2.take (V.msgBound (commonInput lam C))
      let answers := List.ofFn fun i => if 3*7^v ≤ (raw i).length then
        MeasurementBasis.z.decode v π (key i) (nativeRawPacket (reports := 1) (fun j => (raw i).getD j.val false) 0)
      else none
      output (tup [view,tup live]) = encOpt (targetTerminalOutput answers) := by
  obtain ⟨f,hf,h⟩ := targetTerminalTranscriptOutput_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  let part j := field j ∘ context ∘ pair 0
  have hPart (j : Fin 7) : PolyTimeComputable (part j) := (hField j).comp (hContext.comp (hPair 0))
  let fields := [pair 0,part 1,part 4,pair 1,part 6]
  refine ⟨fun w => f (tup (fields.map fun fn => fn w)),hf.comp (tuple_polytime fields ?_),?_⟩
  · intro fn hf'
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hPair _ | exact hPart _
  intro v ambient V lam C tape tr start π live place key leaves roster hLive hRounds hAt view perm hc raw answers
  let w := tup [view,tup live]
  have hView : pair 0 w = view := hP 0 ![view,tup live]
  have hLive' : pair 1 w = tup live := hP 1 ![view,tup live]
  let a : Fin 7 → Str := ![view,unary (7^v),unary (3*7^v),unary leaves,perm,tup roster,unary start]
  have hCtx (j : Fin 7) : part j w = a j := by
    change field j (context (pair 0 w)) = _
    rw [hView,hc]
    exact hF j a
  change f (tup [pair 0 w,part 1 w,part 4 w,pair 1 w,part 6 w]) = _
  rw [hView,hLive',hCtx,hCtx,hCtx]
  exact h V lam C tape tr start π live place key hLive hRounds hAt

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZControlledPostKeys


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection GardenHose

private theorem cvqcPrivate4_targetCCZControlledWorkingCount (g : Fin 3) :
    nativeUseWorkingCount (cczUseControlCut g).succ = nativeUseWorkingCount (cczUseControlCut g).castSucc := by
  fin_cases g <;> rfl

private def cvqcPrivate4_targetCCZControlledOutAddress (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool) (g : Fin 3) :
    Fin 5 ↪ Fin 6 ⊕ TargetCCZAuxPacket :=
  ((finCongr ((cczControlledWrites g).trans (cczUseWriteRoleCount_eq tracks 0 (cczUseControlCut g)).symm)).toEmbedding).trans
      (targetCCZWriteAddress tracks selected (cczUseControlCut g))

private theorem cvqcPrivate4_targetCCZControlledOutAddress_output (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (g : Fin 3) (j : Fin 4) :
    cvqcPrivate4_targetCCZControlledOutAddress tracks selected g j.castSucc =
      .inr (.gadget g ((selected g,false,tracks j),1)) := by
  exact congrArg (Sum.map id TargetCCZAuxPacket.fromUseAddress)
    (cczUseControlledUpdate_output tracks (fun _ => selected) 0 g j)

private def cvqcPrivate4_targetCCZControlledCorrectionPacket (selected : Fin 3 → Bool) (g : Fin 3) : Fin 6 ⊕ TargetCCZAuxPacket :=
  ![.inl 2,.inr (.hadamard 2 1),.inr (.gadget 1 ((selected 1,false,false,0),1))] g

private theorem cvqcPrivate4_targetCCZControlledOutAddress_correction (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (g : Fin 3) :
    cvqcPrivate4_targetCCZControlledOutAddress tracks selected g (Fin.last 4) = cvqcPrivate4_targetCCZControlledCorrectionPacket selected g := by
  have h := congrArg (Sum.map id TargetCCZAuxPacket.fromUseAddress)
    (cczUseControlledUpdate_correction tracks (fun _ => selected) 0 g)
  exact h.trans (by fin_cases g <;> rfl)

private def cvqcPrivate4_targetCCZControlledCorrectionSite (g : Fin 3) : Fin (nativeUseWorkingCount (cczUseControlCut g).castSucc) :=
  ⟨(cczUseCorrectionWire g).val,by fin_cases g <;> decide⟩

private theorem cvqcPrivate4_targetCCZControlledCorrectionPacket_working (selected : Fin 3 → Bool) (g : Fin 3) :
    cvqcPrivate4_targetCCZControlledCorrectionPacket selected g =
      targetCCZLocalBank (useBankWorkingRole selected (cczUseControlCut g).castSucc (cvqcPrivate4_targetCCZControlledCorrectionSite g)) := by
  fin_cases g <;> rfl

/-- The current pads for the four controlled-CNOT output endpoints come
from the original selected member. The fifth row is the existing working
pad on the disjoint packet receiving the next virtual correction. -/
theorem targetCCZControlledWriteKeys_eq {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (s : NativeCCZKeyState v) (g : Fin 3) (selected : Fin 3 → Bool) (decoded : UseDecodedRecord)
    (key : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v)) :
    let stage := cczUseControlCut g
    let original := targetCCZOriginalUsePads tracks selected key
    let pre := nativeUsePreGroupKeys split tracks π decoded (originalNativeUseKeys original) (.controlled g)
    let working := nativeUseBoundaryWorkingKeys split tracks π original decoded stage.castSucc
    let P := targetCCZPlacedUse G fallback split tracks (s.verifierState.member 0 0) stage
    let write := P.writeKeys s ∘ finCongr (cczControlledWrites g)
    (∀ j, (cczUseControlCut j).val ≤ stage.val → s.verifierState.member 0 0 j = selected j) →
    targetCCZNativeWorkingKeys G fallback s selected stage.castSucc = working →
    (∀ p : TargetCCZAuxPacket, stage.val ≤ p.openCut.val → targetCCZBankKey G fallback s (.inr p) = key (.inr p)) →
    (∀ j : Fin 4, write j.castSucc = pre (useControlledEndpoint g j)) ∧
      write 4 = pre (useWire (cczUseCorrectionWire g)) := by
  intro stage original pre working P write hKnown hWorking hFresh
  have hAt (j : Fin 5) : write j = targetCCZBankKey G fallback s (cvqcPrivate4_targetCCZControlledOutAddress tracks selected g j) := by
    unfold write P
    rw [targetCCZPlacedUse_agrees G fallback split tracks _ selected stage hKnown]
    exact targetCCZBankKey_write G fallback split tracks selected stage s (finCongr (cczControlledWrites g) j)
  constructor
  · intro j
    rw [hAt,cvqcPrivate4_targetCCZControlledOutAddress_output]
    have hEq : key (.inr (.gadget g ((selected g,false,tracks j),1))) =
        originalNativeUseKeys original (useControlledEndpoint g j) :=
      (congrFun (targetCCZOriginalUsePads_keys tracks selected key) (useControlledEndpoint g j)).symm
    rw [hFresh (.gadget g ((selected g,false,tracks j),1)) le_rfl,hEq]
    fin_cases g <;> rfl
  · rw [hAt]
    have hr := cvqcPrivate4_targetCCZControlledOutAddress_correction tracks selected g
    change targetCCZBankKey G fallback s (cvqcPrivate4_targetCCZControlledOutAddress tracks selected g (Fin.last 4)) = _
    rw [hr,cvqcPrivate4_targetCCZControlledCorrectionPacket_working]
    change targetCCZNativeWorkingKeys G fallback s selected stage.castSucc (cvqcPrivate4_targetCCZControlledCorrectionSite g) = _
    rw [hWorking]
    fin_cases g <;> rfl

/-- The aligned analytic boundary of a controlled cut absorbs exactly
the four output frames and the designated fifth-row Pauli correction. -/
theorem targetCCZAlignedAfterKeys_controlled {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (decoded : UseDecodedRecord) (g : Fin 3) (p : NativeUseKeys v) :
    let c := useDecodedBit decoded.2.2 g
    let bits := nativeCCZPauliCorrection g c
    let after := useControlledCNOTKeys split tracks π g (![0,0,1] g) (![1,2,2] g) c (decoded.2.1 g) p
    targetCCZAlignedAfterKeys split tracks π decoded (cczUseControlCut g) p =
      usePauliKeys π (cczUseCorrectionWire g) bits.1 bits.2 after := by
  have hGroup : nativeUseLayerGroup (cczUseControlCut g) = .controlled g := by fin_cases g <;> rfl
  unfold targetCCZAlignedAfterKeys
  rw [hGroup]
  fin_cases g <;>
    simp (config := {decide := true}) [nativeUseAfterReportKeys,nativeCCZPauliCorrection,cczUseControlCut,cczUseCorrectionWire]

private theorem cvqcPrivate4_targetCCZControlled_workingAfter (selected : Fin 3 → Bool) (g : Fin 3)
    (r : Fin (nativeUseWorkingCount (cczUseControlCut g).succ)) :
    let s := cczUseControlCut g
    let old := Fin.cast (cvqcPrivate4_targetCCZControlledWorkingCount g) r
    useBankWorkingRole selected s.succ r =
      if r.val = ((![0,0,1] : Fin 3 → Fin 6) g).val then .inr (.inr (.inl (g,((selected g,false,false,0),1))))
      else if r.val = ((![1,2,2] : Fin 3 → Fin 6) g).val then .inr (.inr (.inl (g,((selected g,false,false,1),1))))
      else useBankWorkingRole selected s.castSucc old := by
  fin_cases g <;> fin_cases r <;> rfl

private theorem cvqcPrivate4_targetCCZControlled_workingAway (selected : Fin 3 → Bool) (g : Fin 3)
    (r : Fin (nativeUseWorkingCount (cczUseControlCut g).castSucc)) (e : Distillation.GadgetEndpoint 2) :
    targetCCZLocalBank (useBankWorkingRole selected (cczUseControlCut g).castSucc r) ≠ .inr (.gadget g e) := by
  fin_cases g <;> fin_cases r <;> intro h <;> cases h

/-- Installing the exact five decoded masks on the literal controlled
feedback rows gives the next analytic working-key table on its new
physical packet chart, including the off-operand virtual correction. -/
theorem targetCCZControlledPostWorkingKeys {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (selected : Fin 3 → Bool) (g : Fin 3) (s next : NativeCCZKeyState v) (hLen : s.pads.length = ambient)
    (key : NativeUseKeys v) (decoded : UseDecodedRecord) :
    let stage := cczUseControlCut g
    let P := targetCCZPlacedUse G fallback split tracks selected stage
    let row := finCongr (cczControlledWrites g)
    let c := useDecodedBit decoded.2.2 g
    let labels := decoded.2.1 g
    let layers := splitLayerLabels split labels
    let frame := gadgetOutputFrames cnotFrameUpdate c (layerReports tracks layers.1) (layerReports tracks layers.2)
    let ready := updateOutputKeys tracks π (fun j => key (useControlledEndpoint g j)) frame
    let bits := nativeCCZPauliCorrection g c
    let correction := absorbLogicalFrame π (key (useWire (cczUseCorrectionWire g))) bits.1 bits.2
    let patch (r : Fin (cczUseWriteRoleCount stage)) :=
      if h : (row.symm r).val < 4 then ready ⟨(row.symm r).val,h⟩ else correction
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc), targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r =
      key (useWire (Fin.ofNat 6 r.val))) →
    P.applyPatch s (some patch) = some next →
    ∀ r : Fin (nativeUseWorkingCount stage.succ), targetCCZNativeWorkingKeys G fallback next selected stage.succ r =
      targetCCZAlignedAfterKeys split tracks π decoded stage key (useWire (Fin.ofNat 6 r.val)) := by
  intro stage P row c labels layers frame ready bits correction patch hBefore hStep r
  let A : Fin 6 := ![0,0,1] g
  let B : Fin 6 := ![1,2,2] g
  let D := cczUseCorrectionWire g
  let w := Fin.ofNat 6 r.val
  let post := useControlledCNOTKeys split tracks π g A B c labels key
  have hAt := targetCCZBankKey_applyPatch G fallback split tracks selected stage s next hLen patch hStep
  have hWrite (j : Fin 5) : targetCCZBankKey G fallback next (cvqcPrivate4_targetCCZControlledOutAddress tracks selected g j) = patch (row j) :=
    hAt.1 (row j)
  have hOutput (t : Fin 2) : targetCCZBankKey G fallback next (.inr (.gadget g ((selected g,false,false,t),1))) =
      trackKeys tracks ready false t := by
    let j := tracks.symm (false,t)
    have hj : tracks j = (false,t) := tracks.apply_symm_apply _
    have h := hWrite j.castSucc
    rw [cvqcPrivate4_targetCCZControlledOutAddress_output,hj] at h
    simpa only [patch,Equiv.symm_apply_apply,Fin.val_castSucc,dif_pos j.isLt,Fin.eta,trackKeys,j] using h
  have hFix : targetCCZBankKey G fallback next (cvqcPrivate4_targetCCZControlledCorrectionPacket selected g) = correction := by
    have h := hWrite (Fin.last 4)
    rw [cvqcPrivate4_targetCCZControlledOutAddress_correction] at h
    simpa only [patch,Equiv.symm_apply_apply,Fin.val_last,lt_irrefl,dif_neg,not_false_eq_true] using h
  have hLe : nativeUseWorkingCount stage.succ ≤ 6 := by fin_cases g <;> decide
  have hW : w.val = r.val := Nat.mod_eq_of_lt (r.isLt.trans_le hLe)
  have hDA : useWire A ≠ useWire D := by fin_cases g <;> decide
  have hDB : useWire B ≠ useWire D := by fin_cases g <;> decide
  have hAB : A ≠ B := by fin_cases g <;> decide
  have hPair := useControlledCNOTKeys_live split tracks π g A B hAB c labels key
  let old := Fin.cast (cvqcPrivate4_targetCCZControlledWorkingCount g) r
  let p := targetCCZLocalBank (useBankWorkingRole selected stage.castSucc old)
  have hRole := cvqcPrivate4_targetCCZControlled_workingAfter selected g r
  change targetCCZBankKey G fallback next (targetCCZLocalBank (useBankWorkingRole selected stage.succ r)) =
    targetCCZAlignedAfterKeys split tracks π decoded stage key (useWire w)
  rw [hRole,targetCCZAlignedAfterKeys_controlled]
  change _ = usePauliKeys π D bits.1 bits.2 post (useWire w)
  by_cases ha : r.val = A.val
  · have hw : w = A := Fin.ext (hW.trans ha)
    rw [if_pos ha,hw,usePauliKeys_away π _ _ _ _ _ hDA]
    exact (hOutput 0).trans (congrArg Prod.fst hPair).symm
  by_cases hb : r.val = B.val
  · have hw : w = B := Fin.ext (hW.trans hb)
    rw [if_neg ha,if_pos hb,hw,usePauliKeys_away π _ _ _ _ _ hDB]
    exact (hOutput 1).trans (congrArg Prod.snd hPair).symm
  rw [if_neg ha,if_neg hb]
  have hA : useWire w ≠ useWire A := fun he => ha (hW.symm.trans (congrArg Fin.val (Sum.inl.inj he)))
  have hB : useWire w ≠ useWire B := fun he => hb (hW.symm.trans (congrArg Fin.val (Sum.inl.inj he)))
  have hOff : post (useWire w) = key (useWire w) :=
    useControlledCNOTKeys_away split tracks π g A B c labels key _ hA hB (by intro _ h; cases h)
  by_cases hd : w = D
  · have he : old = cvqcPrivate4_targetCCZControlledCorrectionSite g := Fin.ext (hW.symm.trans (congrArg Fin.val hd))
    change targetCCZBankKey G fallback next p = _
    have hp : p = cvqcPrivate4_targetCCZControlledCorrectionPacket selected g := by
      unfold p
      rw [he]
      exact (cvqcPrivate4_targetCCZControlledCorrectionPacket_working selected g).symm
    rw [hp,hFix,hd,usePauliKeys_at,← hd,hOff,hd]
  · have hD : useWire w ≠ useWire D := fun he => hd (Sum.inl.inj he)
    rw [usePauliKeys_away π _ _ _ _ _ hD,hOff]
    change targetCCZBankKey G fallback next p = _
    have hAway (j : Fin (cczUseWriteRoleCount stage)) :
        (((finCongr (cczUseWriteRoleCount_eq tracks 0 stage).symm).toEmbedding.trans
          (targetCCZWriteAddress tracks selected stage)) j) ≠ p := by
      obtain ⟨j,rfl⟩ := row.surjective j
      change cvqcPrivate4_targetCCZControlledOutAddress tracks selected g j ≠ p
      by_cases hj : j.val < 4
      · let t : Fin 4 := ⟨j.val,hj⟩
        rw [show j = t.castSucc from Fin.ext rfl,cvqcPrivate4_targetCCZControlledOutAddress_output]
        exact (cvqcPrivate4_targetCCZControlled_workingAway selected g old _).symm
      · rw [show j = Fin.last 4 from Fin.ext (by have := j.isLt; change j.val = 4; omega),
          cvqcPrivate4_targetCCZControlledOutAddress_correction,cvqcPrivate4_targetCCZControlledCorrectionPacket_working]
        intro he
        apply hd
        have hq := useBankWorkingRole_injective selected stage.castSucc (targetCCZLocalBank.injective he)
        exact Fin.ext (hW.trans (congrArg Fin.val hq.symm))
    have hKeep := hAt.2 p (fun ⟨j,hj⟩ => hAway j hj)
    exact hKeep.trans (hBefore old)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZHadamardPostKeys


set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection

private theorem cvqcPrivate5_targetCCZHadamard_workingCount (g : Fin 4) :
    nativeUseWorkingCount (cczUseOpenHadamard g).succ = nativeUseWorkingCount (cczUseOpenHadamard g).castSucc := by
  fin_cases g <;> rfl

private theorem cvqcPrivate5_targetCCZHadamard_workingAfter (selected : Fin 3 → Bool) (g : Fin 4)
    (r : Fin (nativeUseWorkingCount (cczUseOpenHadamard g).succ)) :
    let stage := cczUseOpenHadamard g
    let old := Fin.cast (cvqcPrivate5_targetCCZHadamard_workingCount g) r
    useBankWorkingRole selected stage.succ r =
      if r.val = (targetCCZHadamardSite g).val then .inr (.inl (g,1)) else useBankWorkingRole selected stage.castSucc old := by
  fin_cases g <;> fin_cases r <;> rfl

private theorem cvqcPrivate5_targetCCZHadamard_workingAway (selected : Fin 3 → Bool) (g : Fin 4)
    (r : Fin (nativeUseWorkingCount (cczUseOpenHadamard g).castSucc)) :
    targetCCZLocalBank (useBankWorkingRole selected (cczUseOpenHadamard g).castSucc r) ≠ .inr (.hadamard g 1) := by
  fin_cases g <;> fin_cases r <;> intro h <;> cases h

theorem targetCCZHadamardPatchAddress (tracks : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (g : Fin 4) (r : Fin (cczUseWriteRoleCount (cczUseOpenHadamard g))) :
    let stage := cczUseOpenHadamard g
    let address := (finCongr (cczUseWriteRoleCount_eq tracks 0 stage).symm).toEmbedding.trans
      (targetCCZWriteAddress tracks selected stage)
    address r = .inr (.hadamard g 1) := by
  intro stage address
  have he : r.val = 0 := by
    have hn : cczUseWriteRoleCount stage = 1 := by fin_cases g <;> rfl
    exact Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (r.isLt.trans_eq hn))
  change targetCCZWriteAddress tracks selected stage (Fin.cast (cczUseWriteRoleCount_eq tracks 0 stage).symm r) = _
  have hr : Fin.cast (cczUseWriteRoleCount_eq tracks 0 stage).symm r =
      ⟨0,by fin_cases g <;> exact Nat.zero_lt_succ 0⟩ := Fin.ext he
  rw [hr]
  exact targetCCZHadamardWrite_recipient tracks selected g

/-- The literal H feedback changes only the consumed working operand,
whose replacement pad is the original recipient's decoded H frame.
The prepared state includes the physical CNOT prelude when applicable. -/
theorem targetCCZHadamardPostWorkingKeys {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (selected : Fin 3 → Bool) (g : Fin 4) (prepared next : NativeCCZKeyState v) (hLen : prepared.pads.length = ambient)
    (key : NativeUseKeys v) (label : BellLabel) :
    let stage := cczUseOpenHadamard g
    let P := targetCCZPlacedUse G fallback split tracks selected stage
    let out := absorbLogicalFrame π (key (useHadamardEndpoint g)) label.1 label.2
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc), targetCCZNativeWorkingKeys G fallback prepared selected stage.castSucc r =
      key (useWire (Fin.ofNat 6 r.val))) →
    P.applyPatch prepared (some fun _ => out) = some next →
    ∀ r : Fin (nativeUseWorkingCount stage.succ), targetCCZNativeWorkingKeys G fallback next selected stage.succ r =
      useHKeys π (![5,1,1,2] g) g label key (useWire (Fin.ofNat 6 r.val)) := by
  intro stage P out hBefore hStep r
  let address := (finCongr (cczUseWriteRoleCount_eq tracks 0 stage).symm).toEmbedding.trans
    (targetCCZWriteAddress tracks selected stage)
  let a : Fin (cczUseWriteRoleCount stage) := ⟨0,by fin_cases g <;> decide⟩
  have hAt := targetCCZBankKey_applyPatch G fallback split tracks selected stage prepared next hLen (fun _ => out) hStep
  have hRecipient (t : Fin (cczUseWriteRoleCount stage)) : address t = .inr (.hadamard g 1) :=
    targetCCZHadamardPatchAddress tracks selected g t
  have hSite : Fin.ofNat 6 (targetCCZHadamardSite g).val = (![5,1,1,2] : Fin 4 → Fin 6) g := by
    fin_cases g <;> rfl
  unfold targetCCZNativeWorkingKeys
  simp only [Function.comp_apply]
  rw [show useBankWorkingRole selected stage.succ r = _ from cvqcPrivate5_targetCCZHadamard_workingAfter selected g r]
  by_cases h : r.val = (targetCCZHadamardSite g).val
  · rw [if_pos h,show Fin.ofNat 6 r.val = (![5,1,1,2] : Fin 4 → Fin 6) g from
      (congrArg (Fin.ofNat 6) h).trans hSite,useHKeys_live]
    change targetCCZBankKey G fallback next (.inr (.hadamard g 1)) = out
    rw [← hRecipient a]
    exact hAt.1 a
  · rw [if_neg h]
    let old := Fin.cast (cvqcPrivate5_targetCCZHadamard_workingCount g) r
    let p := targetCCZLocalBank (useBankWorkingRole selected stage.castSucc old)
    have hAway : p ∉ Set.range address := by
      rintro ⟨t,he⟩
      exact cvqcPrivate5_targetCCZHadamard_workingAway selected g old (he.symm.trans (hRecipient t))
    have hWord : useWire (Fin.ofNat 6 r.val) ≠ useWire (![5,1,1,2] g) := by
      intro he
      apply h
      have hLe : nativeUseWorkingCount stage.succ ≤ 6 := by fin_cases g <;> decide
      have hLt : r.val < 6 := r.isLt.trans_le hLe
      have hn : (Fin.ofNat 6 r.val).val = r.val := Nat.mod_eq_of_lt hLt
      rw [← hSite] at he
      have hh := congrArg (Fin.val : Fin 6 → ℕ) (Sum.inl.inj he)
      rw [hn] at hh
      exact hh.trans (Nat.mod_eq_of_lt (by fin_cases g <;> decide))
    have hH : useWire (Fin.ofNat 6 r.val) ≠ useHadamardEndpoint g := by intro he; cases he
    rw [useHKeys_away π _ g label key _ hWord hH]
    exact (hAt.2 p hAway).trans (hBefore old)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZPreludeWorking


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection

private theorem cvqcPrivate6_targetCCZPrelude_zero_rows (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (j : Fin 6) :
    targetCCZReadAddress split tracks selected 0 j =
      ![Sum.inl 5,Sum.inr (.hadamard 0 0),Sum.inl 0,Sum.inl 3,Sum.inl 1,Sum.inl 4] j := by
  fin_cases j <;> try rfl
  exact targetCCZHadamardRead_first split tracks selected 0

private theorem cvqcPrivate6_targetCCZWorking_zero_incoming (selected : Fin 3 → Bool) (j : Fin 6) :
    targetCCZLocalBank (useBankWorkingRole selected 0 j) = .inl j := by
  fin_cases j <;> rfl

/-- The opening CNOT prelude leaves the original H recipient's pad intact. -/
theorem targetCCZPrelude_zero_recipient {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (s : NativeCCZKeyState v) (hLen : s.pads.length = ambient) :
    let P := targetCCZPlacedUse G fallback split tracks selected 0
    targetCCZBankKey G fallback (P.applyOpening 0 s) (.inr (.hadamard 0 1)) =
      targetCCZBankKey G fallback s (.inr (.hadamard 0 1)) := by
  intro P
  apply (targetCCZBankKey_prelude G fallback split tracks selected 0 s hLen).2
  rintro ⟨r,hr⟩
  have he := cvqcPrivate6_targetCCZPrelude_zero_rows split tracks selected r
  rw [hr] at he
  fin_cases r <;> cases he

/-- The physical two-CNOT opening prelude gives the original grouped
decoder's key table on all six current working packets. -/
theorem targetCCZWorkingPrelude_zero {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (s : NativeCCZKeyState v) (hLen : s.pads.length = ambient)
    (key : NativeUseKeys v) :
    let P := targetCCZPlacedUse G fallback split tracks selected 0
    (∀ j : Fin 6, targetCCZNativeWorkingKeys G fallback s selected 0 j = key (useWire j)) →
    ∀ j : Fin 6, targetCCZNativeWorkingKeys G fallback (P.applyOpening 0 s) selected 0 j =
      nativeUsePreludeKeys 0 key (useWire j) := by
  intro P hBefore j
  let rows : Fin 6 ↪ Fin 6 ⊕ TargetCCZAuxPacket := targetCCZReadAddress split tracks selected 0
  let k : RegisterKeys v 6 := targetCCZBankKey G fallback s ∘ rows
  let f : RegisterKeys v 6 := runAddressedCnotKeys id (cczUsePreludeKeyWord 0) k
  let next := P.applyOpening 0 s
  have hApplied := targetCCZBankKey_prelude G fallback split tracks selected 0 s hLen
  have hin (i : Fin 6) : targetCCZBankKey G fallback s (.inl i) = key (useWire i) := by
    have h := hBefore i
    change targetCCZBankKey G fallback s (targetCCZLocalBank (useBankWorkingRole selected 0 i)) = _ at h
    rwa [cvqcPrivate6_targetCCZWorking_zero_incoming] at h
  have hslot (r i : Fin 6) (h : rows r = .inl i) : k r = key (useWire i) := by
    change targetCCZBankKey G fallback s (rows r) = _
    rw [h,hin]
  have hPatch (r i : Fin 6) (h : rows r = .inl i) : targetCCZBankKey G fallback next (.inl i) = f r := by
    rw [← h]
    exact hApplied.1 r
  have hOne := (cczUsePrelude_zero_CNOTKeys k).1
  rw [show k 2 = key (useWire 0) from hslot 2 0 rfl,show k 3 = key (useWire 3) from hslot 3 3 rfl] at hOne
  have hTwo := (cczUsePrelude_zero_CNOTKeys k).2
  rw [show k 4 = key (useWire 1) from hslot 4 1 rfl,show k 5 = key (useWire 4) from hslot 5 4 rfl] at hTwo
  have hAway : Sum.inl (2 : Fin 6) ∉ Set.range rows := by
    rintro ⟨r,hr⟩
    have he := cvqcPrivate6_targetCCZPrelude_zero_rows split tracks selected r
    rw [show targetCCZReadAddress split tracks selected 0 r = _ from hr] at he
    fin_cases r <;> cases he
  change targetCCZBankKey G fallback next (targetCCZLocalBank (useBankWorkingRole selected 0 j)) = _
  rw [cvqcPrivate6_targetCCZWorking_zero_incoming]
  let k' := useCNOTKeys 1 4 (by decide) (useCNOTKeys 0 3 (by decide) key)
  change _ = k' (useWire j)
  fin_cases j
  · change targetCCZBankKey G fallback next (.inl 0) = k' (useWire 0)
    rw [hPatch 2 0 rfl]
    unfold k'
    rw [useCNOTKeys_away _ _ _ _ _ (by decide) (by decide),useCNOTKeys_left]
    exact congrArg Prod.fst hOne
  · change targetCCZBankKey G fallback next (.inl 1) = k' (useWire 1)
    rw [hPatch 4 1 rfl]
    unfold k'
    rw [useCNOTKeys_left,
      useCNOTKeys_away _ _ _ _ _ (by decide) (by decide),useCNOTKeys_away _ _ _ _ _ (by decide) (by decide)]
    exact congrArg Prod.fst hTwo
  · change targetCCZBankKey G fallback next (.inl 2) = k' (useWire 2)
    trans key (useWire 2)
    · exact (hApplied.2 _ hAway).trans (hin 2)
    · unfold k'
      rw [useCNOTKeys_away _ _ _ _ _ (by decide) (by decide),useCNOTKeys_away _ _ _ _ _ (by decide) (by decide)]
  · change targetCCZBankKey G fallback next (.inl 3) = k' (useWire 3)
    rw [hPatch 3 3 rfl]
    unfold k'
    rw [useCNOTKeys_away _ _ _ _ _ (by decide) (by decide),useCNOTKeys_right]
    exact congrArg Prod.snd hOne
  · change targetCCZBankKey G fallback next (.inl 4) = k' (useWire 4)
    rw [hPatch 5 4 rfl]
    unfold k'
    rw [useCNOTKeys_right,
      useCNOTKeys_away _ _ _ _ _ (by decide) (by decide),useCNOTKeys_away _ _ _ _ _ (by decide) (by decide)]
    exact congrArg Prod.snd hTwo
  · change targetCCZBankKey G fallback next (.inl 5) = k' (useWire 5)
    rw [hPatch 0 5 rfl]
    unfold k'
    rw [useCNOTKeys_away _ _ _ _ _ (by decide) (by decide),
      useCNOTKeys_away _ _ _ _ _ (by decide) (by decide)]
    exact (cczUsePrelude_zero_measuredKeys k).1.trans (hslot 0 5 rfl)

/-- The third original CNOT uses the first H recipient and working
coordinate two. Its physical store implements the corresponding two-pad
update and retains all other current working keys. -/
theorem targetCCZWorkingPrelude_one {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (s : NativeCCZKeyState v) (hLen : s.pads.length = ambient)
    (key : NativeUseKeys v) :
    let P := targetCCZPlacedUse G fallback split tracks selected 1
    (∀ j : Fin 6, targetCCZNativeWorkingKeys G fallback s selected 1 j = key (useWire j)) →
    ∀ j : Fin 6, targetCCZNativeWorkingKeys G fallback (P.applyOpening 1 s) selected 1 j =
      nativeUsePreludeKeys 1 key (useWire j) := by
  intro P hBefore j
  let rows : Fin 2 ↪ Fin 6 ⊕ TargetCCZAuxPacket := targetCCZReadAddress split tracks selected 1
  let k : RegisterKeys v 2 := targetCCZBankKey G fallback s ∘ rows
  let f : RegisterKeys v 2 := runAddressedCnotKeys id (cczUsePreludeKeyWord 1) k
  let next := P.applyOpening 1 s
  let loc : Fin 6 → Fin 6 ⊕ TargetCCZAuxPacket := targetCCZLocalBank ∘ useBankWorkingRole selected 1
  let a : Fin 2 → Fin 6 := ![5,2]
  have hLoc : Function.Injective loc :=
    targetCCZLocalBank.injective.comp (useBankWorkingRole_injective selected 1)
  have hRows (r : Fin 2) : rows r = loc (a r) := by
    fin_cases r
    · exact targetCCZDirectRead_working split tracks selected 0
    · rfl
  have hApplied := targetCCZBankKey_prelude G fallback split tracks selected 1 s hLen
  have hInput (r : Fin 2) : k r = key (useWire (a r)) := by
    change targetCCZBankKey G fallback s (rows r) = _
    rw [hRows]
    exact hBefore (a r)
  have hPatch (r : Fin 2) : targetCCZBankKey G fallback next (loc (a r)) = f r := by
    rw [← hRows]
    exact hApplied.1 r
  obtain ⟨h0,h1⟩ := cczUsePrelude_one_measuredKey k
  rw [hInput 0,hInput 1] at h0 h1
  change targetCCZBankKey G fallback next (loc j) = useCNOTKeys 5 2 (by decide) key (useWire j)
  by_cases h5 : j = 5
  · subst j
    rw [useCNOTKeys_left]
    exact (hPatch 0).trans h0
  by_cases h2 : j = 2
  · subst j
    rw [useCNOTKeys_right]
    exact (hPatch 1).trans h1
  have hAway : loc j ∉ Set.range rows := by
    rintro ⟨r,hr⟩
    have he : a r = j := hLoc ((hRows r).symm.trans hr)
    fin_cases r
    · exact h5 he.symm
    · exact h2 he.symm
  have he := useCNOTKeys_away 5 2 (by decide) key (useWire j)
    (fun h => h5 (Sum.inl.inj h)) (fun h => h2 (Sum.inl.inj h))
  exact (hApplied.2 _ hAway).trans ((hBefore j).trans he.symm)

/-- A direct check retires the last working packet. Its classical control
write changes neither the pads nor the order on the surviving ports. -/
theorem targetCCZDirectPostWorkingKeys {v base height ambient : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (selected : Fin 3 → Bool) (g : Fin 3) (s : NativeCCZKeyState v) (bits : Str) (key : NativeUseKeys v) :
    let stage : Fin 10 := ![1,5,7] g
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc), targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r =
      key (useWire (Fin.ofNat 6 r.val))) →
    ∀ r : Fin (nativeUseWorkingCount stage.succ),
      targetCCZNativeWorkingKeys G fallback (s.writeControl g.val bits) selected stage.succ r =
        key (useWire (Fin.ofNat 6 r.val)) := by
  intro stage hBefore r
  let old := r.castLE (show nativeUseWorkingCount stage.succ ≤ nativeUseWorkingCount stage.castSucc from by fin_cases g <;> decide)
  have hAddress : useBankWorkingRole selected stage.succ r = useBankWorkingRole selected stage.castSucc old := by
    fin_cases g <;> fin_cases r <;> rfl
  change targetCCZBankKey G fallback s (targetCCZLocalBank (useBankWorkingRole selected stage.succ r)) = _
  rw [hAddress]
  exact hBefore old

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCompiledPadTape


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation TriorthogonalCCZ RealCompilerLayout

private abbrev cvqcPrivate7_TargetWidth (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate7_TargetPadRows (v lam : ℕ) (C : TargetCircuit) := Fin (cvqcPrivate7_TargetWidth lam C) → Report v × Report v

/-- The private reports and member orders that specify one fixed
refinement of the compiled target replay. -/
structure TargetPadRefinement (lam : ℕ) (C : TargetCircuit) where
  hadamard : Fin (compiledTargetWord lam C).length → BellLabel
  ccz : Fin (compiledTargetWord lam C).length → UseDecodedRecord
  order : Fin (compiledTargetWord lam C).length → Fin 3 → Bool

private noncomputable def cvqcPrivate7_targetCompiledGatePadCutAt {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length) :
    (g : RealInstr (cvqcPrivate7_TargetWidth lam C)) → (compiledTargetWord lam C)[i] = g → TargetGatePadCut (cvqcPrivate7_TargetPadRows v lam C)
  | .h wire, _ => targetHadamardPadCut π wire (b.hadamard i)
  | .ccz a d e, hGate =>
    targetCCZCompletePadCut (targetCCZOperandEmbedding lam C i ![a,d,e] hGate) split tracks π (b.order i) (b.ccz i)

/-- Select the pad cut of the actual compiled instruction at this clock.
The CCZ cut includes the whole original prepared input bank. -/
noncomputable def targetCompiledGatePadCut {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : ℕ) : TargetGatePadCut (cvqcPrivate7_TargetPadRows v lam C) :=
  if hi : i < (compiledTargetWord lam C).length then
    cvqcPrivate7_targetCompiledGatePadCutAt π split tracks b ⟨i,hi⟩ (compiledTargetWord lam C)[i] rfl
  else ⟨Unit,Unit,inferInstance,inferInstance,Equiv.refl _⟩

private theorem cvqcPrivate7_targetCompiledGatePadCutAt_get {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length)
    (g : RealInstr (cvqcPrivate7_TargetWidth lam C)) (hGate : (compiledTargetWord lam C)[i] = g) :
    cvqcPrivate7_targetCompiledGatePadCutAt π split tracks b i (compiledTargetWord lam C)[i] rfl =
      cvqcPrivate7_targetCompiledGatePadCutAt π split tracks b i g hGate :=
  let f := cvqcPrivate7_targetCompiledGatePadCutAt π split tracks b i
  Eq.rec (motive := fun g h => f (compiledTargetWord lam C)[i] rfl = f g h) rfl hGate

theorem targetCompiledGatePadCut_hadamard {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length)
    (wire : Fin (cvqcPrivate7_TargetWidth lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire) :
    targetCompiledGatePadCut π split tracks b i.val = targetHadamardPadCut π wire (b.hadamard i) := by
  rw [targetCompiledGatePadCut,dif_pos i.isLt]
  change cvqcPrivate7_targetCompiledGatePadCutAt π split tracks b i (compiledTargetWord lam C)[i] rfl = _
  exact cvqcPrivate7_targetCompiledGatePadCutAt_get π split tracks b i (.h wire) hGate

theorem targetCompiledGatePadCut_ccz {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i : Fin (compiledTargetWord lam C).length)
    (op : Fin 3 → Fin (cvqcPrivate7_TargetWidth lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz (op 0) (op 1) (op 2)) :
    targetCompiledGatePadCut π split tracks b i.val =
      targetCCZCompletePadCut (targetCCZOperandEmbedding lam C i op hGate) split tracks π (b.order i) (b.ccz i) := by
  rw [targetCompiledGatePadCut,dif_pos i.isLt]
  change cvqcPrivate7_targetCompiledGatePadCutAt π split tracks b i (compiledTargetWord lam C)[i] rfl = _
  have hOp : ![op 0,op 1,op 2] = op := by
    funext j
    fin_cases j <;> rfl
  rw [cvqcPrivate7_targetCompiledGatePadCutAt_get π split tracks b i (.ccz (op 0) (op 1) (op 2)) hGate]
  change targetCCZCompletePadCut (targetCCZOperandEmbedding lam C i ![op 0,op 1,op 2] hGate)
    split tracks π (b.order i) (b.ccz i) = _
  congr 1
  exact Function.Embedding.ext_iff.mpr (congrFun hOp)

/-- Reindex the original input pads and fresh pads of the entire compiled
word. The final fields distinguish the actual output masks, compiler work
masks, and every measured or retired packet of the preceding gates. -/
noncomputable def targetCompiledPadTapeEquiv {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) :
    let cut := targetCompiledGatePadCut π split tracks b
    let count := (compiledTargetWord lam C).length
    (cvqcPrivate7_TargetPadRows v lam C × targetFreshPadSuffix cut 0 count) ≃
      ((Fin C.outW.length → Report v × Report v) ×
        (Fin (targetGoodWorkWidth lam C hOut) → Report v × Report v)) × targetSpentPadSuffix cut 0 count :=
  (targetOriginalPadTapeEquiv (targetCompiledGatePadCut π split tracks b) 0
    (compiledTargetWord lam C).length).trans ((targetTerminalPadSplit v lam C hOut).prodCongr (Equiv.refl _))

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetReplayFromView


set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1850000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout

/-- The logical replay completes an instruction only after all of its
native reads. All terminal commands see the same final live table. -/
def targetCompletedLogicalGates (lam : ℕ) (C : TargetCircuit) (relative : ℕ) : ℕ :=
  match (targetReadRounds lam C)[relative]? with
  | some (.hadamard i) | some (.ccz i _) => i
  | _ => (compiledTargetWord lam C).length

theorem targetCompletedLogicalGates_le (lam : ℕ) (C : TargetCircuit) (relative : ℕ) :
    targetCompletedLogicalGates lam C relative ≤ (compiledTargetWord lam C).length := by
  unfold targetCompletedLogicalGates
  cases h : (targetReadRounds lam C)[relative]? with
  | none => exact le_rfl
  | some t =>
    have ht : t ∈ targetReadRounds lam C := List.mem_of_getElem? h
    have hGate := targetReadRounds_gateIndex_lt lam C t ht
    cases t with
    | hadamard i => exact hGate.le
    | ccz i j => exact hGate.le
    | terminalZ j => exact le_rfl

private theorem cvqcPrivate8_constantWord_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact he ▸ StringTransducers.rewriteBits_polytime ..

/-- Recover the exact completed logical gate count from the same
chronological target descriptor used by public command dispatch. -/
theorem targetCompletedLogicalGates_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C rel, f (tup [commonInput lam C,unary rel]) = unary (targetCompletedLogicalGates lam C rel) := by
  obtain ⟨round,hRound,hr⟩ := targetReadRoundAt_polytime
  obtain ⟨count,hCount,hc⟩ := targetReadRoundCount_polytime
  obtain ⟨compile,hCompile,hw⟩ := compiledTargetWord_polytime
  obtain ⟨tags,hTags,ht⟩ := PhysicalEmitter.gateTags_polytime
  obtain ⟨under,hUnder,hu⟩ := ifLt (argument (0 : Fin 2)) (argument 1) (constant 1) (constant 0)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose code hCode hG using (fun j : Fin 3 => tupField_polytime j)
  let total (w : Str) := unary (tags (compile (pair 0 w))).length
  have hTotal : PolyTimeComputable total := unaryLength_polytime.comp (hTags.comp (hCompile.comp (hPair 0)))
  let outerIndex (w : Str) := under (tup [pair 1 w,count (pair 0 w)])
  have hOuterIndex : PolyTimeComputable outerIndex := hUnder.comp ((hPair 1).tup2 (hCount.comp (hPair 0)))
  obtain ⟨beforeZ,hBeforeZ,hbz⟩ := ifLt (argument (0 : Fin 1)) (constant 2) (constant 1) (constant 0)
  let nonterminal := beforeZ ∘ selfDelim ∘ code 0 ∘ round
  have hNonterminal : PolyTimeComputable nonterminal := hBeforeZ.comp
    (StringTransducers.selfDelim_polytime.comp ((hCode 0).comp hRound))
  let ordinal := code 1 ∘ round
  have hOrdinal : PolyTimeComputable ordinal := (hCode 1).comp hRound
  let relative (w : Str) := lookup (tup [nonterminal w,tup [total w,ordinal w]])
  have hRelative : PolyTimeComputable relative := hLookup.comp (hNonterminal.tup2 (hTotal.tup2 hOrdinal))
  refine ⟨fun w => lookup (tup [outerIndex w,tup [total w,relative w]]),
    hLookup.comp (hOuterIndex.tup2 (hTotal.tup2 hRelative)),?_⟩
  intro lam C rel
  let x := commonInput lam C
  let w := tup [x,unary rel]
  let rounds := targetReadRounds lam C
  let n := (compiledTargetWord lam C).length
  have hX : pair 0 w = x := hP 0 ![x,unary rel]
  have hR : pair 1 w = unary rel := hP 1 ![x,unary rel]
  have hTotal' : total w = unary n := by
    change unary (tags (compile (pair 0 w))).length = _
    rw [hX,show compile x = PhysicalEmitter.encodeWord (compiledTargetWord lam C) from hw lam C,ht,List.length_map]
  have hIndex : outerIndex w = unary (if rel < rounds.length then 1 else 0) := by
    change under (tup [pair 1 w,count (pair 0 w)]) = _
    rw [hX,hR,show count x = unary rounds.length from hc lam C]
    exact hu ![rel,rounds.length]
  change lookup (tup [outerIndex w,tup [total w,relative w]]) = _
  rw [hIndex,hTotal']
  by_cases h : rel < rounds.length
  · rw [if_pos h,hl _ 1 (by simp)]
    have hSelected : round w = rounds[rel].code := hr lam C ⟨rel,h⟩
    have hOne (tag num stage : ℕ) (hEq : round w = tup [unary tag,unary num,unary stage]) :
        relative w = if tag < 2 then unary num else unary n := by
      have hn : nonterminal w = unary (if tag < 2 then 1 else 0) := by
        change beforeZ (selfDelim (code 0 (round w))) = _
        rw [hEq,show code 0 (tup [unary tag,unary num,unary stage]) = unary tag from hG 0 ![unary tag,unary num,unary stage]]
        by_cases hp : tag < 2 <;> simpa [UnaryTupleArithmetic.input,tup,hp] using hbz ![tag]
      have ho : ordinal w = unary num := (congrArg (code 1) hEq).trans (hG 1 ![unary tag,unary num,unary stage])
      change lookup (tup [nonterminal w,tup [total w,ordinal w]]) = _
      rw [hn,hTotal',ho]
      by_cases hp : tag < 2
      · rw [if_pos hp,if_pos hp,hl _ 1 (by simp)]
        rfl
      · rw [if_neg hp,if_neg hp,hl _ 0 (by simp)]
        rfl
    unfold targetCompletedLogicalGates
    change relative w = unary (match rounds[rel]? with
      | some (.hadamard i) | some (.ccz i _) => i
      | _ => n)
    rw [List.getElem?_eq_getElem h]
    cases hRoundAt : rounds[rel] with
    | hadamard i =>
      rw [hRoundAt] at hSelected
      exact hOne 0 i 0 hSelected
    | ccz i s =>
      rw [hRoundAt] at hSelected
      exact hOne 1 i s.val hSelected
    | terminalZ i =>
      rw [hRoundAt] at hSelected
      exact hOne 2 i 0 hSelected
  · rw [if_neg h,hl _ 0 (by simp)]
    unfold targetCompletedLogicalGates
    change unary n = unary (match rounds[rel]? with
      | some (.hadamard i) | some (.ccz i _) => i
      | _ => n)
    rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]

/-- Replay complete logical gate feedback directly from the original
view and its actual accepted-prefix clock. Callbacks see the same
provided replay context, with the literal gate index recorded. -/
theorem targetLiveReplayFromView_polytime {start capacity : Str → ℕ} {initial context : Str → Str}
    (hStart : PolyTimeComputable (fun x => unary (start x))) (hCapacity : PolyTimeComputable (fun w => unary (capacity w)))
    (hInitial : PolyTimeComputable initial) (hContext : PolyTimeComputable context)
    {advance : Bool → Str → Str → Option Str}
    (hStep : ∀ tag : Bool, ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ payload state, f (tup [payload,state]) = encOpt (advance tag payload state)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)),
        let x := commonInput lam C
        let view := V.view x tape tr
        let completed := targetCompletedLogicalGates lam C (tr.length-start x)
        let instructions := targetLiveCompiledInstructions lam C completed (context view)
        (∀ pre : List (Bool × Str), pre <+: instructions →
          (encOpt (pre.foldl (targetLiveAdvance advance) (some (initial view)))).length ≤ capacity view) →
        f view = encOpt (instructions.foldl (targetLiveAdvance advance) (some (initial view))) := by
  obtain ⟨complete,hComplete,hc⟩ := targetCompletedLogicalGates_polytime
  obtain ⟨replay,hReplay,hr⟩ := targetLiveReplayFromCompiled_polytime hStep
  obtain ⟨rawCount,hRawCount,hl⟩ := verifierTranscriptLength_polytime
  obtain ⟨subtract,hSubtract,hs⟩ := sub (argument (0 : Fin 2)) (argument 1)
  obtain ⟨common,hCommon,hCommonAt⟩ := tupField_polytime (0 : Fin 3)
  let rel (w : Str) := subtract (tup [rawCount w,unary (start (common w))])
  have hRel : PolyTimeComputable rel := hSubtract.comp (hRawCount.tup2 (hStart.comp hCommon))
  let done (w : Str) := complete (tup [common w,rel w])
  have hDone : PolyTimeComputable done := hComplete.comp (hCommon.tup2 hRel)
  let fields := [common,done,(fun w => unary (capacity w)),initial,context]
  refine ⟨fun w => replay (tup (fields.map fun f => f w)),hReplay.comp (tuple_polytime fields ?_),?_⟩
  · intro f hf
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hCommon
    · exact hDone
    · exact hCapacity
    · exact hInitial
    · exact hContext
  intro V lam C tape tr x view completed instructions hCap
  let clipped := tup (tr.flatMap fun r => [r.1.take (V.msgBound x),r.2.take (V.msgBound x)])
  have hX : common view = x := hCommonAt ![x,tape,clipped]
  have hRel' : rel view = unary (tr.length-start x) := by
    change subtract (tup [rawCount view,unary (start (common view))]) = _
    rw [hX,show rawCount view = unary tr.length from hl V x tape tr]
    exact hs ![tr.length,start x]
  have hDone' : done view = unary completed := by
    change complete (tup [common view,rel view]) = _
    rw [hX,hRel']
    exact hc lam C _
  change replay (tup [common view,done view,unary (capacity view),initial view,context view]) = _
  rw [hX,hDone']
  exact hr lam C completed (capacity view) (initial view) (context view)
    (targetCompletedLogicalGates_le lam C (tr.length-start x)) hCap

/-- Every logical instruction counted as complete has finished all of
its original native reads by the given relative transcript position. -/
theorem targetCompletedLogicalGates_window (lam : ℕ) (C : TargetCircuit) (relative : ℕ) :
    targetReadGateStart lam C (targetCompletedLogicalGates lam C relative) ≤ relative := by
  by_cases h : relative < (targetReadRounds lam C).length
  · let r : Fin (targetReadRounds lam C).length := ⟨relative,h⟩
    obtain ⟨i,q,hGate,hr,hDesc⟩ | ⟨i,a,b,c,s,hGate,hr,hDesc⟩ | ⟨out,hr,hDesc⟩ :=
      targetReadRound_cases_at lam C r
    · unfold targetCompletedLogicalGates
      rw [List.getElem?_eq_getElem h,show (targetReadRounds lam C)[relative] = .hadamard i.val from hDesc]
      exact hr.ge
    · unfold targetCompletedLogicalGates
      rw [List.getElem?_eq_getElem h,show (targetReadRounds lam C)[relative] = .ccz i.val s from hDesc]
      exact (Nat.le_add_right ..).trans hr.ge
    · unfold targetCompletedLogicalGates
      rw [List.getElem?_eq_getElem h,show (targetReadRounds lam C)[relative] = .terminalZ out.val from hDesc]
      exact (Nat.le_add_right ..).trans hr.ge
  · unfold targetCompletedLogicalGates
    rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    change targetReadGateStart lam C (compiledTargetWord lam C).length ≤ relative
    have hLength := targetReadRounds_length_eq lam C
    omega

theorem targetCompletedLogicalGates_after (lam : ℕ) (C : TargetCircuit) (relative : ℕ)
    (h : (targetReadRounds lam C).length ≤ relative) :
    targetCompletedLogicalGates lam C relative = (compiledTargetWord lam C).length := by
  unfold targetCompletedLogicalGates
  rw [List.getElem?_eq_none h]

theorem targetReadWindow_complete (lam : ℕ) (C : TargetCircuit) (relative : ℕ)
    (i : Fin (compiledTargetWord lam C).length) (h : i.val < targetCompletedLogicalGates lam C relative) :
    targetReadGateStart lam C i.val+
      (TargetReadRound.gateRounds (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) i.val).length ≤ relative := by
  rw [← targetReadGateStart_succ lam C i]
  exact (targetReadGateStart_mono lam C h).trans (targetCompletedLogicalGates_window lam C relative)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetBoundaryCertification


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout TrapCode Distillation
open NativeProgramEncoding

/-- The actual view callback emits the physical Bell read on the
current data packet and the first endpoint of the original H job. -/
def TargetHadamardSendSpec (context bounds send : Str → Str) : Prop :=
  ∀ {v base ambient sourceRounds : ℕ} {plans : List MBQCCopyPlan}
    (V : ClassicalVerifier) lam C tape (tr : List (Str × Str))
    (i : Fin (compiledTargetWord lam C).length) (q : Fin (ambientWidth C.n (targetTicketBits lam C)))
    (place : Fin 2 × Fin (3*7^v) ↪ Fin ambient) (dataKey : Pad (Positions v))
    (L : PreparationLeafPlacement .hadamard v base ambient sourceRounds plans)
    (keys roster live : List Str) (height start gates reports : ℕ) (perm : Str)
    (hLeaf : 0 < L.selected.length) (hLive : q.val < live.length),
    (compiledTargetWord lam C)[i] = .h q →
    live[q.val] = targetLivePacket (fun j => place (0,j)) dataKey →
    (∀ j, preparationLeafPacket L ⟨0,hLeaf⟩ ⟨0,by decide⟩ j = place (1,j)) →
    4^height ≤ L.selected.length →
    (∀ j : Fin L.selected.length, mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 sourceRounds plans)
      (L.copyIndex j).val 0+PreparationTreeKind.hadamard.resourceRows v ≤ keys.length) →
    (∀ w ∈ keys, w.length ≤ 2) →
    roster[targetInstructionRosterBase lam C i.val]? = some (distillationKeyRecords (L.distillationBank keys)) →
    2*(3*7^v) ≤ gates → 2*(3*7^v) ≤ reports →
    let x := commonInput lam C
    let view := V.view x tape tr
    context view = tup [view,unary (7^v),unary (3*7^v),unary (4^height),perm,tup roster,unary start] →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    send (TargetReadRound.callbackInput (.hadamard i.val) (tup [view,tup live])) =
      evalProgram ambient gates reports (nativeBellReadEval (pairs := 1) place) le_rfl

/-- The terminal callback reads just the live packet of the designated
output wire, in the original output sequence. -/
def TargetTerminalSendSpec (context bounds send : Str → Str) : Prop :=
  ∀ {v ambient : ℕ} (V : ClassicalVerifier) lam C tape (tr : List (Str × Str))
    (i : Fin (targetTerminalWires lam C).length) (place : Fin 1 × Fin (3*7^v) ↪ Fin ambient)
    (key : Pad (Positions v)) (live roster : List Str) (height start gates reports : ℕ) (perm : Str)
    (hLive : ((targetTerminalWires lam C)[i]).val < live.length),
    live[((targetTerminalWires lam C)[i]).val] = targetLivePacket (fun j => place (0,j)) key →
    3*7^v ≤ reports →
    let x := commonInput lam C
    let view := V.view x tape tr
    context view = tup [view,unary (7^v),unary (3*7^v),unary (4^height),perm,tup roster,unary start] →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    send (TargetReadRound.callbackInput (.terminalZ i.val) (tup [view,tup live])) =
      evalProgram ambient gates reports (nativePacketReadEval .z place) le_rfl

/-- Bind both uniform view callbacks to their original native quantum
commands whenever the accepted live geometry supplies the typed rows. -/
theorem targetBoundaryPrograms_polytime {context bounds : Str → Str}
    (hContext : PolyTimeComputable context) (hBounds : PolyTimeComputable bounds) :
    ∃ hadamard terminal : Str → Str,
      PolyTimeComputable hadamard ∧ PolyTimeComputable terminal ∧
      TargetHadamardSendSpec context bounds hadamard ∧ TargetTerminalSendSpec context bounds terminal := by
  obtain ⟨prepare,hPrepare,hPrep⟩ := targetHadamardPreparedPackets_polytime
  obtain ⟨directH,hDirectH,hH⟩ := targetHadamardLiveCommand_polytime
  obtain ⟨directZ,hDirectZ,hZ⟩ := targetTerminalLiveCommand_polytime
  obtain ⟨emitH,emitZ,hEmitH,hEmitZ,hAt⟩ := targetHZProgramsFromView_polytime hContext hBounds hPrepare hDirectH hDirectZ
  refine ⟨emitH,emitZ,hEmitH,hEmitZ,?_,?_⟩
  · intro v base ambient sourceRounds plans V lam C tape tr i q place dataKey L keys roster live height start gates reports perm hLeaf hLive
      hInstr hData hResource hFit hWidths hDigits hRoster hGates hReports x view hCtx hBounds
    have hModel := (hAt V lam C tape tr i.val (tup live) perm (7^v) (3*7^v) (4^height) start ambient gates reports roster hCtx hBounds).1
    let firstKey := distillationReplayPacketKey (PreparationTreeKind.hadamard.distillationOrientation v)
      (L.distillationBank keys) 0 height ⟨0,by decide⟩
    let second := targetPreparedPacketRecord L keys height hLeaf ⟨1,by decide⟩
    have hPrepared : prepare (tup [x,unary i.val,unary (3*7^v),unary (4^height),tup roster]) =
        tup [targetLivePacket (fun j => place (1,j)) firstKey,second] := by
      rw [hPrep lam C i q L keys roster height hLeaf hInstr hFit hWidths hDigits hRoster]
      have hFirst : targetPreparedPacketRecord L keys height hLeaf ⟨0,by decide⟩ =
          targetLivePacket (fun j => place (1,j)) firstKey := by
        unfold targetPreparedPacketRecord targetLivePacket
        have hAt : (⇑(preparationLeafPacket L ⟨0,hLeaf⟩ ⟨0,by decide⟩)) = fun j => place (1,j) :=
          funext hResource
        rw [hAt]
      change tup [targetPreparedPacketRecord L keys height hLeaf ⟨0,by decide⟩,second] = _
      rw [hFirst]
    change emitH (tup [unary i.val,unary 0,tup [view,tup live]]) = _
    rw [hModel,hPrepared]
    exact hH lam C i q place dataKey firstKey second gates reports live hLive hInstr hData hGates hReports
  · intro v ambient V lam C tape tr i place key live roster height start gates reports perm hLive hRow hFit x view hCtx hBounds
    have hModel := (hAt V lam C tape tr i.val (tup live) perm (7^v) (3*7^v) (4^height) start ambient gates reports roster hCtx hBounds).2
    change emitZ (tup [unary i.val,unary 0,tup [view,tup live]]) = _
    rw [hModel]
    exact hZ lam C i place key gates reports live hLive hRow hFit

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestControlledStep


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9800

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection GardenHose

/-- An accepted controlled raw group installs the analytic next working
keys on the actual target packets with the earlier private control and
its corresponding masked resource choice. -/
theorem targetCCZControlledStep_alignedGroup {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (selected : Fin 3 → Bool) (source : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v))
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (g : Fin 3) (s : NativeCCZKeyState v) (hSize : s.pads.length = ambient) :
    let stage := cczUseControlCut g
    let original := targetCCZOriginalUsePads tracks selected source
    let key := originalNativeUseKeys original
    let aux := originalNativeUseAux original
    let reply := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    let boundary := targetCCZAlignedBoundaryKeys split tracks π decoded key
    (∀ j, (cczUseControlCut j).val ≤ stage.val → s.verifierState.member 0 0 j = selected j) →
    s.verifierState.privateControl 0 0 g = useDecodedBit decoded.2.2 g →
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc), targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r =
      boundary stage.castSucc (useWire (Fin.ofNat 6 r.val))) →
    (∀ p : TargetCCZAuxPacket, stage.val ≤ p.openCut.val → targetCCZBankKey G fallback s (.inr p) = source (.inr p)) →
    (NativeUseGroup.controlled g).verifierAccepts v π (useBankRawRecord raw) decoded
      (nativeUseGroupMeasuredPads split tracks π decoded key aux (.controlled g)) →
    ∃ next, targetCCZNativeAdvance G fallback split tracks π order stage.val reply s = some next ∧
      ∀ r : Fin (nativeUseWorkingCount stage.succ), targetCCZNativeWorkingKeys G fallback next selected stage.succ r =
        boundary stage.succ (useWire (Fin.ofNat 6 r.val)) := by
  intro stage original key aux reply boundary hKnown hDecoded hBefore hFresh hStrict
  let P := targetCCZPlacedUse G fallback split tracks selected stage
  let row := finCongr (cczControlledWrites g)
  let read : RegisterKeys v 16 := P.readKeys s ∘ finCongr (cczControlledReads g)
  let write : RegisterKeys v 5 := P.writeKeys s ∘ row
  let c := useDecodedBit decoded.2.2 g
  let labels := decoded.2.1 g
  let layers := splitLayerLabels split labels
  let frame := gadgetOutputFrames cnotFrameUpdate c (layerReports tracks layers.1) (layerReports tracks layers.2)
  let pre := nativeUsePreGroupKeys split tracks π decoded key (.controlled g)
  have hPre : boundary stage.castSucc = pre := by fin_cases g <;> rfl
  have hPrep : nativeUsePreludeKeys stage (boundary stage.castSucc) = pre := by fin_cases g <;> rfl
  have hWorking : targetCCZNativeWorkingKeys G fallback s selected stage.castSucc =
      nativeUseBoundaryWorkingKeys split tracks π original decoded stage.castSucc := by
    funext r
    refine (hBefore r).trans ?_
    fin_cases g <;> rfl
  have hP := targetCCZPlacedUse_agrees G fallback split tracks _ selected stage hKnown
  have hMeasured := targetCCZControlledReadKeys_eq G fallback split tracks π s g selected decoded source hKnown hWorking hFresh
  rw [hP] at hMeasured
  have hWritten := targetCCZControlledWriteKeys_eq G fallback split tracks π s g selected decoded source hKnown hWorking hFresh
  rw [hP] at hWritten
  have hOutput (j : Fin 4) : write j.castSucc = pre (useControlledEndpoint g j) := hWritten.1 j
  have hCorrection : write 4 = pre (useWire (cczUseCorrectionWire g)) := hWritten.2
  have hLabels : decodeBellPairs v 8 π (fun j => read (bellReadAddressPair j 0)) (fun j => read (bellReadAddressPair j 1))
      ((useBankRawRecord raw).2.1 g) = some labels := by
    exact (congrArg (fun p : (Fin 8 → Pad (Positions v)) × (Fin 8 → Pad (Positions v)) =>
      decodeBellPairs v 8 π p.1 p.2 ((useBankRawRecord raw).2.1 g)) hMeasured).trans hStrict
  let ready := updateOutputKeys tracks π (fun j => pre (useControlledEndpoint g j)) frame
  let bits := nativeCCZPauliCorrection g c
  let correction := absorbLogicalFrame π (pre (useWire (cczUseCorrectionWire g))) bits.1 bits.2
  let patch (r : Fin (cczUseWriteRoleCount stage)) :=
    if h : (row.symm r).val < 4 then ready ⟨(row.symm r).val,h⟩ else correction
  let next := s.writePads (packetKeyAddress P.write (by positivity)) patch
  have hPatch : P.applyPatch s (some patch) = some next := rfl
  refine ⟨next,?_,?_⟩
  · have hRun := targetCCZNativeAdvance_controlled_padded G fallback split tracks π order s raw hCount g
    dsimp only at hRun
    rw [hP] at hRun
    change targetCCZNativeAdvance G fallback split tracks π order stage.val reply s =
      P.applyPatch s ((decodeBellPairs v 8 π (fun j => read (bellReadAddressPair j 0))
        (fun j => read (bellReadAddressPair j 1)) ((useBankRawRecord raw).2.1 g)).map fun z =>
          let i := layerReports tracks (splitLayerLabels split z).1
          let o := layerReports tracks (splitLayerLabels split z).2
          let output := updateOutputKeys tracks π (fun j : Fin 4 => write j.castSucc)
            (gadgetOutputFrames cnotFrameUpdate (s.verifierState.privateControl 0 0 g) i o)
          let corr := nativeCCZPauliCorrection g (s.verifierState.privateControl 0 0 g)
          fun r => if h : (row.symm r).val < 4 then output ⟨(row.symm r).val,h⟩
            else absorbLogicalFrame π (write 4) corr.1 corr.2) at hRun
    rw [hLabels,hDecoded,funext hOutput,hCorrection] at hRun
    exact hRun.trans hPatch
  · intro r
    have hReady (r : Fin (nativeUseWorkingCount stage.castSucc)) :
        targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r = pre (useWire (Fin.ofNat 6 r.val)) :=
      (hBefore r).trans (congrFun hPre _)
    have hResult := targetCCZControlledPostWorkingKeys G fallback split tracks π selected g s next hSize pre decoded hReady hPatch r
    have hAligned := targetCCZAlignedBoundaryKeys_succ split tracks π decoded key stage
    change _ = targetCCZAlignedBoundaryKeys split tracks π decoded key stage.succ _
    rw [hAligned]
    exact hResult.trans (congrFun (congrArg (targetCCZAlignedAfterKeys split tracks π decoded stage) hPrep.symm) _)

/-- Specialize the strict local transition to a completely decoded original record. -/
theorem targetCCZControlledStep_aligned {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (selected : Fin 3 → Bool) (source : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v))
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (g : Fin 3) (s : NativeCCZKeyState v) (hSize : s.pads.length = ambient) :
    let stage := cczUseControlCut g
    let original := targetCCZOriginalUsePads tracks selected source
    let key := originalNativeUseKeys original
    let aux := originalNativeUseAux original
    let reply := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    let boundary := targetCCZAlignedBoundaryKeys split tracks π decoded key
    (∀ j, (cczUseControlCut j).val ≤ stage.val → s.verifierState.member 0 0 j = selected j) →
    s.verifierState.privateControl 0 0 g = useDecodedBit decoded.2.2 g →
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc), targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r =
      boundary stage.castSucc (useWire (Fin.ofNat 6 r.val))) →
    (∀ p : TargetCCZAuxPacket, stage.val ≤ p.openCut.val → targetCCZBankKey G fallback s (.inr p) = source (.inr p)) →
    decodeNativeUse split tracks π aux key (useBankRawRecord raw) = some decoded →
    ∃ next, targetCCZNativeAdvance G fallback split tracks π order stage.val reply s = some next ∧
      ∀ r : Fin (nativeUseWorkingCount stage.succ), targetCCZNativeWorkingKeys G fallback next selected stage.succ r =
        boundary stage.succ (useWire (Fin.ofNat 6 r.val)) := by
  intro stage original key aux reply boundary hKnown hDecoded hBefore hFresh hDecode
  exact targetCCZControlledStep_alignedGroup G fallback split tracks π order selected source raw decoded hCount g s hSize
    hKnown hDecoded hBefore hFresh ((decodeNativeUse_eq_some_iff_groups split tracks π aux key (useBankRawRecord raw) decoded).mp hDecode (.controlled g))

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestDirectStep


set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 9800

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection

/-- A grouped direct read accepted by the ideal strict decoder is accepted
by the original target callback, which stores precisely its control bits
and carries the expected keys on the shortened working chart. -/
theorem targetCCZDirectStep_alignedGroup {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (selected : Fin 3 → Bool) (source : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v))
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (g : Fin 3) (s : NativeCCZKeyState v) (hSize : s.pads.length = ambient) (hControls : 3 ≤ s.controls.length) :
    let stage : Fin 10 := ![1,5,7] g
    let original := targetCCZOriginalUsePads tracks selected source
    let key := originalNativeUseKeys original
    let aux := originalNativeUseAux original
    let reply := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    let boundary := targetCCZAlignedBoundaryKeys split tracks π decoded key
    let c := useDecodedBit decoded.2.2 g
    (∀ j, (cczUseControlCut j).val ≤ stage.val → s.verifierState.member 0 0 j = selected j) →
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc), targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r =
      boundary stage.castSucc (useWire (Fin.ofNat 6 r.val))) →
    (NativeUseGroup.direct g).verifierAccepts v π (useBankRawRecord raw) decoded
      (nativeUseGroupMeasuredPads split tracks π decoded key aux (.direct g)) →
    ∃ next, targetCCZNativeAdvance G fallback split tracks π order stage.val reply s = some next ∧
      next.controls[g.val]? = some [c,xor c (order g)] ∧
      ∀ r : Fin (nativeUseWorkingCount stage.succ), targetCCZNativeWorkingKeys G fallback next selected stage.succ r =
        boundary stage.succ (useWire (Fin.ofNat 6 r.val)) := by
  intro stage original key aux reply boundary c hKnown hBefore hCheck
  let P := targetCCZPlacedUse G fallback split tracks selected stage
  let prepared := if g = 0 then P.applyOpening stage s else s
  let a : Fin (cczUseReadRoleCount stage) := ⟨0,cczDirectReads g⟩
  let basis : MeasurementBasis := if g = 0 then .x else .z
  let pre := nativeUsePreludeKeys stage (boundary stage.castSucc)
  have hP := targetCCZPlacedUse_agrees G fallback split tracks _ selected stage hKnown
  have hMeasured := targetCCZDirectReadKeys_eq G fallback split tracks π s hSize g selected decoded source hKnown hBefore
  rw [hP] at hMeasured
  have hStrict : basis.decode v π
      (nativeUseGroupMeasuredPads split tracks π decoded key aux (.direct g)) ((useBankRawRecord raw).2.2 g) = some c :=
    hCheck
  have hLabel : basis.decode v π (P.readKeys prepared a) ((useBankRawRecord raw).2.2 g) = some c := by
    rw [show P.readKeys prepared a = _ from hMeasured]
    exact hStrict
  have hPre (r : Fin (nativeUseWorkingCount stage.castSucc)) :
      targetCCZNativeWorkingKeys G fallback prepared selected stage.castSucc r =
        pre (useWire (Fin.ofNat 6 r.val)) := by
    by_cases hg : g = 0
    · subst g
      have hk (j : Fin 6) : targetCCZNativeWorkingKeys G fallback s selected 1 j = boundary stage.castSucc (useWire j) := by
        have h := hBefore j
        have he : Fin.ofNat 6 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
        rwa [he] at h
      have h := targetCCZWorkingPrelude_one G fallback split tracks selected s hSize (boundary stage.castSucc) hk r
      have he : Fin.ofNat 6 r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
      rw [he]
      exact h
    · have hs : stage ≠ 0 ∧ stage ≠ 1 := by
        fin_cases g <;> first | exact (hg rfl).elim | decide
      simpa only [prepared,pre,nativeUsePreludeKeys,hg,hs.1,hs.2,if_false] using hBefore r
  let next := prepared.writeControl g.val [c,xor c (order g)]
  refine ⟨next,?_,?_,?_⟩
  · have hRun := targetCCZNativeAdvance_direct_padded G fallback split tracks π order s raw hCount g
    dsimp only at hRun
    rw [hP] at hRun
    change targetCCZNativeAdvance G fallback split tracks π order stage.val reply s =
      (basis.decode v π (P.readKeys prepared a) ((useBankRawRecord raw).2.2 g)).map
        (fun z => prepared.writeControl g.val [z,xor z (order g)]) at hRun
    rw [hLabel] at hRun
    exact hRun
  · have hp : prepared.controls = s.controls := by unfold prepared; split <;> rfl
    have hFit : g.val < prepared.controls.length := by rw [hp]; exact g.isLt.trans_le hControls
    exact List.getElem?_set_self hFit
  · intro r
    have hResult := targetCCZDirectPostWorkingKeys G fallback selected g prepared [c,xor c (order g)] pre hPre r
    have hAligned := targetCCZAlignedBoundaryKeys_succ split tracks π decoded key stage
    have hAfter : targetCCZAlignedAfterKeys split tracks π decoded stage pre = pre := by fin_cases g <;> rfl
    change _ = targetCCZAlignedBoundaryKeys split tracks π decoded key stage.succ _
    rw [hAligned]
    exact hResult.trans (congrFun hAfter _).symm

/-- Specialize the strict local transition to a completely decoded original record. -/
theorem targetCCZDirectStep_aligned {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (selected : Fin 3 → Bool) (source : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v))
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (g : Fin 3) (s : NativeCCZKeyState v) (hSize : s.pads.length = ambient) (hControls : 3 ≤ s.controls.length) :
    let stage : Fin 10 := ![1,5,7] g
    let original := targetCCZOriginalUsePads tracks selected source
    let key := originalNativeUseKeys original
    let aux := originalNativeUseAux original
    let reply := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    let boundary := targetCCZAlignedBoundaryKeys split tracks π decoded key
    let c := useDecodedBit decoded.2.2 g
    (∀ j, (cczUseControlCut j).val ≤ stage.val → s.verifierState.member 0 0 j = selected j) →
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc), targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r =
      boundary stage.castSucc (useWire (Fin.ofNat 6 r.val))) →
    decodeNativeUse split tracks π aux key (useBankRawRecord raw) = some decoded →
    ∃ next, targetCCZNativeAdvance G fallback split tracks π order stage.val reply s = some next ∧
      next.controls[g.val]? = some [c,xor c (order g)] ∧
      ∀ r : Fin (nativeUseWorkingCount stage.succ), targetCCZNativeWorkingKeys G fallback next selected stage.succ r =
        boundary stage.succ (useWire (Fin.ofNat 6 r.val)) := by
  intro stage original key aux reply boundary c hKnown hBefore hDecode
  exact targetCCZDirectStep_alignedGroup G fallback split tracks π order selected source raw decoded hCount g s hSize hControls
    hKnown hBefore ((decodeNativeUse_eq_some_iff_groups split tracks π aux key (useBankRawRecord raw) decoded).mp hDecode (.direct g))

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestHadamardStep


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection

/-- A grouped strict H report accepted on the chosen original pads
passes the actual target callback and produces the next working keys. -/
theorem targetCCZHadamardStep_alignedGroup {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (selected : Fin 3 → Bool) (source : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v))
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (g : Fin 4) (s : NativeCCZKeyState v) (hSize : s.pads.length = ambient) :
    let stage := cczUseOpenHadamard g
    let original := targetCCZOriginalUsePads tracks selected source
    let key := originalNativeUseKeys original
    let aux := originalNativeUseAux original
    let reply := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    let boundary := targetCCZAlignedBoundaryKeys split tracks π decoded key
    (∀ j, (cczUseControlCut j).val ≤ stage.val → s.verifierState.member 0 0 j = selected j) →
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc), targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r =
      boundary stage.castSucc (useWire (Fin.ofNat 6 r.val))) →
    (∀ p : TargetCCZAuxPacket, stage.val ≤ p.openCut.val → targetCCZBankKey G fallback s (.inr p) = source (.inr p)) →
    (NativeUseGroup.hadamard g).verifierAccepts v π (useBankRawRecord raw) decoded
      (nativeUseGroupMeasuredPads split tracks π decoded key aux (.hadamard g)) →
    ∃ next, targetCCZNativeAdvance G fallback split tracks π order stage.val reply s = some next ∧
      ∀ r : Fin (nativeUseWorkingCount stage.succ), targetCCZNativeWorkingKeys G fallback next selected stage.succ r =
        boundary stage.succ (useWire (Fin.ofNat 6 r.val)) := by
  intro stage original key aux reply boundary hKnown hBefore hFresh hStrict
  let P := targetCCZPlacedUse G fallback split tracks selected stage
  let prepared := if g = 0 then P.applyOpening stage s else s
  let a : Fin (cczUseReadRoleCount stage) := ⟨0,Nat.zero_lt_of_lt (cczHadamardReads g)⟩
  let b : Fin (cczUseReadRoleCount stage) := ⟨1,cczHadamardReads g⟩
  let out : Fin (cczUseWriteRoleCount stage) := ⟨0,by fin_cases g <;> decide⟩
  let pre := nativeUsePreludeKeys stage (boundary stage.castSucc)
  have hP := targetCCZPlacedUse_agrees G fallback split tracks _ selected stage hKnown
  have hMeasured := targetCCZHadamardReadKeys_eq G fallback split tracks π s hSize g selected decoded source
    hKnown hBefore (hFresh (.hadamard g 0) le_rfl)
  rw [hP] at hMeasured
  change decodeBell v π _ _ ((useBankRawRecord raw).1 g) = some (decoded.1 g) at hStrict
  have hLabel : decodeBell v π (P.readKeys prepared a) (P.readKeys prepared b) ((useBankRawRecord raw).1 g) =
      some (decoded.1 g) := by
    exact (congrArg (fun pads : Pad (Positions v) × Pad (Positions v) =>
      decodeBell v π pads.1 pads.2 ((useBankRawRecord raw).1 g)) hMeasured).trans hStrict
  have hPreparedSize : prepared.pads.length = ambient := by
    unfold prepared
    split
    · exact (NativeCCZKeyState.writePads_length s _ _).trans hSize
    · exact hSize
  have hPre (r : Fin (nativeUseWorkingCount stage.castSucc)) :
      targetCCZNativeWorkingKeys G fallback prepared selected stage.castSucc r =
        pre (useWire (Fin.ofNat 6 r.val)) := by
    by_cases hg : g = 0
    · subst g
      have hk (j : Fin 6) : targetCCZNativeWorkingKeys G fallback s selected 0 j = boundary stage.castSucc (useWire j) := by
        have h := hBefore j
        have he : Fin.ofNat 6 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
        rwa [he] at h
      have h := targetCCZWorkingPrelude_zero G fallback split tracks selected s hSize (boundary stage.castSucc) hk r
      have he : Fin.ofNat 6 r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
      rw [he]
      exact h
    · have hs : stage ≠ 0 ∧ stage ≠ 1 := by
        fin_cases g <;> first | exact (hg rfl).elim | decide
      simpa only [prepared,pre,nativeUsePreludeKeys,hg,hs.1,hs.2,if_false] using hBefore r
  have hRecipient : P.writeKeys prepared out = pre (useHadamardEndpoint g) := by
    rw [show P.writeKeys prepared out = _ from targetCCZBankKey_write G fallback split tracks selected stage prepared out]
    have hAddress := targetCCZHadamardPatchAddress tracks selected g out
    change targetCCZWriteAddress tracks selected stage (Fin.cast (cczUseWriteRoleCount_eq tracks 0 stage).symm out) =
      .inr (.hadamard g 1) at hAddress
    rw [hAddress]
    have hKeep : targetCCZBankKey G fallback prepared (.inr (.hadamard g 1)) =
        targetCCZBankKey G fallback s (.inr (.hadamard g 1)) := by
      by_cases hg : g = 0
      · subst g
        exact targetCCZPrelude_zero_recipient G fallback split tracks selected s hSize
      · simp only [prepared,hg,if_false]
    rw [hKeep,hFresh (.hadamard g 1) le_rfl]
    have hNew := congrFun (targetCCZOriginalUsePads_keys tracks selected source) (useHadamardEndpoint g)
    change key (useHadamardEndpoint g) = source (.inr (.hadamard g 1)) at hNew
    rw [← hNew]
    fin_cases g <;> rfl
  let update : RegisterKeys v (cczUseWriteRoleCount stage) := fun _ =>
    absorbLogicalFrame π (pre (useHadamardEndpoint g)) (decoded.1 g).1 (decoded.1 g).2
  let next := prepared.writePads (packetKeyAddress P.write (by positivity)) update
  have hPatch : P.applyPatch prepared (some update) = some next := rfl
  refine ⟨next,?_,?_⟩
  · have hRun := targetCCZNativeAdvance_hadamard_padded G fallback split tracks π order s raw hCount g
    dsimp only at hRun
    rw [hP] at hRun
    change targetCCZNativeAdvance G fallback split tracks π order stage.val reply s =
      P.applyPatch prepared ((decodeBell v π (P.readKeys prepared a) (P.readKeys prepared b)
        ((useBankRawRecord raw).1 g)).map fun z _ => absorbLogicalFrame π (P.writeKeys prepared out) z.1 z.2) at hRun
    rw [hLabel,hRecipient] at hRun
    exact hRun.trans hPatch
  · intro r
    have hResult := targetCCZHadamardPostWorkingKeys G fallback split tracks π selected g prepared next hPreparedSize
      pre (decoded.1 g) hPre hPatch r
    have hAligned := targetCCZAlignedBoundaryKeys_succ split tracks π decoded key stage
    have hAfter : targetCCZAlignedAfterKeys split tracks π decoded stage pre =
        useHKeys π (![5,1,1,2] g) g (decoded.1 g) pre := by fin_cases g <;> rfl
    change _ = targetCCZAlignedBoundaryKeys split tracks π decoded key stage.succ _
    rw [hAligned]
    exact hResult.trans (congrFun hAfter _).symm

/-- Specialize the strict local transition to a completely decoded original record. -/
theorem targetCCZHadamardStep_aligned {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (selected : Fin 3 → Bool) (source : (Fin 6 ⊕ TargetCCZAuxPacket) → Pad (Positions v))
    (raw : CCZGlobalPreparationLayout.UseBankReports v) (decoded : UseDecodedRecord)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (g : Fin 4) (s : NativeCCZKeyState v) (hSize : s.pads.length = ambient) :
    let stage := cczUseOpenHadamard g
    let original := targetCCZOriginalUsePads tracks selected source
    let key := originalNativeUseKeys original
    let aux := originalNativeUseAux original
    let reply := List.ofFn (paddedOutcome (hCount stage) ((nativeRawPacketEquiv v _).symm (raw stage)))
    let boundary := targetCCZAlignedBoundaryKeys split tracks π decoded key
    (∀ j, (cczUseControlCut j).val ≤ stage.val → s.verifierState.member 0 0 j = selected j) →
    (∀ r : Fin (nativeUseWorkingCount stage.castSucc), targetCCZNativeWorkingKeys G fallback s selected stage.castSucc r =
      boundary stage.castSucc (useWire (Fin.ofNat 6 r.val))) →
    (∀ p : TargetCCZAuxPacket, stage.val ≤ p.openCut.val → targetCCZBankKey G fallback s (.inr p) = source (.inr p)) →
    decodeNativeUse split tracks π aux key (useBankRawRecord raw) = some decoded →
    ∃ next, targetCCZNativeAdvance G fallback split tracks π order stage.val reply s = some next ∧
      ∀ r : Fin (nativeUseWorkingCount stage.succ), targetCCZNativeWorkingKeys G fallback next selected stage.succ r =
        boundary stage.succ (useWire (Fin.ofNat 6 r.val)) := by
  intro stage original key aux reply boundary hKnown hBefore hFresh hDecode
  exact targetCCZHadamardStep_alignedGroup G fallback split tracks π order selected source raw decoded hCount g s hSize
    hKnown hBefore hFresh ((decodeNativeUse_eq_some_iff_groups split tracks π aux key (useBankRawRecord raw) decoded).mp hDecode (.hadamard g))

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetFrontReplay


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout

/-- The logical replay storage is sized entirely by the actual padded
physical core and the public target circuit. -/
theorem targetReplayCapacityFromView_polytime {context bounds : Str → Str}
    (hContext : PolyTimeComputable context) (hBounds : PolyTimeComputable bounds) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (perm : Str) (roster : List Str)
        (block width leaves start ambient gates reports : ℕ),
        let x := commonInput lam C
        let view := V.view x tape tr
        context view = tup [view,unary block,unary width,unary leaves,perm,tup roster,unary start] →
        bounds x = tup [unary ambient,unary gates,unary reports] →
        f view = unary (targetLiveTableCapacity (ambientWidth C.n (targetTicketBits lam C)) width ambient) := by
  obtain ⟨core,hCore,hc⟩ := tupField_polytime (0 : Fin 3)
  obtain ⟨width,hWidth,hw⟩ := tupField_polytime (2 : Fin 7)
  obtain ⟨logical,hLogical,hl⟩ := targetLogicalWidth_polytime
  obtain ⟨cap,hCap,h⟩ := targetLiveTableCapacity_polytime
  let logicalWidth := logical ∘ core
  let packet := width ∘ context
  let ambient := core ∘ bounds ∘ core
  have hLogicalWidth : PolyTimeComputable logicalWidth := hLogical.comp hCore
  have hPacket : PolyTimeComputable packet := hWidth.comp hContext
  have hAmbient : PolyTimeComputable ambient := hCore.comp (hBounds.comp hCore)
  let fs := [logicalWidth,packet,ambient]
  refine ⟨fun w => cap (tup (fs.map fun f => f w)),hCap.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hLogicalWidth
    · exact hPacket
    · exact hAmbient
  intro V lam C tape tr perm roster block n leaves start a g r x view hCtx hBoundsAt
  let log := tup (tr.flatMap fun p => [p.1.take (V.msgBound x),p.2.take (V.msgBound x)])
  have hX : core view = x := hc ![x,tape,log]
  change cap (tup [logical (core view),width (context view),core (bounds (core view))]) = _
  rw [hX,hl,hCtx,show width (tup [view,unary block,unary n,unary leaves,perm,tup roster,unary start]) = unary n from
    hw ![view,unary block,unary n,unary leaves,perm,tup roster,unary start],
    hBoundsAt,show core (tup [unary a,unary g,unary r]) = unary a from hc ![unary a,unary g,unary r]]
  exact h _ _ _

/-- H feedback needs the front context and current live table. The
paired Section 10 state remains available for every CCZ instruction. -/
theorem targetHadamardReplayWithRetained_polytime {hadamard : Str → Str} (hH : PolyTimeComputable hadamard) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ context retained i live,
      f (tup [tup [tup [context,retained],unary i],live]) = hadamard (tup [tup [context,unary i],live]) := by
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let context := pair 0 ∘ pair 0 ∘ pair 0
  let index := pair 1 ∘ pair 0
  have hContext : PolyTimeComputable context := (hPair 0).comp ((hPair 0).comp (hPair 0))
  have hIndex : PolyTimeComputable index := (hPair 1).comp (hPair 0)
  refine ⟨fun w => hadamard (tup [tup [context w,index w],pair 1 w]),
    hH.comp ((hContext.tup2 hIndex).tup2 (hPair 1)),?_⟩
  intro con retained i live
  let payload := tup [tup [con,retained],unary i]
  let w := tup [payload,live]
  have h0 : pair 0 w = payload := hP 0 ![payload,live]
  have h1 : pair 1 w = live := hP 1 ![payload,live]
  change hadamard (tup [tup [pair 0 (pair 0 (pair 0 w)),pair 1 (pair 0 w)],pair 1 w]) = _
  rw [h0,h1,show pair 0 payload = tup [con,retained] from hP 0 ![tup [con,retained],unary i],
    show pair 1 payload = unary i from hP 1 ![tup [con,retained],unary i],
    show pair 0 (tup [con,retained]) = con from hP 0 ![con,retained]]

/-- Route both the literal current command and the finished replay
through the same final Section 10 pad state. -/
theorem targetCCZCommandWithRetained_polytime {retained emit : Str → Str}
    (hRetained : PolyTimeComputable retained) (hEmit : PolyTimeComputable emit) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ i stage view live,
      let args := tup [unary i,unary stage,tup [view,live]]
      f args = emit (tup [args,retained view]) := by
  obtain ⟨commandArgs,hCommandArgs,h⟩ := tupField_polytime (2 : Fin 3)
  obtain ⟨view,hView,hv⟩ := tupField_polytime (0 : Fin 2)
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have he : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact he ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => emit (tup [w,retained (view (commandArgs w))]),
    hEmit.comp (hIdentity.tup2 (hRetained.comp (hView.comp hCommandArgs))),?_⟩
  intro i stage original live args
  change emit (tup [args,retained (view (commandArgs args))]) = _
  rw [show commandArgs args = tup [original,live] from h ![unary i,unary stage,tup [original,live]],
    show view (tup [original,live]) = original from hv ![original,live]]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOutputWidth


set_option autoImplicit false
set_option maxHeartbeats 1350000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- A successful output has the exact public number of decoded bits. -/
def targetSizedOutput (n : ℕ) (w : Str) : Option Str :=
  if w.length = n+1 then targetVerifierOption w else none

theorem targetSizedOutput_length {n : ℕ} {w s : Str} (h : targetSizedOutput n w = some s) : s.length = n := by
  unfold targetSizedOutput targetVerifierOption at h
  split at h
  · rename_i hLength
    split at h
    · obtain rfl := Option.some.inj h
      rw [List.length_drop,hLength,Nat.add_sub_cancel]
    · contradiction
  · contradiction

theorem targetSizedOutput_terminal (answers : List (Option Bool)) :
    targetSizedOutput answers.length (encOpt (targetTerminalOutput answers)) = targetTerminalOutput answers := by
  unfold targetTerminalOutput
  split
  · unfold targetSizedOutput
    rw [if_pos (by simp [encOpt]),targetVerifierOption_encOpt]
  · unfold targetSizedOutput
    split
    · exact targetVerifierOption_encOpt _
    · rfl

/-- Reject a length-inconsistent terminal encoding while preserving
every correctly sized terminal sample and the rejection flag. -/
theorem targetSizedOutput_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ n w, f (tup [unary n,w]) = encOpt (targetSizedOutput n w) := by
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  let a := add (argument (0 : Fin 2)) (constant 1)
  let b := argument (1 : Fin 2)
  obtain ⟨eq,hEq,he⟩ := ifLt a b (constant 0) (ifLt b a (constant 0) (constant 1))
  let size (w : Str) := eq (tup [pair 0 w,unary (pair 1 w).length])
  have hSize : PolyTimeComputable size := hEq.comp ((hPair 0).tup2 (unaryLength_polytime.comp (hPair 1)))
  let no := StringTransducers.rewriteBits [false] [] (fun _ => [])
  have hNo : PolyTimeComputable no := StringTransducers.rewriteBits_polytime ..
  let yes := (fun w => encOpt (targetVerifierOption w)) ∘ pair 1
  have hYes : PolyTimeComputable yes := targetVerifierOption_polytime.comp (hPair 1)
  refine ⟨fun w => lookup (tup [size w,tup [no w,yes w]]),hLookup.comp (hSize.tup2 (hNo.tup2 hYes)),?_⟩
  intro n raw
  let w := tup [unary n,raw]
  have hRaw : pair 1 w = raw := hP 1 ![unary n,raw]
  have hSize' : size w = unary (if raw.length = n+1 then 1 else 0) := by
    change eq (tup [pair 0 w,unary (pair 1 w).length]) = _
    rw [show pair 0 w = unary n from hP 0 ![unary n,raw],hRaw]
    have h := he ![n,raw.length]
    change eq (tup [unary n,unary raw.length]) =
      unary (if n+1 < raw.length then 0 else if raw.length < n+1 then 0 else 1) at h
    rw [h]
    rcases lt_trichotomy raw.length (n+1) with h | h | h
    · rw [if_neg (by omega),if_pos h,if_neg (Nat.ne_of_lt h)]
    · rw [h,if_neg (Nat.lt_irrefl _),if_neg (Nat.lt_irrefl _),if_pos rfl]
    · rw [if_pos h,if_neg (Nat.ne_of_gt h)]
  have hNo' : no w = [false] := by simp [no,StringTransducers.rewriteBits]
  have hYes' : yes w = encOpt (targetVerifierOption raw) := congrArg (fun s => encOpt (targetVerifierOption s)) hRaw
  change lookup (tup [size w,tup [no w,yes w]]) = _
  rw [hSize',hNo',hYes']
  by_cases h : raw.length = n+1
  · rw [if_pos h,hl _ 1 (by simp),targetSizedOutput,if_pos h]
    rfl
  · rw [if_neg h,hl _ 0 (by simp),targetSizedOutput,if_neg h]
    rfl

/-- Match the decoded result to the output count in the actual compiled
target, on every clipped transcript and every raw current table. -/
theorem targetSizedOutputFromView_polytime {output : Str → Str} (hOutput : PolyTimeComputable output) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) live,
      let view := V.view (commonInput lam C) tape tr
      let w := tup [view,live]
      f w = encOpt (targetSizedOutput (targetTerminalWires lam C).length (output w)) := by
  obtain ⟨check,hCheck,h⟩ := targetSizedOutput_polytime
  obtain ⟨count,hCount,hc⟩ := terminalOutputCount_polytime
  obtain ⟨viewOf,hViewOf,hv⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨common,hCommon,hx⟩ := tupField_polytime (0 : Fin 3)
  let width := count ∘ common ∘ viewOf
  have hWidth : PolyTimeComputable width := hCount.comp (hCommon.comp hViewOf)
  refine ⟨fun w => check (tup [width w,output w]),hCheck.comp (hWidth.tup2 hOutput),?_⟩
  intro V lam C tape tr live view w
  let x := commonInput lam C
  let log := tup (tr.flatMap fun r => [r.1.take (V.msgBound x),r.2.take (V.msgBound x)])
  have hWidth' : width w = unary (targetTerminalWires lam C).length := by
    change count (common (viewOf w)) = _
    rw [show viewOf w = view from hv ![view,live],show common view = x from hx ![x,tape,log]]
    exact hc lam C
  change check (tup [width w,output w]) = _
  rw [hWidth',h]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZGateAdvance


set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1900000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout TriorthogonalCCZ TrapCode

private theorem cvqcPrivate15_constantWord_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact he ▸ StringTransducers.rewriteBits_polytime ..

/-- The trusted target CCZ update replays all ten clipped replies before replacing the three logical records. -/
def TargetCCZTranscriptAdvanceSpec (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (f : Str → Str) : Prop :=
  ∀ {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
    (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
    (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (keys : RegisterKeys v 6),
    (∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r)) →
    ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart : ℕ) (i : Fin (compiledTargetWord lam C).length)
      (operands : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C))) (live : List Str)
      (hLive : ∀ r, (operands r).val < live.length),
      (compiledTargetWord lam C)[i] = .ccz (operands 0) (operands 1) (operands 2) →
      (∀ r : Fin 3, incoming ((finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6) (.inr r)) = live[(operands r).val]'(hLive r)) →
      let x := commonInput lam C
      let start := prefixStart+targetReadGateStart lam C i.val
      start+10 ≤ tr.length →
      let header := tup [unary (3*7^v),unary (4^height),unary base,tup roster]
      let inRows := tup (List.ofFn incoming)
      let origins := tup (List.ofFn fun r => (fallback r).code)
      let context := targetCCZReplayRequestContext header inRows origins (unary (7^v))
        (wireList (List.ofFn (flatTrapPermutation π))) (tup (List.ofFn fun g => [order g]))
      let finishContext := tup [header,inRows,origins,wireList (List.ofFn operands),tup live]
      let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
      let advance := targetCCZNativeAdvance G fallback split tracks π order
      let state := (List.range 10).foldl (fun s r => s.bind (advance r (raw r)))
        (some (targetCCZInitialKeyState G.incomingPlace keys))
      let result (s : NativeCCZKeyState v) :=
        let member := s.verifierState.member 0 0
        let place := targetCCZSurvivorPlacement G member
        let origin (r : Fin 3) := targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r)
        tup (targetCCZLiveUpdate operands (fun r => targetLivePacket (fun j => place (r,j)) (s.live place origin r)) live)
      f (tup [V.view x tape tr,unary i.val,unary ambient,unary (3*7^v),inRows,context,finishContext,unary prefixStart]) =
        encOpt (state.map result)

/-- Finish a literal target CCZ using all ten actual authenticated
replies. Only a successful physical trajectory may install the three
surviving packs at their original logical operand indices. -/
theorem targetCCZTranscriptAdvance_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ TargetCCZTranscriptAdvanceSpec split tracks f := by
  obtain ⟨replay,hReplay,hr⟩ := targetCCZAuthenticatedReplay_polytime split tracks
  obtain ⟨finish,hFinish,hf⟩ := targetCCZFinishGate_polytime
  choose field hField hF using (fun j : Fin 8 => tupField_polytime j)
  let replayFields := [field 0,field 1,(fun _ : Str => unary 10),field 2,field 3,field 4,field 5,field 7]
  let state (w : Str) := replay (tup (replayFields.map fun f => f w))
  have hState : PolyTimeComputable state := by
    apply hReplay.comp
    apply tuple_polytime replayFields
    intro f hf
    simp only [replayFields,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hField _ | exact cvqcPrivate15_constantWord_polytime _
  refine ⟨fun w => finish (tup [field 6 w,state w]),hFinish.comp ((hField 6).tup2 hState),?_⟩
  intro v base height ambient roster R incoming G fallback π order keys hIncoming V lam C tape tr prefixStart i ops live hLive
    hInstruction hCurrent x start hLength header inRows origins context finishContext raw advance final result
  let a : Fin 8 → Str := ![V.view x tape tr,unary i.val,unary ambient,unary (3*7^v),inRows,context,finishContext,unary prefixStart]
  let w := tup (List.ofFn a)
  have hA (j : Fin 8) : field j w = a j := hF j a
  have hCount : min (tr.length-start) 10 = 10 := Nat.min_eq_right (Nat.le_sub_of_add_le' hLength)
  have hState' : state w = encOpt (final.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
    change replay (tup [field 0 w,field 1 w,unary 10,field 2 w,field 3 w,field 4 w,field 5 w,field 7 w]) = _
    rw [hA,hA,hA,hA,hA,hA,hA]
    have hAt := hr R incoming G fallback π order keys hIncoming V lam C tape tr prefixStart i ⟨10,by decide⟩
    change replay (tup [a 0,a 1,unary 10,a 2,a 3,a 4,a 5,a 7]) =
      encOpt (((List.range (min (tr.length-start) 10)).foldl (fun s r => s.bind (advance r (raw r)))
        (some (targetCCZInitialKeyState G.incomingPlace keys))).map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) at hAt
    rw [hCount] at hAt
    exact hAt
  have hInitial : (targetCCZInitialKeyState G.incomingPlace keys).Valid ambient 1 :=
    NativeCCZKeyState.writePads_valid (NativeCCZKeyState.initial_valid ambient 1) _ keys
  have hKeep (rs : List ℕ) (s : Option (NativeCCZKeyState v)) (hValid : ∀ q ∈ s, q.Valid ambient 1) :
      ∀ q ∈ rs.foldl (fun s r => s.bind (advance r (raw r))) s, q.Valid ambient 1 := by
    induction rs generalizing s with
    | nil => exact hValid
    | cons r rs ih =>
      apply ih
      intro t ht
      cases s with
      | none => contradiction
      | some s => exact targetCCZNativeAdvance_valid G fallback split tracks π order r (raw r) (hValid s rfl) ht
  have hFinal (s : NativeCCZKeyState v) (hs : s ∈ final) :
      42 ≤ s.controls.length ∧ (∀ entry ∈ s.controls, entry.length ≤ 2) ∧ s.pads.length = ambient := by
    have hAt := hKeep (List.range 10) (some (targetCCZInitialKeyState G.incomingPlace keys))
      (fun q hq => by cases hq; exact hInitial) s hs
    refine ⟨?_,hAt.2.2,hAt.1⟩
    simp [hAt.2.1]
  change finish (tup [field 6 w,state w]) = _
  rw [show field 6 w = finishContext from hA 6,hState']
  exact hf R incoming G fallback final ops live hLive hFinal

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestReplay


set_option autoImplicit false
set_option maxHeartbeats 2750000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection

/-- Every grouped strict report on the selected original target resource
bank passes the actual typed verifier. The chronological state has the
analytic working keys and exactly the earlier decoded control cells. -/
theorem targetCCZHonestReplay_aligned {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports) (decoded : UseDecodedRecord) :
    let seed := targetCCZInitialKeyState G.incomingPlace keys
    let c := useDecodedBit decoded.2.2
    let selected (g : Fin 3) := xor (c g) (order g)
    let source := targetCCZBankKey G fallback seed
    let original := targetCCZOriginalUsePads tracks selected source
    let key := originalNativeUseKeys original
    let aux := originalNativeUseAux original
    let pad (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s)))
    let reply (j : ℕ) := if hj : j < 10 then pad ⟨j,hj⟩ else []
    let advance (s : Option (NativeCCZKeyState v)) (r : ℕ) :=
      s.bind (targetCCZNativeAdvance G fallback split tracks π order r (reply r))
    let boundary := targetCCZAlignedBoundaryKeys split tracks π decoded key
    decodeNativeUse split tracks π aux key (useBankRawRecord raw) = some decoded →
    ∃ states : Fin 11 → NativeCCZKeyState v,
      (∀ j, (List.range j.val).foldl advance (some seed) = some (states j)) ∧
      (∀ j r, targetCCZNativeWorkingKeys G fallback (states j) selected j r = boundary j (useWire (Fin.ofNat 6 r.val))) ∧
      (∀ j g, ((![1,5,7] : Fin 3 → Fin 10) g).val < j.val →
        (states j).controls[g.val]? = some [c g,selected g]) := by
  classical
  intro seed c selected source original key aux pad reply advance boundary hDecode
  let direct (g : Fin 3) : Fin 10 := ![1,5,7] g
  let works (q : NativeCCZKeyState v) (j : Fin 11) := ∀ r : Fin (nativeUseWorkingCount j),
    targetCCZNativeWorkingKeys G fallback q selected j r = boundary j (useWire (Fin.ofNat 6 r.val))
  let controls (q : NativeCCZKeyState v) (j : Fin 11) := ∀ g : Fin 3, (direct g).val < j.val →
    q.controls[g.val]? = some [c g,selected g]
  have hChrono (k : ℕ) : ∀ hk : k < 11, ∃ q,
      (List.range k).foldl advance (some seed) = some q ∧ works q ⟨k,hk⟩ ∧ controls q ⟨k,hk⟩ := by
    induction k with
    | zero =>
      intro hk
      refine ⟨seed,rfl,?_,fun g h => (Nat.not_lt_zero _ h).elim⟩
      intro r
      change targetCCZNativeWorkingKeys G fallback seed selected 0 r = boundary 0 (useWire (Fin.ofNat 6 r.val))
      rw [targetCCZNativeWorkingKeys_initial G fallback keys selected]
      have he : Fin.ofNat 6 r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
      change keys r = key (useWire (Fin.ofNat 6 r.val))
      rw [he]
      exact (targetCCZSelectedOriginalPads_incoming G fallback tracks selected keys r).symm
    | succ k ih =>
      intro hk
      let stage : Fin 10 := ⟨k,by omega⟩
      obtain ⟨s,hAt,hWork,hCells⟩ := ih (Nat.lt_trans (Nat.lt_succ_self k) hk)
      have hh : (List.range k).foldl advance (some seed) = some s := hAt
      have hf := targetCCZReplay_futureKeys G fallback split tracks π order reply keys k s hh
      have hs : s.pads.length = ambient := hf.1.1
      have hc : 3 ≤ s.controls.length := by simp [hf.1.2.1]
      have hFresh (p : TargetCCZAuxPacket) (hp : stage.val ≤ p.openCut.val) :
          targetCCZBankKey G fallback s (.inr p) = source (.inr p) := hf.2 p hp
      have hBefore : works s stage.castSucc := hWork
      have hStored (g : Fin 3) (h : (direct g).val < stage.val) :
          s.verifierState.privateControl 0 0 g = c g ∧ s.verifierState.member 0 0 g = selected g := by
        have hi : NativeCCZVerifierState.controlIndex 0 0 g = g.val := by fin_cases g <;> rfl
        unfold NativeCCZVerifierState.privateControl NativeCCZVerifierState.member
        rw [hi]
        change ((s.controls[g.val]?).getD []).getD 0 false = c g ∧ ((s.controls[g.val]?).getD []).getD 1 false = selected g
        rw [hCells g h]
        exact ⟨rfl,rfl⟩
      have hEarlier (g : Fin 3) : (direct g).val < (cczUseControlCut g).val := by fin_cases g <;> decide
      have known (j : Fin 10) (h : j = stage) (g : Fin 3) (hg : (cczUseControlCut g).val ≤ j.val) :
          s.verifierState.member 0 0 g = selected g := (hStored g ((hEarlier g).trans_le (h ▸ hg))).2
      have hStep :
          ∃ next, targetCCZNativeAdvance G fallback split tracks π order stage.val (pad stage) s = some next ∧
            works next stage.succ ∧
            ∀ g : Fin 3, direct g = stage → next.controls[g.val]? = some [c g,selected g] := by
        by_cases hH : ∃ g, cczUseOpenHadamard g = stage
        · obtain ⟨g,he⟩ := hH
          obtain ⟨n,hn,hw⟩ := targetCCZHadamardStep_aligned G fallback split tracks π order selected source raw decoded hCount g s hs
            (known _ he) (he ▸ hBefore) (fun p hp => hFresh p (he ▸ hp)) hDecode
          refine ⟨n,he ▸ hn,he ▸ hw,?_⟩
          intro j hj
          have hn : direct j ≠ cczUseOpenHadamard g := by fin_cases g <;> fin_cases j <;> decide
          exact (hn (hj.trans he.symm)).elim
        by_cases hD : ∃ g, direct g = stage
        · obtain ⟨g,he⟩ := hD
          have hb : works s (direct g).castSucc := he.symm ▸ hBefore
          obtain ⟨n,hn,hd,hw⟩ := targetCCZDirectStep_aligned G fallback split tracks π order selected source raw decoded hCount g s hs hc
            (known _ he) hb hDecode
          refine ⟨n,he ▸ hn,he ▸ hw,?_⟩
          intro j hj
          have hdInj : Function.Injective direct := by
            intro a b hh
            fin_cases a <;> fin_cases b <;> first | rfl | cases hh
          have hv : j = g := hdInj (hj.trans he.symm)
          exact hv ▸ hd
        have hC : ∃ g, cczUseControlCut g = stage := by
          generalize he : stage = j at hH hD ⊢
          fin_cases j
          · exact (hH ⟨0,rfl⟩).elim
          · exact (hD ⟨0,rfl⟩).elim
          · exact (hH ⟨1,rfl⟩).elim
          · exact ⟨0,rfl⟩
          · exact (hH ⟨2,rfl⟩).elim
          · exact (hD ⟨1,rfl⟩).elim
          · exact ⟨1,rfl⟩
          · exact (hD ⟨2,rfl⟩).elim
          · exact ⟨2,rfl⟩
          · exact (hH ⟨3,rfl⟩).elim
        obtain ⟨g,he⟩ := hC
        have hPrivate := (hStored g (he ▸ hEarlier g)).1
        obtain ⟨n,hn,hw⟩ := targetCCZControlledStep_aligned G fallback split tracks π order selected source raw decoded
          hCount g s hs (known _ he) hPrivate (he ▸ hBefore) (fun p hp => hFresh p (he ▸ hp)) hDecode
        refine ⟨n,he ▸ hn,he ▸ hw,?_⟩
        intro j hj
        have hn : direct j ≠ cczUseControlCut g := by fin_cases g <;> fin_cases j <;> decide
        exact (hn (hj.trans he.symm)).elim
      obtain ⟨n,hn,hw,hDirect⟩ := hStep
      have hReply : reply k = pad stage := dif_pos stage.isLt
      refine ⟨n,?_,hw,?_⟩
      · rw [List.range_succ,List.foldl_append,hAt]
        change targetCCZNativeAdvance G fallback split tracks π order k (reply k) s = some n
        rw [hReply]
        exact hn
      · intro g hg
        change (direct g).val < k+1 at hg
        by_cases he : (direct g).val < k
        · exact (targetCCZNativeAdvance_preservesControl G fallback split tracks π order k (pad stage) s n g he hn).trans (hCells g he)
        · exact hDirect g (Fin.ext (by change (direct g).val = k; omega))
  have ht (j : Fin 11) := hChrono j.val j.isLt
  choose states hRun hWork hCells using ht
  exact ⟨states,hRun,hWork,hCells⟩

/-- A physical reply word can belong to at most one accepted decoded
control fiber, even when the original resource pads selected by distinct
control fibers are different. -/
theorem targetCCZHonestReport_unique {v base height ambient reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports) (a b : UseDecodedRecord) :
    let original (d : UseDecodedRecord) := targetCCZSelectedOriginalPads G fallback tracks
      (fun g => xor (useDecodedBit d.2.2 g) (order g)) keys
    let check (d : UseDecodedRecord) := decodeNativeUse split tracks π
      (originalNativeUseAux (original d)) (originalNativeUseKeys (original d)) (useBankRawRecord raw) = some d
    check a → check b → a = b := by
  intro original check ha hb
  obtain ⟨A,hA,_,haCells⟩ := targetCCZHonestReplay_aligned G fallback split tracks π order keys raw hCount a ha
  obtain ⟨B,hB,_,hbCells⟩ := targetCCZHonestReplay_aligned G fallback split tracks π order keys raw hCount b hb
  let final := Fin.last 10
  have hSame : A final = B final := Option.some.inj ((hA final).symm.trans (hB final))
  have hBit (g : Fin 3) : useDecodedBit a.2.2 g = useDecodedBit b.2.2 g := by
    have hPast : ((![1,5,7] : Fin 3 → Fin 10) g).val < final.val := by fin_cases g <;> decide
    have h := (haCells final g hPast).symm.trans ((congrArg (fun s : NativeCCZKeyState v => s.controls[g.val]?) hSame).trans
      (hbCells final g hPast))
    exact congrArg (fun w : Str => w.getD 0 false) (Option.some.inj h)
  have hReports : a.2.2 = b.2.2 := Prod.ext (hBit 0) (Prod.ext (hBit 1) (hBit 2))
  have hOriginal : original a = original b := by
    unfold original
    rw [hReports]
  unfold check at ha hb
  rw [hOriginal,hb] at ha
  exact (Option.some.inj ha).symm

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZTranscriptCommand


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout TriorthogonalCCZ TrapCode
open NativeProgramEncoding

/-- A target CCZ reads the placed native circuit for its actual partial reply state. -/
def TargetCCZTranscriptCommandSpec (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (f : Str → Str) : Prop :=
  ∀ {v base height ambient : ℕ} {roster : List Str} (R : TargetCCZAuxiliaryBank v base height roster)
    (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
    (fallback : Fin 6 → NativeRosterKeyOrigin v roster) (π : Equiv.Perm (Positions v)) (order : Fin 3 → Bool)
    (keys : RegisterKeys v 6),
    (∀ r, incoming r = targetLivePacket (fun j => G.incomingPlace (r,j)) (keys r)) →
    ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (prefixStart gates reports : ℕ)
      (i : Fin (compiledTargetWord lam C).length) (s : Fin 10),
      16*(3*7^v) ≤ gates → 16*(3*7^v) ≤ reports →
      let x := commonInput lam C
      let rows := tup (List.ofFn incoming)
      let header := tup [unary (3*7^v),unary (4^height),unary base,tup roster]
      let context := targetCCZReplayRequestContext header rows (tup (List.ofFn fun g => (fallback g).code))
        (unary (7^v)) (wireList (List.ofFn (flatTrapPermutation π))) (tup (List.ofFn fun g => [order g]))
      let start := prefixStart+targetReadGateStart lam C i.val
      let completed := List.range (min (tr.length-start) s.val)
      let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take (V.msgBound x))
      let update := targetCCZNativeAdvance G fallback split tracks π order
      let state := completed.foldl (fun st r => st.bind (update r (raw r)))
        (some (targetCCZInitialKeyState G.incomingPlace keys))
      f (tup [V.view x tape tr,unary i.val,unary s.val,unary ambient,unary gates,unary reports,
        unary (3*7^v),rows,context,unary prefixStart]) =
        (state.map fun st =>
          let place := targetCCZReadPlacement split tracks (st.verifierState.member 0 0) s G.place
          evalProgram ambient gates reports (packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) place) le_rfl).getD []

/-- Read the next native target CCZ cut after replaying precisely its
completed clipped replies. The command uses the current member choices
and addresses from the same typed check state as the feedback. -/
theorem targetCCZTranscriptCommand_polytime (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ TargetCCZTranscriptCommandSpec split tracks f := by
  obtain ⟨replay,hReplay,hr⟩ := targetCCZAuthenticatedReplay_polytime split tracks
  obtain ⟨members,hMembers,hm⟩ := targetCCZCurrentMembers_polytime
  obtain ⟨emit,hEmit,he⟩ := targetCCZReadProgram_polytime split tracks
  obtain ⟨removeFlag,hRemoveFlag,hDrop⟩ := dropLeadingBit_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 10 => tupField_polytime j)
  let p : Fin 8 → Fin 10 := ![0,1,2,3,6,7,8,9]
  let fs := List.ofFn (field ∘ p)
  let packetReplay (w : Str) := replay (tup (fs.map fun fn => fn w))
  have hPacketReplay : PolyTimeComputable packetReplay := by
    apply hReplay.comp
    apply tuple_polytime fs
    intro fn hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    exact hField (p j)
  let F (j : Fin 10) := field j ∘ pair 0
  have hF' (j : Fin 10) : PolyTimeComputable (F j) := (hField j).comp (hPair 0)
  obtain ⟨headerOf,hHeaderOf,hHeader⟩ := tupField_polytime (0 : Fin 6)
  let word (w : Str) := tup [headerOf (F 8 w),members (pair 1 w),F 7 w]
  have hWord : PolyTimeComputable word := by
    apply tuple_polytime [headerOf ∘ F 8,members ∘ pair 1,F 7]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hHeaderOf.comp (hF' 8)
    · exact hMembers.comp (hPair 1)
    · exact hF' 7
  let args (w : Str) := tup [F 3 w,F 4 w,F 5 w,F 6 w,word w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [F 3,F 4,F 5,F 6,word]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hF' _ | exact hWord
  let run (w : Str) := true :: emit (tup [F 2 w,args w])
  have hRun : PolyTimeComputable run := (StringTransducers.prepend_polytime [true]).comp (hEmit.comp ((hF' 2).tup2 hArgs))
  obtain ⟨bind,hBind,hb⟩ := nativeVerifierStateBind_polytime hRun
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have hid : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact hid ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => removeFlag (bind (tup [w,packetReplay w])),
    hRemoveFlag.comp (hBind.comp (hIdentity.tup2 hPacketReplay)),?_⟩
  intro v base height ambient roster R incoming G fallback π order keys hIncoming V lam C tape tr prefixStart gates reports
    i s hG hR x rows header context start completed raw update state
  let view := V.view x tape tr
  let a : Fin 10 → Str := ![view,unary i.val,unary s.val,unary ambient,unary gates,unary reports,unary (3*7^v),rows,context,unary prefixStart]
  let w := tup (List.ofFn a)
  have hA (j : Fin 10) : field j w = a j := hF j a
  have hReplay' : packetReplay w = encOpt (state.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) := by
    change replay (tup (List.ofFn fun j : Fin 8 => field (p j) w)) = _
    simp only [hA]
    exact hr R incoming G fallback π order keys hIncoming V lam C tape tr prefixStart i ⟨s.val,by omega⟩
  have hStart : (targetCCZInitialKeyState G.incomingPlace keys).Valid ambient 1 :=
    NativeCCZKeyState.writePads_valid (NativeCCZKeyState.initial_valid ambient 1) _ keys
  have hFold (rs : List ℕ) (st : Option (NativeCCZKeyState v)) (h : ∀ q ∈ st, q.Valid ambient 1) :
      ∀ q ∈ rs.foldl (fun st r => st.bind (update r (raw r))) st, q.Valid ambient 1 := by
    induction rs generalizing st with
    | nil => exact h
    | cons r rs ih =>
      rw [List.foldl_cons]
      apply ih
      intro q hq
      obtain ⟨z,hz,hn⟩ := Option.mem_bind_iff.mp hq
      exact targetCCZNativeAdvance_valid G fallback split tracks π order r (raw r) (h z hz) hn
  have hValid : ∀ q ∈ state, q.Valid ambient 1 :=
    hFold completed _ (by intro q hq; simpa only [Option.mem_some_iff.mp hq] using hStart)
  change removeFlag (bind (tup [w,packetReplay w])) = _
  rw [hReplay',hb]
  cases h : state with
  | none => exact hDrop false []
  | some st =>
    let stCode := st.verifierState.code
    let b : Fin 2 → Str := ![w,stCode]
    let input := tup (List.ofFn b)
    have hV := hValid st (by rw [h]; simp)
    have hM : members stCode = tup (List.ofFn fun g : Fin 3 => unary (st.verifierState.member 0 0 g).toNat) :=
      hm _ (by simp [NativeCCZKeyState.verifierState,hV.2.1]) hV.2.2
    have hFAt (j : Fin 10) : F j input = a j := (congrArg (field j) (hP 0 b)).trans (hA j)
    have hHdr : headerOf context = header :=
      hHeader ![header,rows,tup (List.ofFn fun g => (fallback g).code),unary (7^v),
        wireList (List.ofFn (flatTrapPermutation π)),tup (List.ofFn fun g => [order g])]
    have hWord' : word input = tup [header,tup (List.ofFn fun g : Fin 3 => unary (st.verifierState.member 0 0 g).toNat),rows] := by
      change tup [headerOf (F 8 input),members (pair 1 input),F 7 input] = _
      rw [show F 8 input = context from hFAt 8,show F 7 input = rows from hFAt 7,
        show pair 1 input = stCode from hP 1 b,hM,hHdr]
    let member := st.verifierState.member 0 0
    let place := targetCCZReadPlacement split tracks member s G.place
    let role (r : Fin (cczUseReadRoleCount s)) :=
      Sum.map id TargetCCZAuxPacket.fromUseAddress (resolveUsePacket (fun _ => member) (cczUseReadRole split tracks 0 s r))
    have hRecord (r : Fin (cczUseReadRoleCount s)) :
        targetCCZUsePacketRecord R member incoming (cczUseReadRole split tracks 0 s r) =
          tup [wireList (List.ofFn fun j => place (r,j)),G.initialKey (role r)] := by
      rw [targetCCZUsePacketRecord_cases]
      exact G.recordAt (role r)
    change removeFlag (true :: emit (tup [F 2 input,tup [F 3 input,F 4 input,F 5 input,F 6 input,word input]])) = _
    rw [hDrop,hFAt,hFAt,hFAt,hFAt,hFAt,hWord']
    exact he s R member incoming place (fun r => G.initialKey (role r)) gates reports hRecord hG hR

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetFromRetained


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval UnaryTupleArithmetic RealCompilerLayout
open NativeEvalProgram TrapCode Distillation TriorthogonalCCZ

/-- Extend the actual Section 10 state with the original target word.
The two CCZ callbacks receive the final Section 10 state on the same
literal view and can load its retained masks using the selected roots.
H feedback, bounded replay, and terminal logical readout are fixed here. -/
theorem protocolAppendTargetFromRetained {prior : ClassicalVerifier} (Pprep : ℕ → TargetCircuit → Prover)
    (hPrefix : prior.IsPPT) (hPrep : IsQPTProver Pprep) {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    {bounds bank retained cczStep cczSend : Str → Str}
    (hBounds : PolyTimeComputable bounds) (hBank : PolyTimeComputable bank) (hRetained : PolyTimeComputable retained)
    (hCCZStep : PolyTimeComputable cczStep) (hCCZSend : PolyTimeComputable cczSend)
    (hBoundsAt : ∀ lam C, bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hPrefixRounds : ∀ lam C, prior.rounds (commonInput lam C) =
      (Pprep lam C).steps.length+1+protocolThroughCCZRounds lam C) :
    ∃ (V : ClassicalVerifier) (P : ℕ → TargetCircuit → Prover)
      (context seed hStep hadamard ccz terminal : Str → Str) (capacity : Str → ℕ),
      V.IsPPT ∧ IsQPTProver P ∧ V.msgBound = prior.msgBound ∧ V.coinLen = prior.coinLen ∧
      (∀ lam C, let x := commonInput lam C
        V.rounds x = prior.rounds x+(targetReadRounds lam C).length ∧
        (P lam C).steps.length = V.rounds x ∧
        P lam C = appendSharedPipeline M.toTM2ComputableAux (Pprep lam C).appendDisclosure
          (sharedEvalBounds M (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
          (protocolThroughTargetRounds lam C)) ∧
      (∀ i stage view live, let args := tup [unary i,unary stage,tup [view,live]]
        ccz args = cczSend (tup [args,retained view])) ∧
      (∀ lam C tape tr sample, V.output (V.view (commonInput lam C) tape tr) = some sample →
        sample.length = (targetTerminalWires lam C).length) ∧
      TargetFrontContextSpec prior.rounds bank context ∧ TargetInitialFromViewSpec context seed ∧
      TargetHadamardSendSpec context bounds hadamard ∧ TargetTerminalSendSpec context bounds terminal ∧
      (∃ hadamardFeedback : Str → Str, TargetHadamardTranscriptAdvanceSpec hadamardFeedback ∧
        ∀ ctx state i live, hStep (tup [tup [tup [ctx,state],unary i],live]) =
          hadamardFeedback (tup [tup [ctx,unary i],live])) ∧
      (∀ lam C tape tr perm roster,
        let x := commonInput lam C
        let view := V.view x tape tr
        let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
        bank view = tup [perm,tup roster] →
        capacity view = targetLiveTableCapacity (ambientWidth C.n (targetTicketBits lam C)) (3*7^v) (Pprep lam C).n) ∧
      ∀ lam C tape (tr : List (Str × Str)),
        let x := commonInput lam C
        let view := V.view x tape tr
        let start := prior.rounds x
        let accepted := (prior.output (prior.view x tape (tr.take start))).isSome
        let advance (tag : Bool) (payload table : Str) :=
          targetVerifierOption ((if tag then cczStep else hStep) (tup [payload,table]))
        let instructions := targetLiveCompiledInstructions lam C (targetCompletedLogicalGates lam C (tr.length-start))
          (tup [context view,retained view])
        let current := instructions.foldl (targetLiveAdvance advance) (some (seed view))
        (tr.length < start → V.next view = prior.next (prior.view x tape tr)) ∧
        (accepted = false → V.output view = none) ∧
        ((∀ pre : List (Bool × Str), pre <+: instructions →
          (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤ capacity view) →
          (∀ (i : Fin (targetReadRounds lam C).length), start+i.val = tr.length →
            V.next view = if accepted then (current.map fun s =>
              TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[i] (tup [view,s])).getD [] else []) ∧
          (current = none → V.output view = none) ∧
          ∀ (roster : List Str),
            let μ := protocolScale lam C.encode.length
            let v := Nat.clog 3 (μ^3)
            ∀ (π : Equiv.Perm (Positions v))
              (live : List Str) (place : Fin (targetTerminalWires lam C).length → Fin (3*7^v) → Fin (Pprep lam C).n)
              (key : Fin (targetTerminalWires lam C).length → Pad (Positions v))
              (hLive : ∀ i : Fin (targetTerminalWires lam C).length, ((targetTerminalWires lam C)[i]).val < live.length)
              (hRounds : protocolTargetTerminalStart start lam C+(targetTerminalWires lam C).length ≤ tr.length),
              current = some (tup live) →
              bank view = tup [wireList (List.ofFn (flatTrapPermutation π)),tup roster] →
              (∀ i : Fin (targetTerminalWires lam C).length,
                live[((targetTerminalWires lam C)[i]).val]'(hLive i) = targetLivePacket (place i) (key i)) →
              let raw (i : Fin (targetTerminalWires lam C).length) :=
                (tr[protocolTargetTerminalStart start lam C+i.val]'(by have := i.isLt; omega)).2.take (V.msgBound x)
              let answers := List.ofFn fun i => if 3*7^v ≤ (raw i).length then
                MeasurementBasis.z.decode v π (key i) (nativeRawPacket (reports := 1) (fun j => (raw i).getD j.val false) 0)
              else none
              V.output view = if accepted then targetTerminalOutput answers else none) := by
  obtain ⟨context,hContext,hCtx⟩ := targetFrontContext_polytime hPrefix.2.2.1 hBank
  obtain ⟨seed,hSeed,hSeedAt⟩ := targetInitialFromView_polytime hContext
  obtain ⟨cap,hCap,hCapAt⟩ := targetReplayCapacityFromView_polytime hContext hBounds
  obtain ⟨hFeedback,hHFeedback,hHFeedbackAt⟩ := targetHadamardTranscriptAdvance_polytime
  obtain ⟨hStep,hHStep,hHStepAt⟩ := targetHadamardReplayWithRetained_polytime hHFeedback
  obtain ⟨hadamard,terminal,hH,hZ,hHadamardAt,hTerminalAt⟩ := targetBoundaryPrograms_polytime hContext hBounds
  obtain ⟨ccz,hC,hCAt⟩ := targetCCZCommandWithRetained_polytime hRetained hCCZSend
  obtain ⟨rawOutput,hRawOutput,hOut⟩ := targetTerminalFromView_polytime hContext
  obtain ⟨output,hOutput,hSized⟩ := targetSizedOutputFromView_polytime hRawOutput
  let capacity (w : Str) := (cap w).length
  have hCapacity : PolyTimeComputable (fun w => unary (capacity w)) := unaryLength_polytime.comp hCap
  let advance (tag : Bool) (payload table : Str) :=
    targetVerifierOption ((if tag then cczStep else hStep) (tup [payload,table]))
  have hSteps (tag : Bool) : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ payload state, f (tup [payload,state]) = encOpt (advance tag payload state) := by
    cases tag
    · exact ⟨_,targetVerifierOption_polytime.comp hHStep,fun _ _ => rfl⟩
    · exact ⟨_,targetVerifierOption_polytime.comp hCCZStep,fun _ _ => rfl⟩
  obtain ⟨read,hRead,hr⟩ := targetLiveReplayFromView_polytime hPrefix.2.2.1 hCapacity hSeed
    (hContext.tup2 hRetained) hSteps
  obtain ⟨viewOf,hViewOf,hv⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨V,P,hV,hP,hMsg,hCoin,hSize,hAt⟩ := protocolAppendTargetViewRuntime Pprep hPrefix hPrep
    M hBounds hRetained (hRead.comp hViewOf) hH hC hZ hOutput hBoundsAt hPrefixRounds
  refine ⟨V,P,context,seed,hStep,hadamard,ccz,terminal,capacity,hV,hP,hMsg,hCoin,hSize,hCAt,?_,hCtx,hSeedAt,hHadamardAt,hTerminalAt,⟨hFeedback,hHFeedbackAt,hHStepAt⟩,?_,?_⟩
  · intro lam C tape tr sample hSample
    rw [(hAt lam C tape tr).1] at hSample
    split at hSample
    · let v := V.view (commonInput lam C) tape tr
      change ((targetVerifierOption ((read ∘ viewOf) (tup [v,retained v]))).bind fun s =>
        targetVerifierOption (output (tup [v,s]))) = some sample at hSample
      cases hLive : targetVerifierOption ((read ∘ viewOf) (tup [v,retained v])) with
      | none => rw [hLive] at hSample; contradiction
      | some s =>
        rw [hLive,Option.bind_some,hSized V lam C tape tr s,targetVerifierOption_encOpt] at hSample
        exact targetSizedOutput_length hSample
    · contradiction
  · intro lam C tape tr perm roster x view v hb
    let depth := Nat.clog 2 ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1)
    have hctx := hCtx V lam C tape tr perm roster hb
    have hAt := hCapAt V lam C tape tr perm roster (7^v) (3*7^v) (4^depth) (prior.rounds x)
      (Pprep lam C).n (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) hctx (hBoundsAt lam C)
    change (cap view).length = _
    rw [hAt]
    exact List.length_replicate
  intro lam C tape tr x view start accepted advance' instructions current
  obtain ⟨hFinish,hBefore,hNext⟩ := hAt lam C tape tr
  refine ⟨hBefore,?_,?_⟩
  · intro hReject
    rw [hFinish,show (prior.output (prior.view x tape (tr.take start))).isSome = false from hReject]
    rfl
  intro hFit
  have hCurrent : targetVerifierOption ((read ∘ viewOf) (tup [view,retained view])) = current := by
    change targetVerifierOption (read (viewOf (tup [view,retained view]))) = _
    rw [show viewOf (tup [view,retained view]) = view from hv ![view,retained view],hr V lam C tape tr hFit]
    exact targetVerifierOption_encOpt current
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [hNext i hi,hCurrent]
  · intro hRejected
    rw [hFinish,hCurrent,hRejected]
    simp
  intro roster μ v π live place key hLive hRounds hlive hBankAt hPacket raw answers
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  have hc := hCtx V lam C tape tr (wireList (List.ofFn (flatTrapPermutation π))) roster hBankAt
  have hOutAt := hOut V lam C tape tr start π live place key (4^depth) roster hLive hRounds hPacket hc
  rw [hFinish,hCurrent,hlive]
  change (if accepted then targetVerifierOption (output (tup [view,tup live])) else none) = _
  have hDecoded : targetVerifierOption (output (tup [view,tup live])) = targetTerminalOutput answers := by
    rw [hSized V lam C tape tr (tup live),hOutAt,targetVerifierOption_encOpt]
    change targetSizedOutput (targetTerminalWires lam C).length (encOpt (targetTerminalOutput answers)) = _
    have hLength : answers.length = (targetTerminalWires lam C).length := List.length_ofFn
    exact (congrArg (fun n => targetSizedOutput n (encOpt (targetTerminalOutput answers))) hLength.symm).trans
      (targetSizedOutput_terminal answers)
  rw [hDecoded]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestPhysical


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection NativeEvalProgram

/-- On a strict honest target record, the actual ten verifier updates
accept and install the final analytic pads on the original ordered
survivor chart. The same literal commands act on an arbitrary reference
fiber by the verified local native bank operator. -/
theorem targetCCZHonestReplay_runOnBank {v base height ambient gates reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (hGates : ∀ stage, (cczUseReadGateWord stage).length*(3*7^v) ≤ gates) (decoded : UseDecodedRecord) :
    let seed := targetCCZInitialKeyState G.incomingPlace keys
    let c := useDecodedBit decoded.2.2
    let selected (g : Fin 3) := xor (c g) (order g)
    let original := targetCCZSelectedOriginalPads G fallback tracks selected keys
    let place := targetCCZLocalBankPlace G.place
    let pad (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s)))
    let reply (j : ℕ) := if hj : j < 10 then pad ⟨j,hj⟩ else []
    let advance (s : Option (NativeCCZKeyState v)) (r : ℕ) :=
      s.bind (targetCCZNativeAdvance G fallback split tracks π order r (reply r))
    decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original)
        (useBankRawRecord raw) = some decoded →
    ∃ states : Fin 11 → NativeCCZKeyState v,
      (∀ j, (List.range j.val).foldl advance (some seed) = some (states j)) ∧
      let final := states (Fin.last 10)
      let chosen := final.verifierState.member 0 0
      chosen = selected ∧
      final.live (targetCCZSurvivorPlacement G chosen)
        (fun r => targetCCZUseKeyOrigin R fallback chosen (targetCCZSurvivorChoice r)) =
          nativeUseBoundaryWorkingKeys split tracks π original decoded 10 ∧
      ∀ (φ : RegisterBasis v (Fintype.card UseBankPacket) → AmbientPacketReference place → ℂ) (cut : Fin 11),
        targetCCZSharedUsePrefix G.place split tracks (fun s => (states s.castSucc).verifierState.member 0 0)
          raw hCount hGates (ambientPacketState place φ) cut =
            ambientPacketState place (nativeLocalBankPrefix split tracks selected 0 raw φ cut) := by
  intro seed c selected original place pad reply advance hDecode
  obtain ⟨states,hAt,hWork,hCells⟩ := targetCCZHonestReplay_aligned G fallback split tracks π order keys raw hCount decoded hDecode
  let final := states (Fin.last 10)
  let chosen := final.verifierState.member 0 0
  have hMember : chosen = selected := by
    funext g
    have hi : NativeCCZVerifierState.controlIndex 0 0 g = g.val := by fin_cases g <;> rfl
    have hRead := hCells (Fin.last 10) g (by fin_cases g <;> decide)
    unfold chosen NativeCCZVerifierState.member
    rw [hi]
    change ((final.controls[g.val]?).getD []).getD 1 false = _
    rw [show final.controls[g.val]? = _ from hRead]
    rfl
  refine ⟨states,hAt,hMember,?_,?_⟩
  · rw [← targetCCZNativeWorkingKeys_survivor G fallback final]
    change targetCCZNativeWorkingKeys G fallback final chosen (Fin.last 10) = _
    rw [hMember]
    funext r
    exact hWork (Fin.last 10) r
  · intro φ cut
    have hRun := targetCCZSharedUsePrefix_ofReplay G fallback split tracks π order seed raw hCount hGates
      (ambientPacketState place φ) cut states hAt
    change _ = ambientPacketState place (nativeLocalBankPrefix split tracks selected 0 raw φ cut)
    rw [hRun,show final.verifierState.member 0 0 = selected from hMember]
    exact nativeLocalUsePrefix_run split tracks selected 0 raw place φ cut

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZViewRuntime


set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic TriorthogonalCCZ

/-- The completed target gate advances from the original rooted request. -/
def TargetCCZAdvanceFromViewSpec (prepare finish bounds f : Str → Str) : Prop :=
  (∀ context retained i live view (width start ambient gates reports : ℕ) rows replay complete x tape log,
    prepare (tup [context,unary i,retained,live]) =
      encOpt (some (tup [view,unary i,unary width,rows,replay,complete,unary start])) →
    view = tup [x,tape,log] →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    f (tup [tup [tup [context,retained],unary i],live]) =
      finish (tup [view,unary i,unary ambient,unary width,rows,replay,complete,unary start])) ∧
  (∀ context retained i live, prepare (tup [context,unary i,retained,live]) = [false] →
    f (tup [tup [tup [context,retained],unary i],live]) = [false])

/-- Replay one complete target CCZ with the exact request derived from
the rooted Section 10 supplies. A rejected root cannot advance replay. -/
theorem targetCCZAdvanceFromView_polytime {prepare finish bounds : Str → Str}
    (hPrepare : PolyTimeComputable prepare) (hFinish : PolyTimeComputable finish) (hBounds : PolyTimeComputable bounds) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ TargetCCZAdvanceFromViewSpec prepare finish bounds f := by
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let ctx := pair 0 ∘ pair 0 ∘ pair 0
  let index := pair 1 ∘ pair 0
  let ret := pair 1 ∘ pair 0 ∘ pair 0
  let live := pair 1
  have hCtx : PolyTimeComputable ctx := (hPair 0).comp ((hPair 0).comp (hPair 0))
  have hIndex : PolyTimeComputable index := (hPair 1).comp (hPair 0)
  have hRet : PolyTimeComputable ret := (hPair 1).comp ((hPair 0).comp (hPair 0))
  let req (w : Str) := prepare (tup [ctx w,index w,ret w,live w])
  have hReq : PolyTimeComputable req := by
    apply hPrepare.comp
    apply tuple_polytime [ctx,index,ret,live]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hCtx | exact hIndex | exact hRet | exact hPair _
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have he : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact he ▸ StringTransducers.rewriteBits_polytime ..
  choose field hField hF using (fun j : Fin 7 => tupField_polytime j)
  obtain ⟨head,hHead,hh⟩ := tupField_polytime (0 : Fin 3)
  let part (j : Fin 7) := field j ∘ pair 1
  have hPart (j : Fin 7) : PolyTimeComputable (part j) := (hField j).comp (hPair 1)
  let ambient := head ∘ bounds ∘ head ∘ part 0
  have hAmbient : PolyTimeComputable ambient := hHead.comp (hBounds.comp (hHead.comp (hPart 0)))
  let fs := [part 0,part 1,ambient,part 2,part 3,part 4,part 5,part 6]
  let emit (w : Str) := finish (tup (fs.map fun fn => fn w))
  have hEmit : PolyTimeComputable emit := by
    apply hFinish.comp
    apply tuple_polytime fs
    intro fn hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hPart _ | exact hAmbient
  obtain ⟨f,hf,hr⟩ := nativeVerifierStateBind_polytime hEmit
  have atRequest (con retWord : Str) (i : ℕ) (l : Str) :
      req (tup [tup [tup [con,retWord],unary i],l]) = prepare (tup [con,unary i,retWord,l]) := by
    let a := tup [con,retWord]
    let payload := tup [a,unary i]
    let w := tup [payload,l]
    have h0 : pair 0 w = payload := hP 0 ![payload,l]
    have h1 : pair 1 w = l := hP 1 ![payload,l]
    have hA : pair 0 payload = a := hP 0 ![a,unary i]
    have hI : pair 1 payload = unary i := hP 1 ![a,unary i]
    have hC : pair 0 a = con := hP 0 ![con,retWord]
    have hR : pair 1 a = retWord := hP 1 ![con,retWord]
    change prepare (tup [pair 0 (pair 0 (pair 0 w)),pair 1 (pair 0 w),pair 1 (pair 0 (pair 0 w)),pair 1 w]) = _
    rw [h0,h1,hA,hI,hC,hR]
  refine ⟨fun w => f (tup [w,req w]),hf.comp (hIdentity.tup2 hReq),?_,?_⟩
  · intro con retWord i l view width start n gates reports rows replay complete x tape log he hv hb
    let w := tup [tup [tup [con,retWord],unary i],l]
    let c : Fin 7 → Str := ![view,unary i,unary width,rows,replay,complete,unary start]
    let ready := tup (List.ofFn c)
    have hReq' : req w = encOpt (some ready) := (atRequest con retWord i l).trans he
    let p := tup [w,ready]
    have hPart' (j : Fin 7) : part j p = c j := (congrArg (field j) (hP 1 ![w,ready])).trans (hF j c)
    have hAmbient' : ambient p = unary n := by
      change head (bounds (head (part 0 p))) = _
      rw [show part 0 p = view from hPart' 0,hv,show head (tup [x,tape,log]) = x from hh ![x,tape,log],hb]
      exact hh ![unary n,unary gates,unary reports]
    change f (tup [w,req w]) = _
    rw [hReq',hr]
    change finish (tup [part 0 p,part 1 p,ambient p,part 2 p,part 3 p,part 4 p,part 5 p,part 6 p]) = _
    rw [hAmbient',hPart',hPart',hPart',hPart',hPart',hPart',hPart']
    rfl
  · intro con retWord i l he
    let w := tup [tup [tup [con,retWord],unary i],l]
    have hReq' : req w = encOpt none := (atRequest con retWord i l).trans he
    change f (tup [w,req w]) = _
    rw [hReq',hr]

/-- The literal target command uses the same prepared request as replay. -/
def TargetCCZSendFromViewSpec (context prepare emit bounds f : Str → Str) : Prop :=
  (∀ view retained i stage live (width start ambient gates reports : ℕ) rows replay complete x tape log,
    prepare (tup [context view,unary i,retained,live]) =
      encOpt (some (tup [view,unary i,unary width,rows,replay,complete,unary start])) →
    view = tup [x,tape,log] →
    bounds x = tup [unary ambient,unary gates,unary reports] →
    f (tup [tup [unary i,unary stage,tup [view,live]],retained]) =
      emit (tup [view,unary i,unary stage,unary ambient,unary gates,unary reports,unary width,rows,replay,unary start])) ∧
  (∀ view retained i stage live, prepare (tup [context view,unary i,retained,live]) = [false] →
    f (tup [tup [unary i,unary stage,tup [view,live]],retained]) = [])

/-- Emit the current native CCZ read after preparing the same rooted
request used by the completed gate's authenticated feedback. -/
theorem targetCCZSendFromView_polytime {context prepare emit bounds : Str → Str}
    (hContext : PolyTimeComputable context) (hPrepare : PolyTimeComputable prepare)
    (hEmit : PolyTimeComputable emit) (hBounds : PolyTimeComputable bounds) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ TargetCCZSendFromViewSpec context prepare emit bounds f := by
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose normalized hNorm hN using (fun j : Fin 7 => tupField_polytime j)
  obtain ⟨dropFlag,hDropFlag,hDrop⟩ := dropLeadingBit_polytime
  let payload := field 2 ∘ pair 0
  have hPayload : PolyTimeComputable payload := (hField 2).comp (hPair 0)
  let contextOf := context ∘ pair 0 ∘ payload
  have hContextOf : PolyTimeComputable contextOf := hContext.comp ((hPair 0).comp hPayload)
  let index := field 0 ∘ pair 0
  have hIndex : PolyTimeComputable index := (hField 0).comp (hPair 0)
  let live := pair 1 ∘ payload
  have hLive : PolyTimeComputable live := (hPair 1).comp hPayload
  let req (w : Str) := prepare (tup [contextOf w,index w,pair 1 w,live w])
  have hReq : PolyTimeComputable req := by
    apply hPrepare.comp
    apply tuple_polytime [contextOf,index,pair 1,live]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hContextOf | exact hIndex | exact hPair _ | exact hLive
  let part (j : Fin 7) := normalized j ∘ pair 1
  have hPart (j : Fin 7) : PolyTimeComputable (part j) := (hNorm j).comp (hPair 1)
  let slots (j : Fin 3) := field j ∘ bounds ∘ field 0 ∘ part 0
  have hSlots (j : Fin 3) : PolyTimeComputable (slots j) := (hField j).comp (hBounds.comp ((hField 0).comp (hPart 0)))
  let stageOf := field 1 ∘ pair 0 ∘ pair 0
  have hStage : PolyTimeComputable stageOf := (hField 1).comp ((hPair 0).comp (hPair 0))
  let fs := [part 0,part 1,stageOf,slots 0,slots 1,slots 2,part 2,part 3,part 4,part 6]
  let run (w : Str) := true :: emit (tup (fs.map fun fn => fn w))
  have hRun : PolyTimeComputable run := by
    apply (StringTransducers.prepend_polytime [true]).comp
    apply hEmit.comp
    apply tuple_polytime fs
    intro fn hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hPart _ | exact hStage | exact hSlots _
  obtain ⟨bind,hBind,hb⟩ := nativeVerifierStateBind_polytime hRun
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have he : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact he ▸ StringTransducers.rewriteBits_polytime ..
  have reqAt (view retWord : Str) (i j : ℕ) (l : Str) :
      req (tup [tup [unary i,unary j,tup [view,l]],retWord]) = prepare (tup [context view,unary i,retWord,l]) := by
    let a := tup [unary i,unary j,tup [view,l]]
    let w := tup [a,retWord]
    have h0 : pair 0 w = a := hP 0 ![a,retWord]
    have h1 : pair 1 w = retWord := hP 1 ![a,retWord]
    have hA : field 2 a = tup [view,l] := hF 2 ![unary i,unary j,tup [view,l]]
    have hI : field 0 a = unary i := hF 0 ![unary i,unary j,tup [view,l]]
    change prepare (tup [context (pair 0 (field 2 (pair 0 w))),field 0 (pair 0 w),pair 1 w,pair 1 (field 2 (pair 0 w))]) = _
    rw [h0,h1,hA,hI,show pair 0 (tup [view,l]) = view from hP 0 ![view,l],
      show pair 1 (tup [view,l]) = l from hP 1 ![view,l]]
  refine ⟨fun w => dropFlag (bind (tup [w,req w])),hDropFlag.comp (hBind.comp (hIdentity.tup2 hReq)),?_,?_⟩
  · intro view retWord i stage l width start n gates reports rows replay complete x tape log he hv hs
    let a := tup [unary i,unary stage,tup [view,l]]
    let w := tup [a,retWord]
    let c : Fin 7 → Str := ![view,unary i,unary width,rows,replay,complete,unary start]
    let ready := tup (List.ofFn c)
    let p := tup [w,ready]
    have hReq' : req w = encOpt (some ready) := (reqAt view retWord i stage l).trans he
    have hPart' (j : Fin 7) : part j p = c j := (congrArg (normalized j) (hP 1 ![w,ready])).trans (hN j c)
    have hStage' : stageOf p = unary stage := by
      change field 1 (pair 0 (pair 0 p)) = _
      rw [show pair 0 p = w from hP 0 ![w,ready],show pair 0 w = a from hP 0 ![a,retWord]]
      exact hF 1 ![unary i,unary stage,tup [view,l]]
    have hSlots' (j : Fin 3) : slots j p = (![unary n,unary gates,unary reports] : Fin 3 → Str) j := by
      change field j (bounds (field 0 (part 0 p))) = _
      rw [show part 0 p = view from hPart' 0,hv,show field 0 (tup [x,tape,log]) = x from hF 0 ![x,tape,log],hs]
      exact hF j ![unary n,unary gates,unary reports]
    change dropFlag (bind (tup [w,req w])) = _
    rw [hReq',hb]
    change dropFlag (true :: emit (tup [part 0 p,part 1 p,stageOf p,slots 0 p,slots 1 p,slots 2 p,
      part 2 p,part 3 p,part 4 p,part 6 p])) = _
    simp only [hDrop,hStage',hPart',hSlots']
    rfl
  · intro view retWord i j l he
    let w := tup [tup [unary i,unary j,tup [view,l]],retWord]
    have hReq' : req w = encOpt none := (reqAt view retWord i j l).trans he
    change dropFlag (bind (tup [w,req w])) = _
    rw [hReq',hb]
    exact hDrop false []

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZHonestOrdered


set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ CCZInjection Distillation NativeEvalProgram
open scoped BigOperators Classical

/-- For each strict grouped raw branch, the actual target key feedback and
chronological padded interpreter perform one logical CCZ on the original
physical survivor packets. The private member ordering is respected and
all inactive resource and reference amplitudes are retained. -/
theorem targetCCZHonestReplay_orderedAction {v base height ambient gates reports : ℕ} {roster : List Str}
    {R : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry R incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (keys : RegisterKeys v 6) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ stage, (cczUseReadWord stage).length*(3*7^v) ≤ reports)
    (hGates : ∀ stage, (cczUseReadGateWord stage).length*(3*7^v) ≤ gates) (decoded : UseDecodedRecord) :
    let place := targetCCZLocalBankPlace G.place
    let q := orderedNativeUsePlace order place
    let chosen := useDecodedBit decoded.2.2
    let selected := orderedNativeUseMembers chosen order
    let original := targetCCZSelectedOriginalPads G fallback tracks selected keys
    let seed := targetCCZInitialKeyState G.incomingPlace keys
    let pad (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v _).symm (raw s)))
    let reply (j : ℕ) := if hj : j < 10 then pad ⟨j,hj⟩ else []
    let advance (s : Option (NativeCCZKeyState v)) (r : ℕ) :=
      s.bind (targetCCZNativeAdvance G fallback split tracks π order r (reply r))
    decodeNativeUse split tracks π (originalNativeUseAux original) (originalNativeUseKeys original)
        (useBankRawRecord raw) = some decoded →
    ∀ (ψ : Qubits 3 → AmbientPacketReference q → ℂ)
      (extra : (Fin 3 → GadgetMemberEndpoint 2 → Report v) → AmbientPacketReference q → ℂ),
      ∃ states : Fin 11 → NativeCCZKeyState v,
        (∀ j, (List.range j.val).foldl advance (some seed) = some (states j)) ∧
        let final := states (Fin.last 10)
        let actual := final.verifierState.member 0 0
        actual = selected ∧
        let finalKeys := final.live (targetCCZSurvivorPlacement G actual)
          (fun r => targetCCZUseKeyOrigin R fallback actual (targetCCZSurvivorChoice r))
        let initial := ambientPacketState q (literalLocalCCZInput split tracks chosen 0 π original raw decoded ψ extra)
        let result : RegisterBasis v (Fintype.card UseBankPacket) → AmbientPacketReference q → ℂ := fun a r =>
          let chart := localTerminalUseBasis v split tracks chosen 0 a
          let coeff := nativeAcceptedCoeff split tracks π (originalNativeUseAux original) (originalNativeUseKeys original)
            (useBankRawRecord raw) chart.1.2
          if chart.1.1 = raw then
            coeff * encodeRegister v 3 π finalKeys (logicalInstruction (.ccz 0 1 2) ψ) chart.2.1 r * extra chart.2.2 r
          else 0
        targetCCZSharedUsePrefix G.place split tracks (fun s => (states s.castSucc).verifierState.member 0 0)
          raw hCount hGates initial (Fin.last 10) = ambientPacketState q result := by
  intro place q chosen selected original seed pad reply advance hDecode ψ extra
  obtain ⟨states,hAt,hMember,hFinal,_⟩ := targetCCZHonestReplay_runOnBank G fallback split tracks π order keys raw
    hCount hGates decoded hDecode
  let initial := ambientPacketState q (literalLocalCCZInput split tracks chosen 0 π original raw decoded ψ extra)
  refine ⟨states,hAt,hMember,?_⟩
  have hPrefix := targetCCZSharedUsePrefix_ofReplay G fallback split tracks π order seed raw hCount hGates initial
    (Fin.last 10) states hAt
  intro payload initialState result
  change targetCCZSharedUsePrefix G.place split tracks (fun s => (states s.castSucc).verifierState.member 0 0)
    raw hCount hGates initial (Fin.last 10) = ambientPacketState q result
  trans nativeLocalUsePrefix split tracks selected 0 raw place initial (Fin.last 10)
  · exact hPrefix.trans (congrArg (fun member => nativeLocalUsePrefix split tracks member 0 raw place initial (Fin.last 10)) hMember)
  have hAction := nativeLocalUsePrefix_honestOrderedCCZ split tracks 0 order place π original raw decoded ψ extra hDecode
  refine hAction.trans ?_
  apply congrArg (ambientPacketState q)
  funext a r
  simp only [result,payload,localTerminalUseBasis_apply,hFinal]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetPrefixStable


set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TriorthogonalCCZ

/-- Taking a longer transcript prefix leaves each previously completed
native check on its exact original clipped reply. -/
theorem targetNativeReplay_take {S : Type} (advance : ℕ → Str → S → Option S)
    (seed : Option S) (first count cap k : ℕ) (tr : List (Str × Str)) (h : first+count ≤ k) :
    (List.range count).foldl (fun s r => s.bind fun st =>
      advance r (((((tr.take k)[first+r]?).map Prod.snd).getD []).take cap) st) seed =
    (List.range count).foldl (fun s r => s.bind fun st =>
      advance r ((((tr[first+r]?).map Prod.snd).getD []).take cap) st) seed := by
  have hFold (rs : List ℕ) (hRs : ∀ r ∈ rs,r < count) (s : Option S) :
      rs.foldl (fun s r => s.bind fun st =>
        advance r (((((tr.take k)[first+r]?).map Prod.snd).getD []).take cap) st) s =
      rs.foldl (fun s r => s.bind fun st =>
        advance r ((((tr[first+r]?).map Prod.snd).getD []).take cap) st) s := by
    induction rs generalizing s with
    | nil => rfl
    | cons r rest ih =>
      simp only [List.foldl_cons]
      have hr := hRs r List.mem_cons_self
      rw [List.getElem?_take_of_lt (show first+r < k by omega)]
      exact ih (fun _ ht => hRs _ (List.mem_cons_of_mem _ ht)) _
  exact hFold _ (fun _ hr => List.mem_range.mp hr) _

/-- A full accepted target CCZ cannot have rejected at an earlier
native cut on the same clipped replies. -/
theorem targetNativeReplay_prefix_accepted {S : Type} (advance : ℕ → Str → S → Option S)
    (seed : Option S) (first count total cap k : ℕ) (tr : List (Str × Str)) (hCount : count ≤ total)
    (hFit : first+count ≤ k)
    (hAccepted : ((List.range total).foldl (fun s r => s.bind fun st =>
      advance r ((((tr[first+r]?).map Prod.snd).getD []).take cap) st) seed).isSome = true) :
    ((List.range count).foldl (fun s r => s.bind fun st =>
      advance r (((((tr.take k)[first+r]?).map Prod.snd).getD []).take cap) st) seed).isSome = true := by
  rw [targetNativeReplay_take advance seed first count cap k tr hFit]
  let step (s : Option S) (r : ℕ) := s.bind fun st =>
    advance r ((((tr[first+r]?).map Prod.snd).getD []).take cap) st
  change ((List.range total).foldl step seed).isSome = true at hAccepted
  change ((List.range count).foldl step seed).isSome = true
  have hRange : List.range total = List.range count ++ (List.range total).drop count := by
    have he := List.take_append_drop count (List.range total)
    rw [List.take_range,Nat.min_eq_left hCount] at he
    exact he.symm
  rw [hRange,List.foldl_append] at hAccepted
  cases hNow : (List.range count).foldl step seed with
  | some s => rfl
  | none =>
    have hNone (rs : List ℕ) : rs.foldl step none = none := by
      induction rs with
      | nil => rfl
      | cons r rs ih => exact ih
    rw [hNow,hNone] at hAccepted
    contradiction

/-- The retained pad/member state from Section 10 is constant once all
of its rounds have been recorded. -/
theorem TriorthogonalCCZ.NativeCCZRun.stateAt_take_completed {v depth ambient : ℕ}
    (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (first cap k : ℕ) (tr : List (Str × Str)) (hDone : first+R.horizon ≤ k) (hFit : k ≤ tr.length) :
    R.stateAt split tracks first cap (tr.take k) = R.stateAt split tracks first cap tr := by
  unfold NativeCCZRun.stateAt
  have hLen : (tr.take k).length = k := by rw [List.length_take,Nat.min_eq_left hFit]
  rw [hLen,Nat.min_eq_right (by omega),Nat.min_eq_right (by omega : R.horizon ≤ tr.length-first)]
  exact targetNativeReplay_take (R.advance split tracks) _ first R.horizon cap k tr hDone

end QSampVerif

end


