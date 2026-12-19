-- Prove2me | Definitions.hex_54.hex_54.Def_CVQC_FourState_435dd06f91
-- name    : CVQC_FourState_435dd06f91
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:37:43.065285+00:00
-- url     : https://prove2.me/theorems/5454de45-23f7-53ac-be94-136daf361e7a
-- title:
--   Four Distillation Pair
-- statement:
--   - **Four Distillation Pair.** Read the disclosure packet from the original common input and tape.
--   - **Four Gadget Physical Commands.** The physical circuit placed at an original four-ary node fits the same Eval bank used in the later CCZ and target stages.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolFourDistillationPair](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourDistillationPair.lean), [Lem_QSampVerif_ProtocolFourGadgetPhysicalCommands](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourGadgetPhysicalCommands.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFourDistillationPair.lean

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

import Definitions.hex_05.hex_e0.Def_CVQC_Protocol_d53fdb115b
import Definitions.hex_4c.hex_ce.Def_CVQC_FourState_60c1695536
import Definitions.hex_76.hex_a4.Def_CVQC_QuantumCircuits_87c0491eff
import Definitions.hex_9c.hex_64.Def_CVQC_Protocol_7e414d61f9
import Definitions.hex_fb.hex_b1.Def_CVQC_QuantumCircuits_4cdd1a595e


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourDistillationPair


set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeEvalProgram UnaryTupleArithmetic

/-- Read the disclosure packet from the original common input and tape. -/
theorem fourDistillationRevealFromTape_polytime {offset : Str → Str}
    (hOffset : PolyTimeComputable offset) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ lam C tape first, offset (commonInput lam C) = unary first →
        f (tup [commonInput lam C,tape]) = protocolPreparationReveal lam C first tape := by
  obtain ⟨reveal,hReveal,hr⟩ := protocolPreparationReveal_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let args (w : Str) := tup [pair 0 w,offset (pair 0 w),pair 1 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [pair 0,offset ∘ pair 0,pair 1]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hPair 0
    · exact hOffset.comp (hPair 0)
    · exact hPair 1
  refine ⟨reveal ∘ args,hReveal.comp hArgs,?_⟩
  intro lam C tape first hOffset'
  let x := commonInput lam C
  let w := tup [x,tape]
  have h0 : pair 0 w = x := hP 0 ![x,tape]
  have h1 : pair 1 w = tape := hP 1 ![x,tape]
  change reveal (tup [pair 0 w,offset (pair 0 w),pair 1 w]) = _
  rw [h0,h1,hOffset',hr]

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationRunTapes

/-- The actual original preparation pair, real-copy disclosure and
four-ary distillation form a single uniform protocol prefix on the
common input of Theorem 14.5. -/
theorem protocolFourDistillationPair {S : QFHEScheme} (hS : S.Efficient) (b : ℕ) :
    ∃ (front V : ClassicalVerifier) (Pprep P : ℕ → TargetCircuit → Prover)
      (setup offset config source suffix : Str → Str) (family : ℕ → TargetCircuit → PublicSource),
      front.IsPPT ∧ V.IsPPT ∧ IsQPTProver Pprep ∧ IsQPTProver P ∧
      ProtocolPreparationFrontSpec S b suffix front setup offset config source family ∧
      V.msgBound = front.msgBound ∧ V.coinLen = front.coinLen ∧
      (∀ lam C, let x := commonInput lam C
        V.rounds x = front.rounds x+1+protocolFourDistillationRounds lam C ∧
        (Pprep lam C).steps.length = front.rounds x ∧
        (P lam C).steps.length = V.rounds x) ∧
      ∀ lam C (tape : Str) (tr : List (Str × Str)),
        let x := commonInput lam C
        (tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr)) ∧
        (tr.length = front.rounds x →
          V.next (V.view x tape tr) =
            if (front.output (front.view x tape tr)).isSome then
              protocolPreparationReveal lam C (offset x).length tape else []) := by
  obtain ⟨family,source,hSource,hs⟩ := protocolSourcePublicFamily hS b
  have hCircuit (lam : ℕ) (C : TargetCircuit) : (family lam C).circuit = sourceCircuit := (hs lam C).2.1
  have hSerialize (lam : ℕ) (C : TargetCircuit) : source (commonInput lam C) = (family lam C).serialInput := (hs lam C).1
  obtain ⟨sourceFn,tagFn,B,T,sourceAlphabet,tagAlphabet,_,_,hPrep⟩ :=
    protocolPreparationFrontProver_exists hS family hCircuit hSource hSerialize
  let _ : ∀ k, Fintype (B.tm.Γ k) := sourceAlphabet
  let _ : ∀ k, Fintype (T.tm.Γ k) := tagAlphabet
  let prep := protocolPreparationFrontProver B T family hCircuit
  let core (lam : ℕ) (C : TargetCircuit) := (prep lam C).n
  obtain ⟨layout,hLayout,hl⟩ := protocolPreparationFrontLayout_polytime B T family hCircuit hSource hSerialize
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  have hFirstAt (a b : Str) : field 0 (tup [a,b]) = a := hF 0 ![a,b]
  let width := field 0 ∘ layout
  let base := field 1 ∘ layout
  have hWidth : PolyTimeComputable width := (hField 0).comp hLayout
  have hBase : PolyTimeComputable base := (hField 1).comp hLayout
  have hCore (lam : ℕ) (C : TargetCircuit) : width (commonInput lam C) = unary (core lam C) := by
    change field 0 (layout (commonInput lam C)) = _
    rw [hl]
    exact hFirstAt _ _
  obtain ⟨suffix,hSuffix,_⟩ := protocolFourDistillationSuffixCap_polytime core hWidth hCore
  obtain ⟨front,setup,offset,config,hFront,hSetup,hOffset,hConfig,hFrontSpec⟩ :=
    protocolPreparationFrontVerifierFromSource hS b family hSource hs hSuffix
  obtain ⟨geo,hGeo,_⟩ := protocolPreparationGeometry_polytime
  obtain ⟨bank,hBank,hAuth⟩ := protocolAuthenticatedHandoff_polytime hS hConfig hGeo hOffset hBase
  obtain ⟨context,hContext,hCtx⟩ := protocolFourDistillationContextFromView_polytime hOffset hBank
  obtain ⟨reveal,hReveal,hr⟩ := fourDistillationRevealFromTape_polytime hOffset
  obtain ⟨command,hCommand,_⟩ := fourDistillationRosterCommand_polytime
  obtain ⟨verdict,hVerdict,_⟩ := fourDistillationVerdict_polytime
  obtain ⟨verify,hVerify,_⟩ := fourDistillationReply_polytime hVerdict
  obtain ⟨sizes,hSizes,hSizesAt⟩ := protocolFourDistillationSizes_polytime core hWidth hCore
  choose dim hDim hD using (fun j : Fin 4 => tupField_polytime j)
  let bounds (w : Str) := tup [dim 0 (sizes w),dim 1 (sizes w),dim 2 (sizes w)]
  have hBounds : PolyTimeComputable bounds := by
    apply tuple_polytime [dim 0 ∘ sizes,dim 1 ∘ sizes,dim 2 ∘ sizes]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact (hDim _).comp hSizes
  obtain ⟨V,send,check,pass,hV,hSend,hCheck,hPass,hMsg,hCoin,hRounds,hReplay,hCheckAt,hSendAt⟩ :=
    verifierFourDistillationFront_polytime hFront hReveal hContext hBounds hCommand hVerify
  obtain ⟨decode,M,hAlphabet,hDecode⟩ := evalProgramDecoder_normalized
  obtain ⟨alphabet⟩ := hAlphabet
  let _ : ∀ k, Fintype (M.tm.Γ k) := alphabet
  let disclosed := fun lam C => (prep lam C).appendDisclosure
  have hDisclosed : IsQPTProver disclosed := Prover.appendDisclosure_qpt prep hPrep
  let Q := fun lam C => appendSharedPipeline M.toTM2ComputableAux (disclosed lam C)
    (sharedEvalBounds M (core lam C) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)) rfl
    (protocolFourDistillationRounds lam C)
  have hQ : IsQPTProver Q :=
    appendSharedEvalPipeline_qpt M disclosed hDisclosed protocolFourGateSlots protocolFourReportSlots
      protocolFourDistillationRounds ⟨sizes,hSizes,hSizesAt⟩
  have hPrepRounds (lam : ℕ) (C : TargetCircuit) : (prep lam C).steps.length = front.rounds (commonInput lam C) := by
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length []
    have hGeo' : plans.map MBQCCopyPlan.dimensions = protocolPreparationGeometry lam C :=
      protocolRosterPlansFromTape_geometry lam C (offset x).length []
    have h := protocolPreparationFrontProver_rounds B T family hCircuit b lam C (suffix x).length plans hGeo'
    have hf := (hFrontSpec lam C []).2.2.2.2.2.2.1
    exact h.trans hf.symm
  refine ⟨front,V,prep,Q,setup,offset,config,source,suffix,family,hFront,hV,hPrep,hQ,hFrontSpec,hMsg,hCoin,?_,?_⟩
  · intro lam C x
    refine ⟨hRounds lam C,hPrepRounds lam C,?_⟩
    let d := sharedEvalBounds M (core lam C) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
    have hD : d.data = (disclosed lam C).n := rfl
    have hLen : (Q lam C).steps.length = (disclosed lam C).steps.length+protocolFourDistillationRounds lam C :=
      appendSharedPipeline_rounds M.toTM2ComputableAux (disclosed lam C) d hD (protocolFourDistillationRounds lam C)
    calc
      _ = (disclosed lam C).steps.length+protocolFourDistillationRounds lam C := hLen
      _ = front.rounds x+1+protocolFourDistillationRounds lam C := by
        change (prep lam C).appendDisclosure.steps.length+protocolFourDistillationRounds lam C =
          front.rounds (commonInput lam C)+1+protocolFourDistillationRounds lam C
        rw [Prover.appendDisclosure_rounds,hPrepRounds]
      _ = _ := (hRounds lam C).symm
  · intro lam C tape tr x
    have hZero (ht : tr.length ≤ front.rounds x) :
        min (tr.length-(front.rounds x+1)) (protocolFourDistillationRounds lam C) = 0 := by
      rw [Nat.sub_eq_zero_of_le (by omega),Nat.zero_min]
    have hp (ht : tr.length ≤ front.rounds x) :=
      (hReplay lam C tape tr (fun _ => false) (fun i hi => by
        rw [show min (tr.length-(front.rounds x+1)) (protocolFourDistillationRounds lam C) = 0 from hZero ht] at hi
        exact (Nat.not_lt_zero i hi).elim)).2.1
    refine ⟨fun ht => ?_,fun he => ?_⟩
    · have h := hp ht.le
      rwa [if_pos ht] at h
    · have h := hp he.le
      have hEq : tr.length = front.rounds (commonInput lam C) := he
      rw [if_neg (Nat.not_lt_of_ge hEq.ge),if_pos hEq,List.take_of_length_le hEq.le] at h
      have ho : offset x = unary (offset x).length := (hFrontSpec lam C tape).2.2.2.2.1.trans
        (congrArg unary (by
          have e := congrArg List.length (hFrontSpec lam C tape).2.2.2.2.1
          simpa only [unary,List.length_replicate] using e.symm))
      rw [hr lam C tape (offset x).length ho] at h
      exact h

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolFourGadgetPhysicalCommands


set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeEvalProgram

/-- The physical circuit placed at an original four-ary node fits the
same Eval bank used in the later CCZ and target stages. -/
theorem Distillation.FourTreeNode.program_hasNativeCircuit {depth width ambient : ℕ} (node : FourTreeNode depth)
    (pattern : Fin width → Bool) (leaves : Fin (4^depth) × Fin width ↪ Fin ambient)
    (gates reports : ℕ) (hGate : 6*width ≤ gates) (hReport : 3*width ≤ reports) :
    ∃ cmd : SharedEvalCommand ambient gates, cmd.circuit.outW.length ≤ reports ∧
      node.program pattern leaves gates reports = NativeProgramEncoding.evalProgram ambient gates reports cmd.circuit cmd.dataFits := by
  have h := nativeDistillationRound_bounds pattern (node.placement leaves)
  let E := node.evalCircuit pattern leaves
  have hG : E.circ.flatten.length ≤ gates := h.1.trans hGate
  have hR : E.outW.length ≤ reports := h.2.le.trans hReport
  exact ⟨⟨E,le_rfl,hG⟩,hR,rfl⟩

/-- The terminal CNOT correction always fits, and its physical
measurement list is empty before the public reply padding. -/
theorem gadgetTerminalProgram_hasNativeCircuit {ambient : ℕ} (v : ℕ)
    (place : Fin (PreparationTreeKind.cnotPair.resourceRows v) ↪ Fin ambient)
    (gates reports : ℕ) (hGate : 2*(3*7^v) ≤ gates) :
    ∃ cmd : SharedEvalCommand ambient gates, cmd.circuit.outW.length = 0 ∧
      gadgetTerminalProgram v place gates reports = NativeProgramEncoding.evalProgram ambient gates reports cmd.circuit cmd.dataFits := by
  let E := gadgetTerminalEval v place
  have hG : E.circ.flatten.length ≤ gates := (gadgetTerminalCircuit_gateCount v place).trans_le hGate
  exact ⟨⟨E,le_rfl,hG⟩,rfl,rfl⟩

/-- The exact accepted four-ary roster supplies an ordinary circuit
certificate for each original command. -/
theorem fourDistillationRosterCircuit_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (v depth bits base ambient sourceRounds gates reports round : ℕ)
      (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
      (_hLen : jobs.length = tapes.length)
      (_hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π jobs tapes) ≤ ambient)
      (_hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)).map
        MBQCVerifierCopy.terminalRounds).sum ≤ keys.length),
      round < (fourPreparationJobIndices jobs).length*distillationRounds depth →
      (∀ k ∈ jobs,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports) →
      let copies := mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π jobs tapes)
      let reveals := preparationRosterRevealRows v depth bits π jobs tapes
      let roster := preparationSelectedRosterBank v base jobs reveals copies keys
      ∃ cmd : SharedEvalCommand ambient gates, cmd.circuit.outW.length ≤ reports ∧
        f (tup [preparationJobsCode jobs,unary (4^depth),unary round,unary (7^v),unary ambient,
          unary gates,unary reports,tup roster]) =
            NativeProgramEncoding.evalProgram ambient gates reports cmd.circuit cmd.dataFits := by
  obtain ⟨f,hf,h⟩ := fourDistillationRosterCommand_polytime
  refine ⟨f,hf,?_⟩
  intro v depth bits base ambient sourceRounds gates reports round π jobs tapes keys hLen hData hKeys hRange hCap copies reveals roster
  let a := fourDistillationRoundAddress jobs depth round
  obtain ⟨hJob,hKind,hNode⟩ := fourDistillationRoundAddress_valid jobs depth round hRange
  let j : Fin jobs.length := ⟨a.1,hJob⟩
  let i : Fin (fourTreeNodeOrder depth).length := ⟨a.2,hNode⟩
  let k := jobs[j]
  let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j
  have hk : k ≠ .ccz := by
    change jobs.getD a.1 .ccz ≠ .ccz at hKind
    rw [List.getD_eq_getElem _ _ j.isLt] at hKind
    exact hKind
  have hLeaves : L.selected.length = 4^depth :=
    (preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys j).trans
      (k.realCopies_of_four depth hk)
  have ⟨hg,hr⟩ := hCap k (List.getElem_mem j.isLt)
  obtain ⟨cmd,hRead,hEmit⟩ := ((fourTreeNodeOrder depth)[i]).program_hasNativeCircuit (k.distillationOrientation v)
    (L.fourPlacement hLeaves) gates reports hg hr
  have hAt := h v depth bits base ambient sourceRounds gates reports round π jobs tapes keys hLen hData hKeys j i hRange rfl hg hr
  exact ⟨cmd,hRead,hAt.trans hEmit⟩

end QSampVerif

end


