-- Prove2me | Definitions.hex_72.hex_9b.Def_CVQC_CCZ_181f228003
-- name    : CVQC_CCZ_181f228003
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:33:18.279701+00:00
-- url     : https://prove2.me/theorems/729b2ec2-bdab-5f89-8e9b-30057ece9568
-- title:
--   CCZ Original Selected Node Density
-- statement:
--   - **CCZ Original Selected Node Density.** An exact native refinement that passes the original local guards produces the strict 154-round replay starting from the original live state.
--   - **CCZ Original Suffix Frontier Pads.** The packets any later node can access consist of its future supplies, future child supplies, and the exact still-live outputs of completed nodes. Earlier discarded nodes provide no additional slots.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZOriginalSelectedNodeDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalSelectedNodeDensity.lean), [Lem_QSampVerif_ProtocolCCZOriginalSuffixFrontierPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalSuffixFrontierPads.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalSelectedNodeDensity.lean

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

import Definitions.hex_70.hex_ad.Def_CVQC_CCZ_f02fd98bbe
import Definitions.hex_10.hex_d1.Def_CVQC_CCZ_d7e8704494
import Definitions.hex_81.hex_b5.Def_CVQC_CCZ_d3085255b0
import Definitions.hex_98.hex_d1.Def_CVQC_CCZ_8a0178ec54


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalSelectedNodeDensity


set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 10500
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev cvqcPrivate1_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate1_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

attribute [local irreducible] originalNodeRetainedTapeEquiv originalNodeRefinedPhysicalDensity

/-- An exact native refinement that passes the original local guards
produces the strict 154-round replay starting from the original live state. -/
theorem originalNodeLiteralPath_of_guard {v depth ambient lam n reports : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (start cap : ℕ)
    (τ : Transcript) (j : cvqcPrivate1_Roots R) (node : CCZTreeNode depth)
    (member : cvqcPrivate1_Roots R → CCZPublicMembers depth) (keys : cvqcPrivate1_Roots R → MagicSource depth → RegisterKeys v 3)
    (seed : NativeCCZKeyState v) (F : NativePacketPathFields n)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) :
    let rank := (R.literalForestNodeEquiv (j,node)).val
    let first := j.val*cczDistillationNodes depth
    let P := R.originalCCZReplayBlock B hJobs j
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) B.keyDigits
    let child (i : Fin 14) := keys j (node.childSource i)
    let old := (originalNodeUsePads node (member j) tracks K child,originalNodeCheckKeys K,originalNodeDecoderKeys K)
    let ord (i : Fin 14) (g : Fin 3) := R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false
    let raw := R.acceptedNodeClippedReplies start cap τ j node
    R.OriginalCCZForestFrontier B hJobs member keys rank seed →
    (∀ k : Fin cvqcPrivate1_Rounds, raw k = (List.ofFn (F.raw k.val)).take cap) →
    (∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (ord i)) →
    originalNodeTapeGuards R.π split tracks cap F old.1 old.2.1 old.2.2 (b,bell) →
    ∃ final : RegisterKeys v 42, Nonempty (P.HonestCCZNodeLiteralPath node (member j) first B.keyDigits
      (P.roundAdvance split tracks node first R.π R.orders B.keyDigits) raw seed final) := by
  intro rank first P K child old ord raw hFrontier hRaw hMember hGuard
  have hWidth (k : Fin cvqcPrivate1_Rounds) : cczDistillationVerifiedWidth v k ≤ (raw k).length := by
    rw [hRaw k]
    exact originalNodeTapeGuards_verifiedWidth R.π split tracks cap F old.1 old.2.1 old.2.2 (b,bell) hGuard k
  obtain ⟨hNode,hChild,hFresh,hCells,hEarlier⟩ := R.originalCCZForestFrontier_nodeInputs B hJobs member keys j node seed hFrontier
  obtain ⟨final,scalar,hLiteral,_⟩ := originalNodeTapeGuards_literalInputs node (member j) R.π split tracks ord K child cap F b bell
    hMember hGuard
  have hRecord : originalNodeClippedRecord v raw = originalNodeClippedRecord v (fun k => (List.ofFn (F.raw k.val)).take cap) :=
    congrArg (originalNodeClippedRecord v) (funext hRaw)
  exact ⟨final,P.originalStrictNode_keyPath_onClipped node (member j) first hNode B.keyDigits split tracks R.π R.orders
    hUse hSyn hBell child seed hFrontier.valid hChild hFresh hCells hEarlier raw hWidth final scalar (hRecord.symm ▸ hLiteral)⟩

/-- After grouping by physically selected members, each refined original
node density may use the common fixed public sender. The authenticated
guards and all original raw reply words are preserved. -/
theorem originalSelectedNodeRefinedDensity_eq {v depth ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (V : ClassicalVerifier) (x tape : Str) (start gates reports : ℕ)
    (j : cvqcPrivate1_Roots R) (node : CCZTreeNode depth)
    (member : cvqcPrivate1_Roots R → CCZPublicMembers depth) (keys : cvqcPrivate1_Roots R → MagicSource depth → RegisterKeys v 3)
    (seed : NativeCCZKeyState v) (prover : Prover) (prior : Transcript)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel) (ψ : QState prover.n)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) :
    let rank := (R.literalForestNodeEquiv (j,node)).val
    let P := R.originalCCZReplayBlock B hJobs j
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) B.keyDigits
    let child (i : Fin 14) := keys j (node.childSource i)
    let old := (originalNodeUsePads node (member j) tracks K child,originalNodeCheckKeys K,originalNodeDecoderKeys K)
    let ord (i : Fin 14) (g : Fin 3) := R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false
    let cap := V.msgBound x
    let begin := start+rank*cvqcPrivate1_Rounds
    let next (t : Transcript) := (V.next (V.view x tape t)).take cap
    let fixed := P.originalCCZSelectedNodeNext node (member j) split tracks begin gates reports cap
    prior.length = begin → R.stateAt split tracks start cap prior = some seed →
    (∀ t : Transcript, prior <+: t → ∀ h : t.length-start < R.horizon, V.next (V.view x tape t) =
      ((R.stateAt split tracks start cap t).map (R.command split tracks (t.length-start) gates reports h)).getD []) →
    R.OriginalCCZForestFrontier B hJobs member keys rank seed →
    (∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (ord i)) →
    ∀ a : Path prover begin cvqcPrivate1_Rounds,
      originalNodeRefinedPhysicalDensity R.π split tracks cap
        (originalNodeFieldSuffix (NativePacketPathFields.adaptive prover next begin cvqcPrivate1_Rounds a prior) 0) old (b,bell) ψ =
      originalNodeRefinedPhysicalDensity R.π split tracks cap
        (originalNodeFieldSuffix (NativePacketPathFields.adaptive prover fixed begin cvqcPrivate1_Rounds a prior) 0) old (b,bell) ψ := by
  intro rank P K child old ord cap begin next fixed hPrior hSeed hRoute hFrontier hSelected a
  let τ := adaptiveResourceHistory prover next begin cvqcPrivate1_Rounds a prior
  let fields := NativePacketPathFields.adaptive prover next begin cvqcPrivate1_Rounds a prior
  let virtual := NativePacketPathFields.adaptive prover fixed begin cvqcPrivate1_Rounds a prior
  let F := originalNodeFieldSuffix fields 0
  let F' := originalNodeFieldSuffix virtual 0
  have hRaw := R.originalNodeClippedReplies_adaptive prover next start cap prior j node hPrior a
  by_cases hg : originalNodeTapeGuards R.π split tracks cap F old.1 old.2.1 old.2.2 (b,bell)
  · obtain ⟨final,⟨path⟩⟩ := R.originalNodeLiteralPath_of_guard B hJobs split tracks start cap τ j node member keys seed F b bell
      hUse hSyn hBell hFrontier hRaw hSelected hg
    have hRecords := R.originalSelectedNodeRecords_onPath B hJobs hRoster split tracks V x tape start gates reports j node
      (member j) seed final prover prior hPrior hSeed hRoute a path
    change adaptiveRecords prover next begin cvqcPrivate1_Rounds a prior = adaptiveRecords prover fixed begin cvqcPrivate1_Rounds a prior at hRecords
    have hFields : fields = virtual := by
      unfold fields virtual NativePacketPathFields.adaptive
      rw [hRecords]
    exact congrArg (fun f => originalNodeRefinedPhysicalDensity R.π split tracks cap (originalNodeFieldSuffix f 0) old (b,bell) ψ) hFields
  · have hMsg : {fields with msg := virtual.msg} = virtual :=
      NativePacketPathFields.adaptive_changeMessage prover next fixed begin cvqcPrivate1_Rounds a prior prior
    have hF : {F with msg := F'.msg} = F' := congrArg (fun f => originalNodeFieldSuffix f 0) hMsg
    have hGuard : ¬ originalNodeTapeGuards R.π split tracks cap F' old.1 old.2.1 old.2.2 (b,bell) := by
      rw [← hF,originalNodeTapeGuards_changeMessage R.π split tracks cap F F'.msg old (b,bell)]
      exact hg
    exact (originalNodeRefinedPhysicalDensity_zero_of_guard R.π split tracks cap F old (b,bell) ψ hg).trans
      (originalNodeRefinedPhysicalDensity_zero_of_guard R.π split tracks cap F' old (b,bell) ψ hGuard).symm

/-- One complete original node block uses the literal native Kraus
paths and retains its actual physical survivor key. Its raw indexed
continuation may be evaluated with the public selected-member fields. -/
theorem originalSelectedNodeReadout_refinements {v depth ambient lam : ℕ} {C : TargetCircuit}
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (V : ClassicalVerifier) (x tape : Str) (start gates reports : ℕ)
    (j : cvqcPrivate1_Roots R) (node : CCZTreeNode depth)
    (member : cvqcPrivate1_Roots R → CCZPublicMembers depth) (keys : cvqcPrivate1_Roots R → MagicSource depth → RegisterKeys v 3)
    (seed : NativeCCZKeyState v) (prover : Prover) (prior : Transcript) (ψ : QState prover.n)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) :
    let rank := (R.literalForestNodeEquiv (j,node)).val
    let first := j.val*cczDistillationNodes depth
    let P := R.originalCCZReplayBlock B hJobs j
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) B.keyDigits
    let child (i : Fin 14) := keys j (node.childSource i)
    let old := (originalNodeUsePads node (member j) tracks K child,originalNodeCheckKeys K,originalNodeDecoderKeys K)
    let ord (i : Fin 14) (g : Fin 3) := R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false
    let cap := V.msgBound x
    let begin := start+rank*cvqcPrivate1_Rounds
    let next (t : Transcript) := (V.next (V.view x tape t)).take cap
    let fixed := P.originalCCZSelectedNodeNext node (member j) split tracks begin gates reports cap
    prior.length = begin → R.stateAt split tracks start cap prior = some seed →
    (∀ t : Transcript, prior <+: t → ∀ h : t.length-start < R.horizon, V.next (V.view x tape t) =
      ((R.stateAt split tracks start cap t).map (R.command split tracks (t.length-start) gates reports h)).getD []) →
    R.OriginalCCZForestFrontier B hJobs member keys rank seed →
    ∀ read : Path prover begin cvqcPrivate1_Rounds → RegisterKeys v 3 → Matrix (Qubits prover.n) (Qubits prover.n) ℂ →ₗ[ℂ] Y,
      (∑ a : Path prover begin cvqcPrivate1_Rounds,
        let τ := adaptiveResourceHistory prover next begin cvqcPrivate1_Rounds a prior
        let Q := adaptivePathKraus prover next begin cvqcPrivate1_Rounds a prior
        (R.stateAt split tracks start cap τ).elim 0 (fun s =>
          if cczStateMembers first s.verifierState node = member j node then
            read a (P.liveTreePad B.keyDigits s ∘ node.retainedPacket (member j)) (Q * amplitudeDensity ψ * Qᴴ)
          else 0)) =
      ∑ a : Path prover begin cvqcPrivate1_Rounds,
        let F := originalNodeFieldSuffix (NativePacketPathFields.adaptive prover fixed begin cvqcPrivate1_Rounds a prior) 0
        ∑ b : (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel),
          if ∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (ord i) then
            read a (originalNodeRetainedTapeEquiv R.π split tracks b.1 b.2 old).2.2.2.2.2
              (originalNodeRefinedPhysicalDensity R.π split tracks cap F old b ψ)
          else 0 := by
  intro rank first P K child old ord cap begin next fixed hPrior hSeed hRoute hFrontier read
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  let Q := adaptivePathKraus prover next begin cvqcPrivate1_Rounds a prior
  have hDensity : Q * amplitudeDensity ψ * Qᴴ =
      amplitudeDensity ((adaptiveRecords prover next begin cvqcPrivate1_Rounds a prior).foldl replayRecord ψ) := by
    rw [← syndromeDecoderDensity_mulVec,adaptivePathKraus_apply,adaptivePath_eq_replay]
  rw [hDensity]
  refine (R.originalNodeRetainedReadout_eq B hJobs hRoster split tracks start cap j node member keys seed prover next prior
    hUse hSyn hBell ψ (read a) hPrior hSeed hFrontier a).trans ?_
  apply Finset.sum_congr rfl
  rintro ⟨b,bell⟩ _
  split_ifs with hSelected
  · have hCell := R.originalSelectedNodeRefinedDensity_eq B hJobs hRoster split tracks V x tape start gates reports j node
      member keys seed prover prior b bell ψ hUse hSyn hBell hPrior hSeed hRoute hFrontier hSelected a
    exact congrArg (read a (originalNodeRetainedTapeEquiv R.π split tracks b bell old).2.2.2.2.2) hCell
  · rfl

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalSuffixFrontierPads


set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection
open scoped Classical

noncomputable section

private theorem cvqcPrivate2_futureChild_live {depth : ℕ} (done : List (CCZTreeNode depth)) (node : CCZTreeNode depth)
    (hNode : node ∉ done) (i : Fin 14) :
    (match node.childSource i with | .inl _ => True | .inr p => p ∈ done) → node.childSource i ∈ cczLiveSources done := by
  intro hCreated
  refine mem_cczLiveSources.mpr ⟨hCreated,?_⟩
  intro n hn hConsumed
  obtain ⟨j,hChild⟩ := CCZTreeNode.mem_childSources.mp hConsumed
  exact hNode ((CCZTreeNode.childSource_unique hChild).1 ▸ hn)

private theorem cvqcPrivate2_liveSource_packet_of_members {depth : ℕ} (done : List (CCZTreeNode depth))
    (old next : CCZPublicMembers depth) (h : ∀ n ∈ done, next n = old n)
    (p : MagicSource depth) (hp : p ∈ cczLiveSources done) (r : Fin 3) : p.packet next r = p.packet old r := by
  cases p with
  | inl leaf => rfl
  | inr node =>
    have hNode : node ∈ done := (mem_cczLiveSources.mp hp).1
    exact congrArg (fun g => (Sum.inr (node,CCZNodeAuxPacket.retained g r) : CCZTreePacket depth)) (h node hNode)

/-- The packets any later node can access consist of its future supplies, future child supplies,
and the exact still-live outputs of completed nodes. Earlier discarded nodes provide no additional slots. -/
theorem liveTreePad_agree_of_frontier {v depth ambient : ℕ} {before after before' after' : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (Q : CCZGlobalPreparationLayout v depth ambient before' after')
    (digitsP : ∀ k ∈ P.keys,k.length ≤ 2) (digitsQ : ∀ k ∈ Q.keys,k.length ≤ 2)
    (s t : NativeCCZKeyState v) (done : List (CCZTreeNode depth)) (old next : CCZPublicMembers depth)
    (hMember : ∀ n ∈ done, next n = old n)
    (hLive : ∀ p ∈ cczLiveSources done, ∀ r, P.liveTreePad digitsP s (p.packet old r) = Q.liveTreePad digitsQ t (p.packet old r))
    (hFresh : ∀ n ∉ done, ∀ a : CCZNodeAuxPacket, P.liveTreePad digitsP s (.inr (n,a)) = Q.liveTreePad digitsQ t (.inr (n,a)))
    (node : CCZTreeNode depth) (hNode : node ∉ done) (p : CCZTreePacket depth) (hp : p ∈ node.honestNodePackets next) :
    P.liveTreePad digitsP s p = Q.liveTreePad digitsQ t p := by
  rcases hp with ⟨a,rfl⟩ | ⟨⟨i,r⟩,rfl⟩
  · exact hFresh node hNode a
  · change P.liveTreePad digitsP s (node.childPacket next i r) = Q.liveTreePad digitsQ t (node.childPacket next i r)
    rw [← node.childSource_packet next i r]
    cases he : node.childSource i with
    | inl leaf =>
      have hp := cvqcPrivate2_futureChild_live done node hNode i (by rw [he]; trivial)
      rw [he] at hp
      rw [cvqcPrivate2_liveSource_packet_of_members done old next hMember _ hp]
      exact hLive _ hp r
    | inr child =>
      by_cases hd : child ∈ done
      · have hp := cvqcPrivate2_futureChild_live done node hNode i (by rwa [he])
        rw [he] at hp
        rw [cvqcPrivate2_liveSource_packet_of_members done old next hMember _ hp]
        exact hLive _ hp r
      · exact hFresh child hd _

end
end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


