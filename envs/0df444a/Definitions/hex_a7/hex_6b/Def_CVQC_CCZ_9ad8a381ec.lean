-- Prove2me | Definitions.hex_a7.hex_6b.Def_CVQC_CCZ_9ad8a381ec
-- name    : CVQC_CCZ_9ad8a381ec
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:37:30.686695+00:00
-- url     : https://prove2.me/theorems/a76b4dc0-5eec-58da-bb1b-b82ec093f566
-- title:
--   CCZ Original Node Next Realization
-- statement:
--   - **CCZ Original Node Next Realization.** The actual native transcript after the same original prover's complete node reply.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZOriginalNodeNextRealization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalNodeNextRealization.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalNodeNextRealization.lean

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

import Definitions.hex_e2.hex_fd.Def_CVQC_CCZ_a989e312d6
import Definitions.hex_c6.hex_41.Def_CVQC_CCZ_90eb18d00e



set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 9800
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZNodeRealization

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {prover : Prover}
variable {V : ClassicalVerifier} {x : Str} {start gates reports : ℕ}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (w : OriginalCCZNodeRealization v depth ambient lam C prover V x start gates reports split tracks)

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

/-- The actual native transcript after the same original prover's complete node reply. -/
noncomputable def nextTranscript : Transcript :=
  adaptiveResourceHistory prover (fun t => (V.next (V.view x w.tape t)).take (V.msgBound x))
    w.clock Rounds w.raw w.prior

theorem nextTranscript_length :
    w.nextTranscript.length = start+((w.run.literalForestNodeEquiv (w.root,w.node)).val+1)*Rounds := by
  calc
    w.nextTranscript.length = w.prior.length+Rounds := adaptiveResourceHistory_length prover _ w.clock Rounds w.raw w.prior
    _ = _ := by rw [w.length,Nat.succ_mul,Nat.add_assoc]

theorem nextTranscript_prefix : w.nextTranscript.take w.clock = w.prior := by
  calc
    w.nextTranscript.take w.clock = w.nextTranscript.take w.prior.length :=
      congrArg (fun i => w.nextTranscript.take i) w.length.symm
    _ = _ := List.take_append_length

theorem nextTranscript_clipped (k : Fin Rounds) :
    w.run.acceptedNodeClippedReplies start (V.msgBound x) w.nextTranscript w.root w.node k =
      (List.ofFn (w.publicFields.raw k.val)).take (V.msgBound x) := by
  let next (t : Transcript) := (V.next (V.view x w.tape t)).take (V.msgBound x)
  let fixed := w.nativeLayout.originalCCZSelectedNodeNext w.node (w.member w.root) split tracks
    w.clock gates reports (V.msgBound x)
  let A := NativePacketPathFields.adaptive prover next w.clock Rounds w.raw w.prior
  let B := NativePacketPathFields.adaptive prover fixed w.clock Rounds w.raw w.prior
  have hFields : {A with msg := B.msg} = B :=
    NativePacketPathFields.adaptive_changeMessage prover next fixed w.clock Rounds w.raw w.prior w.prior
  have hRaw : List.ofFn (A.raw (0+k.val)) = List.ofFn (B.raw (0+k.val)) := by
    have h := congrArg (fun F : NativePacketPathFields prover.n => List.ofFn (F.raw (0+k.val))) hFields
    exact h
  have hClipped := w.run.originalNodeClippedReplies_adaptive prover next start (V.msgBound x) w.prior
    w.root w.node w.length w.raw k
  exact hClipped.trans (congrArg (List.take (V.msgBound x)) hRaw)

/-- Every guarded original retained-pad fiber has an actual admitted next witness.
The native reply and verifier transcript used by the witness are unchanged. -/
theorem next_of_retainedTape (b : Labels)
    (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v)
    (r : Lower v) (i : Inactive v) (l : RegisterKeys v 3)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hPick : w.selected b)
    (hKey : w.oldKeys = (originalNodeRetainedTapeEquiv w.run.π split tracks b.1 b.2).symm (q,s,d,r,i,l))
    (hGuard : originalNodeTapeGuards w.run.π split tracks (V.msgBound x) w.publicFields
      w.oldKeys.1 w.oldKeys.2.1 w.oldKeys.2.2 b) :
    let rank := (w.run.literalForestNodeEquiv (w.root,w.node)).val
    let first := w.root.val*cczDistillationNodes depth
    let keys := Function.update w.keys w.root (Function.update (w.keys w.root) (.inr w.node) l)
    ∃ last, w.run.stateAt split tracks start (V.msgBound x) w.nextTranscript = some last ∧
      cczStateMembers first last.verifierState w.node = w.member w.root w.node ∧
      w.nativeLayout.liveTreePad w.layout.keyDigits last ∘ w.node.retainedPacket (w.member w.root) = l ∧
      w.run.OriginalCCZForestFrontier w.layout w.jobs w.member keys (rank+1) last := by
  intro rank first keys
  rw [hKey] at hGuard
  have hg := (originalNodeTapeGuards_retainedTape w.run.π split tracks (V.msgBound x) w.publicFields b q s d r i l).mp hGuard
  have hState : w.run.stateAt split tracks start (V.msgBound x) (w.nextTranscript.take (start+rank*Rounds)) = some w.seed :=
    w.nextTranscript_prefix.symm ▸ w.state
  obtain ⟨last,hLast,hMember,hLive,hFrontier⟩ := w.run.originalNodeRetainedWitness w.layout w.jobs w.roster
    split tracks start (V.msgBound x) w.nextTranscript w.root w.node w.member w.keys w.seed w.publicFields b.1 b.2
    q s d r i l hUse hSyn hBell w.nextTranscript_length.ge hState w.frontier w.nextTranscript_clipped hPick hKey hg.1 hg.2.1 hg.2.2
  rw [← w.nextTranscript_length,List.take_length] at hLast
  exact ⟨last,hLast,hMember,hLive,hFrontier⟩

end QSampVerif.TriorthogonalCCZ.OriginalCCZNodeRealization


