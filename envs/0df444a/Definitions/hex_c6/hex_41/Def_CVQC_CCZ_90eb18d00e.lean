-- Prove2me | Definitions.hex_c6.hex_41.Def_CVQC_CCZ_90eb18d00e
-- name    : CVQC_CCZ_90eb18d00e
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:34:24.918762+00:00
-- url     : https://prove2.me/theorems/c641f7e9-9636-59b1-82af-65dd9ce69e55
-- title:
--   CCZ Original Retained Witness
-- statement:
--   - **CCZ Original Retained Witness.** Keeping the three strict original read histories fixed, every inverse pad choice that realizes the incoming original frontier gives an admitted physical next boundary with its prescribed survivor key.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZOriginalRetainedWitness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalRetainedWitness.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalRetainedWitness.lean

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

import Definitions.hex_72.hex_9b.Def_CVQC_CCZ_181f228003
import Definitions.hex_64.hex_16.Def_CVQC_CCZ_904263431f



set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 9600
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev Use (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v)) × NativeMeasuredWord (36*(3*7^v))
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)

attribute [local irreducible] originalNodeRetainedTapeEquiv originalNodeUsePads originalNodeSyndromeKeys

/-- Keeping the three strict original read histories fixed, every
inverse pad choice that realizes the incoming original frontier gives
an admitted physical next boundary with its prescribed survivor key. -/
theorem originalNodeRetainedWitness {v depth ambient lam n reports : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (start cap : ℕ)
    (τ : Transcript) (j : Roots R) (node : CCZTreeNode depth)
    (member : Roots R → CCZPublicMembers depth) (keys : Roots R → MagicSource depth → RegisterKeys v 3)
    (seed : NativeCCZKeyState v) (F : NativePacketPathFields n)
    (b : Fin 14 → UseDecodedRecord) (bell : Fin 11 → BellLabel)
    (u : Use v) (s : Syn v) (d : OriginalDecoderPauliTape v) (r : Lower v) (i : Inactive v) (l : RegisterKeys v 3)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports) :
    let rank := (R.literalForestNodeEquiv (j,node)).val
    let first := j.val*cczDistillationNodes depth
    let P := R.originalCCZReplayBlock B hJobs j
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) B.keyDigits
    let child (a : Fin 14) := keys j (node.childSource a)
    let old := (originalNodeUsePads node (member j) tracks K child,originalNodeCheckKeys K,originalNodeDecoderKeys K)
    let ord (a : Fin 14) (g : Fin 3) := R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) a g) false
    let E := originalNodeRetainedTapeEquiv R.π split tracks b bell
    let newKeys := Function.update keys j (Function.update (keys j) (.inr node) l)
    start+(rank+1)*Rounds ≤ τ.length →
    R.stateAt split tracks start cap (τ.take (start+rank*Rounds)) = some seed →
    R.OriginalCCZForestFrontier B hJobs member keys rank seed →
    (∀ k : Fin Rounds, R.acceptedNodeClippedReplies start cap τ j node k = (List.ofFn (F.raw k.val)).take cap) →
    (∀ a, member j node a = orderedNativeUseMembers (useDecodedBit (b a).2.2) (ord a)) →
    old = E.symm (u,s,d,r,i,l) →
    (nativeCCZOriginalLayerReadPath cap (originalNodeFieldSuffix F 1) R.π split tracks b).passes 0 (14*10) u →
    (36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length ∧
      zeroSyndromeAccepted v R.π ((nativeOriginalSyndromeMaskEquiv v).symm s)
        (nativeOriginalSyndromeWord v (nativeOriginalSyndromeSelector v cap (F.raw 141)))) →
    (originalDecoderLiteralReadPath cap (originalNodeFieldSuffix F 143) R.π bell).passes 0 11 d →
    ∃ last, R.stateAt split tracks start cap (τ.take (start+(rank+1)*Rounds)) = some last ∧
      cczStateMembers first last.verifierState node = member j node ∧
      P.liveTreePad B.keyDigits last ∘ node.retainedPacket (member j) = l ∧
      R.OriginalCCZForestFrontier B hJobs member newKeys (rank+1) last := by
  intro rank first P K child old ord E newKeys hLength hSeed hFrontier hRaw hMember hKey hUsePass hSyndrome hBellPass
  have hRead : E old = (u,s,d,r,i,l) := by rw [hKey,E.apply_symm_apply]
  have hGuards : originalNodeTapeGuards R.π split tracks cap F old.1 old.2.1 old.2.2 (b,bell) := by
    rw [hKey]
    exact (originalNodeTapeGuards_retainedTape R.π split tracks cap F (b,bell) u s d r i l).mpr
      ⟨hUsePass,hSyndrome,hBellPass⟩
  obtain ⟨last,hLast,hSelected,hRetain⟩ := R.stateAt_literalPreparedNode_of_guards B hJobs hRoster split tracks start cap
    τ j node member keys seed F b bell hUse hSyn hBell hLength hSeed hFrontier hRaw hMember hGuards
  have he : (E old).2.2.2.2.2 = l := by rw [hRead]
  have hPad : P.liveTreePad B.keyDigits last ∘ node.retainedPacket (member j) = l := hRetain.trans he
  refine ⟨last,hLast,hSelected,hPad,?_⟩
  have hNext := R.originalNodeAcceptedFrontier_next B hJobs hRoster split tracks start cap τ j node member keys seed last
    hLength hSeed hLast hFrontier hSelected
  let invariant (value : RegisterKeys v 3) := R.OriginalCCZForestFrontier B hJobs member
    (Function.update keys j (Function.update (keys j) (.inr node) value)) (rank+1) last
  exact Eq.mp (congrArg invariant hPad) hNext

end QSampVerif.TriorthogonalCCZ.NativeCCZRun


