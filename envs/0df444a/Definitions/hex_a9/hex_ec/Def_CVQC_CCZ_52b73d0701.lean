-- Prove2me | Definitions.hex_a9.hex_ec.Def_CVQC_CCZ_52b73d0701
-- name    : CVQC_CCZ_52b73d0701
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:36:56.172406+00:00
-- url     : https://prove2.me/theorems/a9ecae53-6869-5f4c-813f-b8d3403bac7a
-- title:
--   CCZ Original Boundary Suffix
-- statement:
--   - **CCZ Original Boundary Suffix.** Read an effective original pad from the current state of the literal CCZ ledger.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZOriginalBoundarySuffix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalBoundarySuffix.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalBoundarySuffix.lean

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

import Definitions.hex_de.hex_b8.Def_CVQC_CCZ_9b7381f58f



set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10100
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ}
private abbrev Rounds := cczDistillationNodeRounds
private abbrev Roots (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

/-- Read an effective original pad from the current state of the literal CCZ ledger. -/
def ledgerLivePad (R : NativeCCZRun v depth ambient) (state : NativeCCZKeyState v)
    (j : Roots R) (p : CCZTreePacket depth) : Pad (Positions v) :=
  (R.rootAt j).layout.liveTreePad (R.rootAt j).keyDigits state p

theorem ledgerLivePad_eq (R : NativeCCZRun v depth ambient) (state : NativeCCZKeyState v)
    (j : Roots R) (p : CCZTreePacket depth) :
    R.ledgerLivePad state j p = (state.pads[R.ledgerPadSlot (j,p)]?.getD none).getD (R.ledgerFallback (R.ledgerPadSlot (j,p))) := by
  rw [R.ledgerFallback_packet]
  rfl

namespace SuffixGeometryEq

variable {R T : NativeCCZRun v depth ambient} (h : R.SuffixGeometryEq T)

/-- The same root position in the paired original controller. -/
def otherRoot (j : Roots R) : Roots T :=
  Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) h.jobs) j

theorem ledgerPadSlot_eq (j : Roots R) (p : CCZTreePacket depth) :
    R.ledgerPadSlot (j,p) = T.ledgerPadSlot (h.otherRoot j,p) := by
  have he : (R.rootAt j).layout.place = (T.rootAt (h.otherRoot j)).layout.place :=
    h.place j.val j.isLt (h.otherRoot j).isLt
  exact congrArg (fun a : CCZTreePacket depth × Fin (3*7^v) ↪ Fin ambient => (a (p,⟨0,by positivity⟩)).val) he

theorem ledgerLivePad_eq {slots : Set ℕ} {s t : NativeCCZKeyState v}
    (hp : CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback s t)
    (j : Roots R) (p : CCZTreePacket depth) (hSlot : R.ledgerPadSlot (j,p) ∈ slots) :
    R.ledgerLivePad s j p = T.ledgerLivePad t (h.otherRoot j) p := by
  rw [R.ledgerLivePad_eq,T.ledgerLivePad_eq,← h.ledgerPadSlot_eq j p]
  exact hp.live _ hSlot

/-- Equality of the actual retained live keys and unopened future supplies gives full
agreement on the exact boundary slots used by the remaining original forest. -/
theorem boundaryPadAgreement (past : ℕ) (s t : NativeCCZKeyState v)
    (hSize : s.pads.length = t.pads.length) (hControl : s.controls = t.controls) :
    let old (j : Roots R) : CCZPublicMembers depth := cczStateMembers (j.val*cczDistillationNodes depth) s.verifierState
    (∀ (j : Roots R) (p : MagicSource depth), p ∈ cczLiveSources (R.originalCCZTreePrefix past j) → ∀ r,
        R.ledgerLivePad s j (p.packet (old j) r) = T.ledgerLivePad t (h.otherRoot j) (p.packet (old j) r)) →
    (∀ (j : Roots R) (n : CCZTreeNode depth), n ∉ R.originalCCZTreePrefix past j → ∀ p : CCZNodeAuxPacket,
        R.ledgerLivePad s j (.inr (n,p)) = T.ledgerLivePad t (h.otherRoot j) (.inr (n,p))) →
    CCZEffectivePadAgreement (R.boundaryPadSlots past old) R.ledgerFallback T.ledgerFallback s t := by
  intro old hLive hFresh
  refine ⟨hSize,hControl,?_⟩
  have hPair (j : Roots R) (p : CCZTreePacket depth) (he : R.ledgerLivePad s j p = T.ledgerLivePad t (h.otherRoot j) p) :
      (s.pads[R.ledgerPadSlot (j,p)]?.getD none).getD (R.ledgerFallback (R.ledgerPadSlot (j,p))) =
      (t.pads[R.ledgerPadSlot (j,p)]?.getD none).getD (T.ledgerFallback (R.ledgerPadSlot (j,p))) := by
    have hLeft := R.ledgerLivePad_eq s j p
    have hRight := T.ledgerLivePad_eq t (h.otherRoot j) p
    rw [← h.ledgerPadSlot_eq j p] at hRight
    exact hLeft.symm.trans (he.trans hRight)
  intro slot hMem
  rcases hMem with hAlready | hFuture
  · obtain ⟨j,p,r,hp,rfl⟩ := hAlready
    exact hPair j (p.packet (old j) r) (hLive j p hp r)
  · obtain ⟨j,node,hNode,member,hMember,p,hp,rfl⟩ := hFuture
    let P := R.rootAt j
    let Q := T.rootAt (h.otherRoot j)
    have he := liveTreePad_agree_of_frontier P.layout Q.layout P.keyDigits Q.keyDigits s t
      (R.originalCCZTreePrefix past j) (old j) member hMember (hLive j) (hFresh j) node hNode p hp
    exact hPair j p he

include h in
/-- Two admitted original boundaries with the same effective live frontier and future supplies
have the same strict suffix guards and preserve the exact live state needed by the target. -/
theorem stateAt_boundary (past count cap offset : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (left right : Transcript) (s t : NativeCCZKeyState v) :
    let begin := past*Rounds
    let old (j : Roots R) : CCZPublicMembers depth := cczStateMembers (j.val*cczDistillationNodes depth) s.verifierState
    offset+(begin+count) ≤ left.length → offset+(begin+count) ≤ right.length → begin+count ≤ R.horizon →
    R.stateAt split tracks offset cap (left.take (offset+begin)) = some s →
    T.stateAt split tracks offset cap (right.take (offset+begin)) = some t →
    CCZEffectivePadAgreement (R.boundaryPadSlots past old) R.ledgerFallback T.ledgerFallback s t →
    (∀ k, begin ≤ k → k < begin+count →
      ((((left[offset+k]?).map Prod.snd).getD []).take cap) = ((((right[offset+k]?).map Prod.snd).getD []).take cap)) →
    Option.Rel (CCZEffectivePadAgreement (R.boundaryPadSlots past old) R.ledgerFallback T.ledgerFallback)
      (R.stateAt split tracks offset cap (left.take (offset+(begin+count))))
      (T.stateAt split tracks offset cap (right.take (offset+(begin+count)))) := by
  intro begin old hLeft hRight hHorizon hs ht hp hRaw
  refine h.stateAt_on_scope offset cap begin count split tracks left right hLeft hRight hHorizon s t hs ht hp hRaw ?_
  intro k hk hEnd a ha
  exact R.boundaryPadSlots_coversRound past k cap offset split tracks left s a (by omega) hk hs ha

/-- Read the same live original target magic packets from the two terminal controllers. -/
theorem targetRootPad_boundary {past : ℕ} {old : Roots R → CCZPublicMembers depth}
    {s t : NativeCCZKeyState v} (hp : CCZEffectivePadAgreement (R.boundaryPadSlots past old) R.ledgerFallback T.ledgerFallback s t)
    (j : Roots R) (hDepth : 0 < depth)
    (hMember : ∀ n ∈ R.originalCCZTreePrefix past j,
      cczStateMembers (j.val*cczDistillationNodes depth) s.verifierState n = old j n) (r : Fin 3) :
    let root := cczTreeRoot hDepth
    let first := j.val*cczDistillationNodes depth
    R.ledgerLivePad s j (root.retainedPacket (cczStateMembers first s.verifierState) r) =
      T.ledgerLivePad t (h.otherRoot j) (root.retainedPacket (cczStateMembers first t.verifierState) r) := by
  intro root first
  rw [← hp.members depth first]
  exact h.ledgerLivePad_eq hp j _ (R.boundaryPadSlots_targetRoot past old j hDepth (cczStateMembers first s.verifierState) hMember r)

end SuffixGeometryEq
end
end QSampVerif.TriorthogonalCCZ.NativeCCZRun


