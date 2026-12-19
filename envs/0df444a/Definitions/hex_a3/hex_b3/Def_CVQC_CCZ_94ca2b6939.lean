-- Prove2me | Definitions.hex_a3.hex_b3.Def_CVQC_CCZ_94ca2b6939
-- name    : CVQC_CCZ_94ca2b6939
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:38:34.962906+00:00
-- url     : https://prove2.me/theorems/a3b3d283-5e9d-5d40-80be-667a70683815
-- title:
--   CCZ Original Control Suffix
-- statement:
--   - **CCZ Original Control Suffix.** Effective original suffix keys and physical member records agree; only entries already consumed by prior nodes have their private bit erased.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZOriginalControlSuffix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalControlSuffix.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalControlSuffix.lean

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

import Definitions.hex_a9.hex_ec.Def_CVQC_CCZ_52b73d0701
import Definitions.hex_24.hex_e0.Def_CVQC_CCZ_82667fa513
import Definitions.hex_5f.hex_24.Def_CVQC_CCZ_6a92a83097



set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 9500

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection NativeFixedTranscript

variable {v depth ambient : ℕ}

namespace NativeCCZRun

private abbrev Rounds := cczDistillationNodeRounds

/-- Effective original suffix keys and physical member records agree;
only entries already consumed by prior nodes have their private bit erased. -/
def OriginalBoundaryAgreement (R T : NativeCCZRun v depth ambient) (past : ℕ) (slots : Set ℕ)
    (s t : NativeCCZKeyState v) : Prop :=
  CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback
    (s.forgetPrivateBefore (42*past)) (t.forgetPrivateBefore (42*past))

theorem OriginalBoundaryAgreement.members {R T : NativeCCZRun v depth ambient} {past : ℕ} {slots : Set ℕ}
    {s t : NativeCCZKeyState v} (h : R.OriginalBoundaryAgreement T past slots s t) (first : ℕ) :
    cczStateMembers (depth := depth) first s.verifierState = cczStateMembers first t.verifierState := by
  exact (s.forgetPrivateBefore_members (42*past) first).symm.trans
    ((CCZEffectivePadAgreement.members h depth first).trans (t.forgetPrivateBefore_members (42*past) first))

private theorem optionRel_of_mapped {A B C D : Type*} {l : Option A} {r : Option B}
    (f : A → C) (g : B → D) (p : C → D → Prop) (h : Option.Rel p (l.map f) (r.map g)) :
    Option.Rel (fun a b => p (f a) (g b)) l r := by
  cases l <;> cases r <;> cases h
  · exact Option.Rel.none
  · exact Option.Rel.some (by assumption)

namespace SuffixGeometryOn

variable {R T : NativeCCZRun v depth ambient} {past : ℕ} (h : R.SuffixGeometryOn T (past*Rounds))

include h in
theorem advance_on_boundary {slots : Set ℕ} (k : ℕ) (hk : past*Rounds ≤ k)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (raw : Str)
    (s t : NativeCCZKeyState v) (hp : R.OriginalBoundaryAgreement T past slots s t) (hc : R.coversRoundPadSlots slots k s) :
    Option.Rel (R.OriginalBoundaryAgreement T past slots) (R.advance split tracks k raw s) (T.advance split tracks k raw t) := by
  have hc' : R.coversRoundPadSlots slots k (s.forgetPrivateBefore (42*past)) := by
    intro hClock
    dsimp only
    rw [s.forgetPrivateBefore_members]
    exact hc hClock
  have ht := h.advance_on_scope split tracks k hk raw _ _ hp hc'
  rw [← R.advance_forgetPrivateBefore past k hk,← T.advance_forgetPrivateBefore past k hk] at ht
  exact optionRel_of_mapped (NativeCCZKeyState.forgetPrivateBefore (42*past))
    (NativeCCZKeyState.forgetPrivateBefore (42*past)) (CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback) ht

include h in
theorem command_on_boundary {slots : Set ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (k gates reports : ℕ)
    (hr : k < R.horizon) (ht : k < T.horizon) (s t : NativeCCZKeyState v)
    (hp : R.OriginalBoundaryAgreement T past slots s t) :
    R.command split tracks k gates reports hr s = T.command split tracks k gates reports ht t := by
  rw [← R.command_forgetPrivateBefore (42*past),← T.command_forgetPrivateBefore (42*past)]
  exact h.command split tracks k gates reports hr ht _ _ hp

/-- The same original root ordinal in the two physical ledgers. -/
def otherRoot (j : Fin (cczRootJobIndices R.jobs).length) : Fin (cczRootJobIndices T.jobs).length :=
  Fin.cast (congrArg (fun jobs => (cczRootJobIndices jobs).length) h.jobs) j

theorem ledgerPadSlot_eq (j : Fin (cczRootJobIndices R.jobs).length) (p : CCZTreePacket depth) :
    R.ledgerPadSlot (j,p) = T.ledgerPadSlot (h.otherRoot j,p) := by
  have he : (R.rootAt j).layout.place = (T.rootAt (h.otherRoot j)).layout.place :=
    h.place j.val j.isLt (h.otherRoot j).isLt
  exact congrArg (fun a : CCZTreePacket depth × Fin (3*7^v) ↪ Fin ambient => (a (p,⟨0,by positivity⟩)).val) he

theorem ledgerLivePad_eq {slots : Set ℕ} {s t : NativeCCZKeyState v}
    (hp : R.OriginalBoundaryAgreement T past slots s t)
    (j : Fin (cczRootJobIndices R.jobs).length) (p : CCZTreePacket depth) (hSlot : R.ledgerPadSlot (j,p) ∈ slots) :
    R.ledgerLivePad s j p = T.ledgerLivePad t (h.otherRoot j) p := by
  rw [R.ledgerLivePad_eq,T.ledgerLivePad_eq,← h.ledgerPadSlot_eq j p]
  exact (show CCZEffectivePadAgreement slots R.ledgerFallback T.ledgerFallback
    (s.forgetPrivateBefore (42*past)) (t.forgetPrivateBefore (42*past)) from hp).live _ hSlot

/-- The live frontier and unconsumed supplies determine all the paired
key reads of the original continuation. -/
theorem boundaryAgreement_of_live (s t : NativeCCZKeyState v)
    (hSize : s.pads.length = t.pads.length)
    (hControl : (s.forgetPrivateBefore (42*past)).controls = (t.forgetPrivateBefore (42*past)).controls) :
    let old (j : Fin (cczRootJobIndices R.jobs).length) : CCZPublicMembers depth :=
      cczStateMembers (j.val*cczDistillationNodes depth) s.verifierState
    (∀ j p, p ∈ cczLiveSources (R.originalCCZTreePrefix past j) → ∀ r,
        R.ledgerLivePad s j (p.packet (old j) r) = T.ledgerLivePad t (h.otherRoot j) (p.packet (old j) r)) →
    (∀ j n, n ∉ R.originalCCZTreePrefix past j → ∀ p : CCZNodeAuxPacket,
        R.ledgerLivePad s j (.inr (n,p)) = T.ledgerLivePad t (h.otherRoot j) (.inr (n,p))) →
    R.OriginalBoundaryAgreement T past (R.boundaryPadSlots past old) s t := by
  intro old hLive hFresh
  refine ⟨hSize,hControl,?_⟩
  have hPair (j : Fin (cczRootJobIndices R.jobs).length) (p : CCZTreePacket depth)
      (he : R.ledgerLivePad s j p = T.ledgerLivePad t (h.otherRoot j) p) :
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
    have he := CCZGlobalPreparationLayout.liveTreePad_agree_of_frontier P.layout Q.layout P.keyDigits Q.keyDigits s t
      (R.originalCCZTreePrefix past j) (old j) member hMember (hLive j) (hFresh j) node hNode p hp
    exact hPair j p he

/-- The target reads the same retained original magic packet in a
paired suffix whose consumed private controls have been forgotten. -/
theorem targetRootPad_boundary {old : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers depth}
    {s t : NativeCCZKeyState v} (hp : R.OriginalBoundaryAgreement T past (R.boundaryPadSlots past old) s t)
    (j : Fin (cczRootJobIndices R.jobs).length) (hDepth : 0 < depth)
    (hMember : ∀ n ∈ R.originalCCZTreePrefix past j,
      cczStateMembers (j.val*cczDistillationNodes depth) s.verifierState n = old j n) (r : Fin 3) :
    let root := cczTreeRoot hDepth
    let first := j.val*cczDistillationNodes depth
    R.ledgerLivePad s j (root.retainedPacket (cczStateMembers first s.verifierState) r) =
      T.ledgerLivePad t (h.otherRoot j) (root.retainedPacket (cczStateMembers first t.verifierState) r) := by
  intro root first
  rw [← hp.members first]
  exact h.ledgerLivePad_eq hp j _ (R.boundaryPadSlots_targetRoot past old j hDepth (cczStateMembers first s.verifierState) hMember r)

include h in
/-- The original clipped suffix sees only residual live pads, original
selected members and the private controls of unfinished nodes. -/
theorem stateAt_boundary (count cap offset : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (left right : Transcript) (s t : NativeCCZKeyState v) :
    let begin := past*Rounds
    let old (j : Fin (cczRootJobIndices R.jobs).length) : CCZPublicMembers depth :=
      cczStateMembers (j.val*cczDistillationNodes depth) s.verifierState
    let scope := R.boundaryPadSlots past old
    offset+(begin+count) ≤ left.length → offset+(begin+count) ≤ right.length → begin+count ≤ R.horizon →
    R.stateAt split tracks offset cap (left.take (offset+begin)) = some s →
    T.stateAt split tracks offset cap (right.take (offset+begin)) = some t →
    R.OriginalBoundaryAgreement T past scope s t →
    (∀ k, begin ≤ k → k < begin+count →
      ((((left[offset+k]?).map Prod.snd).getD []).take cap) = ((((right[offset+k]?).map Prod.snd).getD []).take cap)) →
    Option.Rel (R.OriginalBoundaryAgreement T past scope)
      (R.stateAt split tracks offset cap (left.take (offset+(begin+count))))
      (T.stateAt split tracks offset cap (right.take (offset+(begin+count)))) := by
  intro begin old scope hLeft hRight hHorizon hs ht hp hRaw
  refine stateAt_related _ h.horizon offset cap begin count split tracks left right hLeft hRight hHorizon s t hs ht hp hRaw ?_
  intro k hk hEnd a b ha hn raw
  exact h.advance_on_boundary k hk split tracks raw a b hn
    (R.boundaryPadSlots_coversRound past k cap offset split tracks left s a (by omega) hk hs ha)

end SuffixGeometryOn
end NativeCCZRun
end QSampVerif.TriorthogonalCCZ


