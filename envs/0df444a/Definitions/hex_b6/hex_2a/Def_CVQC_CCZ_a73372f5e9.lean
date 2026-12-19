-- Prove2me | Definitions.hex_b6.hex_2a.Def_CVQC_CCZ_a73372f5e9
-- name    : CVQC_CCZ_a73372f5e9
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:04:39.695726+00:00
-- url     : https://prove2.me/theorems/b62a9348-a14f-5a83-ab65-1236963aea9a
-- title:
--   CCZ Native Original Decoder Accepted
-- statement:
--   - **CCZ Native Original Decoder Accepted.** A successful original decoder frame gives strict Bell labels on the exact original independent input pads of all eleven measurements.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalDecoderAccepted](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderAccepted.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderAccepted.lean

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

import Definitions.hex_fb.hex_45.Def_CVQC_CCZ_270b2e02ec
import Definitions.hex_b3.hex_42.Def_CVQC_CCZ_c17d5a9439
import Definitions.hex_47.hex_a6.Def_CVQC_CCZ_cf980ba0ab



set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical

/-- A successful original decoder frame gives strict Bell labels on
the exact original independent input pads of all eleven measurements. -/
theorem decoderFramePrefix_decodeAll {v : ℕ} (π : Equiv.Perm (Positions v)) (fresh : DecoderPairKeys v)
    (raw : Fin 11 → BellRecord v) (keys : RegisterKeys v 42) (z : RegisterKeys v 42 × ℂ)
    (h : decoderFramePrefix π fresh raw keys 11 = some z) :
    ∃ decoded : Fin 11 → BellLabel, ∀ g, decodeBell v π (keys (decoderHData g)) (fresh g).1 (raw g) = some (decoded g) := by
  let replay := decoderFramePrefix π fresh raw keys
  have next (g : Fin 11) : replay g.succ = (replay g.castSucc).bind (decoderFrameStep π fresh raw g) := by
    unfold replay decoderFramePrefix
    rw [Fin.induction_succ]
  have hAt (j : Fin 12) : ∃ q, replay j = some q := by
    induction j using Fin.reverseInduction with
    | last => exact ⟨z,h⟩
    | cast g ih =>
      obtain ⟨q,hq⟩ := ih
      rw [next] at hq
      exact ⟨(Option.bind_eq_some_iff.mp hq).choose,(Option.bind_eq_some_iff.mp hq).choose_spec.1⟩
  have accepted (g : Fin 11) : ∃ b, decodeBell v π (keys (decoderHData g)) (fresh g).1 (raw g) = some b := by
    obtain ⟨q,hq⟩ := hAt g.succ
    rw [next] at hq
    obtain ⟨p,hp,hStep⟩ := Option.bind_eq_some_iff.mp hq
    have hData : p.1 (decoderHData g) = keys (decoderHData g) := decoderFramePrefix_pending π fresh raw keys g.castSucc p hp g le_rfl
    unfold decoderFrameStep at hStep
    dsimp only at hStep
    rw [hData] at hStep
    exact ⟨(Option.bind_eq_some_iff.mp hStep).choose,(Option.bind_eq_some_iff.mp hStep).choose_spec.1⟩
  choose decoded hDecoded using accepted
  exact ⟨decoded,hDecoded⟩

/-- Every real accepted original decoder tail realizes exactly a
strict native Bell word path on the original initial data and fresh
input pads, keeping the decoder's actual final authenticated outputs. -/
theorem CCZGlobalPreparationLayout.literalDecoderReplay_passesOriginal {v depth ambient : ℕ}
    {before after : List PreparationTreeKind} (P : CCZGlobalPreparationLayout v depth ambient before after)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (node : CCZTreeNode depth) (first : ℕ)
    (π : Equiv.Perm (Positions v)) (orders : List Bool) (digits : ∀ w ∈ P.keys, w.length ≤ 2)
    (cap : ℕ) (F : NativePacketPathFields ambient) (s t : NativeCCZKeyState v) (hLen : s.pads.length = ambient)
    (keys : RegisterKeys v 42) (fresh : DecoderPairKeys v)
    (hInput : ∀ j, P.liveTreePad digits s (node.decoderWorkingPackets (cczStateMembers first s.verifierState) 0 j) = keys j)
    (hFresh : ∀ (g : Fin 11) (r : Fin 2), P.liveTreePad digits s (.inr (node,CCZNodeAuxPacket.decoderH g r)) =
      if r = 0 then (fresh g).1 else (fresh g).2)
    (hAccepted : P.literalDecoderReplayPrefix split tracks node first π orders digits
      (fun g => (List.ofFn (F.raw g)).take cap) s 11 = some t) :
    let p (g : Fin 11) := (keys (decoderHData g),(fresh g).1)
    let raw (g : Fin 11) := originalDecoderClippedBell v cap (F.raw g)
    ∃ (decoded : Fin 11 → BellLabel) (z : RegisterKeys v 42 × ℂ),
      (originalDecoderLiteralReadPath cap F π decoded).passes 0 11 (originalDecoderPadTape v p) ∧
      decoderFramePrefix π fresh raw keys 11 = some z ∧ t.controls = s.controls ∧
      ∀ j, P.liveTreePad digits t (node.decoderWorkingPackets (cczStateMembers first t.verifierState) 11 j) = z.1 j := by
  intro p raw
  obtain ⟨hWidth,z,hFrame,hControl,hKept,_⟩ := P.literalDecoderReplayPrefix_recoverFrame split tracks node first π orders
    digits (fun g => (List.ofFn (F.raw g)).take cap) s t hLen fresh keys hInput hFresh hAccepted
  obtain ⟨decoded,hDecoded⟩ := decoderFramePrefix_decodeAll π fresh raw keys z hFrame
  refine ⟨decoded,z,?_,hFrame,hControl,hKept⟩
  apply (originalDecoderLiteralReadPath_passes cap F π decoded p).2
  exact fun g => ⟨hWidth g,hDecoded g⟩

end QSampVerif.TriorthogonalCCZ


