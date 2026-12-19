-- Prove2me | Definitions.hex_81.hex_b5.Def_CVQC_CCZ_d3085255b0
-- name    : CVQC_CCZ_d3085255b0
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:16:42.854771+00:00
-- url     : https://prove2.me/theorems/81b51663-3b1e-523c-bfe5-256a82b2af8b
-- title:
--   CCZ Native Original Tail Weighted Cell
-- statement:
--   - **CCZ Native Original Tail Weighted Cell.** The exact original retired decoder contribution for one Fourier tape is the same as averaging its original inactive and lower pad keys. The physical dimension of all eleven Bell reads is explicit.
--   - **CCZ Original Live Round.** A packet's original physical pad is stored at the anchor of its authenticated block.
--   - **CCZ Native Original Retired Bell Mass.** Averaging the original final active key together with the retired inactive key gives the unchanged full retained Bell pad average.
--   - **CCZ Original Suffix Pad Slots.** The physical slot of an original Section 10 packet in the common global pad store.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalTailWeightedCell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalTailWeightedCell.lean), [Lem_QSampVerif_ProtocolCCZOriginalLiveRound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalLiveRound.lean), [Lem_QSampVerif_CCZNativeOriginalRetiredBellMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalRetiredBellMass.lean), [Lem_QSampVerif_ProtocolCCZOriginalSuffixPadSlots](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalSuffixPadSlots.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalTailWeightedCell.lean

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

import Definitions.hex_b7.hex_45.Def_CVQC_CCZ_fb74ae7957
import Definitions.hex_87.hex_97.Def_CVQC_CCZ_56db55f7e0
import Definitions.hex_62.hex_fc.Def_CVQC_CCZ_dc498d2dcb
import Definitions.hex_5a.hex_4b.Def_CVQC_CCZ_42fd6b5395
import Definitions.hex_af.hex_9e.Def_CVQC_CCZ_045fc34999
import Definitions.hex_05.hex_d6.Def_CVQC_CCZ_e029e75e6c
import Definitions.hex_7d.hex_20.Def_CVQC_CCZ_d5a2bc74b8


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalTailWeightedCell


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev cvqcPrivate1_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate1_Ret := P.OriginalDecoderRetainedBasis node member
private abbrev cvqcPrivate1_Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev cvqcPrivate1_Word (v : ℕ) := NativeMeasuredWord (cvqcPrivate1_Width v)
private abbrev cvqcPrivate1_InactiveReports (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate1_Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

private theorem cvqcPrivate1_sum_lower_cell {B L Y I : Type*} [Fintype L] [Fintype Y] [Fintype I]
    (c d : ℂ) (f : L → Y → I → Matrix B B ℂ) :
    c • ∑ l, d • ∑ y, ∑ i, f l y i = d • ∑ y, ∑ i, c • ∑ l, f l y i := by
  rw [← Finset.smul_sum,smul_comm c d,Finset.sum_comm,Finset.smul_sum]
  apply congrArg (d • ·)
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm,Finset.smul_sum]

/-- The exact original retired decoder contribution for one Fourier tape
is the same as averaging its original inactive and lower pad keys.
The physical dimension of all eleven Bell reads is explicit. -/
theorem originalNodeRetiredDecoderCell_weightedAverage {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (k : RegisterKeys v 3)
    (φ : (Fin 11 → BellRecord v) → P.cvqcPrivate1_Ret node member → ℂ) (G : Matrix (Qubits n) (P.cvqcPrivate1_Ret node member) ℂ) :
    let A := originalDecoderActiveBasis v (P.cvqcPrivate1_Ext node member)
    let L := P.originalDecoderActiveLowerBasis node member
    let U (l : cvqcPrivate1_Lower v) := P.originalDecoderExternalLowerPad node member π l
    let H (i : cvqcPrivate1_InactiveReports v) := discardedResourceResidual (G.submatrix id A.symm) i
    let H' (i : cvqcPrivate1_InactiveReports v) (l : SyndromeRetiredBank v) := discardedResourceResidual ((H i).submatrix id L.symm) l
    let m : ℕ → ℕ := fun _ => cvqcPrivate1_Width v
    let path := originalDecoderLiteralReadPath cap F π decoded
    let w i := path.select i (path.raw i)
    let test (i : ℕ) (_ : cvqcPrivate1_Word v) := path.accept i
    let Y := FutureUseOutcomes m w test 0 11
    let a (y : Y) := originalDecoderLiteralClearRow π cap F decoded (originalDecoderAbsolutePauliTape d) φ y
    let σ (y : Y) := P.originalDecoderNativeActiveRow node member π decoded k (a y)
    let τ (y : Y) := traceExtracted ((σ y).submatrix L.symm L.symm)
    (Fintype.card (cvqcPrivate1_Lower v) : ℂ)⁻¹ • ∑ l : cvqcPrivate1_Lower v,
      originalDecoderInactiveWeighted π cap F decoded d k φ (originalDecoderWithExternalReference G (U l)) =
      (Fintype.card (Fin 11 → cvqcPrivate1_Word v) : ℂ) • ∑ y : Y,
        ∑ i : cvqcPrivate1_InactiveReports v, ∑ l : SyndromeRetiredBank v, H' i l * τ y * (H' i l)ᴴ := by
  intro A L U H H' m path w test Y a σ τ
  let c := (Fintype.card (cvqcPrivate1_Lower v) : ℂ)⁻¹
  let b := (Fintype.card (Fin 11 → cvqcPrivate1_Word v) : ℂ)
  let W (l : cvqcPrivate1_Lower v) := (1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ U l
  let M (l : cvqcPrivate1_Lower v) (i : cvqcPrivate1_InactiveReports v) :=
    discardedResourceResidual ((originalDecoderWithExternalReference G (U l)).submatrix id A.symm) i
  let X (l : cvqcPrivate1_Lower v) := originalDecoderInactiveWeighted π cap F decoded d k φ
    (originalDecoderWithExternalReference G (U l))
  have hM (l : cvqcPrivate1_Lower v) (i : cvqcPrivate1_InactiveReports v) : M l i = H i * W l :=
    originalDecoderActiveResidual_rightReference (U l) G i
  have hX (l : cvqcPrivate1_Lower v) : X l = b • ∑ y : Y, ∑ i : cvqcPrivate1_InactiveReports v, M l i * σ y * (M l i)ᴴ := by
    refine (originalDecoderInactiveWeighted_expand (R := P.cvqcPrivate1_Ext node member) π cap F decoded d k φ
      (originalDecoderWithExternalReference G (U l))).trans ?_
    apply congrArg (b • ·)
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro i _
    unfold σ M originalDecoderNativeActiveRow
    apply decoderActiveDensity_conjInstances
  change c • (∑ l, X l) = _
  calc
    _ = c • ∑ l, b • ∑ y : Y, ∑ i : cvqcPrivate1_InactiveReports v, (H i*W l) * σ y * (H i*W l)ᴴ := by
      simp only [hX,hM]
    _ = b • ∑ y : Y, ∑ i : cvqcPrivate1_InactiveReports v, c • ∑ l, (H i*W l) * σ y * (H i*W l)ᴴ :=
      cvqcPrivate1_sum_lower_cell c b _
    _ = _ := by
      apply congrArg (b • ·)
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro i _
      exact P.originalDecoderExternalLowerPad_average node member π (H i) (σ y)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalLiveRound


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10300
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection
open scoped Classical

noncomputable section

namespace CCZEffectivePadAgreement

variable {v : ℕ} {slots : Set ℕ} {l r : ℕ → Pad (Positions v)} {s t : NativeCCZKeyState v}

theorem members (h : CCZEffectivePadAgreement slots l r s t) (depth first : ℕ) :
    cczStateMembers (depth := depth) first s.verifierState = cczStateMembers first t.verifierState := by
  unfold cczStateMembers NativeCCZVerifierState.member
  change (fun node i g => (s.controls[NativeCCZVerifierState.controlIndex (first+(cczTreeNodeOrdinal node).val) i g]?.getD []).getD 1 false) = _
  rw [h.controls]
  rfl

theorem privateControl (h : CCZEffectivePadAgreement slots l r s t) (node : ℕ) (i : Fin 14) (g : Fin 3) :
    s.verifierState.privateControl node i g = t.verifierState.privateControl node i g :=
  congrArg (fun cs : List Str => (cs[NativeCCZVerifierState.controlIndex node i g]?.getD []).getD 0 false) h.controls

end CCZEffectivePadAgreement

private theorem cvqcPrivate2_resolveUseAddress_live {depth : ℕ} (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (i : Fin 14) (q : CCZResolvedUsePacket) : node.resolveUseAddress member i q ∈ node.honestNodePackets member := by
  cases q with
  | inl r => exact node.useBank_mem_honestNodePackets member i (.inl r)
  | inr p => exact node.owned_mem_honestNodePackets member p

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P Q : CCZGlobalPreparationLayout v depth ambient before after)

/-- A packet's original physical pad is stored at the anchor of its authenticated block. -/
def packetPadSlot (a : CCZTreePacket depth) : ℕ := (P.place (a,⟨0,by positivity⟩)).val

theorem packetPadSlot_injective : Function.Injective P.packetPadSlot := by
  intro a b h
  exact congrArg Prod.fst (P.place.injective (Fin.ext h))

theorem packetPadSlot_eq_of_place (hPlace : P.place = Q.place) (a : CCZTreePacket depth) : P.packetPadSlot a = Q.packetPadSlot a :=
  congrArg (fun e : CCZTreePacket depth × Fin (3*7^v) ↪ Fin ambient => (e (a,⟨0,by positivity⟩)).val) hPlace

/-- An original node reads only the private order bits at its own fourteen ordered gadget banks. -/
theorem roundAdvance_eq_of_controlOrders
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (l r : List Bool)
    (digits : ∀ d ∈ P.keys,d.length ≤ 2) (k : Fin cczDistillationNodeRounds) (raw : Str) (s : NativeCCZKeyState v)
    (h : ∀ i g, l.getD (cczUseControlJob (firstNodeJob before node) i g) false =
      r.getD (cczUseControlJob (firstNodeJob before node) i g) false) :
    P.roundAdvance split tracks node first π l digits k raw s =
      P.roundAdvance split tracks node first π r digits k raw s := by
  unfold roundAdvance
  cases eq : cczDistillationRoundAt k with
  | use i stage => simp only [h i (cczUseControlGroup stage)]
  | outerEncoder | syndrome | outerDecoder | decoderH => rfl

/-- An actual original node round sees only the effective live incoming, fresh auxiliary and decoder keys.
Its output preserves agreement on the future pad slots even when consumed keys or fallback records differ. -/
theorem roundAdvance_effectiveAgreement {slots : Set ℕ} {fallbackL fallbackR : ℕ → Pad (Positions v)}
    (hPlace : P.place = Q.place) (hP : ∀ d ∈ P.keys,d.length ≤ 2) (hQ : ∀ d ∈ Q.keys,d.length ≤ 2)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (node : CCZTreeNode depth) (first : ℕ) (π : Equiv.Perm (Positions v)) (orders : List Bool)
    (k : Fin cczDistillationNodeRounds) (raw : Str) (s t : NativeCCZKeyState v)
    (h : CCZEffectivePadAgreement slots fallbackL fallbackR s t) :
    let member := cczStateMembers first s.verifierState
    (∀ a ∈ node.honestNodePackets member, P.packetPadSlot a ∈ slots) →
    (∀ a ∈ node.honestNodePackets member, P.originalPacketPad a hP = fallbackL (P.packetPadSlot a)) →
    (∀ a ∈ node.honestNodePackets member, Q.originalPacketPad a hQ = fallbackR (P.packetPadSlot a)) →
    Option.Rel (CCZEffectivePadAgreement slots fallbackL fallbackR)
      (P.roundAdvance split tracks node first π orders hP k raw s) (Q.roundAdvance split tracks node first π orders hQ k raw t) := by
  intro member hSlots hl hr
  have hMember : cczStateMembers first t.verifierState = member := (h.members depth first).symm
  let A {reads writes : ℕ} (r : Fin reads ↪ CCZTreePacket depth) (w : Fin writes ↪ CCZTreePacket depth) :=
    P.typedPacketContext r w hP
  let B {reads writes : ℕ} (r : Fin reads ↪ CCZTreePacket depth) (w : Fin writes ↪ CCZTreePacket depth) :=
    Q.typedPacketContext r w hQ
  let ok {n : ℕ} (r : Fin n ↪ CCZTreePacket depth) := ∀ i, r i ∈ node.honestNodePackets member
  have hRead {reads writes : ℕ} (r : Fin reads ↪ CCZTreePacket depth) (w : Fin writes ↪ CCZTreePacket depth) :
      (A r w).read = (B r w).read := congrArg (CCZTreeNode.placePackets r) hPlace
  have hWrite {reads writes : ℕ} (r : Fin reads ↪ CCZTreePacket depth) (w : Fin writes ↪ CCZTreePacket depth) :
      (A r w).write = (B r w).write := congrArg (CCZTreeNode.placePackets w) hPlace
  have hKeyRead {reads writes : ℕ} (r : Fin reads ↪ CCZTreePacket depth) (w : Fin writes ↪ CCZTreePacket depth)
      (hR : ok r) : (A r w).readKeys s = (B r w).readKeys t := by
    funext i
    rw [P.typedPacketContext_readKeys_at,Q.typedPacketContext_readKeys_at]
    unfold liveTreePad
    have hSlot : P.packetPadSlot (r i) = Q.packetPadSlot (r i) := P.packetPadSlot_eq_of_place Q hPlace _
    change (s.pads[P.packetPadSlot (r i)]?.getD none).getD (P.originalPacketPad (r i) hP) =
      (t.pads[Q.packetPadSlot (r i)]?.getD none).getD (Q.originalPacketPad (r i) hQ)
    rw [hl _ (hR i),hr _ (hR i),← hSlot]
    exact h.live _ (hSlots _ (hR i))
  have hStatic {reads writes : ℕ} (r : Fin reads ↪ CCZTreePacket depth) (w : Fin writes ↪ CCZTreePacket depth)
      (hR : ok r) (patch : RegisterKeys v reads → Option (RegisterKeys v writes)) :
      Option.Rel (CCZEffectivePadAgreement slots fallbackL fallbackR)
        ((A r w).applyPatch s (patch ((A r w).readKeys s)))
        ((B r w).applyPatch t (patch ((B r w).readKeys t))) := by
    rw [← hKeyRead r w hR]
    exact h.applyPatch (A r w) (B r w) (hWrite r w) _
  unfold roundAdvance
  dsimp only
  rw [hMember]
  cases hn : cczDistillationRoundAt k with
  | outerEncoder =>
    exact hStatic (cczEncoderPacket node) (cczEncoderPacket node) (node.encoder_mem_honestNodePackets member)
      (fun p => some (runThreeBlockCnotKeys outerEncoderGates p))
  | use i stage =>
    let r := node.readRole member split tracks i stage
    let w := (finCongr (cczUseWriteRoleCount_eq tracks i stage).symm).toEmbedding.trans (node.updateRole member tracks i stage)
    let g := cczUseControlGroup stage
    let abs := first+(cczTreeNodeOrdinal node).val
    let cell := NativeCCZVerifierState.controlIndex abs i g
    let bit := s.verifierState.privateControl abs i g
    let order := orders.getD (cczUseControlJob (firstNodeJob before node) i g) false
    have hR : ok r := fun j => cvqcPrivate2_resolveUseAddress_live node member i _
    have hW : ok w := fun j => cvqcPrivate2_resolveUseAddress_live node member i _
    have hb : t.verifierState.privateControl abs i g = bit := (h.privateControl abs i g).symm
    change Option.Rel (CCZEffectivePadAgreement slots fallbackL fallbackR)
      (nativeCCZUseAdvance split tracks π s raw bit order cell stage (A r w))
      (nativeCCZUseAdvance split tracks π t raw (t.verifierState.privateControl abs i g) order cell stage (B r w))
    rw [hb]
    apply nativeCCZUseAdvance_effectiveAgreement split tracks π stage (A r w) (B r w) s t raw bit order cell h (hRead r w) (hWrite r w)
    · exact fun j => hSlots _ (hR j)
    · exact fun j => hSlots _ (hW j)
    · exact fun j => hl _ (hR j)
    · intro j
      change Q.originalPacketPad (r j) hQ = fallbackR (Q.packetPadSlot (r j))
      rw [← P.packetPadSlot_eq_of_place Q hPlace]
      exact hr _ (hR j)
    · exact fun j => hl _ (hW j)
    · intro j
      change Q.originalPacketPad (w j) hQ = fallbackR (Q.packetPadSlot (w j))
      rw [← P.packetPadSlot_eq_of_place Q hPlace]
      exact hr _ (hW j)
  | syndrome =>
    exact hStatic (node.syndromePacket member) (node.decoderInputPacket member) (node.syndrome_mem_honestNodePackets member)
      (fun p => nativeCCZAuthenticatedSyndromeKeys π p raw)
  | outerDecoder =>
    exact hStatic (node.decoderInputPacket member) (node.decoderInputPacket member) (node.decoderInput_mem_honestNodePackets member)
      (fun p => some (runThreeBlockCnotKeys outerDecoderGates p))
  | decoderH j =>
    exact hStatic (cczDecoderHKeyPacket node member j) (cczDecoderHRecipient node j)
      (fun z => node.owned_mem_honestNodePackets member _) (fun p => nativeCCZAuthenticatedHKeys π p 0 1 (p 2) raw)

end CCZGlobalPreparationLayout
end
end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalRetiredBellMass


set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate3_BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev cvqcPrivate3_Word (v : ℕ) := NativeMeasuredWord (cvqcPrivate3_BellWidth v)
private abbrev cvqcPrivate3_InactiveKeys (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev cvqcPrivate3_InactiveReports (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate3_Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

private theorem cvqcPrivate3_trace_smul_realCast {A : Type*} [Fintype A] (r : ℝ) (M : Matrix A A ℂ) :
    (((r : ℂ) • M).trace).re = r * M.trace.re := by
  simp only [Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]

/-- Averaging the original final active key together with the retired
inactive key gives the unchanged full retained Bell pad average. -/
theorem originalDecoderInactiveWeighted_averageActive_trace {v n : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R] [Fintype O] (π : Equiv.Perm (Positions v)) (cap : ℕ)
    (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ) :
    (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹ * ∑ k : RegisterKeys v 3,
      (originalDecoderInactiveWeighted π cap F decoded d k φ G).trace.re =
    (Fintype.card (Fin 11 → cvqcPrivate3_Word v) : ℝ) * ((Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ *
      ∑ o : OriginalDecoderOutsidePads v, originalDecoderRetainedTrace π cap F decoded d φ G o) := by
  let E := originalDecoderFinalActivePadTape π decoded
  let value := originalDecoderRetainedTrace π cap F decoded d φ G
  let h := (Fintype.card (Fin 11 → cvqcPrivate3_Word v) : ℝ)
  let a := (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹
  let b := (Fintype.card (cvqcPrivate3_InactiveKeys v) : ℝ)⁻¹
  have hCard : a*b = (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ := by
    rw [Fintype.card_congr E,Fintype.card_prod,Nat.cast_mul,mul_inv_rev]
  have hTrace (k : RegisterKeys v 3) :
      (originalDecoderInactiveWeighted π cap F decoded d k φ G).trace.re =
        b * ∑ i : cvqcPrivate3_InactiveKeys v, h * value (E.symm (i,k)) := by
    unfold originalDecoderInactiveWeighted
    simp only [← Complex.ofReal_natCast,← Complex.ofReal_inv,cvqcPrivate3_trace_smul_realCast,
      Matrix.trace_sum,Complex.re_sum]
    rfl
  simp only [hTrace]
  change a * (∑ k : RegisterKeys v 3, b * ∑ i : cvqcPrivate3_InactiveKeys v, h * value (E.symm (i,k))) = _
  calc
    _ = h * ((a*b) * ∑ k : RegisterKeys v 3, ∑ i : cvqcPrivate3_InactiveKeys v, value (E.symm (i,k))) := by
      simp only [← Finset.mul_sum]
      ring
    _ = h * ((a*b) * ∑ o : OriginalDecoderOutsidePads v, value o) := by
      rw [Finset.sum_comm,← Fintype.sum_prod_type (fun x => value (E.symm x)),E.symm.sum_comp]
    _ = _ := by rw [hCard]

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate3_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate3_Ret := P.OriginalDecoderRetainedBasis node member

/-- One fixed-syndrome and fixed-Bell-Fourier contribution to the
original arbitrary node density, on the two physical retired charts. -/
noncomputable def originalNodeRetiredBellCell {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (k : RegisterKeys v 3)
    (φ : (Fin 11 → BellRecord v) → P.cvqcPrivate3_Ret node member → ℂ) (G : Matrix (Qubits n) (P.cvqcPrivate3_Ret node member) ℂ) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  let A := originalDecoderActiveBasis v (P.cvqcPrivate3_Ext node member)
  let L := P.originalDecoderActiveLowerBasis node member
  let H (i : cvqcPrivate3_InactiveReports v) := discardedResourceResidual (G.submatrix id A.symm) i
  let H' (i : cvqcPrivate3_InactiveReports v) (l : SyndromeRetiredBank v) := discardedResourceResidual ((H i).submatrix id L.symm) l
  ∑ y : OriginalDecoderLabelOutcomes π cap F decoded,
    let a := originalDecoderLiteralClearRow π cap F decoded (originalDecoderAbsolutePauliTape d) φ y
    let σ := P.originalDecoderNativeActiveRow node member π decoded k a
    let τ := traceExtracted (σ.submatrix L.symm L.symm)
    ∑ i : cvqcPrivate3_InactiveReports v, ∑ l : SyndromeRetiredBank v, H' i l * τ * (H' i l)ᴴ

/-- After averaging its original active parent key, the exact physical
retired cell pays the full uniform lower and retained Bell charge. -/
theorem originalNodeRetiredBellCell_averageActive_trace {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v)
    (φ : (Fin 11 → BellRecord v) → P.cvqcPrivate3_Ret node member → ℂ) (G : Matrix (Qubits n) (P.cvqcPrivate3_Ret node member) ℂ) :
    (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹ * ∑ k : RegisterKeys v 3,
      (P.originalNodeRetiredBellCell node member π cap F decoded d k φ G).trace.re =
    (Fintype.card (cvqcPrivate3_Lower v) : ℝ)⁻¹ * ∑ l : cvqcPrivate3_Lower v,
      (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ * ∑ o : OriginalDecoderOutsidePads v,
        originalDecoderRetainedTrace π cap F decoded d φ
          (originalDecoderWithExternalReference G (P.originalDecoderExternalLowerPad node member π l)) o := by
  let a := (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹
  let b := (Fintype.card (cvqcPrivate3_Lower v) : ℝ)⁻¹
  let c := (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹
  let h := (Fintype.card (Fin 11 → cvqcPrivate3_Word v) : ℝ)
  let U (l : cvqcPrivate3_Lower v) := P.originalDecoderExternalLowerPad node member π l
  let W (l : cvqcPrivate3_Lower v) := originalDecoderWithExternalReference G (U l)
  let term (k : RegisterKeys v 3) (l : cvqcPrivate3_Lower v) := (originalDecoderInactiveWeighted π cap F decoded d k φ (W l)).trace.re
  let cell (k : RegisterKeys v 3) := (P.originalNodeRetiredBellCell node member π cap F decoded d k φ G).trace.re
  let val (l : cvqcPrivate3_Lower v) (o : OriginalDecoderOutsidePads v) := originalDecoderRetainedTrace π cap F decoded d φ (W l) o
  have hWeighted (k : RegisterKeys v 3) : b * (∑ l : cvqcPrivate3_Lower v, term k l) = h * cell k := by
    have e := congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ => M.trace.re)
      (P.originalNodeRetiredDecoderCell_weightedAverage node member π cap F decoded d k φ G)
    dsimp only at e
    change ((Fintype.card (cvqcPrivate3_Lower v) : ℂ)⁻¹ • (∑ l, originalDecoderInactiveWeighted π cap F decoded d k φ (W l))).trace.re =
      ((Fintype.card (Fin 11 → cvqcPrivate3_Word v) : ℂ) • P.originalNodeRetiredBellCell node member π cap F decoded d k φ G).trace.re at e
    simpa only [← Complex.ofReal_natCast,← Complex.ofReal_inv,cvqcPrivate3_trace_smul_realCast,Matrix.trace_sum,Complex.re_sum]
      using e
  have hVal (l : cvqcPrivate3_Lower v) : a * (∑ k : RegisterKeys v 3, term k l) =
      h * (c * ∑ o : OriginalDecoderOutsidePads v, val l o) :=
    originalDecoderInactiveWeighted_averageActive_trace π cap F decoded d φ (W l)
  have hPos : 0 < h := Nat.cast_pos.mpr Fintype.card_pos
  change a * (∑ k, cell k) = b * ∑ l, c * ∑ o, val l o
  apply (mul_left_cancel₀ hPos.ne')
  calc
    _ = a * ∑ k : RegisterKeys v 3, h * cell k := by rw [← Finset.mul_sum,mul_left_comm h a]
    _ = b * ∑ l : cvqcPrivate3_Lower v, a * ∑ k : RegisterKeys v 3, term k l := by
      simp only [← hWeighted,← Finset.mul_sum]
      rw [Finset.sum_comm,mul_left_comm a b]
    _ = _ := by simp only [hVal,← Finset.mul_sum,mul_left_comm h b]

/-- The kernel of the arbitrary original accepted tail is the sum of
its exact Bell cells, indexed by the same syndrome and Bell Fourier
labels as the first-high classifier. -/
theorem originalNodeArbitraryTailRetiredDensity_bellCells {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (k : RegisterKeys v 3) (D : RegisterBasis v 42 → P.cvqcPrivate3_Ext node member → ℂ)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let W := P.originalDecoderFullSyndromePrepare node member
    let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let BF := originalNodeFieldSuffix F 143
    let K := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      (G * Sᴴ) (F.raw 141)
    P.originalNodeArbitraryTailRetiredDensity node member π cap F decoded k D G =
      if 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length then
        ∑ s : NativeMeasuredWord (36*(3*7^v)) × NativeMeasuredWord (36*(3*7^v)),
          ∑ z ∈ nativeOriginalSyndromeAccept v π, ∑ d : OriginalDecoderPauliTape v,
            let φ := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (z+s.1) D)
            let Q := originalDecoderDirectOuter cap BF π decoded d ((J * K s) * Wᴴ)
            P.originalNodeRetiredBellCell node member π cap BF decoded d k φ Q
      else 0 := by
  intros
  rfl

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalSuffixPadSlots


set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 9400
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)

/-- The physical slot of an original Section 10 packet in the common global pad store. -/
def ledgerPadSlot (a : Fin (cczRootJobIndices R.jobs).length × CCZTreePacket depth) : ℕ :=
  (R.rootAt a.1).layout.packetPadSlot a.2

theorem ledgerPadSlot_injective : Function.Injective R.ledgerPadSlot := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  by_cases he : i = j
  · subst j
    exact Prod.ext rfl ((R.rootAt i).layout.packetPadSlot_injective h)
  · let P := (R.rootAt i).layout
    let Q := (R.rootAt j).layout
    let zero : Fin (3*7^v) := ⟨0,by positivity⟩
    have hw : P.place (a,zero) = Q.place (b,zero) := Fin.ext h
    exact ((Set.disjoint_left.mp (R.rootAt_disjoint i j he)) ⟨(a,zero),rfl⟩ ⟨(b,zero),hw.symm⟩).elim

/-- Read a packet's original prepared fallback pad at its native ledger role. -/
def ledgerPacketPad (a : Fin (cczRootJobIndices R.jobs).length × CCZTreePacket depth) : Pad (Positions v) :=
  (R.rootAt a.1).layout.originalPacketPad a.2 (R.rootAt a.1).keyDigits

/-- The fallback at a ledger packet's actual physical address is its own original prepared pad. -/
def ledgerFallback (slot : ℕ) : Pad (Positions v) :=
  if h : ∃ a, R.ledgerPadSlot a = slot then R.ledgerPacketPad h.choose else ⟨0,0⟩

attribute [local irreducible] ledgerPacketPad in
theorem ledgerFallback_packet (j : Fin (cczRootJobIndices R.jobs).length) (a : CCZTreePacket depth) :
    R.ledgerFallback (R.ledgerPadSlot (j,a)) = R.ledgerPacketPad (j,a) := by
  have h : ∃ p, R.ledgerPadSlot p = R.ledgerPadSlot (j,a) := ⟨(j,a),rfl⟩
  have he := R.ledgerPadSlot_injective h.choose_spec
  unfold ledgerFallback
  rw [dif_pos h,he]

/-- The native root slot of one actual Section 10 round. -/
def roundRoot (clock : ℕ) (h : clock < R.horizon) : Fin (cczRootJobIndices R.jobs).length :=
  ⟨(cczDistillationRoundAddress depth clock).1,(R.address_bounds clock h).1⟩

/-- A continuation reads and updates the packet anchors of its remaining original nodes.
This set includes the possible original member choices and forgets all unrelated slots. -/
def suffixPadSlots (start : ℕ) : Set ℕ :=
  {w | ∃ (clock : ℕ) (_hTime : start ≤ clock) (h : clock < R.horizon)
    (member : CCZPublicMembers depth) (a : CCZTreePacket depth),
    a ∈ (R.nodeAt clock h).honestNodePackets member ∧ R.ledgerPadSlot (R.roundRoot clock h,a) = w}

theorem suffixPadSlots_packet (start clock : ℕ) (hTime : start ≤ clock) (h : clock < R.horizon)
    (member : CCZPublicMembers depth) (a : CCZTreePacket depth) (ha : a ∈ (R.nodeAt clock h).honestNodePackets member) :
    R.ledgerPadSlot (R.roundRoot clock h,a) ∈ R.suffixPadSlots start := ⟨clock,hTime,h,member,a,ha,rfl⟩

/-- All packet anchors used by this actual round lie in the specified live set. -/
def coversRoundPadSlots (slots : Set ℕ) (clock : ℕ) (state : NativeCCZKeyState v) : Prop :=
  ∀ h : clock < R.horizon,
    let j := R.roundRoot clock h
    let member := cczStateMembers (j.val*cczDistillationNodes depth) state.verifierState
    ∀ a ∈ (R.nodeAt clock h).honestNodePackets member, R.ledgerPadSlot (j,a) ∈ slots

theorem suffixPadSlots_coversRound (slots : Set ℕ) (start clock : ℕ) (hTime : start ≤ clock)
    (hSlots : R.suffixPadSlots start ⊆ slots) (state : NativeCCZKeyState v) :
    R.coversRoundPadSlots slots clock state :=
  fun h a ha => hSlots (R.suffixPadSlots_packet start clock hTime h _ a ha)

end
end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end


