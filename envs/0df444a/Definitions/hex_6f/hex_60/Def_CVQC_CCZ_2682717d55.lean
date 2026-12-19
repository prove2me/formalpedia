-- Prove2me | Definitions.hex_6f.hex_60.Def_CVQC_CCZ_2682717d55
-- name    : CVQC_CCZ_2682717d55
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:40:42.797674+00:00
-- url     : https://prove2.me/theorems/6f6025b5-6813-5281-a3aa-fffb976d0aeb
-- title:
--   CCZ Native Original Outside Bell Row
-- statement:
--   - **CCZ Native Original Outside Bell Row.** The original retired response operator reattached to a parent word and an explicit outside ket on the same physical chart.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalOutsideBellRow](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOutsideBellRow.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOutsideBellRow.lean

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

import Definitions.hex_68.hex_4c.Def_CVQC_CCZ_e99986e5dd



set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev N := 14*10
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev Lower := SyndromeRetiredBank
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

/-- The original retired response operator reattached to a parent
word and an explicit outside ket on the same physical chart. -/
noncomputable def originalNodeOutsideParentRow {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.Ret node member) ℂ)
    (i : Inactive v) (l : Lower v) (parent : RegisterBasis v 3 → ℂ) (out : QState ambient) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  let state (x : Qubits ambient) := parent (fun r => P.decoderPacketReport x (node.retainedPacket member r)) * out x
  ∑ a : Alt v, amplitudeDensity (P.originalNodeFrontierAmbientOperator node member split tr records tail Q i l a *ᵥ state)

/-- The unused original pads give the same common ciphertext operators
on all outside rows of the current physical chart. -/
theorem originalNodeOutsideBellRow_mean {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (s : NativeMeasuredWord (36*(3*7^v)))
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v) (z : OriginalDecoderLabelOutcomes π cap F decoded)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.Ret node member) ℂ)
    (i j : Inactive v) (l t : Lower v) (k : RegisterKeys v 3)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (out : QState ambient) (hOut : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) out) :
    let E := originalNodeKeyTapeEquiv node member tr
    let B := P.fullNodeBankBasis node member
    let C := P.originalNodeRetiredParentChart node member split tr
    let c (u : OriginalNodeUnopenedKeys v) (r : P.Passive node member) :=
      P.originalNodePreparedInactiveColumn node member π (E.symm (opened,u)).1 order r * out (B.symm (0,r.2))
    let parent := packetBankPadMatrix π k *ᵥ originalNodeArbitraryLocalParent split tr π cap F raw b q y s decoded d z ψ j t
    let K := P.originalNodeFrontierBellOuter node member split tr records Q i l
    let row (u : OriginalNodeUnopenedKeys v) :=
      P.originalNodeFrontierClearBellRow node member split tr π cap F raw b q y s decoded d z ψ (c u)
    let φ (u : OriginalNodeUnopenedKeys v) (x : RegisterBasis v 3 × P.Passive node member) :=
      P.originalNodeDoubleRetiredClearColumn node member π decoded k (row u) j t (C.symm (x,records))
    (Fintype.card (OriginalNodeUnopenedKeys v) : ℂ)⁻¹ •
      (∑ u : OriginalNodeUnopenedKeys v, amplitudeDensity (K *ᵥ φ u)) =
      P.originalNodeOutsideParentRow node member split tr records tail Q i l parent out := by
  intro E B C c parent K row φ
  have hφ (u : OriginalNodeUnopenedKeys v) :
      φ u = fun x => parent x.1 * c u x.2 := by
    funext x
    unfold φ row originalNodeFrontierClearBellRow
    have h := P.originalNodeArbitraryDoubleRetired_factor node member split tr π cap F raw b q y s
      decoded d z ψ (c u) k j t (C.symm (x,records))
    dsimp only at h
    have hParent : (C.symm (x,records)).1 = x.1 := rfl
    have hPassive : (P.originalNodeParentReferenceEquiv node member split tr (C.symm (x,records)).2).2 = x.2 :=
      congrArg (Prod.snd : Use v × P.Passive node member → _) ((P.originalNodeParentReferenceEquiv node member split tr).apply_symm_apply _)
    exact h.trans (by rw [hParent,hPassive])
  simp only [hφ]
  exact P.originalNodeUnopenedParent_mean node member split tr (records,tail,i,l) K π opened order parent out hOut

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


