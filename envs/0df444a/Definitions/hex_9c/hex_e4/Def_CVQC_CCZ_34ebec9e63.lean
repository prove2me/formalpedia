-- Prove2me | Definitions.hex_9c.hex_e4.Def_CVQC_CCZ_34ebec9e63
-- name    : CVQC_CCZ_34ebec9e63
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:46:27.972315+00:00
-- url     : https://prove2.me/theorems/9ce4926f-093e-580d-b271-1aeb308fcb70
-- title:
--   CCZ Original Forest Node Slices
-- statement:
--   - **CCZ Original Forest Node Slices.** Expose the three public ciphertext Pauli histories in the original node expansion before summing the compatible private clear refinements.
--   - **CCZ Native Original Node Visible Cells.** After the original clipped widths pass, the uniform pad expansion sums the same strict clear branches at each fixed public Pauli cell.
--   - **CCZ Native Original Dependent Fold.** A visible Section 10 cell contains the literal native reply word at its absolute clock, the selected members, the three original Pauli   histories, the two retired ciphertext coordinates, and the basis label   used to contract the unused original resource packets.
--   - **CCZ Native Original Graph Leaf Normalization.** Moving an original graph CCZ leaf into the unpermuted packet chart is a basis reindexing and preserves its full Born weight.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZOriginalForestNodeSlices](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestNodeSlices.lean), [Lem_QSampVerif_CCZNativeOriginalNodeVisibleCells](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeVisibleCells.lean), [Lem_QSampVerif_CCZNativeOriginalDependentFold](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDependentFold.lean), [Lem_QSampVerif_CCZNativeOriginalGraphLeafNormalization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalGraphLeafNormalization.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestNodeSlices.lean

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

import Definitions.hex_7a.hex_2f.Def_CVQC_CCZ_ae0e91b500
import Definitions.hex_6b.hex_30.Def_CVQC_CCZ_bd406c8fd1
import Definitions.hex_72.hex_9b.Def_CVQC_CCZ_181f228003
import Definitions.hex_47.hex_a6.Def_CVQC_CCZ_cf980ba0ab
import Definitions.hex_68.hex_d4.Def_CVQC_CCZ_66e8dcb723
import Definitions.hex_31.hex_f6.Def_CVQC_CCZ_dbbb91a4df


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestNodeSlices


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9700
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate1_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate1_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate1_Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev cvqcPrivate1_Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- Expose the three public ciphertext Pauli histories in the original
node expansion before summing the compatible private clear refinements. -/
theorem originalNodePhysicalFrontierExpansion_eq_slices {n : ℕ} {Y : Type*}
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    [AddCommMonoid Y] [Module ℂ Y]
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (b : cvqcPrivate1_Labels)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (live : RegisterKeys v 3)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (column : MagicSource depth → RegisterBasis v 3 → ℂ)
    (done future : List (CCZTreeNode depth)) (ρ external : QState ambient)
    (read : Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] Y) :
    let UF := originalNodeFieldSuffix F 1
    let BF := originalNodeFieldSuffix F 143
    let raw := nativeCCZOriginalLayerRaw v cap UF
    let records (a : Fin 14) := (useBankRawRecordEquiv v).symm (raw a)
    let A := P.originalNodeEncoderOuter node member split tr F G
    let Q (q : cvqcPrivate1_Mask v) (s : cvqcPrivate1_Syn v × cvqcPrivate1_Syn v) (d : OriginalDecoderPauliTape v) :=
      P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d A
    let U := ∀ j : Fin (14*10), nativeUseLayerGroupWidth v j ≤ ((List.ofFn (UF.raw j)).take cap).length
    let S := 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
    read (P.originalNodePhysicalFrontierExpansion node member gates reports hDigits hSlots split tr π cap F b G live
      ψ column done future ρ external) =
      if U ∧ S then
        ∑ q : cvqcPrivate1_Mask v, ∑ s : cvqcPrivate1_Syn v × cvqcPrivate1_Syn v, ∑ d : OriginalDecoderPauliTape v,
          ∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ y : cvqcPrivate1_Outcomes v split tr π raw b.1,
            read (P.originalNodeFrontierBellSlice node member gates reports hDigits hSlots split tr π cap BF raw b.1
              q y (w+s.1) b.2 d records (originalPlacedTailReports v cap F) (Q q s d) live ψ column done future ρ external)
      else 0 := by
  intro UF BF raw records A Q U S
  by_cases h : U ∧ S
  · have he : P.originalNodePhysicalFrontierExpansion node member gates reports hDigits hSlots split tr π cap F b G live
        ψ column done future ρ external =
        ∑ q : cvqcPrivate1_Mask v, ∑ y : cvqcPrivate1_Outcomes v split tr π raw b.1, ∑ s : cvqcPrivate1_Syn v × cvqcPrivate1_Syn v,
          ∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ d : OriginalDecoderPauliTape v,
            P.originalNodeFrontierBellSlice node member gates reports hDigits hSlots split tr π cap BF raw b.1
              q y (w+s.1) b.2 d records (originalPlacedTailReports v cap F) (Q q s d) live ψ column done future ρ external := by
      unfold originalNodePhysicalFrontierExpansion
      exact if_pos h
    rw [he,if_pos h]
    simp only [originalNodeFrontierBellSlice,map_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    let f (y : cvqcPrivate1_Outcomes v split tr π raw b.1) (w : cvqcPrivate1_Syn v) (d : OriginalDecoderPauliTape v) :=
      read (P.originalNodeFrontierBellSlice node member gates reports hDigits hSlots split tr π cap BF raw b.1
        q y (w+s.1) b.2 d records (originalPlacedTailReports v cap F) (Q q s d) live ψ column done future ρ external)
    have hMove :
        (∑ y : cvqcPrivate1_Outcomes v split tr π raw b.1, ∑ w ∈ nativeOriginalSyndromeAccept v π,
          ∑ d : OriginalDecoderPauliTape v, f y w d) =
          ∑ d : OriginalDecoderPauliTape v, ∑ w ∈ nativeOriginalSyndromeAccept v π,
            ∑ y : cvqcPrivate1_Outcomes v split tr π raw b.1, f y w d := by
      calc
        _ = ∑ y : cvqcPrivate1_Outcomes v split tr π raw b.1, ∑ d : OriginalDecoderPauliTape v,
            ∑ w ∈ nativeOriginalSyndromeAccept v π, f y w d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ d : OriginalDecoderPauliTape v, ∑ y : cvqcPrivate1_Outcomes v split tr π raw b.1,
            ∑ w ∈ nativeOriginalSyndromeAccept v π, f y w d := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simpa only [f,originalNodeFrontierBellSlice,map_sum] using hMove
  · rw [if_neg h]
    have hz : P.originalNodePhysicalFrontierExpansion node member gates reports hDigits hSlots split tr π cap F b G live
        ψ column done future ρ external = 0 := by
      unfold originalNodePhysicalFrontierExpansion
      exact if_neg h
    exact (congrArg read hz).trans (map_zero _)

/-- Expose the three public ciphertext Pauli histories in the original
node expansion before summing the compatible private clear refinements. -/
theorem originalNodePhysicalOutsideExpansion_eq_slices {n : ℕ} {Y : Type*}
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    [AddCommMonoid Y] [Module ℂ Y]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (b : cvqcPrivate1_Labels)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (live : RegisterKeys v 3)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (out : QState ambient)
    (read : Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] Y) :
    let UF := originalNodeFieldSuffix F 1
    let BF := originalNodeFieldSuffix F 143
    let raw := nativeCCZOriginalLayerRaw v cap UF
    let records (a : Fin 14) := (useBankRawRecordEquiv v).symm (raw a)
    let A := P.originalNodeEncoderOuter node member split tr F G
    let Q (q : cvqcPrivate1_Mask v) (s : cvqcPrivate1_Syn v × cvqcPrivate1_Syn v) (d : OriginalDecoderPauliTape v) :=
      P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d A
    let U := ∀ j : Fin (14*10), nativeUseLayerGroupWidth v j ≤ ((List.ofFn (UF.raw j)).take cap).length
    let S := 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
    read (P.originalNodePhysicalOutsideExpansion node member split tr π cap F b G live
      ψ out) =
      if U ∧ S then
        ∑ q : cvqcPrivate1_Mask v, ∑ s : cvqcPrivate1_Syn v × cvqcPrivate1_Syn v, ∑ d : OriginalDecoderPauliTape v,
          ∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ y : cvqcPrivate1_Outcomes v split tr π raw b.1,
            read (P.originalNodeOutsideBellSlice node member split tr π cap BF raw b.1
              q y (w+s.1) b.2 d records (originalPlacedTailReports v cap F) (Q q s d) live ψ out)
      else 0 := by
  intro UF BF raw records A Q U S
  by_cases h : U ∧ S
  · have he : P.originalNodePhysicalOutsideExpansion node member split tr π cap F b G live
        ψ out =
        ∑ q : cvqcPrivate1_Mask v, ∑ y : cvqcPrivate1_Outcomes v split tr π raw b.1, ∑ s : cvqcPrivate1_Syn v × cvqcPrivate1_Syn v,
          ∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ d : OriginalDecoderPauliTape v,
            P.originalNodeOutsideBellSlice node member split tr π cap BF raw b.1
              q y (w+s.1) b.2 d records (originalPlacedTailReports v cap F) (Q q s d) live ψ out := by
      unfold originalNodePhysicalOutsideExpansion
      exact if_pos h
    rw [he,if_pos h]
    simp only [originalNodeOutsideBellSlice,map_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    let f (y : cvqcPrivate1_Outcomes v split tr π raw b.1) (w : cvqcPrivate1_Syn v) (d : OriginalDecoderPauliTape v) :=
      read (P.originalNodeOutsideBellSlice node member split tr π cap BF raw b.1
        q y (w+s.1) b.2 d records (originalPlacedTailReports v cap F) (Q q s d) live ψ out)
    have hMove :
        (∑ y : cvqcPrivate1_Outcomes v split tr π raw b.1, ∑ w ∈ nativeOriginalSyndromeAccept v π,
          ∑ d : OriginalDecoderPauliTape v, f y w d) =
          ∑ d : OriginalDecoderPauliTape v, ∑ w ∈ nativeOriginalSyndromeAccept v π,
            ∑ y : cvqcPrivate1_Outcomes v split tr π raw b.1, f y w d := by
      calc
        _ = ∑ y : cvqcPrivate1_Outcomes v split tr π raw b.1, ∑ d : OriginalDecoderPauliTape v,
            ∑ w ∈ nativeOriginalSyndromeAccept v π, f y w d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ d : OriginalDecoderPauliTape v, ∑ y : cvqcPrivate1_Outcomes v split tr π raw b.1,
            ∑ w ∈ nativeOriginalSyndromeAccept v π, f y w d := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    simpa only [f,originalNodeOutsideBellSlice,map_sum] using hMove
  · rw [if_neg h]
    have hz : P.originalNodePhysicalOutsideExpansion node member split tr π cap F b G live
        ψ out = 0 := by
      unfold originalNodePhysicalOutsideExpansion
      exact if_neg h
    exact (congrArg read hz).trans (map_zero _)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalNodeVisibleCells


set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 11500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate2_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate2_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate2_Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev cvqcPrivate2_Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)

private theorem cvqcPrivate2_sum_selectedBellSlices {W B D Q S T A : Type*} [Fintype B] [Fintype D] [Fintype Q]
    [Fintype S] [Fintype T] [AddCommMonoid A] {Y : B → Type*} [∀ b, Fintype (Y b)]
    (accept : Finset W) (keep : B × D → Prop) (f : Q → S → T → (b : B) → Y b → W → D → A) :
    (∑ p : B × D, if keep p then ∑ q, ∑ s, ∑ t, ∑ w ∈ accept, ∑ y, f q s t p.1 y w p.2 else 0) =
      ∑ q, ∑ s, ∑ t, ∑ w ∈ accept, ∑ b, ∑ y, ∑ d, if keep (b,d) then f q s t b y w d else 0 := by
  classical
  let g (p : B × D) (q : Q) (s : S) (t : T) (w : W) (y : Y p.1) := if keep p then f q s t p.1 y w p.2 else 0
  have split (p : B × D) : (if keep p then ∑ q, ∑ s, ∑ t, ∑ w ∈ accept, ∑ y, f q s t p.1 y w p.2 else 0) =
      ∑ q, ∑ s, ∑ t, ∑ w ∈ accept, ∑ y, g p q s t w y := by
    by_cases hp : keep p <;> simp only [g,hp,if_true,if_false,Finset.sum_const_zero]
  simp only [split]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (∑ d : D, ∑ y : Y b, g (b,d) q s t w y) = ∑ y : Y b, ∑ d : D, g (b,d) q s t w y
  rw [Finset.sum_comm]

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- After the original clipped widths pass, the uniform pad expansion
sums the same strict clear branches at each fixed public Pauli cell. -/
theorem originalNodePhysicalOutsideExpansion_grouped {n : ℕ} {Y : Type*}
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    [AddCommMonoid Y] [Module ℂ Y]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (live : RegisterKeys v 3)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (out : QState ambient)
    (read : Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] Y) (keep : cvqcPrivate2_Labels → Prop) :
    let UF := originalNodeFieldSuffix F 1
    let BF := originalNodeFieldSuffix F 143
    let raw := nativeCCZOriginalLayerRaw v cap UF
    let records (a : Fin 14) := (useBankRawRecordEquiv v).symm (raw a)
    let Q (q : cvqcPrivate2_Mask v) (s : cvqcPrivate2_Syn v × cvqcPrivate2_Syn v) (d : OriginalDecoderPauliTape v) :=
      P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d
        (P.originalNodeEncoderOuter node member split tr F G)
    let U := ∀ j : Fin (14*10), nativeUseLayerGroupWidth v j ≤ ((List.ofFn (UF.raw j)).take cap).length
    let S := 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
    (∑ b : cvqcPrivate2_Labels, if keep b then
      read (P.originalNodePhysicalOutsideExpansion node member split tr π cap F b G live ψ out) else 0) =
      if U ∧ S then ∑ q : cvqcPrivate2_Mask v, ∑ s : cvqcPrivate2_Syn v × cvqcPrivate2_Syn v, ∑ d : OriginalDecoderPauliTape v,
        ∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ b : Fin 14 → UseDecodedRecord,
          ∑ y : cvqcPrivate2_Outcomes v split tr π raw b, ∑ decoded : Fin 11 → BellLabel,
            if keep (b,decoded) then read (P.originalNodeOutsideBellSlice node member split tr π cap BF raw b
              q y (w+s.1) decoded d records (originalPlacedTailReports v cap F) (Q q s d) live ψ out) else 0
      else 0 := by
  intro UF BF raw records Q U S
  let f (q : cvqcPrivate2_Mask v) (s : cvqcPrivate2_Syn v × cvqcPrivate2_Syn v) (d : OriginalDecoderPauliTape v) (b : Fin 14 → UseDecodedRecord)
      (y : cvqcPrivate2_Outcomes v split tr π raw b) (w : cvqcPrivate2_Syn v) (decoded : Fin 11 → BellLabel) :=
    read (P.originalNodeOutsideBellSlice node member split tr π cap BF raw b
      q y (w+s.1) decoded d records (originalPlacedTailReports v cap F) (Q q s d) live ψ out)
  have h (b : cvqcPrivate2_Labels) := P.originalNodePhysicalOutsideExpansion_eq_slices node member split tr π cap F b G live ψ out read
  change ∀ b : cvqcPrivate2_Labels, read (P.originalNodePhysicalOutsideExpansion node member split tr π cap F b G live ψ out) =
    if U ∧ S then ∑ q, ∑ s, ∑ d, ∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ y, f q s d b.1 y w b.2 else 0 at h
  simp only [h]
  by_cases hs : U ∧ S
  · simp only [if_pos hs]
    exact cvqcPrivate2_sum_selectedBellSlices (nativeOriginalSyndromeAccept v π) keep f
  · simp only [if_neg hs,ite_self,Finset.sum_const_zero]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDependentFold


set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev cvqcPrivate3_NodeRounds := cczDistillationNodeRounds

/-- A visible Section 10 cell contains the literal native reply word at
its absolute clock, the selected members, the three original Pauli
  histories, the two retired ciphertext coordinates, and the basis label
  used to contract the unused original resource packets. -/
abbrev OriginalCCZVisibleCell (v : ℕ) (P : Prover) (start k : ℕ) :=
  Path P (start+k*cvqcPrivate3_NodeRounds) cvqcPrivate3_NodeRounds ×
  (Fin 14 → Fin 3 → Bool) ×
  FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10) ×
  (NativeMeasuredWord (36*(3*7^v)) × NativeMeasuredWord (36*(3*7^v))) ×
  OriginalDecoderPauliTape v × (OriginalDecoderInactiveSlot → Report v) × SyndromeRetiredBank v ×
  (Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v)

noncomputable instance (v : ℕ) (P : Prover) (start k : ℕ) : Fintype (OriginalCCZVisibleCell v P start k) := by
  exact @instFintypeProd _ _ (inferInstanceAs (Fintype (Path P (start+k*cvqcPrivate3_NodeRounds) cvqcPrivate3_NodeRounds)))
    (inferInstanceAs (Fintype ((Fin 14 → Fin 3 → Bool) ×
      FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10) ×
      (NativeMeasuredWord (36*(3*7^v)) × NativeMeasuredWord (36*(3*7^v))) ×
      OriginalDecoderPauliTape v × (OriginalDecoderInactiveSlot → Report v) × SyndromeRetiredBank v ×
      (Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v))))

/-- The physical reply lengths at different node clocks can differ. The
finite history retains the correct type at each absolute clock. -/
abbrev OriginalCCZVisiblePrefix (A : ℕ → Type) : ℕ → Type
  | 0 => Unit
  | k+1 => OriginalCCZVisiblePrefix A k × A k

instance (A : ℕ → Type) [∀ k, Fintype (A k)] (k : ℕ) : Fintype (OriginalCCZVisiblePrefix A k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ k ih => exact @instFintypeProd _ _ ih (inferInstanceAs (Fintype (A k)))

private abbrev cvqcPrivate3_Visible (A : ℕ → Type) := OriginalCCZVisiblePrefix A

section

variable {A : ℕ → Type} {H : (k : ℕ) → cvqcPrivate3_Visible A k → Type*} {Code O : Type*}
variable [∀ k, Fintype (A k)] [∀ k p, Fintype (H k p)]

/-- Compose the positive original inner scalars on each actual visible
prefix. Its hidden index may depend on the selected packets of that prefix. -/
noncomputable def originalCCZDependentWeight
    (initial : Code → H 0 () → ℝ)
    (refineAt : (k : ℕ) → (p : cvqcPrivate3_Visible A k) → (a : A k) → Code → H k p → H (k+1) (p,a) → ℝ) :
    (k : ℕ) → (p : cvqcPrivate3_Visible A k) → Code → H k p → ℝ
  | 0, (), c, h => initial c h
  | k+1, (p,a), c, b => ∑ h, originalCCZDependentWeight initial refineAt k p c h * refineAt k p a c h b

omit [∀ k, Fintype (A k)] in
/-- The complete hidden trajectory remains a subprobability at every
fixed physical ciphertext prefix and original code. -/
theorem originalCCZDependentWeight_subprobability
    (initial : Code → H 0 () → ℝ)
    (refineAt : (k : ℕ) → (p : cvqcPrivate3_Visible A k) → (a : A k) → Code → H k p → H (k+1) (p,a) → ℝ)
    (init_nonneg : ∀ c a, 0 ≤ initial c a) (hInit : ∀ c, ∑ a, initial c a ≤ 1)
    (step_nonneg : ∀ k p a c h b, 0 ≤ refineAt k p a c h b)
    (hStep : ∀ k p a c h, ∑ b, refineAt k p a c h b ≤ 1) :
    let W := originalCCZDependentWeight initial refineAt
    ∀ k p c, (∀ h, 0 ≤ W k p c h) ∧ ∑ h, W k p c h ≤ 1 := by
  intro W k
  induction k with
  | zero => rintro ⟨⟩ c; exact ⟨init_nonneg c,hInit c⟩
  | succ k ih =>
    rintro ⟨p,a⟩ c
    obtain ⟨hn,ht⟩ := ih p c
    refine ⟨fun b => Finset.sum_nonneg (?_ : ∀ h ∈ Finset.univ, 0 ≤ W k p c h * refineAt k p a c h b),?_⟩
    · exact fun h _ => mul_nonneg (hn h) (step_nonneg k p a c h b)
    · change (∑ b, ∑ h, W k p c h * refineAt k p a c h b) ≤ 1
      rw [Finset.sum_comm]
      refine (Finset.sum_le_sum fun h _ => ?_).trans ht
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hStep k p a c h) (hn h)).trans_eq (mul_one _)

/-- Telescope the exact admitted original physical node readout. The
stopped high terms retain the original chosen suffix and the terminal
term retains the original recovered live key. -/
theorem originalCCZDependentReadout_decompose
    (initial : Code → H 0 () → ℝ)
    (refineAt : (k : ℕ) → (p : cvqcPrivate3_Visible A k) → (a : A k) → Code → H k p → H (k+1) (p,a) → ℝ)
    (read high : (k : ℕ) → (p : cvqcPrivate3_Visible A k) → Code → H k p → O → ℝ) (steps : ℕ) (c : Code)
    (hReplay : ∀ k < steps, ∀ p h o, read k p c h o = high k p c h o +
      ∑ a : A k, ∑ b : H (k+1) (p,a), refineAt k p a c h b * read (k+1) (p,a) c b o) (o : O) :
    let W := originalCCZDependentWeight initial refineAt
    (∑ h, initial c h * read 0 () c h o) =
      (∑ k ∈ Finset.range steps, ∑ p : cvqcPrivate3_Visible A k, ∑ h, W k p c h * high k p c h o) +
        ∑ p : cvqcPrivate3_Visible A steps, ∑ h, W steps p c h * read steps p c h o := by
  intro W
  induction steps with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,zero_add,Fintype.sum_unique (fun p : cvqcPrivate3_Visible A 0 => ∑ h, W 0 p c h * read 0 p c h o)]
    rfl
  | succ k ih =>
    rw [ih (fun j hj => hReplay j (Nat.lt_succ_of_lt hj)),Finset.sum_range_succ,add_assoc]
    apply congrArg (_ + ·)
    have hCell (p : cvqcPrivate3_Visible A k) :
        (∑ h, W k p c h * read k p c h o) = (∑ h, W k p c h * high k p c h o) +
          ∑ a : A k, ∑ b : H (k+1) (p,a), W (k+1) (p,a) c b * read (k+1) (p,a) c b o := by
      simp only [hReplay k (Nat.lt_succ_self k),mul_add,Finset.sum_add_distrib]
      apply congrArg (_ + ·)
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      change (∑ h, W k p c h * (refineAt k p a c h b * read (k+1) (p,a) c b o)) =
        (∑ h, W k p c h * refineAt k p a c h b) * read (k+1) (p,a) c b o
      simp only [Finset.sum_mul,mul_assoc]
    simp_rw [hCell]
    rw [Finset.sum_add_distrib]
    exact congrArg (_ + ·) (Fintype.sum_prod_type (fun p : cvqcPrivate3_Visible A k × A k => ∑ h, W (k+1) p c h * read (k+1) p c h o)).symm

end

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalGraphLeafNormalization


set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12200

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection PauliBinary
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate4_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate4_Magic (v : ℕ) := authenticatedMagicColumn (v := v) (Equiv.refl _) (fun _ => ⟨0,0⟩)

/-- Moving an original graph CCZ leaf into the unpermuted packet
chart is a basis reindexing and preserves its full Born weight. -/
theorem originalCCZClearPacketColumn_bornWeight (kind : PreparationTreeKind) (hk : kind = .ccz)
    (v : ℕ) (π : Equiv.Perm (Positions v)) (column : cvqcPrivate4_Word (kind.resourceRows v) → ℂ) :
    bornWeight (originalCCZClearPacketColumn kind hk v π column) = bornWeight column := by
  let report : Report v ≃ Report v := Equiv.arrowCongr π (Equiv.refl (ZMod 2))
  let E := (Equiv.piCongrRight (fun _ : Fin 3 => report)).trans (originalCCZLeafRegisterEquiv kind hk v).symm
  unfold bornWeight
  exact Fintype.sum_equiv E _ _ (fun _ => rfl)

/-- The original prepared clean CCZ word is the zero-pad, identity-
permutation authenticated magic column in the graph leaf packet chart. -/
theorem originalCCZClearPacketColumn_plain (kind : PreparationTreeKind) (hk : kind = .ccz)
    (v : ℕ) (order : Bool) (π : Equiv.Perm (Fin (3*7^v))) :
    originalCCZClearPacketColumn kind hk v (PreparationTreeKind.reportPerm v π)
      (kind.plainResourceColumn v order π) = cvqcPrivate4_Magic v := by
  subst kind
  funext a
  let ρ := PreparationTreeKind.reportPerm v π
  let E := originalCCZLeafRegisterEquiv .ccz rfl v
  let w := E.symm (fun j => a j ∘ ρ.symm)
  let p : cvqcPrivate4_Word (PreparationTreeKind.ccz.resourceRows v) × cvqcPrivate4_Word (PreparationTreeKind.ccz.resourceRows v) := (0,0)
  have h := PreparationTreeKind.wordPad_plainResourceColumn_ccz v order π p w
  have hE := E.apply_symm_apply (fun j => a j ∘ ρ.symm)
  change PreparationTreeKind.ccz.resourceReportEquiv v (bitsEquiv _ w) = _ at hE
  have hPad : PreparationTreeKind.ccz.binaryResourcePads v p = fun _ => ⟨0,0⟩ := rfl
  rw [wordPadMatrix_apply,hPad,hE] at h
  change PreparationTreeKind.ccz.plainResourceColumn v order π w = _
  have hVal := h
  simp only [p,add_zero,dotProduct,Pi.zero_apply,zero_mul,Finset.sum_const_zero,sign_zero,one_mul] at hVal
  refine hVal.trans ?_
  change authenticatedMagicColumn ρ (fun _ => ⟨0,0⟩) (fun j => a j ∘ ρ.symm) =
    authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩) a
  unfold authenticatedMagicColumn encodeRegister
  apply Finset.sum_congr rfl
  intro b _
  apply congrArg (· * (magicState (b 0,b 1,b 2) : ℂ))
  apply Finset.prod_congr rfl
  intro j _
  have hPerm : (a j ∘ ρ.symm) ∘ ρ = a j := funext fun t => congrArg (a j) (ρ.symm_apply_apply t)
  simp only [cipherBasis,encrypt,rawZIndex,add_zero,zero_dotProduct,sign_zero,one_mul,hPerm]
  rfl

private theorem cvqcPrivate4_bornWeight_scaled {I : Type*} [Fintype I] (c : ℂ) (u : I → ℂ) :
    bornWeight (c • u) = ‖c‖^2 * bornWeight u := by
  simp only [bornWeight,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]

private theorem cvqcPrivate4_bornWeight_zero_column {I : Type*} [Fintype I] (u : I → ℂ) (h : bornWeight u = 0) : u = 0 := by
  funext i
  have hPoint : ‖u i‖^2 ≤ bornWeight u :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖u j‖) (Finset.mem_univ i)
  rw [h] at hPoint
  have hZero : ‖u i‖ = 0 := by nlinarith
  exact norm_eq_zero.mp hZero

/-- The normalized clear graph packet depends on its original clear
column and fault flag. Ideal and zero columns use the fixed ideal
magic ket, independently of the sampled physical pad. -/
def originalGraphCCZColumn_unit {v : ℕ} (u : RegisterBasis v 3 → ℂ) (fault : Bool) : RegisterBasis v 3 → ℂ :=
  if fault = false ∨ bornWeight u = 0 then cvqcPrivate4_Magic v else ((Real.sqrt (bornWeight u) : ℂ)⁻¹) • u

/-- A canonical normalized graph packet keeps the exact discarded
Born weight and is ideal on the original unfaulted leaf set. -/
theorem originalGraphCCZColumn_normalize_unit {v : ℕ} (u : RegisterBasis v 3 → ℂ) (fault : Bool)
    (hClean : fault = false → ∃ c : ℂ, u = c • cvqcPrivate4_Magic v) :
    let ψ := originalGraphCCZColumn_unit u fault
    ∃ c : ℂ, u = c • ψ ∧ bornWeight ψ = 1 ∧ ‖c‖^2 = bornWeight u ∧ (fault = false → ψ = cvqcPrivate4_Magic v) := by
  intro ψ
  have hMagic : bornWeight (cvqcPrivate4_Magic v) = 1 := authenticatedMagicColumn_weight _ _
  by_cases hGood : fault = false
  · obtain ⟨c,hc⟩ := hClean hGood
    have hψ : ψ = cvqcPrivate4_Magic v := if_pos (Or.inl hGood)
    rw [hψ]
    refine ⟨c,hc,hMagic,?_,fun _ => rfl⟩
    rw [hc,cvqcPrivate4_bornWeight_scaled,hMagic,mul_one]
  by_cases hZero : bornWeight u = 0
  · have hψ : ψ = cvqcPrivate4_Magic v := if_pos (Or.inr hZero)
    rw [hψ]
    refine ⟨0,?_,hMagic,by simp [hZero],fun _ => rfl⟩
    rw [cvqcPrivate4_bornWeight_zero_column u hZero,zero_smul]
  let c : ℂ := Real.sqrt (bornWeight u)
  have hψ : ψ = c⁻¹ • u := if_neg (fun h => h.elim hGood hZero)
  rw [hψ]
  have hWeight : 0 ≤ bornWeight u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : ‖c‖^2 = bornWeight u := by
    simp only [c,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hWeight]
  have hc0 : c ≠ 0 := fun he => hZero (by simpa only [he,norm_zero,zero_pow (by decide : 2 ≠ 0)] using hc.symm)
  refine ⟨c,?_,?_,hc,fun h => (hGood h).elim⟩
  · rw [smul_smul,mul_inv_cancel₀ hc0,one_smul]
  · rw [cvqcPrivate4_bornWeight_scaled,norm_inv,inv_pow, hc, inv_mul_cancel₀ hZero]

/-- Normalize an original graph packet column with its exact scalar
weight and ideal clear column on every unfaulted leaf. -/
theorem originalGraphCCZColumn_normalize {v : ℕ} (u : RegisterBasis v 3 → ℂ) (fault : Bool)
    (hClean : fault = false → ∃ c : ℂ, u = c • cvqcPrivate4_Magic v) :
    ∃ (c : ℂ) (ψ : RegisterBasis v 3 → ℂ), u = c • ψ ∧ bornWeight ψ = 1 ∧
      ‖c‖^2 = bornWeight u ∧ (fault = false → ψ = cvqcPrivate4_Magic v) := by
  obtain ⟨c,h⟩ := originalGraphCCZColumn_normalize_unit u fault hClean
  exact ⟨c,originalGraphCCZColumn_unit u fault,h⟩

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


