-- Prove2me | Definitions.hex_6b.hex_30.Def_CVQC_CCZ_bd406c8fd1
-- name    : CVQC_CCZ_bd406c8fd1
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:44:21.383117+00:00
-- url     : https://prove2.me/theorems/6b3095f6-f74e-52fe-a0b5-dc5945963936
-- title:
--   CCZ Native Original Frontier Bell Slice
-- statement:
--   - **CCZ Native Original Frontier Bell Slice.** The original restored Bell slice at fixed ciphertext Fourier data, keeping its exact actual parent key and the untouched outside product.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalFrontierBellSlice](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierBellSlice.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierBellSlice.lean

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

import Definitions.hex_6f.hex_60.Def_CVQC_CCZ_2682717d55
import Definitions.hex_e3.hex_6b.Def_CVQC_CCZ_c77108addd
import Definitions.hex_29.hex_d4.Def_CVQC_CCZ_1b746fc26d
import Definitions.hex_c7.hex_12.Def_CVQC_CCZ_e315d569bd



set_option autoImplicit false
set_option maxHeartbeats 1680000
set_option maxRecDepth 11000
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Cuts := 14*10
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) := ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) ×
    (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 Cuts
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 Cuts

private noncomputable def matrixMean {I A : Type*} [Fintype I] (f : I → Matrix A A ℂ) : Matrix A A ℂ :=
  (Fintype.card I : ℂ)⁻¹ • ∑ i, f i

private theorem matrixMean_sum {I J A : Type*} [Fintype I] [Fintype J] (f : I → J → Matrix A A ℂ) :
    matrixMean (fun i => ∑ j, f i j) = ∑ j, matrixMean (fun i => f i j) := by
  simp only [matrixMean,Finset.smul_sum]
  exact Finset.sum_comm

/-- The original restored Bell slice at fixed ciphertext Fourier data,
keeping its exact actual parent key and the untouched outside product. -/
noncomputable def originalNodeFrontierBellSlice {n : ℕ}
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (s : Syn v)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.Ret node member) ℂ)
    (k : RegisterKeys v 3) (ψ : (Fin 14 → RegisterBasis v 3) → ℂ)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ) (done future : List (CCZTreeNode depth))
    (ρ external : QState ambient) : Matrix (Qubits n) (Qubits n) ℂ :=
  ∑ z : OriginalDecoderLabelOutcomes π cap F decoded, ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
    ∑ j : Inactive v, ∑ t : SyndromeRetiredBank v,
      let parent := packetBankPadMatrix π k *ᵥ originalNodeArbitraryLocalParent split tr π cap F raw b q y s decoded d z ψ j t
      P.originalNodeFrontierParentRow node member gates reports hDigits hSlots split tr records tail Q i l parent
        column done future ρ external

/-- Summing the restored rows in a Bell slice exactly recovers the
physical node cell needed for the one-bad cleaning and first-high
estimates. -/
theorem originalNodeFrontierBellSlice_eq_cellMean {n : ℕ}
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (s : Syn v)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.Ret node member) ℂ)
    (hQ : Q * ((1 : Matrix (OriginalDecoderOutsideData → Report v) _ ℂ) ⊗ₖ
      ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ P.originalNodeDecoderFixedUseRecord node member split tr records)) = Q)
    (k : RegisterKeys v 3) (ψ : (Fin 14 → RegisterBasis v 3) → ℂ)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExt : P.TreeExternal member external) :
    let E := originalNodeKeyTapeEquiv node member tr
    let B := P.fullNodeBankBasis node member
    let out := P.originalArbitraryFrontierOutside member gates reports hDigits hSlots column done future node ρ external
    let c (u : OriginalNodeUnopenedKeys v) (r : P.Passive node member) :=
      P.originalNodePreparedInactiveColumn node member π (E.symm (opened,u)).1 order r * out (B.symm (0,r.2))
    let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
    let ξ u := P.originalNodeClearWorkingInput node member (fun a r => ψ a * c u r)
    let D u := P.originalNodeArbitraryDecoderData node member split tr
      (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y (ξ u) (T.symm (w,r)))
    let φ u := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π s (D u))
    P.originalNodeFrontierBellSlice node member gates reports hDigits hSlots split tr π cap F raw b q y s decoded d
      records tail Q k ψ column done future ρ external =
    (Fintype.card (OriginalNodeUnopenedKeys v) : ℂ)⁻¹ • ∑ u : OriginalNodeUnopenedKeys v,
      P.originalNodeRetiredBellCell node member π cap F decoded d k (φ u) Q := by
  intro E B out c T ξ D φ
  let C := P.originalNodeRetiredParentChart node member split tr
  let K := P.originalNodeFrontierBellOuter node member split tr records Q
  let row (u : OriginalNodeUnopenedKeys v) (z : OriginalDecoderLabelOutcomes π cap F decoded) :=
    P.originalNodeFrontierClearBellRow node member split tr π cap F raw b q y s decoded d z ψ (c u)
  let retire (u : OriginalNodeUnopenedKeys v) (z : OriginalDecoderLabelOutcomes π cap F decoded)
      (j : Inactive v) (t : SyndromeRetiredBank v) (x : RegisterBasis v 3 × P.Passive node member) :=
    P.originalNodeDoubleRetiredClearColumn node member π decoded k (row u z) j t (C.symm (x,records))
  have hCell (u : OriginalNodeUnopenedKeys v) :
      P.originalNodeRetiredBellCell node member π cap F decoded d k (φ u) Q =
        ∑ z : OriginalDecoderLabelOutcomes π cap F decoded, ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
          ∑ j : Inactive v, ∑ t : SyndromeRetiredBank v, amplitudeDensity (K i l *ᵥ retire u z j t) := by
    unfold originalNodeRetiredBellCell
    simp only
    apply Finset.sum_congr rfl
    intro z _
    exact P.originalNodeArbitraryRetiredParent_density node member split tr records Q hQ π decoded k (row u z)
  change _ = matrixMean (fun u => P.originalNodeRetiredBellCell node member π cap F decoded d k (φ u) Q)
  simp only [hCell,matrixMean_sum,originalNodeFrontierBellSlice]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  exact (P.originalNodeFrontierBellRow_mean node member gates reports hDigits hSlots split tr π cap F raw b q y s decoded d z
    records tail Q i j l t k ψ opened order column hOrder ρ external hρ hExt).symm

/-- The exact original Bell history slice with a common physical
ciphertext chart and explicit outside amplitude. -/
noncomputable def originalNodeOutsideBellSlice {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (s : Syn v)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.Ret node member) ℂ)
    (k : RegisterKeys v 3) (ψ : (Fin 14 → RegisterBasis v 3) → ℂ)
    (out : QState ambient) : Matrix (Qubits n) (Qubits n) ℂ :=
  ∑ z : OriginalDecoderLabelOutcomes π cap F decoded, ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
    ∑ j : Inactive v, ∑ t : SyndromeRetiredBank v,
      let parent := packetBankPadMatrix π k *ᵥ originalNodeArbitraryLocalParent split tr π cap F raw b q y s decoded d z ψ j t
      P.originalNodeOutsideParentRow node member split tr records tail Q i l parent out

/-- Summing the restored rows in a Bell slice exactly recovers the
physical node cell needed for the one-bad cleaning and first-high
estimates. -/
theorem originalNodeOutsideBellSlice_eq_cellMean {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (s : Syn v)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.Ret node member) ℂ)
    (hQ : Q * ((1 : Matrix (OriginalDecoderOutsideData → Report v) _ ℂ) ⊗ₖ
      ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ P.originalNodeDecoderFixedUseRecord node member split tr records)) = Q)
    (k : RegisterKeys v 3) (ψ : (Fin 14 → RegisterBasis v 3) → ℂ)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (out : QState ambient) (hOut : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) out) :
    let E := originalNodeKeyTapeEquiv node member tr
    let B := P.fullNodeBankBasis node member
    let c (u : OriginalNodeUnopenedKeys v) (r : P.Passive node member) :=
      P.originalNodePreparedInactiveColumn node member π (E.symm (opened,u)).1 order r * out (B.symm (0,r.2))
    let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
    let ξ u := P.originalNodeClearWorkingInput node member (fun a r => ψ a * c u r)
    let D u := P.originalNodeArbitraryDecoderData node member split tr
      (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y (ξ u) (T.symm (w,r)))
    let φ u := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π s (D u))
    P.originalNodeOutsideBellSlice node member split tr π cap F raw b q y s decoded d
      records tail Q k ψ out =
    (Fintype.card (OriginalNodeUnopenedKeys v) : ℂ)⁻¹ • ∑ u : OriginalNodeUnopenedKeys v,
      P.originalNodeRetiredBellCell node member π cap F decoded d k (φ u) Q := by
  intro E B c T ξ D φ
  let C := P.originalNodeRetiredParentChart node member split tr
  let K := P.originalNodeFrontierBellOuter node member split tr records Q
  let row (u : OriginalNodeUnopenedKeys v) (z : OriginalDecoderLabelOutcomes π cap F decoded) :=
    P.originalNodeFrontierClearBellRow node member split tr π cap F raw b q y s decoded d z ψ (c u)
  let retire (u : OriginalNodeUnopenedKeys v) (z : OriginalDecoderLabelOutcomes π cap F decoded)
      (j : Inactive v) (t : SyndromeRetiredBank v) (x : RegisterBasis v 3 × P.Passive node member) :=
    P.originalNodeDoubleRetiredClearColumn node member π decoded k (row u z) j t (C.symm (x,records))
  have hCell (u : OriginalNodeUnopenedKeys v) :
      P.originalNodeRetiredBellCell node member π cap F decoded d k (φ u) Q =
        ∑ z : OriginalDecoderLabelOutcomes π cap F decoded, ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
          ∑ j : Inactive v, ∑ t : SyndromeRetiredBank v, amplitudeDensity (K i l *ᵥ retire u z j t) := by
    unfold originalNodeRetiredBellCell
    simp only
    apply Finset.sum_congr rfl
    intro z _
    exact P.originalNodeArbitraryRetiredParent_density node member split tr records Q hQ π decoded k (row u z)
  change _ = matrixMean (fun u => P.originalNodeRetiredBellCell node member π cap F decoded d k (φ u) Q)
  simp only [hCell,matrixMean_sum,originalNodeOutsideBellSlice]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  exact (P.originalNodeOutsideBellRow_mean node member split tr π cap F raw b q y s decoded d z
    records tail Q i j l t k ψ opened order out hOut).symm

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


