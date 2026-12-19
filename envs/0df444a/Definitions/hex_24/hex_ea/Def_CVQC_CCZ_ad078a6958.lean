-- Prove2me | Definitions.hex_24.hex_ea.Def_CVQC_CCZ_ad078a6958
-- name    : CVQC_CCZ_ad078a6958
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:45:13.678651+00:00
-- url     : https://prove2.me/theorems/24ea4be1-274a-5ff7-9c15-1600d169be30
-- title:
--   CCZ Native Original Frontier High Trace
-- statement:
--   - **CCZ Native Original Frontier High Trace.** The trace charge of the complete next-frontier Bell rows is the original physical first-high cell. Both retain exactly the same code, original use replies, selected member and visible Fourier history.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalFrontierHighTrace](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierHighTrace.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierHighTrace.lean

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

import Definitions.hex_6b.hex_30.Def_CVQC_CCZ_bd406c8fd1
import Definitions.hex_3e.hex_d3.Def_CVQC_CCZ_c7f45b72ea



set_option autoImplicit false
set_option maxHeartbeats 1680000
set_option maxRecDepth 11000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

attribute [local irreducible] originalNodeFrontierBellSlice originalNodeRetiredBellCell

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

/-- The trace charge of the complete next-frontier Bell rows is the
original physical first-high cell. Both retain exactly the same code,
original use replies, selected member and visible Fourier history. -/
theorem originalNodeFrontierBellSlices_trace {n : ℕ}
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (q : Mask v) (syn : SyndromeRegisters (Pad (Positions v)))
    (d : OriginalDecoderPauliTape v)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.Ret node member) ℂ)
    (hQ : Q * ((1 : Matrix (OriginalDecoderOutsideData → Report v) _ ℂ) ⊗ₖ
      ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ P.originalNodeDecoderFixedUseRecord node member split tr records)) = Q)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExt : P.TreeExternal member external) :
    let E := originalNodeKeyTapeEquiv node member tr
    let B := P.fullNodeBankBasis node member
    let out := P.originalArbitraryFrontierOutside member gates reports hDigits hSlots column done future node ρ external
    let c (u : OriginalNodeUnopenedKeys v) (r : P.Passive node member) :=
      P.originalNodePreparedInactiveColumn node member π (E.symm (opened,u)).1 order r * out (B.symm (0,r.2))
    let shift := (nativeOriginalSyndromeMaskEquiv v syn).1
    (∑ s ∈ nativeOriginalSyndromeAccept v π, ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
      ∑ decoded : Fin 11 → BellLabel,
        (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹ * ∑ k : RegisterKeys v 3,
          (P.originalNodeFrontierBellSlice node member gates reports hDigits hSlots split tr π cap F raw b q y (s+shift)
            decoded d records tail Q k ψ column done future ρ external).trace.re) =
        (Fintype.card (OriginalNodeUnopenedKeys v) : ℝ)⁻¹ * ∑ u : OriginalNodeUnopenedKeys v,
          P.originalNodeRetiredBellRefinementMass node member split tr π cap F raw q syn d
            (P.originalNodeClearWorkingInput node member (fun a r => ψ a * c u r)) Q := by
  intro E B out c shift
  let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
  let cell (u : OriginalNodeUnopenedKeys v) (s : Syn v) (b : Fin 14 → UseDecodedRecord)
      (y : Outcomes v split tr π raw b) (decoded : Fin 11 → BellLabel) (k : RegisterKeys v 3) :=
    let K := P.originalNodeClearWorkingInput node member (fun a r => ψ a * c u r)
    let D := P.originalNodeArbitraryDecoderData node member split tr
      (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y K (T.symm (w,r)))
    let row := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (s+shift) D)
    P.originalNodeRetiredBellCell node member π cap F decoded d k row Q
  let f (u : OriginalNodeUnopenedKeys v) (s : Syn v) (b : Fin 14 → UseDecodedRecord)
      (y : Outcomes v split tr π raw b) (decoded : Fin 11 → BellLabel) (k : RegisterKeys v 3) :=
    (cell u s b y decoded k).trace.re
  have hSlice (s : Syn v) (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b)
      (decoded : Fin 11 → BellLabel) (k : RegisterKeys v 3) :
      (P.originalNodeFrontierBellSlice node member gates reports hDigits hSlots split tr π cap F raw b q y (s+shift)
        decoded d records tail Q k ψ column done future ρ external).trace.re =
      (Fintype.card (OriginalNodeUnopenedKeys v) : ℝ)⁻¹ * ∑ u, f u s b y decoded k := by
    have h : _ = (Fintype.card (OriginalNodeUnopenedKeys v) : ℂ)⁻¹ • ∑ u, cell u s b y decoded k :=
      P.originalNodeFrontierBellSlice_eq_cellMean node member gates reports hDigits hSlots split tr π cap F raw b q y
        (s+shift) decoded d records tail Q hQ k ψ opened order column hOrder ρ external hρ hExt
    rw [h,Matrix.trace_smul,smul_eq_mul,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul,Matrix.trace_sum,Complex.re_sum]
  simp only [hSlice]
  let α : ℝ := (Fintype.card (OriginalNodeUnopenedKeys v) : ℝ)⁻¹
  let β : ℝ := (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹
  change (∑ s ∈ nativeOriginalSyndromeAccept v π, ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
      ∑ decoded : Fin 11 → BellLabel, β * ∑ k : RegisterKeys v 3, α * ∑ u : OriginalNodeUnopenedKeys v, f u s b y decoded k) =
    α * ∑ u : OriginalNodeUnopenedKeys v, ∑ s ∈ nativeOriginalSyndromeAccept v π, ∑ b : Fin 14 → UseDecodedRecord,
      ∑ y : Outcomes v split tr π raw b, ∑ decoded : Fin 11 → BellLabel, β * ∑ k : RegisterKeys v 3, f u s b y decoded k
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro decoded _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- The first-high trace cell on a fixed public ciphertext chart keeps the complete outside amplitude. -/
theorem originalNodeOutsideBellSlices_trace {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (q : Mask v) (syn : SyndromeRegisters (Pad (Positions v)))
    (d : OriginalDecoderPauliTape v)
    (records : Use v) (tail : Tail v) (Q : Matrix (Qubits n) (P.Ret node member) ℂ)
    (hQ : Q * ((1 : Matrix (OriginalDecoderOutsideData → Report v) _ ℂ) ⊗ₖ
      ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ P.originalNodeDecoderFixedUseRecord node member split tr records)) = Q)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (out : QState ambient) (hOut : SupportedAwayFrom (Set.range (P.fullBankPlace node member)) out) :
    let E := originalNodeKeyTapeEquiv node member tr
    let B := P.fullNodeBankBasis node member
    let c (u : OriginalNodeUnopenedKeys v) (r : P.Passive node member) :=
      P.originalNodePreparedInactiveColumn node member π (E.symm (opened,u)).1 order r * out (B.symm (0,r.2))
    let shift := (nativeOriginalSyndromeMaskEquiv v syn).1
    (∑ s ∈ nativeOriginalSyndromeAccept v π, ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
      ∑ decoded : Fin 11 → BellLabel,
        (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹ * ∑ k : RegisterKeys v 3,
          (P.originalNodeOutsideBellSlice node member split tr π cap F raw b q y (s+shift)
            decoded d records tail Q k ψ out).trace.re) =
        (Fintype.card (OriginalNodeUnopenedKeys v) : ℝ)⁻¹ * ∑ u : OriginalNodeUnopenedKeys v,
          P.originalNodeRetiredBellRefinementMass node member split tr π cap F raw q syn d
            (P.originalNodeClearWorkingInput node member (fun a r => ψ a * c u r)) Q := by
  intro E B c shift
  let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
  let cell (u : OriginalNodeUnopenedKeys v) (s : Syn v) (b : Fin 14 → UseDecodedRecord)
      (y : Outcomes v split tr π raw b) (decoded : Fin 11 → BellLabel) (k : RegisterKeys v 3) :=
    let K := P.originalNodeClearWorkingInput node member (fun a r => ψ a * c u r)
    let D := P.originalNodeArbitraryDecoderData node member split tr
      (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y K (T.symm (w,r)))
    let row := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (s+shift) D)
    P.originalNodeRetiredBellCell node member π cap F decoded d k row Q
  let f (u : OriginalNodeUnopenedKeys v) (s : Syn v) (b : Fin 14 → UseDecodedRecord)
      (y : Outcomes v split tr π raw b) (decoded : Fin 11 → BellLabel) (k : RegisterKeys v 3) :=
    (cell u s b y decoded k).trace.re
  have hSlice (s : Syn v) (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b)
      (decoded : Fin 11 → BellLabel) (k : RegisterKeys v 3) :
      (P.originalNodeOutsideBellSlice node member split tr π cap F raw b q y (s+shift)
        decoded d records tail Q k ψ out).trace.re =
      (Fintype.card (OriginalNodeUnopenedKeys v) : ℝ)⁻¹ * ∑ u, f u s b y decoded k := by
    have h : _ = (Fintype.card (OriginalNodeUnopenedKeys v) : ℂ)⁻¹ • ∑ u, cell u s b y decoded k :=
      P.originalNodeOutsideBellSlice_eq_cellMean node member split tr π cap F raw b q y
        (s+shift) decoded d records tail Q hQ k ψ opened order out hOut
    rw [h,Matrix.trace_smul,smul_eq_mul,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul,Matrix.trace_sum,Complex.re_sum]
  simp only [hSlice]
  let α : ℝ := (Fintype.card (OriginalNodeUnopenedKeys v) : ℝ)⁻¹
  let β : ℝ := (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹
  change (∑ s ∈ nativeOriginalSyndromeAccept v π, ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
      ∑ decoded : Fin 11 → BellLabel, β * ∑ k : RegisterKeys v 3, α * ∑ u : OriginalNodeUnopenedKeys v, f u s b y decoded k) =
    α * ∑ u : OriginalNodeUnopenedKeys v, ∑ s ∈ nativeOriginalSyndromeAccept v π, ∑ b : Fin 14 → UseDecodedRecord,
      ∑ y : Outcomes v split tr π raw b, ∑ decoded : Fin 11 → BellLabel, β * ∑ k : RegisterKeys v 3, f u s b y decoded k
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro decoded _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro u _
  ring

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


