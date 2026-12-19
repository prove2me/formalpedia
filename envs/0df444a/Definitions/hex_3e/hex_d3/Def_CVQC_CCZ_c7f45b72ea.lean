-- Prove2me | Definitions.hex_3e.hex_d3.Def_CVQC_CCZ_c7f45b72ea
-- name    : CVQC_CCZ_c7f45b72ea
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:20:25.376117+00:00
-- url     : https://prove2.me/theorems/3ed319be-3bfc-5fe2-9d45-9d5c40fd9f60
-- title:
--   CCZ Native Original First High Physical Cell
-- statement:
--   - **CCZ Native Original First High Physical Cell.** Original physical cell for a fixed complete Fourier history, with both retired banks on their actual physical packet charts and the original retained parent key averaged independently.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalFirstHighPhysicalCell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFirstHighPhysicalCell.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFirstHighPhysicalCell.lean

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

import Definitions.hex_81.hex_b5.Def_CVQC_CCZ_d3085255b0
import Definitions.hex_3b.hex_86.Def_CVQC_CCZ_71546fb589



set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev N := 14*10
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Syn (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

private theorem commuteLabelAverage {B L O : Type*} [Fintype B] [Fintype L] [Fintype O]
    (a c : ℝ) (f : B → L → O → ℝ) :
    (∑ b, a * ∑ l, c * ∑ o, f b l o) = a * ∑ l, c * ∑ o, ∑ b, f b l o := by
  rw [← Finset.mul_sum,Finset.sum_comm]
  apply congrArg (a * ·)
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.mul_sum,Finset.sum_comm]

/-- Original physical cell for a fixed complete Fourier history, with
both retired banks on their actual physical packet charts and the
original retained parent key averaged independently. -/
noncomputable def originalNodeRetiredBellRefinementMass {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (q : Mask v) (syn : Syn v) (d : OriginalDecoderPauliTape v)
    (ξ : NativeUseLayerBareRegister v 0 (P.Passive node member) → ℂ)
    (G : Matrix (Qubits n) (OriginalDecoderPadReference v (P.Ext node member)) ℂ) : ℝ :=
    let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
    let D (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b) :=
      P.originalNodeArbitraryDecoderData node member split tr
        (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y ξ (T.symm (w,r)))
    let φ (s : SynWord v) (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b) :=
      P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π
        (s+(nativeOriginalSyndromeMaskEquiv v syn).1) (D b y))
    ∑ s ∈ nativeOriginalSyndromeAccept v π, ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
      ∑ decoded : Fin 11 → BellLabel,
        (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹ * ∑ k : RegisterKeys v 3,
          (P.originalNodeRetiredBellCell node member π cap F decoded d k (φ s b y) G).trace.re

/-- The original physical cell for the one-bad family agrees exactly
with its complete reconstructed Bell refinement mass. -/
theorem originalNodeRetiredBellRefinementMass_oneBad {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (bad : Fin 14) (q : Mask v) (syn : Syn v) (d : OriginalDecoderPauliTape v)
    (magic : CoordinateTriple v → ℂ) (η : P.Passive node member → ℂ)
    (G : Matrix (Qubits n) (OriginalDecoderPadReference v (P.Ext node member)) ℂ) :
    P.originalNodeRetiredBellRefinementMass node member split tr π cap F raw q syn d
      (P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad magic η)) G =
      P.originalNodeOneBadDecoderMass node member split tr π cap F raw bad q syn d magic η G := by
  unfold originalNodeRetiredBellRefinementMass originalNodeOneBadDecoderMass
  dsimp only
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro y _
  simp only [P.originalNodeRetiredBellCell_averageActive_trace]
  exact commuteLabelAverage _ _ _

/-- The first-high Bell bound on the actual original syndrome and
Bell ciphertext operators at their literal chronological offsets.
Its right side is precisely the fixed adaptive budget cell. -/
theorem originalNodeRetiredBellFirstHigh_physical {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n)
    (bad : Fin 14) (q : Mask v) (s : SynWord v × SynWord v) (d : OriginalDecoderPauliTape v)
    (j : Fin 11 × Fin 2) (aux : Equiv.Perm (Positions v) → UseAuxiliaryPads (Pad (Positions v)))
    (magic : Equiv.Perm (Positions v) → CoordinateTriple v → ℂ)
    (η : P.Passive node member → ℂ)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr N (P.OriginalNodeLoadedReference node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw j)).take cap).length)
    (hMagic : ∀ π, nativePlainMass (magic π) ≤ 1)
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some (.inr j)) :
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let BF := originalNodeFieldSuffix F 143
    let syn := (nativeOriginalSyndromeMaskEquiv v).symm s
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let G' := P.originalNodeUseTerminalOuter node member split tr records G
    let W := P.originalDecoderFullSyndromePrepare node member
    let B := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let K := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      (G'*Sᴴ) (F.raw 141) s
    let Q := originalDecoderDirectOuter cap BF (Equiv.refl _) (fun _ => (false,false)) d ((B*K)*Wᴴ)
    let D := P.originalNodeParentReferenceEquiv node member split tr
    let δ : Matrix (Fin 14 → UseBankReports v) (Fin 14 → UseBankReports v) ℂ :=
      Matrix.of (fun a b => if a = records ∧ b = records then 1 else 0)
    let Ω := ((δ ⊗ₖ amplitudeDensity η).submatrix D D)
    let A := originalDecoderActiveBasis v (P.Ext node member)
    let V := P.originalDecoderActiveLowerBasis node member
    let H (i : OriginalDecoderInactiveSlot → Report v) := discardedResourceResidual (Q.submatrix id A.symm) i
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Positions v),
      P.originalNodeRetiredBellRefinementMass node member split tr π cap BF raw q syn d
        (P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad (magic π) η)) Q ≤
      (2/3 : ℝ)^(3^v) * ∑ i : OriginalDecoderInactiveSlot → Report v, ∑ l : SyndromeRetiredBank v,
        refMass (liveReference (RegisterBasis v 3) Ω) (discardedResourceResidual ((H i).submatrix id V.symm) l) := by
  intro raw records BF syn S G' W B K Q D δ Ω A V H
  let L := P.originalDecoderLowerBasis node member
  let ξ : P.OriginalDecoderNoLowerReference node member → ℂ := fun a => η (D a).2
  let Ω₀ := (liveReference (SyndromeRetiredBank v) (amplitudeDensity ξ)).submatrix L L
  let μ := originalDecoderReferenceMass
    (liveReference (OriginalDecoderOutsideData → Report v) (liveReference (RegisterBasis v 11) Ω₀)) Q
  have hμ : μ = ∑ i : OriginalDecoderInactiveSlot → Report v, ∑ l : SyndromeRetiredBank v,
      refMass (liveReference (RegisterBasis v 3) Ω) (discardedResourceResidual ((H i).submatrix id V.symm) l) :=
    P.originalNodeFirstHighBell_reference node member split tr records G (Equiv.refl _) cap F (fun _ => (false,false)) s d η
  have h := P.originalNodeOneBadDecoderFirstHigh_permAverage node member split tr cap BF raw bad q syn d j aux magic η Q
    hWidth hMagic hFirst
  dsimp only at h
  change _ ≤ μ * (2/3 : ℝ)^(3^v) at h
  simp only [P.originalNodeRetiredBellRefinementMass_oneBad,mul_comm ((2/3 : ℝ)^(3^v)),← hμ]
  exact h

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


