-- Prove2me | Definitions.hex_b7.hex_45.Def_CVQC_CCZ_fb74ae7957
-- name    : CVQC_CCZ_fb74ae7957
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:12:14.701706+00:00
-- url     : https://prove2.me/theorems/b745fe15-be34-56f3-a470-9f48b46e5cdc
-- title:
--   CCZ Native Original Reconstructed Retired Density
-- statement:
--   - **CCZ Native Original Reconstructed Retired Density.** Apply a decoder reference operator on the external wires only.
--   - **CCZ Native Original Retired Parent Fiber.** Keep the original retained parent packets online while removing the consumed use report directions from the carried reference.
--   - **CCZ Native Original Retired Terminal Chart.** The two complete original read banks and the two retired packet banks are separated from the exact physical parent and its live outside reference.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalReconstructedRetiredDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalReconstructedRetiredDensity.lean), [Lem_QSampVerif_CCZNativeOriginalRetiredParentFiber](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalRetiredParentFiber.lean), [Lem_QSampVerif_CCZNativeOriginalRetiredTerminalChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalRetiredTerminalChart.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalReconstructedRetiredDensity.lean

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

import Definitions.hex_fb.hex_50.Def_CVQC_CCZ_c5ab5b71e9
import Definitions.hex_d4.hex_38.Def_CVQC_CCZ_47baa1a343
import Definitions.hex_f1.hex_78.Def_CVQC_CCZ_7305a0d185


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalReconstructedRetiredDensity


set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev cvqcPrivate1_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate1_Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev cvqcPrivate1_Word (v : ℕ) := NativeMeasuredWord (cvqcPrivate1_Width v)
private abbrev cvqcPrivate1_InactiveKeys (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev cvqcPrivate1_InactiveReports (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate1_Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev cvqcPrivate1_Outside (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev cvqcPrivate1_Ret := P.OriginalDecoderRetainedBasis node member
private abbrev cvqcPrivate1_PairBasis := RegisterBasis v 3 × P.cvqcPrivate1_Ext node member

/-- Apply a decoder reference operator on the external wires only. -/
noncomputable def originalDecoderWithExternalReference {v : ℕ} {R B : Type*} [Fintype R]
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) (Ω : Matrix R R ℂ) :
    Matrix B (OriginalDecoderPadReference v R) ℂ :=
  G * ((1 : Matrix (cvqcPrivate1_Outside v) (cvqcPrivate1_Outside v) ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ Ω))

private noncomputable def cvqcPrivate1_originalDecoderReconstructedResidualOn {v : ℕ} {R B : Type*}
    [Fintype R] [DecidableEq R] (I : Fintype (OriginalDecoderPadReference v R))
    (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) (i : cvqcPrivate1_InactiveReports v) :
    Matrix B (RegisterBasis v 3 × R) ℂ :=
  let p := originalDecoderReconstructedOutsidePauli bad syn
  let A := originalDecoderActiveBasis v R
  letI := I
  let Q : Matrix B (OriginalDecoderPadReference v R) ℂ := G * originalDecoderRetainedPauli p
  discardedResourceResidual (Q.submatrix id A.symm) i

/-- The original ciphertext outer operator after absorbing the reconstructed
Pauli and fixing one retired inactive basis report. -/
noncomputable def originalDecoderReconstructedResidual {v : ℕ} {R B : Type*} [Fintype R] [DecidableEq R]
    (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) (i : cvqcPrivate1_InactiveReports v) :
    Matrix B (RegisterBasis v 3 × R) ℂ :=
  cvqcPrivate1_originalDecoderReconstructedResidualOn inferInstance bad syn G i

/-- The physical residual is unchanged by the enumeration transported
from the original native decoder chart. -/
theorem originalDecoderReconstructedResidual_enumeration {v : ℕ} {R B : Type*}
    [Fintype R] [DecidableEq R] (I : Fintype (OriginalDecoderPadReference v R))
    (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) (i : cvqcPrivate1_InactiveReports v) :
    let p := originalDecoderReconstructedOutsidePauli bad syn
    let A := originalDecoderActiveBasis v R
    originalDecoderReconstructedResidual bad syn G i =
      (letI := I
       let Q : Matrix B (OriginalDecoderPadReference v R) ℂ := G * originalDecoderRetainedPauli p
       discardedResourceResidual (Q.submatrix id A.symm) i) :=
  congrArg (fun I => cvqcPrivate1_originalDecoderReconstructedResidualOn I bad syn G i) (Subsingleton.elim _ _)

private theorem cvqcPrivate1_reconstructedResidual_withExternal {v : ℕ} {R B : Type*} [Fintype R] [DecidableEq R]
    (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v))) (Ω : Matrix R R ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) (i : cvqcPrivate1_InactiveReports v) :
    originalDecoderReconstructedResidual bad syn (originalDecoderWithExternalReference G Ω) i =
      originalDecoderReconstructedResidual bad syn G i * ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ Ω) := by
  let p := originalDecoderReconstructedOutsidePauli bad syn
  have hVT := originalDecoderRetainedPauli_commuteExternal p Ω
  dsimp only at hVT
  unfold originalDecoderReconstructedResidual cvqcPrivate1_originalDecoderReconstructedResidualOn originalDecoderWithExternalReference
  dsimp only
  rw [Matrix.mul_assoc,← hVT,← Matrix.mul_assoc]
  exact originalDecoderActiveResidual_rightReference Ω (G * originalDecoderRetainedPauli p) i

/-- The original Bell density weighted by its physical word dimension
and averaged over the retired inactive pad key. -/
noncomputable def originalDecoderInactiveWeighted {v n : ℕ} {R B : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (k : RegisterKeys v 3)
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) : Matrix B B ℂ :=
  let Q (r : cvqcPrivate1_InactiveKeys v) := originalDecoderRetainedPad π
    ((originalDecoderFinalActivePadTape π decoded).symm (r,k)) (1 : Matrix R R ℂ)
  (Fintype.card (cvqcPrivate1_InactiveKeys v) : ℂ)⁻¹ • ∑ r : cvqcPrivate1_InactiveKeys v,
    (Fintype.card (Fin 11 → cvqcPrivate1_Word v) : ℂ) • originalDecoderLiteralClearDensity π cap F decoded
      (originalDecoderAbsolutePauliTape d) φ (G*Q r)

/-- Specialization of the original weighted Bell density to a
reconstructed physical fault. -/
noncomputable def originalDecoderReconstructedInactiveWeighted {v n : ℕ} {R B : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (k : RegisterKeys v 3) (η : R → ℂ) (G : Matrix B (OriginalDecoderPadReference v R) ℂ) : Matrix B B ℂ :=
  originalDecoderInactiveWeighted π cap F decoded d k (originalDecoderReconstructedRows π bad syn η) G

/-- Each original guarded Bell row contributes its weighted active
density after averaging the original inactive pad key. -/
theorem originalDecoderInactiveWeighted_expand {v n : ℕ} {R : Type} {B : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (k : RegisterKeys v 3)
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) :
    let m : ℕ → ℕ := fun _ => cvqcPrivate1_Width v
    let path := originalDecoderLiteralReadPath cap F π decoded
    let w i := path.select i (path.raw i)
    let test (i : ℕ) (_ : cvqcPrivate1_Word v) := path.accept i
    let Y := FutureUseOutcomes m w test 0 11
    let A := originalDecoderActiveBasis v R
    let T := originalDecoderReceiverFrame (R := R) decoded
    let P := packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)
    let ρ (y : Y) := amplitudeDensity (Tᴴ *ᵥ originalDecoderLiteralClearRow π cap F decoded
      (originalDecoderAbsolutePauliTape d) φ y)
    let σ (y : Y) := P * traceExtracted ((ρ y).submatrix A.symm A.symm) * Pᴴ
    let H (i : cvqcPrivate1_InactiveReports v) := discardedResourceResidual (G.submatrix id A.symm) i
    originalDecoderInactiveWeighted π cap F decoded d k φ G =
      (Fintype.card (Fin 11 → cvqcPrivate1_Word v) : ℂ) • ∑ y : Y, ∑ i : cvqcPrivate1_InactiveReports v, H i * σ y * (H i)ᴴ := by
  intro m path w test Y A T P ρ σ H
  unfold originalDecoderInactiveWeighted
  dsimp only
  rw [← Finset.smul_sum,smul_comm]
  exact congrArg ((Fintype.card (Fin 11 → cvqcPrivate1_Word v) : ℂ) • ·)
    (originalDecoderLiteralClearDensity_inactiveAverage π cap F decoded (originalDecoderAbsolutePauliTape d) k φ G)

private theorem cvqcPrivate1_originalDecoderReconstructedInactiveWeighted_factor {v n : ℕ} {R : Type} {B : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v)) (cap : ℕ)
    (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (k : RegisterKeys v 3) (η : R → ℂ) (G : Matrix B (OriginalDecoderPadReference v R) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (hLow : effectiveDecoderLowWeight v bad syn (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d))) :
    let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    let pads := originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).2
    let o : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
    let σ := amplitudeDensity (originalDecoderLiveMagicColumn π k η)
    originalDecoderReconstructedInactiveWeighted π cap F decoded d bad syn k η G =
      if bellPairHistoryPasses v 11 π e f then
        (↑(originalDecoderCleanWeight π o decoded raw) : ℂ) • ∑ i : cvqcPrivate1_InactiveReports v,
          originalDecoderReconstructedResidual bad syn G i * σ * (originalDecoderReconstructedResidual bad syn G i)ᴴ
      else 0 := by
  exact originalDecoderReconstructedRows_lowWeight_retire π cap F decoded d bad syn k η G hWidth hLow

/-- At an effective-low original decoder history, averaging both old
packet banks leaves the original ideal parent and its exact external
reference. The fixed reconstructed ciphertext Pauli acts before
both retired ciphertext report projections. -/
theorem originalDecoderReconstructedRows_retiredLow {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (k : RegisterKeys v 3) (η : P.cvqcPrivate1_Ext node member → ℂ) (G : Matrix (Qubits n) (P.cvqcPrivate1_Ret node member) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (hLow : effectiveDecoderLowWeight v bad syn (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d))) :
    let L := P.originalDecoderActiveLowerBasis node member
    let B := P.originalDecoderLowerBasis node member
    let U (l : cvqcPrivate1_Lower v) := P.originalDecoderExternalLowerPad node member π l
    let H (i : cvqcPrivate1_InactiveReports v) := originalDecoderReconstructedResidual bad syn G i
    let H' (i : cvqcPrivate1_InactiveReports v) (l : SyndromeRetiredBank v) := discardedResourceResidual ((H i).submatrix id L.symm) l
    let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    let pads := originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).2
    let o : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
    (Fintype.card (cvqcPrivate1_Lower v) : ℂ)⁻¹ • ∑ l : cvqcPrivate1_Lower v,
      originalDecoderReconstructedInactiveWeighted π cap F decoded d bad syn k η (originalDecoderWithExternalReference G (U l)) =
      if bellPairHistoryPasses v 11 π e f then
        (↑(originalDecoderCleanWeight π o decoded raw) : ℂ) •
          ∑ i : cvqcPrivate1_InactiveReports v, ∑ l : SyndromeRetiredBank v, ∑ x : SyndromeRetiredBank v,
            amplitudeDensity (H' i l *ᵥ originalDecoderLiveMagicColumn π k (fun r => η (B.symm (x,r))))
      else 0 := by
  intro L B U H H' raw pads e f o
  let W (l : cvqcPrivate1_Lower v) : Matrix (P.cvqcPrivate1_PairBasis node member) (P.cvqcPrivate1_PairBasis node member) ℂ :=
    (1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ U l
  let K (l : cvqcPrivate1_Lower v) (i : cvqcPrivate1_InactiveReports v) := originalDecoderReconstructedResidual bad syn (originalDecoderWithExternalReference G (U l)) i
  have hK (l : cvqcPrivate1_Lower v) (i : cvqcPrivate1_InactiveReports v) : K l i = H i * W l :=
    cvqcPrivate1_reconstructedResidual_withExternal bad syn (U l) G i
  let σ := amplitudeDensity (originalDecoderLiveMagicColumn π k η)
  let g : ℂ := originalDecoderCleanWeight π o decoded raw
  have hRows (l : cvqcPrivate1_Lower v) :
      originalDecoderReconstructedInactiveWeighted π cap F decoded d bad syn k η (originalDecoderWithExternalReference G (U l)) =
        if bellPairHistoryPasses v 11 π e f then g • ∑ i : cvqcPrivate1_InactiveReports v, K l i * σ * (K l i)ᴴ else 0 :=
    cvqcPrivate1_originalDecoderReconstructedInactiveWeighted_factor (R := P.cvqcPrivate1_Ext node member)
      π cap F decoded d bad syn k η (originalDecoderWithExternalReference G (U l)) hWidth hLow
  by_cases h : bellPairHistoryPasses v 11 π e f
  · simp only [hRows,if_pos h,hK]
    let c := (Fintype.card (cvqcPrivate1_Lower v) : ℂ)⁻¹
    rw [← Finset.smul_sum,smul_comm c g]
    apply congrArg (g • ·)
    rw [Finset.sum_comm,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact P.originalDecoderLiveMagicColumn_lowerAverage node member π k η (H i)
  · simp only [hRows,if_neg h,Finset.sum_const_zero,smul_zero]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalRetiredParentFiber


set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4700
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev cvqcPrivate2_Rest := P.OriginalDecoderNoLowerReference node member
private abbrev cvqcPrivate2_Passive := P.OriginalNodePassiveSpectators node member
private abbrev cvqcPrivate2_Raw (v : ℕ) := Fin 14 → UseBankReports v
private abbrev cvqcPrivate2_Parent := RegisterBasis v 3 × P.cvqcPrivate2_Passive node member

/-- Keep the original retained parent packets online while removing
the consumed use report directions from the carried reference. -/
noncomputable def originalNodeRetiredParentChart
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    (RegisterBasis v 3 × P.cvqcPrivate2_Rest node member) ≃ P.cvqcPrivate2_Parent node member × cvqcPrivate2_Raw v :=
  let E := P.originalNodeParentReferenceEquiv node member split tr
  ⟨fun x => ((x.1,(E x.2).2),(E x.2).1),
   fun x => (x.1.1,E.symm (x.2,x.1.2)),
   fun _ => by simp only [Prod.eta,Equiv.symm_apply_apply],
   fun _ => by simp only [Prod.eta,Equiv.apply_symm_apply]⟩

/-- Restrict the original residual to the literal complete use record.
The live parent words and all passive qubits retain their positions. -/
noncomputable def originalNodeRetiredParentOperator {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate2_Raw v)
    (H : Matrix (Qubits n) (RegisterBasis v 3 × P.cvqcPrivate2_Rest node member) ℂ) :
    Matrix (Qubits n) (P.cvqcPrivate2_Parent node member) ℂ :=
  let E := P.originalNodeRetiredParentChart node member split tr
  H.submatrix id (fun a => E.symm (a,raw))

private theorem cvqcPrivate2_originalNodeRetiredParent_projector
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate2_Raw v) :
    let E := P.originalNodeRetiredParentChart node member split tr
    let V := P.originalNodeRetiredFixedUseRecord node member split tr raw
    (1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ V =
      Matrix.diagonal (fun x => if (E x).2 = raw then 1 else 0) := by
  intro E V
  let D := P.originalNodeParentReferenceEquiv node member split tr
  ext a b
  change ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ
    Matrix.diagonal (fun r : P.cvqcPrivate2_Rest node member => if (D r).1 = raw then 1 else 0)) a b =
      Matrix.diagonal (fun x => if (E x).2 = raw then 1 else 0) a b
  simp only [Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.diagonal_apply,Prod.ext_iff]
  have hEntry (x : RegisterBasis v 3 × P.cvqcPrivate2_Rest node member) : (E x).2 = (D x.2).1 := rfl
  by_cases h₁ : a.1 = b.1 <;> by_cases h₂ : a.2 = b.2 <;>
    simp only [hEntry,h₁,h₂,if_true,if_false,true_and,false_and,one_mul,zero_mul,mul_zero]

private theorem cvqcPrivate2_originalNodeRetiredParentOperator_expand {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate2_Raw v)
    (H : Matrix (Qubits n) (RegisterBasis v 3 × P.cvqcPrivate2_Rest node member) ℂ)
    (hH : H * ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ
      P.originalNodeRetiredFixedUseRecord node member split tr raw) = H) :
    let E := P.originalNodeRetiredParentChart node member split tr
    let K := P.originalNodeRetiredParentOperator node member split tr raw H
    H = (Matrix.of fun (b : Qubits n) (a : P.cvqcPrivate2_Parent node member × cvqcPrivate2_Raw v) =>
      if a.2 = raw then K b a.1 else 0).submatrix id E := by
  intro E K
  have hD := P.cvqcPrivate2_originalNodeRetiredParent_projector node member split tr raw
  dsimp only at hD
  rw [hD] at hH
  ext a x
  let entry (M : Matrix (Qubits n) (RegisterBasis v 3 × P.cvqcPrivate2_Rest node member) ℂ) := M a x
  let f (z : RegisterBasis v 3 × P.cvqcPrivate2_Rest node member) := if (E z).2 = raw then (1 : ℂ) else 0
  have hEntry : (H * Matrix.diagonal f) a x = H a x := congrArg entry hH
  have hx : H a x * (if (E x).2 = raw then 1 else 0) = H a x := by
    rw [Matrix.mul_diagonal] at hEntry
    exact hEntry
  change H a x = if (E x).2 = raw then H a (E.symm ((E x).1,raw)) else 0
  by_cases h : (E x).2 = raw
  · have hy : ((E x).1,raw) = E x := Prod.ext rfl h.symm
    rw [if_pos h,hy,E.symm_apply_apply]
  · rw [if_neg h]
    simpa only [if_neg h,mul_zero] using hx.symm

/-- The original retained column can be passed directly to the next
node after restricting its amplitude to the actual complete use report. -/
theorem originalNodeRetiredParentOperator_restrict {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate2_Raw v)
    (H : Matrix (Qubits n) (RegisterBasis v 3 × P.cvqcPrivate2_Rest node member) ℂ)
    (hH : H * ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ
      P.originalNodeRetiredFixedUseRecord node member split tr raw) = H)
    (ψ : RegisterBasis v 3 × P.cvqcPrivate2_Rest node member → ℂ) :
    let E := P.originalNodeRetiredParentChart node member split tr
    let K := P.originalNodeRetiredParentOperator node member split tr raw H
    H *ᵥ ψ = K *ᵥ (fun x => ψ (E.symm (x,raw))) := by
  intro E K
  have h := P.cvqcPrivate2_originalNodeRetiredParentOperator_expand node member split tr raw H hH
  dsimp only at h
  let L : Matrix (Qubits n) (P.cvqcPrivate2_Parent node member × cvqcPrivate2_Raw v) ℂ :=
    Matrix.of fun a x => if x.2 = raw then K a x.1 else 0
  have hH' : H = L.submatrix id E := h
  calc
    _ = L *ᵥ (ψ ∘ E.symm) := by
      funext a
      let f (x : P.cvqcPrivate2_Parent node member × cvqcPrivate2_Raw v) := L a x * ψ (E.symm x)
      change (∑ x, H a x * ψ x) = ∑ x, f x
      rw [hH']
      simpa only [f,Equiv.symm_apply_apply,Matrix.submatrix_apply,id_eq] using E.sum_comp f
    _ = _ := by
      funext a
      change (∑ x : P.cvqcPrivate2_Parent node member × cvqcPrivate2_Raw v, (if x.2 = raw then K a x.1 else 0) * ψ (E.symm x)) =
        ∑ x, K a x * ψ (E.symm (x,raw))
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- The original fixed report disappears from the clean parent column
when its passive amplitude already lives on the carried chart. -/
theorem originalNodeRetiredParentOperator_mulVec {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate2_Raw v)
    (H : Matrix (Qubits n) (RegisterBasis v 3 × P.cvqcPrivate2_Rest node member) ℂ)
    (hH : H * ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ
      P.originalNodeRetiredFixedUseRecord node member split tr raw) = H)
    (ψ : P.cvqcPrivate2_Parent node member → ℂ) :
    let E := P.originalNodeRetiredParentChart node member split tr
    let K := P.originalNodeRetiredParentOperator node member split tr raw H
    H *ᵥ (fun x => ψ (E x).1) = K *ᵥ ψ := by
  intro E K
  have h := P.originalNodeRetiredParentOperator_restrict node member split tr raw H hH (fun x => ψ (E x).1)
  dsimp only at h
  simpa only [E,Equiv.apply_symm_apply] using h

/-- The remaining original joint ciphertext budget is preserved after
restricting to the actual complete use record. -/
theorem originalNodeRetiredParentOperator_reference {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate2_Raw v)
    (H : Matrix (Qubits n) (RegisterBasis v 3 × P.cvqcPrivate2_Rest node member) ℂ)
    (hH : H * ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ
      P.originalNodeRetiredFixedUseRecord node member split tr raw) = H)
    (Ω : Matrix (P.cvqcPrivate2_Parent node member) (P.cvqcPrivate2_Parent node member) ℂ) :
    let E := P.originalNodeRetiredParentChart node member split tr
    let K := P.originalNodeRetiredParentOperator node member split tr raw H
    let R : Matrix (P.cvqcPrivate2_Parent node member × cvqcPrivate2_Raw v) (P.cvqcPrivate2_Parent node member × cvqcPrivate2_Raw v) ℂ :=
      Ω ⊗ₖ Matrix.of (fun a b => if a = raw ∧ b = raw then (1 : ℂ) else 0)
    refMass (R.submatrix E E) H = refMass Ω K := by
  intro E K R
  have h := P.cvqcPrivate2_originalNodeRetiredParentOperator_expand node member split tr raw H hH
  dsimp only at h
  let L : Matrix (Qubits n) (P.cvqcPrivate2_Parent node member × cvqcPrivate2_Raw v) ℂ :=
    Matrix.of fun a x => if x.2 = raw then K a x.1 else 0
  have hH' : H = L.submatrix id E := h
  unfold refMass
  rw [hH',Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id,fixedReportLift_mul raw K Ω]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalRetiredTerminalChart


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5300
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation CCZInjection
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate3_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate3_Rest := P.OriginalDecoderNoLowerReference node member
private abbrev cvqcPrivate3_Keep := RegisterBasis v 3 × P.cvqcPrivate3_Rest node member
private abbrev cvqcPrivate3_Raw (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev cvqcPrivate3_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v

/-- The two complete original read banks and the two retired packet
banks are separated from the exact physical parent and its live
outside reference. -/
noncomputable def originalNodeRetiredTerminalBasis :
    Qubits ambient ≃ P.cvqcPrivate3_Keep node member × (cvqcPrivate3_Raw v × cvqcPrivate3_Inactive v × SyndromeRetiredBank v) :=
  let E := P.originalNodeDecoderTerminalBasis node member
  let D := originalDecoderActiveBasis v (P.cvqcPrivate3_Ext node member)
  let L := P.originalDecoderActiveLowerBasis node member
  let A : cvqcPrivate3_Inactive v × (SyndromeRetiredBank v × P.cvqcPrivate3_Keep node member) ≃
      P.cvqcPrivate3_Keep node member × (cvqcPrivate3_Inactive v × SyndromeRetiredBank v) :=
    ⟨fun a => (a.2.2,a.1,a.2.1),fun a => (a.2.1,a.2.2,a.1),fun _ => rfl,fun _ => rfl⟩
  let B : (P.cvqcPrivate3_Keep node member × (cvqcPrivate3_Inactive v × SyndromeRetiredBank v)) × cvqcPrivate3_Raw v ≃
      P.cvqcPrivate3_Keep node member × (cvqcPrivate3_Raw v × cvqcPrivate3_Inactive v × SyndromeRetiredBank v) :=
    ⟨fun a => (a.1.1,a.2,a.1.2),fun a => ((a.1,a.2.2),a.2.1),fun _ => rfl,fun _ => rfl⟩
  E.trans (((D.trans (((Equiv.refl _).prodCongr L).trans A)).prodCongr (Equiv.refl _)).trans B)

/-- The surviving triple in the fully retired chart is located at the
same original packet addresses consumed by the next tree node. -/
theorem originalNodeRetiredTerminalBasis_active (z : Qubits ambient) :
    (P.originalNodeRetiredTerminalBasis node member z).1.1 =
      (ambientPacketBasis (P.originalNodeDecoderActivePlace node member) z).1 := by
  exact P.originalNodeDecoderTerminalBasis_active node member z

/-- A residual matrix on the fully retired parent chart is installed
on the original ambient wires by fixing the consumed and retired
directions to one chosen basis word. -/
noncomputable def originalNodeRetiredTerminalOuter {n : ℕ}
    (raw : cvqcPrivate3_Raw v × cvqcPrivate3_Inactive v × SyndromeRetiredBank v)
    (G : Matrix (Qubits n) (P.cvqcPrivate3_Keep node member) ℂ) : Matrix (Qubits n) (Qubits ambient) ℂ :=
  let E := P.originalNodeRetiredTerminalBasis node member
  Matrix.of fun x y => if (E y).2 = raw then G x (E y).1 else 0

theorem originalNodeRetiredTerminalOuter_mulVec {n : ℕ} (raw : cvqcPrivate3_Raw v × cvqcPrivate3_Inactive v × SyndromeRetiredBank v)
    (G : Matrix (Qubits n) (P.cvqcPrivate3_Keep node member) ℂ) (ξ : Qubits ambient → ℂ) :
    let E := P.originalNodeRetiredTerminalBasis node member
    P.originalNodeRetiredTerminalOuter node member raw G *ᵥ ξ =
      G *ᵥ fun x => ξ (E.symm (x,raw)) := by
  intro E
  funext x
  let f (y : Qubits ambient) := if (E y).2 = raw then G x (E y).1 * ξ y else 0
  change (∑ y, (if (E y).2 = raw then G x (E y).1 else 0) * ξ y) = ∑ a, G x a * ξ (E.symm (a,raw))
  simp only [ite_mul,zero_mul]
  change (∑ y, f y) = _
  rw [← E.symm.sum_comp f,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [f,Equiv.apply_symm_apply,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- Install the live clear amplitude on the original surviving wires
with fixed values on every retired or previously measured direction. -/
noncomputable def originalNodeRetiredTerminalColumn
    (raw : cvqcPrivate3_Raw v × cvqcPrivate3_Inactive v × SyndromeRetiredBank v)
    (ψ : P.cvqcPrivate3_Keep node member → ℂ) : QState ambient :=
  let E := P.originalNodeRetiredTerminalBasis node member
  fun x => if (E x).2 = raw then ψ (E x).1 else 0

theorem originalNodeRetiredTerminalOuter_column {n : ℕ} (raw : cvqcPrivate3_Raw v × cvqcPrivate3_Inactive v × SyndromeRetiredBank v)
    (G : Matrix (Qubits n) (P.cvqcPrivate3_Keep node member) ℂ) (ψ : P.cvqcPrivate3_Keep node member → ℂ) :
    P.originalNodeRetiredTerminalOuter node member raw G *ᵥ
      P.originalNodeRetiredTerminalColumn node member raw ψ = G *ᵥ ψ := by
  let E := P.originalNodeRetiredTerminalBasis node member
  let x := P.originalNodeRetiredTerminalColumn node member raw ψ
  have hψ : (fun a => x (E.symm (a,raw))) = ψ := by
    funext a
    change (if (E (E.symm (a,raw))).2 = raw then ψ (E (E.symm (a,raw))).1 else 0) = ψ a
    rw [E.apply_symm_apply,if_pos rfl]
  have h := P.originalNodeRetiredTerminalOuter_mulVec node member raw G x
  dsimp only at h
  exact h.trans (congrArg (G *ᵥ ·) hψ)

/-- Reinstating the separated physical packet directions as a fixed
basis word preserves the full joint ciphertext reference budget. -/
theorem originalNodeRetiredTerminalOuter_reference {n : ℕ}
    (raw : cvqcPrivate3_Raw v × cvqcPrivate3_Inactive v × SyndromeRetiredBank v)
    (G : Matrix (Qubits n) (P.cvqcPrivate3_Keep node member) ℂ)
    (Ω : Matrix (P.cvqcPrivate3_Keep node member) (P.cvqcPrivate3_Keep node member) ℂ) :
    let E := P.originalNodeRetiredTerminalBasis node member
    let R := cvqcPrivate3_Raw v × cvqcPrivate3_Inactive v × SyndromeRetiredBank v
    let ρ : Matrix (P.cvqcPrivate3_Keep node member × R) (P.cvqcPrivate3_Keep node member × R) ℂ := Ω ⊗ₖ
      Matrix.of fun a b => if a = raw ∧ b = raw then (1 : ℂ) else 0
    refMass (ρ.submatrix E E) (P.originalNodeRetiredTerminalOuter node member raw G) = refMass Ω G := by
  intro E R ρ
  let K : Matrix (Qubits n) (P.cvqcPrivate3_Keep node member × R) ℂ := Matrix.of fun x y => if y.2 = raw then G x y.1 else 0
  have hK : P.originalNodeRetiredTerminalOuter node member raw G = K.submatrix id E := rfl
  unfold refMass
  rw [hK,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id,fixedReportLift_mul raw G Ω]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


