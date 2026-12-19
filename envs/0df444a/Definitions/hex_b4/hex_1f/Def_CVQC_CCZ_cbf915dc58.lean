-- Prove2me | Definitions.hex_b4.hex_1f.Def_CVQC_CCZ_cbf915dc58
-- name    : CVQC_CCZ_cbf915dc58
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:05:54.923753+00:00
-- url     : https://prove2.me/theorems/b41ff6d5-f4db-54ba-9143-64817704239b
-- title:
--   CCZ Native Original Decoder Clear Retire Budget
-- statement:
--   - **CCZ Native Original Decoder Clear Retire Budget.** The original clear receiver frame preserves the full norm, including coherence with every unmeasured reference register.
--   - **CCZ Native Original Decoder Fault Reference.** The reconstructed original outside decoder Pauli acts unitarily on its original still-live data registers.
--   - **CCZ Native Original Double Retired Column.** One pure retained column after tracing the original inactive and lower words, preserving arbitrary joint amplitudes on the original parent and all passive coordinates.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalDecoderClearRetireBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderClearRetireBudget.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderFaultReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderFaultReference.lean), [Lem_QSampVerif_CCZNativeOriginalDoubleRetiredColumn](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDoubleRetiredColumn.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderClearRetireBudget.lean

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

import Definitions.hex_b3.hex_95.Def_CVQC_CCZ_eff0d1be22
import Definitions.hex_65.hex_72.Def_CVQC_CCZ_2616d90ab7
import Definitions.hex_fb.hex_50.Def_CVQC_CCZ_c5ab5b71e9
import Definitions.hex_87.hex_97.Def_CVQC_CCZ_56db55f7e0


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderClearRetireBudget


set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 1800
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode Distillation NativeFixedTranscript CCZInjection
open scoped Classical Matrix Kronecker MatrixOrder ComplexOrder

private abbrev cvqcPrivate1_Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev cvqcPrivate1_Word (v : ℕ) := NativeMeasuredWord (cvqcPrivate1_Width v)
private abbrev cvqcPrivate1_InactiveReports (v : ℕ) := OriginalDecoderInactiveSlot → Report v

/-- The original clear receiver frame preserves the full norm, including
coherence with every unmeasured reference register. -/
theorem originalDecoderReceiverFrame_mul_adjoint {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (b : Fin 11 → BellLabel) :
    let T := originalDecoderReceiverFrame (v := v) (R := R) b
    T * Tᴴ = 1 := by
  intro T
  let A := originalDecoderRetainedReportEquiv v R
  let key : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun j => ⟨dataMask (b j).1,dataMask (b j).2⟩)
  let U := packetBankPadMatrix (Equiv.refl _) (originalDecoderRetainedKeyEquiv v key)
  have hT : T = (U ⊗ₖ (1 : Matrix R R ℂ)).submatrix A A :=
    originalDecoderRetainedPad_packetBank (Equiv.refl _) key 1
  have hU : U * Uᴴ = 1 := packetBankPadMatrix_mul_conjTranspose _ _
  rw [hT,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,hU,Matrix.mul_one,Matrix.one_kronecker_one]
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq]

private theorem cvqcPrivate1_decoderAmplitudeDensity_trace {A : Type*} [Fintype A] (ψ : A → ℂ) :
    (amplitudeDensity ψ).trace.re = ∑ x, ‖ψ x‖ ^ 2 := by
  simp only [amplitudeDensity,Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- The inverse Bell frame and retirement add no clear weight. This
identity holds for the whole carried joint amplitude. -/
theorem originalDecoderRetiredClearColumn_norm {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (decoded : Fin 11 → BellLabel) (ψ : OriginalDecoderPadReference v R → ℂ) :
    (∑ r : cvqcPrivate1_InactiveReports v, ∑ x, ‖originalDecoderRetiredClearColumn decoded ψ r x‖ ^ 2) =
      ∑ z, ‖ψ z‖ ^ 2 := by
  let T := originalDecoderReceiverFrame (v := v) (R := R) decoded
  let E := originalDecoderActiveBasis v R
  let f (z : OriginalDecoderPadReference v R) := ‖(Tᴴ *ᵥ ψ) z‖ ^ 2
  change (∑ r : cvqcPrivate1_InactiveReports v, ∑ x : RegisterBasis v 3 × R, f (E.symm (r,x))) = _
  have hReindex : (∑ r : cvqcPrivate1_InactiveReports v, ∑ x : RegisterBasis v 3 × R, f (E.symm (r,x))) = ∑ z, f z :=
    (Fintype.sum_prod_type (fun x => f (E.symm x))).symm.trans (E.symm.sum_comp f)
  rw [hReindex]
  change (∑ z, ‖(Tᴴ *ᵥ ψ) z‖ ^ 2) = _
  rw [← cvqcPrivate1_decoderAmplitudeDensity_trace,← cvqcPrivate1_decoderAmplitudeDensity_trace ψ,syndromeDecoderDensity_mulVec,
    Matrix.conjTranspose_conjTranspose,Matrix.trace_mul_comm (Tᴴ * amplitudeDensity ψ) T,
    ← Matrix.mul_assoc,originalDecoderReceiverFrame_mul_adjoint,Matrix.one_mul]

/-- At each fixed original decoder Pauli history the accepted clear
rows and all retired clear labels together spend at most the incoming
coherent plaintext weight. -/
theorem originalDecoderLiteralClearRetired_norm_le {v ambient : ℕ} {R : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : ℕ → cvqcPrivate1_Word v × cvqcPrivate1_Word v)
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ) :
    let m : ℕ → ℕ := fun _ => cvqcPrivate1_Width v
    let path := originalDecoderLiteralReadPath cap F π decoded
    let w i := path.select i (path.raw i)
    let test (i : ℕ) (_ : cvqcPrivate1_Word v) := path.accept i
    let Y := FutureUseOutcomes m w test 0 11
    let row (y : Y) := originalDecoderLiteralClearRow π cap F decoded q φ y
    (∑ y : Y, ∑ r : cvqcPrivate1_InactiveReports v, ∑ x, ‖originalDecoderRetiredClearColumn decoded (row y) r x‖ ^ 2) ≤
      ∑ x : (Fin 11 → BellRecord v) × OriginalDecoderPadReference v R, ‖φ x.1 x.2‖ ^ 2 := by
  intro m path w test Y row
  simp only [originalDecoderRetiredClearColumn_norm]
  let ξ (x : (Fin 11 → BellRecord v) × OriginalDecoderPadReference v R) := φ x.1 x.2
  let W := originalDecoderLiteralClearDensity π cap F decoded q φ (1 : Matrix (OriginalDecoderPadReference v R) _ ℂ)
  have hBound := originalDecoderLiteralClearDensity_le_marginal π cap F decoded q φ
  change W ≤ traceExtracted (amplitudeDensity ξ) at hBound
  have hTrace : W.trace.re ≤ (amplitudeDensity ξ).trace.re := by
    have hPos := (Matrix.le_iff.mp hBound).trace_nonneg
    rw [Matrix.trace_sub,traceExtracted_trace] at hPos
    exact sub_nonneg.mp (by simpa only [Complex.sub_re] using (Complex.nonneg_iff.mp hPos).1)
  have hw : W = ∑ y : Y, amplitudeDensity (row y) := by
    have h := originalDecoderLiteralClearDensity_rows π cap F decoded q φ (1 : Matrix (OriginalDecoderPadReference v R) _ ℂ)
    simpa only [Matrix.one_mulVec] using h
  rw [hw,Matrix.trace_sum,Complex.re_sum] at hTrace
  simpa only [cvqcPrivate1_decoderAmplitudeDensity_trace] using hTrace

/-- The actual accepted decoder rows and clear retirements yield a
joint Kraus family on the original parent triple and the other bad
registers. The latter keep their existing coherent operators. -/
theorem originalDecoderLiteralClearRetired_jointKraus {v ambient : ℕ} {R J S V : Type*}
    [Fintype R] [DecidableEq R] [Fintype J] [Fintype S] [Fintype V] [DecidableEq S]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields ambient)
    (decoded : Fin 11 → BellLabel) (q : ℕ → cvqcPrivate1_Word v × cvqcPrivate1_Word v)
    (φ : J → (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
    (parent : RegisterBasis v 3 × R → ℂ) (hParent : ∑ x, ‖parent x‖ ^ 2 = 1)
    (C : J → Matrix V S ℂ)
    (hInput : (∑ j, (∑ x : (Fin 11 → BellRecord v) × OriginalDecoderPadReference v R, ‖φ j x.1 x.2‖ ^ 2) •
      ((C j)ᴴ * C j)) ≤ 1) :
    let m : ℕ → ℕ := fun _ => cvqcPrivate1_Width v
    let path := originalDecoderLiteralReadPath cap F π decoded
    let w i := path.select i (path.raw i)
    let test (i : ℕ) (_ : cvqcPrivate1_Word v) := path.accept i
    let Y := FutureUseOutcomes m w test 0 11
    let row (j : J) (y : Y) := originalDecoderLiteralClearRow π cap F decoded q (φ j) y
    let branch (j : J) (u : Y × cvqcPrivate1_InactiveReports v) := originalDecoderRetiredClearColumn decoded (row j u.1) u.2
    let M (j : J) (u : Y × cvqcPrivate1_InactiveReports v) := retainRankOne parent (branch j u)
    (∀ j u, M j u *ᵥ parent = branch j u) ∧
      (∑ j, ∑ u : Y × cvqcPrivate1_InactiveReports v, (((M j u)ᴴ * M j u) ⊗ₖ ((C j)ᴴ * C j))) ≤ 1 := by
  intro m path w test Y row branch M
  refine ⟨fun j u => retainRankOne_apply parent (branch j u) hParent,?_⟩
  apply retainRankOne_joint_budget parent hParent
  refine (Finset.sum_le_sum fun j _ => ?_).trans hInput
  apply Matrix.le_iff.mpr
  rw [← sub_smul]
  apply (Matrix.PosSemidef.smul (Matrix.posSemidef_conjTranspose_mul_self (C j)))
  apply sub_nonneg.mpr
  let g (u : Y × cvqcPrivate1_InactiveReports v) := ∑ x, ‖branch j u x‖ ^ 2
  have hReindex := Fintype.sum_prod_type g
  change (∑ u : Y × cvqcPrivate1_InactiveReports v, g u) ≤ _
  rw [hReindex]
  exact originalDecoderLiteralClearRetired_norm_le π cap F decoded q (φ j)

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderFaultReference


set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate2_Old (v : ℕ) := OriginalDecoderOutsideData → Report v

/-- The reconstructed original outside decoder Pauli acts unitarily on
its original still-live data registers. -/
theorem originalDecoderRetainedPauli_mul_adjoint {v : ℕ} {R : Type*}
    [Fintype R] [DecidableEq R] (p : OriginalDecoderOutsideData → Pad (Positions v)) :
    let T := originalDecoderRetainedPauli (Ref := R) p
    T * Tᴴ = 1 := by
  intro T
  let A := originalDecoderRetainedReportEquiv v R
  let key : OriginalDecoderOutsidePads v := (p,fun _ => ⟨0,0⟩)
  let U := packetBankPadMatrix (Equiv.refl _) (originalDecoderRetainedKeyEquiv v key)
  have hT : T = (U ⊗ₖ (1 : Matrix R R ℂ)).submatrix A A :=
    originalDecoderRetainedPad_packetBank (Equiv.refl _) key 1
  have hU : U * Uᴴ = 1 := packetBankPadMatrix_mul_conjTranspose _ _
  rw [hT,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,hU,Matrix.mul_one,Matrix.one_kronecker_one]
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq]

/-- Absorbing the reconstructed outside Pauli in the ciphertext
operator preserves the uniformly mixed original decoder reference. -/
theorem originalDecoderRetainedPauli_uniformReference {v : ℕ} {R : Type*}
    [Fintype R] [DecidableEq R] (p : OriginalDecoderOutsideData → Pad (Positions v)) (Ω : Matrix R R ℂ) :
    let T := originalDecoderRetainedPauli (Ref := R) p
    let U := liveReference (cvqcPrivate2_Old v) (liveReference (RegisterBasis v 11) Ω)
    T * U * Tᴴ = U := by
  intro T U
  let V : Matrix (OriginalDecoderPadReference v R) (OriginalDecoderPadReference v R) ℂ :=
    (1 : Matrix (cvqcPrivate2_Old v) _ ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ Ω)
  let c : ℂ := (Fintype.card (RegisterBasis v 11) : ℂ)⁻¹ * (Fintype.card (cvqcPrivate2_Old v) : ℂ)⁻¹
  have hU : U = c • V := by
    simp only [U,liveReference,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,V,c]
  have hComm : T * V = V * T := originalDecoderRetainedPauli_commuteExternal p Ω
  have hT : T * Tᴴ = 1 := originalDecoderRetainedPauli_mul_adjoint (R := R) p
  rw [hU,Matrix.mul_smul,Matrix.smul_mul,hComm,Matrix.mul_assoc,hT,Matrix.mul_one]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDoubleRetiredColumn


set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev cvqcPrivate3_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate3_Rest := P.OriginalDecoderNoLowerReference node member
private abbrev cvqcPrivate3_Ret := P.OriginalDecoderRetainedBasis node member
private abbrev cvqcPrivate3_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v

private theorem cvqcPrivate3_traceExtracted_reindex_pure_sum {A B C I : Type*} [Fintype A] [Fintype I]
    (L : C ≃ A × B) (X : I → C → ℂ) :
    traceExtracted ((∑ i, amplitudeDensity (X i)).submatrix L.symm L.symm) =
      ∑ i : I, ∑ a : A, amplitudeDensity (fun b => X i (L.symm (a,b))) := by
  ext a b
  simp only [traceExtracted,Matrix.of_apply,Matrix.submatrix_apply,Matrix.sum_apply,
    amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply]
  exact Finset.sum_comm

private noncomputable def cvqcPrivate3_originalNodeInactiveClearColumn
    (decoded : Fin 11 → BellLabel) (ψ : P.cvqcPrivate3_Ret node member → ℂ) (i : cvqcPrivate3_Inactive v) :
    RegisterBasis v 3 × P.cvqcPrivate3_Ext node member → ℂ :=
  let E := originalDecoderActiveBasis v (P.cvqcPrivate3_Ext node member)
  let D : Matrix (P.cvqcPrivate3_Ret node member) (P.cvqcPrivate3_Ret node member) ℂ :=
    originalDecoderReceiverFrame (R := P.cvqcPrivate3_Ext node member) decoded
  fun x => (Dᴴ *ᵥ ψ) (E.symm (i,x))

/-- One pure retained column after tracing the original inactive and lower
words, preserving arbitrary joint amplitudes on the original parent and
all passive coordinates. -/
noncomputable def originalNodeDoubleRetiredClearColumn
    (π : Equiv.Perm (Positions v)) (decoded : Fin 11 → BellLabel) (k : RegisterKeys v 3)
    (ψ : P.OriginalDecoderRetainedBasis node member → ℂ) (i : cvqcPrivate3_Inactive v) (l : SyndromeRetiredBank v) :
    RegisterBasis v 3 × P.cvqcPrivate3_Rest node member → ℂ :=
  let L := P.originalDecoderActiveLowerBasis node member
  let V : Matrix (RegisterBasis v 3 × P.cvqcPrivate3_Ext node member) _ ℂ :=
    packetBankPadMatrix π k ⊗ₖ (1 : Matrix (P.cvqcPrivate3_Ext node member) (P.cvqcPrivate3_Ext node member) ℂ)
  fun x => (V *ᵥ P.cvqcPrivate3_originalNodeInactiveClearColumn node member decoded ψ i) (L.symm (l,x))

private theorem cvqcPrivate3_decoderRetiredClearColumn_on {w : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (I : Fintype (OriginalDecoderPadReference w R)) (b : Fin 11 → BellLabel)
    (ψ : OriginalDecoderPadReference w R → ℂ) (i : cvqcPrivate3_Inactive w) (x : RegisterBasis w 3 × R) :
    letI := I
    ((originalDecoderReceiverFrame b)ᴴ *ᵥ ψ) ((originalDecoderActiveBasis w R).symm (i,x)) =
      originalDecoderRetiredClearColumn b ψ i x := by
  have hI : I = instFintypeProd (OriginalDecoderOutsideData → Report w) (RegisterBasis w 11 × R) :=
    Subsingleton.elim _ _
  cases hI
  rfl

/-- The physical double retirement applies the final pad after the
same clear inverse frame on the original one-bank retirement chart. -/
theorem originalNodeDoubleRetiredClearColumn_eq_retired
    (π : Equiv.Perm (Positions v)) (decoded : Fin 11 → BellLabel) (k : RegisterKeys v 3)
    (ψ : P.cvqcPrivate3_Ret node member → ℂ) (i : cvqcPrivate3_Inactive v) (l : SyndromeRetiredBank v)
    (x : RegisterBasis v 3 × P.cvqcPrivate3_Rest node member) :
    let V : Matrix (RegisterBasis v 3 × P.cvqcPrivate3_Ext node member) _ ℂ :=
      packetBankPadMatrix π k ⊗ₖ (1 : Matrix (P.cvqcPrivate3_Ext node member) (P.cvqcPrivate3_Ext node member) ℂ)
    P.originalNodeDoubleRetiredClearColumn node member π decoded k ψ i l x =
      (V *ᵥ originalDecoderRetiredClearColumn decoded ψ i)
        ((P.originalDecoderActiveLowerBasis node member).symm (l,x)) := by
  intro V
  unfold originalNodeDoubleRetiredClearColumn
  congr 1
  funext a
  exact cvqcPrivate3_decoderRetiredClearColumn_on (P.originalDecoderRetainedBasis_fintype node member) decoded ψ i a

/-- In the exact original decoder density, tracing the two retired clear
packet banks gives the sum of these pure joint columns. -/
theorem originalNodeDoubleRetiredClearColumn_marginal
    (π : Equiv.Perm (Positions v)) (decoded : Fin 11 → BellLabel) (k : RegisterKeys v 3)
    (ψ : P.OriginalDecoderRetainedBasis node member → ℂ) :
    let L := P.originalDecoderActiveLowerBasis node member
    traceExtracted ((P.originalDecoderNativeActiveRow node member π decoded k ψ).submatrix L.symm L.symm) =
      ∑ i : cvqcPrivate3_Inactive v, ∑ l : SyndromeRetiredBank v,
        amplitudeDensity (P.originalNodeDoubleRetiredClearColumn node member π decoded k ψ i l) := by
  intro L
  let R := P.cvqcPrivate3_Ret node member
  let E := originalDecoderActiveBasis v (P.cvqcPrivate3_Ext node member)
  let D : Matrix R R ℂ := originalDecoderReceiverFrame (R := P.cvqcPrivate3_Ext node member) decoded
  let V : Matrix (RegisterBasis v 3 × P.cvqcPrivate3_Ext node member) _ ℂ :=
    packetBankPadMatrix π k ⊗ₖ (1 : Matrix (P.cvqcPrivate3_Ext node member) (P.cvqcPrivate3_Ext node member) ℂ)
  let C (i : cvqcPrivate3_Inactive v) := P.cvqcPrivate3_originalNodeInactiveClearColumn node member decoded ψ i
  let X (i : cvqcPrivate3_Inactive v) := V *ᵥ C i
  have hTrace : traceExtracted ((amplitudeDensity (Dᴴ *ᵥ ψ)).submatrix E.symm E.symm) =
      ∑ i, amplitudeDensity (C i) := by
    ext a b
    simp only [traceExtracted,Matrix.of_apply,Matrix.submatrix_apply,Matrix.sum_apply,
      amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,C,cvqcPrivate3_originalNodeInactiveClearColumn]
    rfl
  have h : P.originalDecoderNativeActiveRow node member π decoded k ψ =
      ∑ i : cvqcPrivate3_Inactive v, amplitudeDensity (X i) := by
    change V * traceExtracted ((amplitudeDensity (Dᴴ *ᵥ ψ)).submatrix E.symm E.symm) * Vᴴ = _
    rw [hTrace,Matrix.mul_sum,Matrix.sum_mul]
    simp only [syndromeDecoderDensity_mulVec,X]
  rw [h]
  exact cvqcPrivate3_traceExtracted_reindex_pure_sum L X

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


