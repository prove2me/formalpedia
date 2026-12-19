-- Prove2me | Definitions.hex_f1.hex_78.Def_CVQC_CCZ_7305a0d185
-- name    : CVQC_CCZ_7305a0d185
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:52:16.591659+00:00
-- url     : https://prove2.me/theorems/f1788c0e-4f4e-5835-9806-25cdb5695684
-- title:
--   CCZ Native Original Active Lower Average
-- statement:
--   - **CCZ Native Original Active Lower Average.** Separate the carried lower bank while keeping the original three live magic packets and all other external wires.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalActiveLowerAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalActiveLowerAverage.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalActiveLowerAverage.lean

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

import Definitions.hex_19.hex_ad.Def_CVQC_CCZ_017667deef



set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev RefW := {j : Fin ambient // j ∉ Set.range (P.syndromePlace node member)}
private abbrev Rest := P.OriginalDecoderNoLowerReference node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev In := RegisterBasis v 42 × P.Ref node member
private abbrev Out := OriginalDecoderBasis v (P.Ret node member) 0
private abbrev Bank (v : ℕ) := OriginalDecoderRemaining 0 → BellRecord v
private abbrev Old (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

/-- Separate the carried lower bank while keeping the original
three live magic packets and all other external wires. -/
noncomputable def originalDecoderActiveLowerBasis :
    RegisterBasis v 3 × P.Ext node member ≃ SyndromeRetiredBank v × (RegisterBasis v 3 × P.Rest node member) :=
  let E := P.originalDecoderLowerBasis node member
  let swap : RegisterBasis v 3 × (SyndromeRetiredBank v × P.Rest node member) ≃
      SyndromeRetiredBank v × (RegisterBasis v 3 × P.Rest node member) :=
    ⟨fun a => (a.2.1,a.1,a.2.2),fun a => (a.2.1,a.1,a.2.2),fun _ => rfl,fun _ => rfl⟩
  ((Equiv.refl _).prodCongr E).trans swap

private theorem originalDecoderExternalLowerPad_active
    (π : Equiv.Perm (Positions v)) (k : Lower v) :
    let E := P.originalDecoderActiveLowerBasis node member
    let L := packetBankPadMatrix π (originalUseRetiredKeyEquiv v k)
    (1 : Matrix (RegisterBasis v 3) _ ℂ) ⊗ₖ P.originalDecoderExternalLowerPad node member π k =
      (L ⊗ₖ (1 : Matrix (RegisterBasis v 3 × P.Rest node member) _ ℂ)).submatrix E E := by
  intro E L
  let F := P.originalDecoderLowerBasis node member
  ext a b
  simp only [originalDecoderExternalLowerPad,Matrix.kroneckerMap_apply,Matrix.submatrix_apply,Matrix.one_apply]
  have hx : E a = ((F a.2).1,a.1,(F a.2).2) := rfl
  have hy : E b = ((F b.2).1,b.1,(F b.2).2) := rfl
  rw [hx,hy]
  simp only [F,L,Prod.mk.injEq]
  by_cases h : a.1 = b.1 <;>
    by_cases h' : (P.originalDecoderLowerBasis node member a.2).2 = (P.originalDecoderLowerBasis node member b.2).2 <;>
    simp only [h,h',and_true,and_false,if_true,if_false,one_mul,mul_one,mul_zero,zero_mul]

/-- The lower key average retires the original carried lower bank on
the active output. Its ciphertext report and the clear marginal are
kept separately on the same physical parent and outside reference. -/
theorem originalDecoderExternalLowerPad_average {B : Type*}
    (π : Equiv.Perm (Positions v))
    (H : Matrix B (RegisterBasis v 3 × P.Ext node member) ℂ)
    (σ : Matrix (RegisterBasis v 3 × P.Ext node member) (RegisterBasis v 3 × P.Ext node member) ℂ) :
    let E := P.originalDecoderActiveLowerBasis node member
    let L (k : Lower v) : Matrix (RegisterBasis v 3 × P.Ext node member) _ ℂ :=
      (1 : Matrix (RegisterBasis v 3) _ ℂ) ⊗ₖ P.originalDecoderExternalLowerPad node member π k
    let H' (a : SyndromeRetiredBank v) := discardedResourceResidual (H.submatrix id E.symm) a
    let τ := traceExtracted (σ.submatrix E.symm E.symm)
    (Fintype.card (Lower v) : ℂ)⁻¹ • (∑ k : Lower v,
      let A : Matrix B (RegisterBasis v 3 × P.Ext node member) ℂ := H * L k
      A * σ * Aᴴ) =
      ∑ a : SyndromeRetiredBank v, H' a * τ * (H' a)ᴴ := by
  intro E L H' τ
  have hL (k : Lower v) : L k =
      (packetBankPadMatrix π (originalUseRetiredKeyEquiv v k) ⊗ₖ
        (1 : Matrix (RegisterBasis v 3 × P.Rest node member) _ ℂ)).submatrix E E :=
    P.originalDecoderExternalLowerPad_active node member π k
  let ρ := liveReference (SyndromeRetiredBank v) τ
  have hAverage : (Fintype.card (Lower v) : ℂ)⁻¹ • ∑ k : Lower v, L k * σ * (L k)ᴴ = ρ.submatrix E E := by
    simp only [hL]
    exact packetBankPadMatrix_indexed_average_on π E (originalUseRetiredKeyEquiv v) σ
  calc
    _ = H * ((Fintype.card (Lower v) : ℂ)⁻¹ • ∑ k : Lower v, L k * σ * (L k)ᴴ) * Hᴴ := by
      dsimp only
      simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,
        Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = H * (ρ.submatrix E E) * Hᴴ := by rw [hAverage]
    _ = (H.submatrix id E.symm) * ρ * (H.submatrix id E.symm)ᴴ := by
      have hH : H = (H.submatrix id E.symm).submatrix id E := by
        ext a b
        simp only [Matrix.submatrix_apply,id_eq,Equiv.symm_apply_apply]
      conv_lhs => rw [hH]
      rw [Matrix.conjTranspose_submatrix]
      change (H.submatrix id E.symm).submatrix (Equiv.refl _) E * ρ.submatrix E E *
        ((H.submatrix id E.symm)ᴴ).submatrix E (Equiv.refl _) = _
      rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
      rfl
    _ = _ := by
      have h := discardedResourceResidual_reconstruct (H.submatrix id E.symm) τ
      simpa only [ρ,liveReference,Complex.ofReal_inv,Complex.ofReal_natCast,H'] using h.symm

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


