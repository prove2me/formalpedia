-- Prove2me | Definitions.hex_89.hex_2e.Def_CVQC_CCZ_3890067b85
-- name    : CVQC_CCZ_3890067b85
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:25:03.295317+00:00
-- url     : https://prove2.me/theorems/892e2191-40aa-5894-9e6d-befdddc3c931
-- title:
--   CCZ Native Original Frontier Reference
-- statement:
--   - **CCZ Native Original Frontier Reference.** The exact sum of the physical frontier's normalized unopened-basis operations preserves the carried joint reference. This holds for a coherent or mixed outside operator on every untouched physical wire.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalFrontierReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierReference.lean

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

import Definitions.hex_e3.hex_6b.Def_CVQC_CCZ_c77108addd



set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private theorem normalizedBasisForFrontier_density_sum {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] :
    ∑ i : A, amplitudeDensity (normalizedBasisForFrontier i) = nativePacketUniformReference A := by
  let w : ℂ := (Real.sqrt (Fintype.card A) : ℂ)⁻¹
  have hw : w * star w = (Fintype.card A : ℂ)⁻¹ := by
    unfold w
    simp only [star_inv₀,Complex.star_def,Complex.conj_ofReal]
    rw [← mul_inv_rev,← Complex.ofReal_mul,← sq,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  ext a b
  by_cases h : a = b
  · subst b
    simp only [Matrix.sum_apply,amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,
      normalizedBasisForFrontier,apply_ite star,star_zero,ite_mul,mul_ite,zero_mul,mul_zero,
      if_true,Finset.sum_ite_eq,Finset.mem_univ,nativePacketUniformReference,
      Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_one]
    exact hw
  · have hTerm (i : A) : amplitudeDensity (normalizedBasisForFrontier i) a b = 0 := by
      by_cases ha : a = i
      · have hb : b ≠ i := fun he => h (ha.trans he.symm)
        simp only [amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,normalizedBasisForFrontier,
          if_neg hb,star_zero,mul_zero]
      · simp only [amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,normalizedBasisForFrontier,if_neg ha,zero_mul]
    simp only [Matrix.sum_apply,hTerm,Finset.sum_const_zero,nativePacketUniformReference,
      Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,if_neg h,mul_zero]

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Outside := AmbientPacketReference (P.fullBankPlace node member)
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Reports (v : ℕ) := Use v × Tail v × Inactive v × SyndromeRetiredBank v

/-- The exact sum of the physical frontier's normalized unopened-basis
operations preserves the carried joint reference. This holds for a
coherent or mixed outside operator on every untouched physical wire. -/
theorem originalNodeFrontierParent_reference_sum {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Reports v)
    (K : Matrix (Qubits n) (RegisterBasis v 3 × P.Passive node member) ℂ)
    (Ω : Matrix (P.Outside node member) (P.Outside node member) ℂ) :
    let E := P.originalNodeRetiredParentPlacement node member split tr
    let M := P.originalNodeRetiredParentAmbient node member split tr raw K
    let D (a : Alt v) := P.originalNodeRetiredParentInactiveDiagonal node member split tr raw (normalizedBasisForFrontier a)
    let live (x : RegisterBasis v 3 × P.Passive node member) := (x.1,x.2.2)
    let Ω₀ : Matrix (RegisterBasis v 3 × P.Passive node member) _ ℂ :=
      (liveReference (RegisterBasis v 3) Ω).submatrix live live
    let fixed : Matrix (Reports v) _ ℂ := Matrix.of fun a b => if a = raw ∧ b = raw then 1 else 0
    (∑ a : Alt v, refMass ((Ω₀ ⊗ₖ fixed).submatrix E E) (M * D a)) =
      refMass (liveReference (RegisterBasis v 3) (liveReference (Alt v) Ω)) K := by
  intro E M D live Ω₀ fixed
  have hEach (a : Alt v) : refMass ((Ω₀ ⊗ₖ fixed).submatrix E E) (M * D a) =
      refMass (liveReference (RegisterBasis v 3) (amplitudeDensity (normalizedBasisForFrontier a) ⊗ₖ Ω)) K :=
    P.originalNodeRetiredParentAmbient_absorb_uniformReference node member split tr raw K (normalizedBasisForFrontier a) Ω
  simp only [hEach]
  rw [← refMass_sum]
  apply congrArg (fun X => refMass X K)
  ext x y
  simp only [Matrix.sum_apply,liveReference,Matrix.kroneckerMap_apply,← Finset.mul_sum,← Finset.sum_mul]
  let u : Matrix (Alt v) (Alt v) ℂ := ∑ a : Alt v, amplitudeDensity (normalizedBasisForFrontier a)
  have h := congrFun (congrFun (normalizedBasisForFrontier_density_sum (A := Alt v)) x.2.1) y.2.1
  simp only [Matrix.sum_apply] at h
  congr 1
  calc
    _ = u x.2.1 y.2.1 * Ω x.2.2 y.2.2 := by simp only [u,Matrix.sum_apply,Finset.sum_mul]
    _ = _ := by
      simp only [u,Matrix.sum_apply,h]
      rfl

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


