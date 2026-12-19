-- Prove2me | Definitions.hex_6a.hex_a6.Def_CVQC_CCZ_be12585b51
-- name    : CVQC_CCZ_be12585b51
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:26:37.411957+00:00
-- url     : https://prove2.me/theorems/6aa6c3da-f59c-5eaf-b50b-e219cb3a43c7
-- title:
--   CCZ Native Original Future Pad Average
-- statement:
--   - **CCZ Native Original Future Pad Average.** The original complement of a node consists of all future live packet words and the remaining exterior. It is the very same chart used in the normalized physical frontier reference.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalFuturePadAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFuturePadAverage.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFuturePadAverage.lean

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

import Definitions.hex_fc.hex_ec.Def_CVQC_CCZ_ce819a4c4d
import Definitions.hex_02.hex_a8.Def_CVQC_CCZ_676e89a337



set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8200

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Placed (v roles ambient : ℕ) := Fin roles × Fin (3*7^v) ↪ Fin ambient

private theorem outsideFill_value {v roles ambient : ℕ} (p : Placed v roles ambient)
    (x : AmbientPacketReference p) (j : {j : Fin ambient // j ∉ Set.range p}) :
    (ambientPacketBasis p).symm (0,x) j.1 = x j :=
  congrFun (congrArg Prod.snd ((ambientPacketBasis p).apply_symm_apply (0,x))) j

/-- The original complement of a node consists of all future live
packet words and the remaining exterior. It is the very same chart
used in the normalized physical frontier reference. -/
noncomputable def originalCCZOutsideReferenceEquiv {v n k l ambient : ℕ}
    (p : Placed v k ambient) (q : Placed v l ambient) (all : Placed v n ambient)
    (hApart : Disjoint (Set.range p) (Set.range q))
    (hAll : Set.range all = Set.range p ∪ Set.range q) :
    AmbientPacketReference p ≃ RegisterBasis v l × AmbientPacketReference all := by
  let D := originalCCZOutsideReferenceChart p q all
  let B := ambientPacketBasis p
  let Q := ambientPacketBasis q
  let A := ambientPacketBasis all
  let input (a : RegisterBasis v l × AmbientPacketReference all) : AmbientPacketReference q :=
    fun j => if hp : j.1 ∈ Set.range p then false else
      a.2 ⟨j.1,fun h => ((Set.ext_iff.mp hAll j.1).mp h).elim hp j.2⟩
  let put (a : RegisterBasis v l × AmbientPacketReference all) := (B (Q.symm (a.1,input a))).2
  have hPut (a : RegisterBasis v l × AmbientPacketReference all) : D (put a) = a := by
    let y := Q.symm (a.1,input a)
    let x := B.symm (0,(B y).2)
    have hPacked := Q.apply_symm_apply (a.1,input a)
    have hX (j : Fin ambient) (hj : j ∉ Set.range p) : x j = y j :=
      outsideFill_value p (B y).2 ⟨j,hj⟩
    apply Prod.ext
    · change (Q x).1 = a.1
      rw [← congrArg Prod.fst hPacked]
      funext r t
      rw [ambientPacketBasis_used,ambientPacketBasis_used,hX]
      exact fun h => (Set.disjoint_left.mp hApart) h ⟨_,rfl⟩
    · funext j
      have hjp : j.1 ∉ Set.range p := fun h => j.2 ((Set.ext_iff.mp hAll j.1).mpr (Or.inl h))
      have hjq : j.1 ∉ Set.range q := fun h => j.2 ((Set.ext_iff.mp hAll j.1).mpr (Or.inr h))
      change x j.1 = a.2 j
      rw [hX _ hjp]
      exact (congrFun (congrArg Prod.snd hPacked) ⟨j.1,hjq⟩).trans (dif_neg hjp)
  have hInjective : Function.Injective D := by
    intro x y h
    funext j
    let a := B.symm (0,x)
    let b := B.symm (0,y)
    calc
      _ = a j.1 := (outsideFill_value p x j).symm
      _ = b j.1 := by
        by_cases hq : j.1 ∈ Set.range q
        · have hh : (D x).1 = (D y).1 := congrArg Prod.fst h
          exact (originalPlacedBankWord_eq_iff q a b).mp hh _ hq
        · have hAll' : j.1 ∉ Set.range all := fun h => ((Set.ext_iff.mp hAll j.1).mp h).elim j.2 hq
          exact congrFun (congrArg Prod.snd h) ⟨j.1,hAll'⟩
      _ = _ := outsideFill_value p y j
  exact ⟨D,put,fun x => hInjective (hPut (D x)),hPut⟩

/-- Independent retained keys on the actual future live packets blend
the normalized clear product into the exact same exterior reference
seen by the current original physical node. This permits arbitrary
coherence elsewhere in the ambient register. -/
theorem originalCCZFuturePad_average {v n k l ambient : ℕ}
    (p : Placed v k ambient) (q : Placed v l ambient) (all : Placed v n ambient)
    (hApart : Disjoint (Set.range p) (Set.range q))
    (hAll : Set.range all = Set.range p ∪ Set.range q)
    (π : Equiv.Perm (Positions v)) (ψ : RegisterBasis v l → ℂ) (hNorm : nativePlainMass ψ = 1)
    (ξ : AmbientPacketReference all → ℂ) :
    let D := originalCCZOutsideReferenceEquiv p q all hApart hAll
    let z (k : RegisterKeys v l) (r : AmbientPacketReference p) :=
      (packetBankPadMatrix π k *ᵥ ψ) (D r).1 * ξ (D r).2
    (Fintype.card (RegisterKeys v l) : ℂ)⁻¹ • ∑ k : RegisterKeys v l, amplitudeDensity (z k) =
      (liveReference (RegisterBasis v l) (amplitudeDensity ξ)).submatrix D D := by
  intro D z
  let φ (r : AmbientPacketReference p) := ψ (D r).1 * ξ (D r).2
  let A (k : RegisterKeys v l) :=
    (packetBankPadMatrix π k ⊗ₖ (1 : Matrix (AmbientPacketReference all) (AmbientPacketReference all) ℂ)).submatrix D D
  have hA (k : RegisterKeys v l) : A k *ᵥ φ = z k := by
    unfold A
    rw [Matrix.submatrix_mulVec_equiv]
    funext a
    have hφ : (fun (t : RegisterBasis v l × AmbientPacketReference all) => φ (D.symm t)) =
        fun t => ψ t.1 * ξ t.2 := by
      funext t
      unfold φ
      rw [D.apply_symm_apply]
    change ((packetBankPadMatrix π k ⊗ₖ (1 : Matrix (AmbientPacketReference all) (AmbientPacketReference all) ℂ)) *ᵥ
      (fun t => φ (D.symm t))) ((D a).1,(D a).2) = _
    rw [hφ,matrixTensorIdentity_mulVec]
    simp only [z,Matrix.mulVec,dotProduct,mul_assoc,Finset.sum_mul]
  have hFiber : (amplitudeDensity φ).submatrix D.symm D.symm =
      amplitudeDensity (fun x : RegisterBasis v l × AmbientPacketReference all => ψ x.1 * ξ x.2) := by
    ext a b
    simp only [amplitudeDensity,Matrix.submatrix_apply,Matrix.vecMulVec_apply,Pi.star_apply,φ,D.apply_symm_apply]
  simp only [← hA,syndromeDecoderDensity_mulVec]
  have h := packetBankPadMatrix_indexed_average_on π D (Equiv.refl (RegisterKeys v l)) (amplitudeDensity φ)
  dsimp only [Equiv.refl_apply] at h
  refine h.trans ?_
  rw [hFiber,traceExtracted_tensorAmplitude,hNorm,Complex.ofReal_one,one_smul]

end QSampVerif.TriorthogonalCCZ


