-- Prove2me | Definitions.hex_07.hex_46.Def_CVQC_CCZ_78d45d4dc3
-- name    : CVQC_CCZ_78d45d4dc3
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:01:12.967822+00:00
-- url     : https://prove2.me/theorems/0746233a-a4d3-53a3-95b0-a1f6b43031e9
-- title:
--   CCZ Native Layer Outer Prepare
-- statement:
--   - **CCZ Native Layer Outer Prepare.** The actual simultaneous layer's public ciphertext preparation acts only on its live packet coordinates and keeps the outer reference intact.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeLayerOuterPrepare](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerOuterPrepare.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerOuterPrepare.lean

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

import Definitions.hex_0f.hex_28.Def_CVQC_CCZ_c90487902f
import Definitions.hex_5d.hex_07.Def_CVQC_CCZ_753bf59572
import Definitions.hex_cc.hex_4d.Def_CVQC_CCZ_e1bec1b39e



set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker Classical

private abbrev W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

private noncomputable instance {Ref : Type*} [Fintype Ref] (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) :
    Fintype (NativeUseLayerSpectators v split tr k Ref) := by
  unfold NativeUseLayerSpectators
  infer_instance

private def focusedMap {R S : Type*} (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) (p : R → S)
    (x : NativeUseLayerSpectators v split tr k R) : NativeUseLayerSpectators v split tr k S :=
  (x.1,p x.2)

private theorem placed_input_ref {R S : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) (p : R → S)
    (x : NativeUseRegister v split tr (nativeUseLayerAddress k).2.castSucc (NativeUseLayerSpectators v split tr k R)) :
    (nativeUseLayerMapRef v split tr k p ((nativeUseLayerInputEquiv v split tr R k).symm x),
      ((nativeUseLayerInputEquiv v split tr R k).symm x).2) =
      ((nativeUseLayerInputEquiv v split tr S k).symm
        (nativeUseMapRef v split tr (nativeUseLayerAddress k).2.castSucc (focusedMap v split tr k p) x),
        x.2.2.2.2) := by
  rcases x with ⟨a,b,c,d,r⟩
  rfl

private theorem placed_output_ref {R S : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin (14*10)) (p : R → S)
    (x : NativeUseLayerRegister v split tr (k.val+1) R) :
    (nativeUseMapRef v split tr (nativeUseLayerAddress k).2.succ (focusedMap v split tr k p)
      (nativeUseLayerOutputEquiv v split tr R k x),
      (nativeUseLayerOutputEquiv v split tr R k x).2.2.2.2) =
      (nativeUseLayerOutputEquiv v split tr S k (nativeUseLayerMapRef v split tr (k.val+1) p x),x.2) := by
  rcases x with ⟨a,r⟩
  rfl

/-- The actual simultaneous layer's public ciphertext preparation acts
only on its live packet coordinates and keeps the outer reference intact. -/
theorem nativeUseLayerPrepare_mulRef {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (k : Fin (14*10)) (p : R → S) (f : R → ℂ) (φ : NativeUseLayerRegister v split tr k S → ℂ)
    (w : W v k) (x : NativeUseLayerRegister v split tr (k.val+1) R) :
    (nativeUseLayerPrepare v split tr k *ᵥ
      (fun z : NativeUseLayerRegister v split tr k R => f z.2 * φ (nativeUseLayerMapRef v split tr k p z))) (w,x) =
      f x.2 * (nativeUseLayerPrepare v split tr k *ᵥ φ) (w,nativeUseLayerMapRef v split tr (k.val+1) p x) := by
  let s := (nativeUseLayerAddress k).2
  let R' := NativeUseLayerSpectators v split tr k R
  let S' := NativeUseLayerSpectators v split tr k S
  let A := nativeUsePlacedPrepare (Ref := R') v split tr s
  let B := nativeUsePlacedPrepare (Ref := S') v split tr s
  let D := nativeUseLayerInputEquiv v split tr R k
  let E := nativeUseLayerInputEquiv v split tr S k
  let P := nativeUseLayerOutputEquiv v split tr R k
  let Q := nativeUseLayerOutputEquiv v split tr S k
  let W := nativeUseLayerWordEquiv v k
  let p' := focusedMap v split tr k p
  let f' (z : R') := f z.2
  let χ (z : NativeUseLayerRegister v split tr k R) := f z.2 * φ (nativeUseLayerMapRef v split tr k p z)
  have hR := congrFun (Matrix.submatrix_mulVec_equiv A χ (W.prodCongr P) D) (w,x)
  have hS := congrFun (Matrix.submatrix_mulVec_equiv B φ (W.prodCongr Q) E)
    (w,nativeUseLayerMapRef v split tr (k.val+1) p x)
  have hInput : χ ∘ D.symm = fun z => f' z.2.2.2 * (φ ∘ E.symm) (nativeUseMapRef v split tr s.castSucc p' z) := by
    funext z
    exact congrArg (fun y => f y.2 * φ y.1) (placed_input_ref v split tr k p z)
  change (nativeUseLayerPrepare v split tr k *ᵥ χ) (w,x) = _
  rw [show (nativeUseLayerPrepare v split tr k *ᵥ χ) (w,x) = (A *ᵥ (χ ∘ D.symm)) (W w,P x) from hR]
  rw [show (nativeUseLayerPrepare v split tr k *ᵥ φ) (w,nativeUseLayerMapRef v split tr (k.val+1) p x) =
    (B *ᵥ (φ ∘ E.symm)) (W w,Q (nativeUseLayerMapRef v split tr (k.val+1) p x)) from hS,hInput]
  exact (nativeUsePlacedPrepare_mulRef v split tr s p' f' (φ ∘ E.symm) (W w) (P x)).trans
    (congrArg (fun y => f y.2 * (B *ᵥ (φ ∘ E.symm)) (W w,y.1)) (placed_output_ref v split tr k p x))

/-- The physical live ciphertext basis excludes only the independent
outer reference, including all unopened and retired packets. -/
abbrev NativeUseLayerLive (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (k : ℕ) := ∀ i : Fin 14, NativeUseRegister v split tr (nativeUseLayerStage k i) Unit

private def unitEquiv (A : Type*) : A ≃ A × Unit where
  toFun a := (a,())
  invFun x := x.1
  left_inv _ := rfl
  right_inv := by rintro ⟨_,⟨⟩⟩; rfl

/-- The public physical preparation in the original live basis, before
tensoring with any adversarial reference. -/
noncomputable def nativeUseLayerCorePrepare (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : ℕ) :
    Matrix (W v k × NativeUseLayerLive v split tr (k+1)) (NativeUseLayerLive v split tr k) ℂ :=
  (nativeUseLayerPrepareAt (Ref := Unit) v split tr k).submatrix
    ((Equiv.refl _).prodCongr (unitEquiv _)) (unitEquiv _)

private theorem tensor_transport_of_mulRef {A B R W : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (K : Matrix (W × (B × R)) (A × R) ℂ) (J : Matrix (W × (B × Unit)) (A × Unit) ℂ)
    (h : ∀ (f : R → ℂ) (φ : A × Unit → ℂ) (w : W) (x : B) (r : R),
      (K *ᵥ (fun z => f z.2 * φ (z.1,()))) (w,x,r) = f r * (J *ᵥ φ) (w,x,())) :
    K = ((J.submatrix ((Equiv.refl W).prodCongr (unitEquiv B)) (unitEquiv A) ⊗ₖ
      (1 : Matrix R R ℂ))).submatrix (Equiv.prodAssoc W B R).symm id := by
  ext ⟨w,x,r⟩ ⟨y,s⟩
  let f (t : R) : ℂ := if t = s then 1 else 0
  let φ (z : A × Unit) : ℂ := if z = (y,()) then 1 else 0
  let χ (z : A × R) : ℂ := if z = (y,s) then 1 else 0
  have hTensor : (fun z : A × R => f z.2 * φ (z.1,())) = χ := by
    funext z
    rcases z with ⟨a,t⟩
    by_cases hA : a = y <;> by_cases hR : t = s <;> simp [f,φ,χ,hA,hR]
  have hh := h f φ w x r
  rw [hTensor] at hh
  have hχ : (K *ᵥ χ) (w,x,r) = K (w,x,r) (y,s) := by
    simp only [χ,Matrix.mulVec,dotProduct,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hφ : (J *ᵥ φ) (w,x,()) = J (w,x,()) (y,()) := by
    simp only [φ,Matrix.mulVec,dotProduct,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hf : f r = (1 : Matrix R R ℂ) r s := by
    by_cases hEq : r = s <;> simp [f,Matrix.one_apply,hEq]
  change K (w,x,r) (y,s) = J (w,x,()) (y,()) * (1 : Matrix R R ℂ) r s
  exact (hχ.symm.trans hh).trans ((congrArg (f r * ·) hφ).trans ((mul_comm _ _).trans
    (congrArg (J (w,x,()) (y,()) * ·) hf)))

/-- Exact tensor placement of the actual public layer preparation, for
all raw rows, all live ciphertext columns, and any independent reference. -/
theorem nativeUseLayerPrepareAt_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : ℕ) :
    nativeUseLayerPrepareAt (Ref := Ref) v split tr k =
      loadedCutTransport (S := Ref) (nativeUseLayerCorePrepare v split tr k) := by
  by_cases hk : k < 14*10
  · let j : Fin (14*10) := ⟨k,hk⟩
    let P := nativeUseLayerPrepare (Ref := Ref) v split tr j
    let Q := nativeUseLayerPrepare (Ref := Unit) v split tr j
    have hp : nativeUseLayerPrepareAt (Ref := Ref) v split tr k = P := dif_pos hk
    have hq : nativeUseLayerPrepareAt (Ref := Unit) v split tr k = Q := dif_pos hk
    rw [hp,nativeUseLayerCorePrepare,hq]
    apply tensor_transport_of_mulRef P Q
    intro f φ w x r
    exact nativeUseLayerPrepare_mulRef v split tr j (fun _ : Ref => ()) f φ w (x,r)
  · have hz : nativeUseLayerPrepareAt (Ref := Ref) v split tr k = 0 := dif_neg hk
    have hz₀ : nativeUseLayerPrepareAt (Ref := Unit) v split tr k = 0 := dif_neg hk
    rw [hz]
    ext row col
    simp [loadedCutTransport,nativeUseLayerCorePrepare,hz₀]

/-- In its original ciphertext basis the active public preparation is
unitary before the independent outer reference is attached. -/
theorem nativeUseLayerCorePrepare_unitary (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : ℕ) (hk : k < 14*10) :
    let W := nativeUseLayerCorePrepare v split tr k
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  dsimp only [nativeUseLayerCorePrepare]
  let Z := nativeUseLayerPrepareAt (Ref := Unit) v split tr k
  let i := unitEquiv (NativeUseLayerLive v split tr k)
  let o := (Equiv.refl (W v k)).prodCongr (unitEquiv (NativeUseLayerLive v split tr (k+1)))
  obtain ⟨h₁,h₂⟩ := nativeUseLayerPrepareAt_unitary (Ref := Unit) v split tr k hk
  rw [Matrix.conjTranspose_submatrix]
  have hI := Matrix.submatrix_mul_equiv Zᴴ Z i o i
  have hO := Matrix.submatrix_mul_equiv Z Zᴴ o i o
  change Zᴴ * Z = 1 at h₁
  change Z * Zᴴ = 1 at h₂
  rw [h₁,Matrix.submatrix_one_equiv] at hI
  rw [h₂,Matrix.submatrix_one_equiv] at hO
  exact ⟨hI,hO⟩

end QSampVerif.CCZInjection


