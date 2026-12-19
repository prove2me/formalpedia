-- Prove2me | Definitions.hex_65.hex_72.Def_CVQC_CCZ_2616d90ab7
-- name    : CVQC_CCZ_2616d90ab7
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:01:26.043143+00:00
-- url     : https://prove2.me/theorems/6572f118-5cc2-5e51-abe1-e50eb5b02315
-- title:
--   CCZ Native Original Decoder Uniform Pullback
-- statement:
--   - **CCZ Native Original Decoder Uniform Pullback.** The default reference on the original live parent and the original retired decoder bank is the same uniformly mixed decoder reference.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalDecoderUniformPullback](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderUniformPullback.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderUniformPullback.lean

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

import Definitions.hex_32.hex_93.Def_CVQC_CCZ_591866cd14
import Definitions.hex_10.hex_d1.Def_CVQC_CCZ_d7e8704494



set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev In := RegisterBasis v 42 × P.Ref node member
private abbrev Bank (v : ℕ) := OriginalDecoderRemaining 0 → BellRecord v
private abbrev Old (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev Fresh (v : ℕ) := RegisterBasis v 11 × RegisterBasis v 11
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Rest := P.OriginalDecoderNoLowerReference node member

/-- The default reference on the original live parent and the original
retired decoder bank is the same uniformly mixed decoder reference. -/
theorem originalDecoderActiveBasis_uniformReference {R : Type*} [DecidableEq R] (v : ℕ)
    (Ω : Matrix R R ℂ) :
    let E := originalDecoderActiveBasis v R
    (liveReference (Inactive v) (liveReference (RegisterBasis v 3) Ω)).submatrix E E =
      liveReference (Old v) (liveReference (RegisterBasis v 11) Ω) := by
  intro E
  let O : Matrix (OriginalDecoderPadReference v R) (OriginalDecoderPadReference v R) ℂ :=
    (1 : Matrix (Old v) _ ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ Ω)
  let T : Matrix (Inactive v × RegisterBasis v 3 × R) (Inactive v × RegisterBasis v 3 × R) ℂ :=
    (1 : Matrix (Inactive v) _ ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 3) _ ℂ) ⊗ₖ Ω)
  have hO : O.submatrix E.symm E.symm = T := originalDecoderActiveBasis_externalReference v Ω
  have hT : T.submatrix E E = O := by
    rw [← hO]
    ext a b
    simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply]
  let a : ℂ := (Fintype.card (Inactive v) : ℂ)⁻¹
  let b : ℂ := (Fintype.card (RegisterBasis v 3) : ℂ)⁻¹
  let c : ℂ := (Fintype.card (Old v) : ℂ)⁻¹
  let d : ℂ := (Fintype.card (RegisterBasis v 11) : ℂ)⁻¹
  have hCard : a*b = c*d := by
    let B : (Old v × RegisterBasis v 11 × Unit) ≃ (Inactive v × RegisterBasis v 3 × Unit) :=
      originalDecoderActiveBasis v Unit
    have h := Fintype.card_congr B
    simp only [Fintype.card_prod,Fintype.card_unit,mul_one] at h
    simpa only [a,b,c,d,Nat.cast_mul,mul_inv_rev,mul_comm] using congrArg (fun n : ℕ => (n : ℂ)⁻¹) h.symm
  have hL : (liveReference (Inactive v) (liveReference (RegisterBasis v 3) Ω)).submatrix E E =
      (a*b) • (T.submatrix E E) := by
    ext x y
    simp only [liveReference,Matrix.smul_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,smul_eq_mul,a,b,T]
    ring
  have hR : liveReference (Old v) (liveReference (RegisterBasis v 11) Ω) = (c*d) • O := by
    ext x y
    simp only [liveReference,Matrix.smul_apply,Matrix.kroneckerMap_apply,smul_eq_mul,c,d,O]
    ring
  rw [hL,hR,hCard,hT]

/-- Separating the actual lower packet bank keeps its uniform reference
independent of the original live triple and the remaining external matrix. -/
theorem originalDecoderActiveLowerBasis_uniformReference
    (Ω : Matrix (P.Rest node member) (P.Rest node member) ℂ) :
    let E := P.originalDecoderActiveLowerBasis node member
    let L := P.originalDecoderLowerBasis node member
    (liveReference (SyndromeRetiredBank v) (liveReference (RegisterBasis v 3) Ω)).submatrix E E =
      liveReference (RegisterBasis v 3) ((liveReference (SyndromeRetiredBank v) Ω).submatrix L L) := by
  intro E L
  ext a b
  have ha : E a = ((L a.2).1,a.1,(L a.2).2) := rfl
  have hb : E b = ((L b.2).1,b.1,(L b.2).2) := rfl
  simp only [liveReference,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.smul_apply,ha,hb]
  exact mul_left_comm _ _ _

private theorem card_product_instance {A B : Type*} [Fintype A] [Fintype B] (I : Fintype (A × B)) :
    @Fintype.card (A × B) I = Fintype.card A * Fintype.card B := by
  have h := congrArg (fun J : Fintype (A × B) => @Fintype.card (A × B) J)
    (Subsingleton.elim I (instFintypeProd A B))
  exact h.trans (Fintype.card_prod A B)

include P node member in
private theorem originalDecoderFullInputCard :
    Fintype.card (Bank v) * Fintype.card (Old v) * Fintype.card (RegisterBasis v 11) =
      Fintype.card (RegisterBasis v 42) * Fintype.card (Fresh v) := by
  let B := P.originalDecoderFullInputBasis node member
  let J := P.originalNodeSyndromeDecoderExternalBasis node member
  let D := ((Equiv.refl (RegisterBasis v 42)).prodCongr J).symm.trans B
  let e : RegisterBasis v 42 × (Fresh v × P.Ext node member) ≃
      Bank v × (Old v × (RegisterBasis v 11 × P.Ext node member)) := D
  let _ : Nonempty (P.Ext node member) := ⟨fun _ => false⟩
  have h := Fintype.card_congr e
  have hRet : Fintype.card (Old v × (RegisterBasis v 11 × P.Ext node member)) =
      Fintype.card (Old v) * (Fintype.card (RegisterBasis v 11) * Fintype.card (P.Ext node member)) := by
    exact (card_product_instance (P.originalDecoderRetainedBasis_fintype node member)).trans
      (congrArg (Fintype.card (Old v) * ·) (Fintype.card_prod (RegisterBasis v 11) (P.Ext node member)))
  simp only [Fintype.card_prod] at h
  rw [hRet] at h
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := P.Ext node member))
  simpa only [Nat.mul_assoc,Fintype.card_prod,Fresh] using h.symm

/-- The original inverse decoder preserves the common uniform physical
reference on the working packets and both supplied Bell endpoints. Any
joint matrix on the remaining original wires is carried unchanged. -/
theorem originalDecoderFullSyndromePrepare_uniformReference
    (Ω : Matrix (P.Ext node member) (P.Ext node member) ℂ) :
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let W : Matrix (OriginalDecoderBasis v (P.Ret node member) 0) (P.In node member) ℂ :=
      P.originalDecoderFullSyndromePrepare node member
    let R : Matrix (P.Ret node member) (P.Ret node member) ℂ :=
      liveReference (Old v) (liveReference (RegisterBasis v 11) Ω)
    let A : Matrix (P.In node member) (OriginalDecoderBasis v (P.Ret node member) 0) ℂ :=
      W.conjTranspose * originalDecoderJointReference R 0
    A * W =
      liveReference (RegisterBasis v 42) ((liveReference (Fresh v) Ω).submatrix J J) := by
  intro J W R A'
  let c : ℂ := (Fintype.card (Bank v) : ℂ)⁻¹ * ((Fintype.card (Old v) : ℂ)⁻¹ * (Fintype.card (RegisterBasis v 11) : ℂ)⁻¹)
  let c' : ℂ := (Fintype.card (RegisterBasis v 42) : ℂ)⁻¹ * (Fintype.card (Fresh v) : ℂ)⁻¹
  let A : Matrix (P.Ret node member) (P.Ret node member) ℂ :=
    (1 : Matrix (Old v) _ ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ Ω)
  let U := (1 : Matrix (Bank v) (Bank v) ℂ) ⊗ₖ A
  let T := (1 : Matrix (Fresh v) (Fresh v) ℂ) ⊗ₖ Ω
  have hCard : c = c' := by
    have h := congrArg (fun n : ℕ => ((n : ℂ)⁻¹)) (P.originalDecoderFullInputCard node member)
    simpa only [c,c',Nat.cast_mul,mul_inv_rev,mul_left_comm,mul_comm] using h
  have hU : originalDecoderJointReference R 0 = c • U := by
    change (Fintype.card (Bank v) : ℂ)⁻¹ • ((1 : Matrix (Bank v) _ ℂ) ⊗ₖ R) = _
    ext x y
    simp only [R,liveReference,Matrix.smul_apply,Matrix.kroneckerMap_apply,smul_eq_mul,c,U,A]
    ring
  have hT : liveReference (RegisterBasis v 42) ((liveReference (Fresh v) Ω).submatrix J J) =
      c' • ((1 : Matrix (RegisterBasis v 42) _ ℂ) ⊗ₖ T.submatrix J J) := by
    ext x y
    simp only [liveReference,Matrix.smul_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,smul_eq_mul,c',T]
    ring
  let H : Matrix (P.In node member) (OriginalDecoderBasis v (P.Ret node member) 0) ℂ :=
    Matrix.conjTranspose W
  have hA : A' = c • (H * U) := by
    change H * originalDecoderJointReference R 0 = _
    rw [hU,Matrix.mul_smul]
  have h := P.originalDecoderFullSyndromePrepare_externalReference node member Ω
  dsimp only at h
  rw [hA,hT,Matrix.smul_mul,hCard]
  exact congrArg (c' • ·) h

/-- Pulling the same common active-parent normalization back through all
thirteen original tail rounds uniformly fills the consumed and retired
packet addresses, with the prescribed matrix on the untouched reference. -/
theorem originalNodeTail_uniformReference
    (Ω : Matrix (P.Rest node member) (P.Rest node member) ℂ) :
    let E := ambientPacketBasis (P.syndromePlace node member)
    let L := P.originalDecoderLowerBasis node member
    let V := P.originalDecoderActiveLowerBasis node member
    let D := originalDecoderActiveBasis v (P.Ext node member)
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let Λ : Matrix (P.Ret node member) (P.Ret node member) ℂ :=
      (liveReference (Inactive v) ((liveReference (SyndromeRetiredBank v)
        (liveReference (RegisterBasis v 3) Ω)).submatrix V V)).submatrix D D
    let W : Matrix (OriginalDecoderBasis v (P.Ret node member) 0) (P.In node member) ℂ :=
      P.originalDecoderFullSyndromePrepare node member
    let B : Matrix (P.In node member) (OriginalDecoderBasis v (P.Ret node member) 0) ℂ :=
      W.conjTranspose * originalDecoderJointReference Λ 0
    let Γ : Matrix (P.In node member) (P.In node member) ℂ := B * W
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let Ξ := ((liveReference (Fresh v) ((liveReference (SyndromeRetiredBank v) Ω).submatrix L L)).submatrix J J)
    Sᴴ * extendMeasuredReference (36*(3*7^v)) Γ * S =
      (liveReference (RegisterBasis v 78) Ξ).submatrix E E := by
  intro E L V D J Λ W B Γ S Ξ
  let ρ := (liveReference (SyndromeRetiredBank v) Ω).submatrix L L
  have hL : ((liveReference (SyndromeRetiredBank v)
      (liveReference (RegisterBasis v 3) Ω)).submatrix V V) =
        liveReference (RegisterBasis v 3) ρ :=
    P.originalDecoderActiveLowerBasis_uniformReference node member Ω
  have hD : Λ = liveReference (Old v) (liveReference (RegisterBasis v 11) ρ) := by
    change (liveReference (Inactive v) ((liveReference (SyndromeRetiredBank v)
      (liveReference (RegisterBasis v 3) Ω)).submatrix V V)).submatrix D D = _
    rw [hL]
    exact originalDecoderActiveBasis_uniformReference v ρ
  have hΓ : Γ = liveReference (RegisterBasis v 42) Ξ := by
    change (W.conjTranspose * originalDecoderJointReference Λ 0) * W = _
    rw [hD]
    exact P.originalDecoderFullSyndromePrepare_uniformReference node member ρ
  rw [hΓ]
  exact originalSyndromePrepared_reference (P.syndromePlace node member) Ξ

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


