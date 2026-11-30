-- Prove2me | solution 1 for GL2QFT.Circuits.excNormal_preparation
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T03:09:53.857168+00:00
-- url     : https://prove2.me/submissions/fd615c73-e2cd-4576-8bb4-4f37630d22c2

import Theorems.hex_40.hex_0c.Thm_GL2QFT_Circuits_excMagnitude_preparation
import Theorems.hex_54.hex_d1.Thm_GL2QFT_Circuits_excParityPhase_uniform
import Theorems.hex_7c.hex_b1.Thm_GL2QFT_Circuits_excNormal_closedForm
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms
open scoped Matrix
namespace ExceptionalWeights

lemma norm_mulVec_le_of_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (Φ : Matrix Y X ℂ) (hiso : Φ.conjTranspose * Φ = 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))‖ ≤ ‖ψ‖ := by
  have hsq : ‖WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := by
      intro z
      rw [RCLike.star_def, mul_comm, Complex.mul_conj]
      norm_cast
      exact (Complex.normSq_eq_norm_sq z).symm
    have h_lhs : (∑ i : Y, ‖(WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))) i‖ ^ 2) =
        ∑ i : Y, (star ((Φ.mulVec (WithLp.ofLp ψ)) i) * (Φ.mulVec (WithLp.ofLp ψ)) i).re :=
      Finset.sum_congr rfl fun i _ => hnorm _
    have h_rhs : (∑ j : X, ‖ψ j‖ ^ 2) = ∑ j : X, (star (ψ j) * ψ j).re :=
      Finset.sum_congr rfl fun j _ => hnorm _
    rw [h_lhs, h_rhs]
    have hsum : (∑ i : Y, star ((Φ.mulVec (WithLp.ofLp ψ)) i) * (Φ.mulVec (WithLp.ofLp ψ)) i) =
        ∑ j : X, star (ψ j) * ψ j := by
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ x : X, ∑ y : Y, ∑ z : X, star (ψ z) * star (Φ y z) * (Φ y x * ψ x)
          = ∑ x : X, ∑ z : X, (∑ y : Y, star (Φ y z) * Φ y x) * (star (ψ z) * ψ x) := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro z _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro y _
            ring
        _ = ∑ x : X, ∑ z : X, (if z = x then (1 : ℂ) else 0) * (star (ψ z) * ψ x) := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro z _
            have hm : (∑ y : Y, star (Φ y z) * Φ y x) = if z = x then 1 else 0 := by
              have h := congrFun (congrFun hiso z) x
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
            rw [hm]
        _ = ∑ x : X, star (ψ x) * ψ x := by
            apply Finset.sum_congr rfl; intro x _
            simp
    have hre := congrArg Complex.re hsum
    simpa [Complex.re_sum] using hre
  exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hsq.le

lemma block_mul {A X : Type} [Fintype A] [Fintype X] [DecidableEq A]
    (F G : A → Matrix X X ℂ) :
    subMat F * subMat G = subMat (fun a => F a * G a) := by
  classical
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single b]
  · by_cases h : a=b
    · subst b; simp [subMat,Matrix.mul_apply]
    · simp [subMat,h]
  · intro c _ hc; simp [subMat,hc]
  · simp

lemma block_star {A X : Type} [DecidableEq A] (F : A → Matrix X X ℂ) :
    (subMat F)ᴴ = subMat (fun a => (F a)ᴴ) := by
  ext ⟨a,i⟩ ⟨b,j⟩; by_cases h : a=b
  · subst b; simp [subMat,Matrix.conjTranspose_apply]
  · simp [subMat,Matrix.conjTranspose_apply,h,Ne.symm h]

lemma block_one {A X : Type} [DecidableEq A] [DecidableEq X] :
    subMat (fun _ : A => (1 : Matrix X X ℂ)) = 1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a=b
  · subst b; simp [subMat,Matrix.one_apply]
  · simp [subMat,Matrix.one_apply,h]

theorem main (b : Bool) :
    ∃ (c : ℕ) (F : ∀ D : FieldData, D.Lab → Matrix (Suffix D c) (Suffix D c) ℂ),
      UniformlyImplementsOn (fun D => 2 < D.q) (fun D => ambientCode D c)
        (fun D => ambientCode D c) (fun D => subMat (F D)) ∧
      (∀ (D : FieldData) (_ : 2 < D.q) (γ : D.Lab),
        (F D γ)ᴴ * F D γ = 1 ∧ F D γ * (F D γ)ᴴ = 1) ∧
      ∀ D : FieldData, 2 < D.q → PreparesNormal D c b (F D) := by
  obtain ⟨c,F,hF,hU,hW⟩ := excMagnitude_preparation b
  obtain ⟨s,hS,hunit,hrow⟩ := excParityPhase_uniform b c
  let V := fun (D : FieldData) (γ : D.Lab) => Matrix.diagonal (s D γ) * F D γ
  have hglobal (D : FieldData) (hd : 2 < D.q) : (subMat (F D))ᴴ*subMat (F D)=1 := by
    rw [block_star,block_mul]
    simpa only [(hU D hd _).1] using (block_one (A := D.Lab) (X := Suffix D c))
  have h := uniformlyImplementsOn_seq hF hS
    (fun D hd => norm_mulVec_le_of_iso _ (hglobal D hd))
  refine ⟨c,V,uniformlyImplementsOn_eq h (fun D _ => block_mul _ _),?_,?_⟩
  · intro D hd γ
    let S := Matrix.diagonal (s D γ)
    have hs : Sᴴ*S=1 ∧ S*Sᴴ=1 := by
      unfold S
      rw [Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
      constructor <;> ext i j <;> by_cases hij : i=j
      · subst j; simpa using hunit D hd γ i
      · simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
      · subst j; simpa [mul_comm] using hunit D hd γ i
      · simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
    change ((S*F D γ)ᴴ*(S*F D γ)=1) ∧ ((S*F D γ)*(S*F D γ)ᴴ=1)
    rw [Matrix.conjTranspose_mul]
    constructor
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc Sᴴ,hs.1,one_mul,(hU D hd γ).1]
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc (F D γ),(hU D hd γ).2,one_mul,hs.2]
  · intro D hd
    obtain ⟨hp,he⟩ := hW D hd
    constructor
    · intro γ α ha hb z
      change (Matrix.diagonal (s D γ)*F D γ) z (fun _ => false)=_
      rw [Matrix.diagonal_mul,hp γ α ha hb z,Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      by_cases hx : physical D c γ o=z
      · subst z
        rw [if_pos rfl,if_pos rfl,excNormal_closedForm D hd γ α ha o]
        by_cases hw : columnWeight D γ α o=0
        · simp [hw]
        · rw [hrow D hd γ α ha hb o hw]
      · simp [hx]
    · intro γ hem o
      change (Matrix.diagonal (s D γ)*F D γ) _ _ = _
      rw [Matrix.diagonal_mul,he γ hem o,mul_zero]

end ExceptionalWeights

theorem solution (b : Bool) :
    ∃ (c : ℕ) (F : ∀ D : FieldData, D.Lab → Matrix (Suffix D c) (Suffix D c) ℂ),
      UniformlyImplementsOn (fun D => 2 < D.q) (fun D => ambientCode D c)
        (fun D => ambientCode D c) (fun D => subMat (F D)) ∧
      (∀ (D : FieldData) (_ : 2 < D.q) (γ : D.Lab),
        (F D γ)ᴴ * F D γ = 1 ∧ F D γ * (F D γ)ᴴ = 1) ∧
      ∀ D : FieldData, 2 < D.q → PreparesNormal D c b (F D) := ExceptionalWeights.main b
