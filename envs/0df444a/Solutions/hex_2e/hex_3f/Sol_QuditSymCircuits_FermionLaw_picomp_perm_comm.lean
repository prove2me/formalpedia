-- Prove2me | solution 1 for QuditSymCircuits.FermionLaw.picomp_perm_comm
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:57:46.206845+00:00
-- url     : https://prove2.me/submissions/0f065664-2808-41b5-97a6-c9e979b3a16e

import Mathlib
import Definitions.hex_5c.hex_8f.Def_QuditSymCircuits_FermionLaw_Model

open scoped Matrix
open QuditSymCircuits.FermionLaw QAlgorithms.Entanglement

namespace PicompPermCommAux

variable {n d : ℕ}

lemma permOp_mulVec (σ : Equiv.Perm (Fin n)) (v : (Fin n → Fin d) → ℂ) (x : Fin n → Fin d) :
    ((permOp σ : Op n d) *ᵥ v) x = v (x ∘ σ) := by
  simp only [Matrix.mulVec, dotProduct, permOp, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (x ∘ σ)]
  · simp [Function.comp_assoc]
  · intro b _ hb
    rw [if_neg]
    rintro rfl
    exact hb (by funext i; simp)
  · simp

lemma permOp_mulVec_mulVec (σ τ : Equiv.Perm (Fin n)) (v : (Fin n → Fin d) → ℂ) :
    (permOp σ : Op n d) *ᵥ ((permOp τ : Op n d) *ᵥ v) = (permOp (σ * τ) : Op n d) *ᵥ v := by
  funext x
  simp only [permOp_mulVec]
  rfl

/-- The coordinate permutation `y ↦ y ∘ σ⁻¹`. -/
def cfgEquiv (σ : Equiv.Perm (Fin n)) : (Fin n → Fin d) ≃ (Fin n → Fin d) :=
  σ.arrowCongr (Equiv.refl (Fin d))

/-- `P(σ)` as a linear isometry of `EuclideanSpace`. -/
noncomputable def U (σ : Equiv.Perm (Fin n)) :
    EuclideanSpace ℂ (Fin n → Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → Fin d) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cfgEquiv σ)

lemma U_apply (σ : Equiv.Perm (Fin n)) (v : EuclideanSpace ℂ (Fin n → Fin d)) :
    U σ v = WithLp.toLp 2 ((permOp σ : Op n d) *ᵥ v.ofLp) := by
  ext x
  simp only [U, LinearIsometryEquiv.piLpCongrLeft_apply, permOp_mulVec]
  rfl

lemma U_mem [NeZero d] (σ : Equiv.Perm (Fin n)) {v : EuclideanSpace ℂ (Fin n → Fin d)}
    (hv : v ∈ Hcomp n d) : U σ v ∈ Hcomp n d := by
  have h : (Hcomp n d).map ((U (d := d) σ).toLinearEquiv : _ →ₗ[ℂ] _) ≤ Hcomp n d := by
    unfold Hcomp
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨(σ * p.1, p.2), ?_⟩
    simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, U_apply,
      permOp_mulVec_mulVec]
  exact h ⟨v, hv, rfl⟩

lemma map_U [NeZero d] (σ : Equiv.Perm (Fin n)) :
    (Hcomp n d).map ((U (d := d) σ).toLinearEquiv : _ →ₗ[ℂ] _) = Hcomp n d := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact U_mem σ hv
  · intro v hv
    refine ⟨U σ⁻¹ v, U_mem σ⁻¹ hv, ?_⟩
    simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, U_apply,
      permOp_mulVec_mulVec, mul_inv_cancel]
    ext x
    simp [permOp_mulVec]

end PicompPermCommAux

open PicompPermCommAux in
theorem solution (n d : ℕ) [NeZero d] (σ : Equiv.Perm (Fin n)) :
    (permOp σ : Op n d) * Picomp n d = Picomp n d * permOp σ := by
  ext x y
  have key : ∀ v : EuclideanSpace ℂ (Fin n → Fin d),
      U σ ((Hcomp n d).starProjection v) = (Hcomp n d).starProjection (U σ v) := by
    intro v
    have := Submodule.starProjection_map_apply (U σ) (Hcomp n d) (U σ v)
    simp only [LinearIsometryEquiv.symm_apply_apply] at this
    rw [← this]; simp only [map_U]
  have hL : ((permOp σ : Op n d) * Picomp n d) x y = Picomp n d (x ∘ σ) y := by
    have := permOp_mulVec (d := d) σ (fun z => Picomp n d z y) x
    exact this
  have hR : (Picomp n d * permOp σ : Op n d) x y = Picomp n d x (y ∘ σ.symm) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ σ.symm)]
    · simp [permOp]
    · intro b _ hb
      simp [permOp, hb]
    · simp
  rw [hL, hR]
  have hU : U σ (EuclideanSpace.single y (1 : ℂ)) = EuclideanSpace.single (y ∘ σ.symm) 1 := by
    rw [U, EuclideanSpace.piLpCongrLeft_single]
    rfl
  have := congrArg (fun w : EuclideanSpace ℂ (Fin n → Fin d) => w.ofLp x)
    (key (EuclideanSpace.single y (1 : ℂ)))
  simp only [hU, U_apply, WithLp.ofLp_toLp, permOp_mulVec] at this
  simpa [Picomp] using this
