-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MM.NuFin.image_eq
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:47:58.596735+00:00
-- url     : https://prove2.me/submissions/646df8f5-6c0f-4695-84ae-c3061d7cc166

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Group.Subgroup.Map

set_option autoImplicit false
open scoped Matrix

theorem solution {R : Type} [CommRing R] {n : ℕ}
    (A Ai A' B Dm K3 K4 C : Matrix (Fin n) (Fin n) R)
    (O : AddSubgroup (Fin n → R))
    (hAiA : Ai * A = 1) (hC : A * C = B * A')
    (hD3 : Dm * K3 = -1) (hD4 : Dm * K4 = -C)
    (hset : {x | ∃ y ∈ O, ∃ y' ∈ O, x = K3 *ᵥ y + K4 *ᵥ y'} =
      (O : Set (Fin n → R))) :
    {x | ∃ y ∈ O.map (Matrix.mulVecLin A).toAddMonoidHom,
      ∃ y' ∈ O.map (Matrix.mulVecLin A').toAddMonoidHom,
        x = y + B *ᵥ y'} =
      (fun x => (A * Dm * Ai) *ᵥ x) ''
        (O.map (Matrix.mulVecLin A).toAddMonoidHom : Set (Fin n → R)) := by
  classical
  have hcancel (w : Fin n → R) :
      (A * Dm * Ai) *ᵥ (A *ᵥ w) = A *ᵥ (Dm *ᵥ w) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hAiA, Matrix.mul_one]
  have hD (u v : Fin n → R) :
      Dm *ᵥ (K3 *ᵥ u + K4 *ᵥ v) = -u - C *ᵥ v := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hD3, hD4,
      Matrix.neg_mulVec, Matrix.one_mulVec, sub_eq_add_neg]
  have hAC (v : Fin n → R) : A *ᵥ (C *ᵥ v) = B *ᵥ (A' *ᵥ v) := by
    simp only [Matrix.mulVec_mulVec, hC]
  ext x
  constructor
  · rintro ⟨y, ⟨u, hu, rfl⟩, z, ⟨v, hv, rfl⟩, rfl⟩
    let w := K3 *ᵥ (-u) + K4 *ᵥ (-v)
    have hw : w ∈ O := by
      change w ∈ (O : Set (Fin n → R))
      rw [← hset]
      exact ⟨-u, O.neg_mem hu, -v, O.neg_mem hv, rfl⟩
    refine ⟨A *ᵥ w, ⟨w, hw, rfl⟩, ?_⟩
    change (A * Dm * Ai) *ᵥ (A *ᵥ w) = A *ᵥ u + B *ᵥ (A' *ᵥ v)
    rw [hcancel, hD]
    simp only [Matrix.mulVec_neg, neg_neg, sub_neg_eq_add,
      Matrix.mulVec_add, hAC]
  · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
    rw [← hset] at hw
    rcases hw with ⟨u, hu, v, hv, rfl⟩
    refine ⟨A *ᵥ (-u), ⟨-u, O.neg_mem hu, rfl⟩,
      A' *ᵥ (-v), ⟨-v, O.neg_mem hv, rfl⟩, ?_⟩
    change (A * Dm * Ai) *ᵥ (A *ᵥ (K3 *ᵥ u + K4 *ᵥ v)) =
      A *ᵥ (-u) + B *ᵥ (A' *ᵥ (-v))
    rw [hcancel, hD]
    simp only [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg, hAC]
