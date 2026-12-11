-- Prove2me | solution 1 for DaviesMFHeis.observation_A_5
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T00:40:49.667492+00:00
-- url     : https://prove2.me/submissions/65a64a02-47dd-4d09-8cc5-0507c7ced1b1

import Mathlib
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Definitions.hex_e1.hex_14.Def_SysBathGibbs_KMS

open Matrix MFHeisGibbs Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace AppendixA5
variable {n : ℕ}
private theorem permU_one : permU (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x y
  simp [permU, Matrix.one_apply, funext_iff]

theorem permU_mul_left (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (permU π * X) x y = X (x ∘ π) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ π)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, x k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
    simp [permU, h]
  · simp

theorem permU_mul (π τ : Equiv.Perm (Fin n)) : permU π * permU τ = permU (π * τ) := by
  ext x y
  rw [permU_mul_left]
  simp only [permU, Matrix.of_apply, Function.comp_apply]
  congr 1
  apply propext
  constructor
  · exact fun h k ↦ by simpa using h (π.symm k)
  · exact fun h k ↦ by simpa using h (π k)

theorem permU_adjoint (π : Equiv.Perm (Fin n)) : (permU π)ᴴ = permU π⁻¹ := by
  ext x y
  simp only [permU, Matrix.conjTranspose_apply, Matrix.of_apply, inv_inv]
  have q : (∀ k, y k = x (π⁻¹ k)) ↔ (∀ k, x k = y (π k)) := by
    constructor
    · exact fun h k ↦ by simpa using (h (π k)).symm
    · exact fun h k ↦ by simpa using (h (π⁻¹ k)).symm
  by_cases h : ∀ k, y k = x (π⁻¹ k)
  · rw [if_pos h, if_pos (q.mp h)]
    simp
  · rw [if_neg h, if_neg (mt q.mpr h)]
    simp

theorem permU_unitary (π : Equiv.Perm (Fin n)) :
    permU π ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change permU π * (permU π)ᴴ = 1
  rw [permU_adjoint, permU_mul, mul_inv_cancel, permU_one]

theorem tensorPow_mul (g h : Matrix Bool Bool ℂ) : tensorPow n g * tensorPow n h = tensorPow n (g*h) := by
  ext x y
  simp only [Matrix.mul_apply,tensorPow,Matrix.of_apply,← Finset.prod_mul_distrib,
    Finset.prod_univ_sum,Fintype.piFinset_univ]

theorem tensorPow_adjoint (g : Matrix Bool Bool ℂ) : (tensorPow n g)ᴴ = tensorPow n gᴴ := by
  ext x y
  simp [tensorPow, Matrix.conjTranspose_apply]

theorem tensorPow_one : tensorPow n (1 : Matrix Bool Bool ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · simp [h,tensorPow,Matrix.one_apply]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    simp only [tensorPow,Matrix.of_apply,Matrix.one_apply,if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

theorem tensorPow_unitary (g : Matrix Bool Bool ℂ) (hg : g ∈ Matrix.unitaryGroup Bool ℂ) :
    tensorPow n g ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change tensorPow n g * (tensorPow n g)ᴴ = 1
  rw [tensorPow_adjoint, tensorPow_mul, (show g * gᴴ = 1 from hg.2), tensorPow_one]


variable {d : Type*} [Fintype d] [DecidableEq d]
theorem kmsTrace_unitary_of_commute (ρ : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ)
    (h : Commute ρ U.val) (X Y : Matrix d d ℂ) :
    let R := CFC.sqrt ρ
    (R * (U.val * X * U.valᴴ)ᴴ * R * (U.val * Y * U.valᴴ)).trace =
      (R * Xᴴ * R * Y).trace := by
  intro R
  have hR : Commute R U.val := by
    unfold R CFC.sqrt
    exact h.cfcₙ_nnreal _
  have hU : U.valᴴ * U.val = 1 := U.property.1
  have hconj : U.valᴴ * (R * U.val) = R := by rw [hR.eq, ← mul_assoc, hU, one_mul]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
  rw [← mul_assoc R U.val, hR.eq, mul_assoc, Matrix.trace_mul_comm U.val]
  have hh (A : Matrix d d ℂ) : U.valᴴ * (R * (U.val * A)) = R * A := by
    rw [← mul_assoc R U.val, ← mul_assoc, hconj]
  simp only [mul_assoc, hU, mul_one, hh]


private theorem half_sqrt (β : ℝ) (H : Op n) (hH : H.IsHermitian) :
    CFC.sqrt (SysBathGibbs.gibbsPow β H 1) = SysBathGibbs.gibbsPow β H (1/2) := by
  let Z := (Matrix.trace (NormedSpace.exp ((-(β : ℂ)) • H))).re
  have pos (t : ℝ) : (NormedSpace.exp ((-(t : ℂ)) • H)).PosDef := by
    have h := hH.smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
    exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)
  have hZ : 0 < Z := (Complex.pos_iff.mp (pos β).trace_pos).1
  have hpos : 0 ≤ SysBathGibbs.gibbsPow β H (1/2) := by
    apply Matrix.PosSemidef.nonneg
    apply Matrix.PosDef.posSemidef
    exact (pos ((1/2)*β)).smul (Complex.pos_iff.mpr ⟨Real.rpow_pos_of_pos hZ _, by simp⟩)
  apply CFC.sqrt_unique _ hpos
  change (((Z ^ (-(1/2 : ℝ)) : ℝ) : ℂ) • NormedSpace.exp ((-(((1/2:ℝ)*β : ℝ):ℂ)) • H)) *
      (((Z ^ (-(1/2 : ℝ)) : ℝ) : ℂ) • NormedSpace.exp ((-(((1/2:ℝ)*β : ℝ):ℂ)) • H)) =
      ((Z ^ (-(1:ℝ)) : ℝ) : ℂ) • NormedSpace.exp ((-(((1:ℝ)*β : ℝ):ℂ)) • H)
  simp only [SysBathGibbs.gibbsPow, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Complex.ofReal_mul, ← Real.rpow_add hZ, ← Matrix.exp_add_of_commute _ _ (Commute.refl _),
    ← add_smul, ← Complex.ofReal_neg, ← Complex.ofReal_add, one_mul]
  norm_num
  ring_nf
  rw [neg_smul]
  rfl
end AppendixA5

open AppendixA5 DaviesMFHeis

theorem solution (n : ℕ) (H : Op n) (hH : H.IsHermitian) (β : ℝ) :
    ((∀ U : Matrix.specialUnitaryGroup Bool ℂ,
        SysBathGibbs.gibbsPow β H 1 * tensorPow n (U : Matrix Bool Bool ℂ) =
          tensorPow n (U : Matrix Bool Bool ℂ) * SysBathGibbs.gibbsPow β H 1) →
      ∀ U : Matrix.specialUnitaryGroup Bool ℂ, ∀ A B : Op n,
        SysBathGibbs.kmsInner β H (Delta (U : Matrix Bool Bool ℂ) 1 A)
            (Delta (U : Matrix Bool Bool ℂ) 1 B) = SysBathGibbs.kmsInner β H A B) ∧
    ((∀ σ : Equiv.Perm (Fin n),
        SysBathGibbs.gibbsPow β H 1 * permU σ = permU σ * SysBathGibbs.gibbsPow β H 1) →
      ∀ σ : Equiv.Perm (Fin n), ∀ A B : Op n,
        SysBathGibbs.kmsInner β H (Delta 1 σ A) (Delta 1 σ B) =
          SysBathGibbs.kmsInner β H A B) := by
  have inv (u : Matrix.unitaryGroup (Fin n → Bool) ℂ)
      (hc : Commute (SysBathGibbs.gibbsPow β H 1) u.val) (A B : Op n) :=
    kmsTrace_unitary_of_commute _ u hc A B
  constructor
  · intro hc U A B
    have hp := inv ⟨_, tensorPow_unitary (n := n) U.val U.property.1⟩ (hc U) A B
    simpa only [SysBathGibbs.kmsInner, Delta, conjMap, LinearMap.coe_mk, AddHom.coe_mk,
      AppendixA5.permU_one, mul_one, AppendixA5.half_sqrt β H hH] using hp
  · intro hc σ A B
    have hp := inv ⟨_, permU_unitary σ⟩ (hc σ) A B
    simpa only [SysBathGibbs.kmsInner, Delta, conjMap, LinearMap.coe_mk, AddHom.coe_mk,
      tensorPow_one, one_mul, AppendixA5.half_sqrt β H hH] using hp
