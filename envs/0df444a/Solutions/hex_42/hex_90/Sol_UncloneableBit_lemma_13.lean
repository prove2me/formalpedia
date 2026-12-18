-- Prove2me | solution 1 for UncloneableBit.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:50:59.809038+00:00
-- url     : https://prove2.me/submissions/81d354ec-4d30-4cf6-8a7a-af26a94f3d7c

import Mathlib
import Definitions.hex_bf.hex_90.Def_UncloneableBit_Quantum
import Theorems.hex_41.hex_ed.Thm_HKOT23_BHH_unitary_tensor_commutant_mem_permutation_span
import Theorems.hex_13.hex_66.Thm_HKOT23_BHH_permutation_tensorPower_commute

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory QAdvFew.PoQOracle.Supplement

open UncloneableBit

namespace W63L13

open IncoherentPurity.Adaptive (tensorPower permutationOp)

/-- Vectorization `T ↦ (x, y) ↦ T x y`. -/
def vecL (d n : ℕ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ →ₗ[ℂ] ((Fin n → Fin d) × (Fin n → Fin d) → ℂ) where
  toFun M := fun p => M p.1 p.2
  map_add' M N := by funext p; rfl
  map_smul' c M := by funext p; rfl

theorem vecL_apply (d n : ℕ) (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (p : (Fin n → Fin d) × (Fin n → Fin d)) : vecL d n M p = M p.1 p.2 := rfl

variable {d n : ℕ}

theorem tensorPower_mul (A B : Matrix (Fin d) (Fin d) ℂ) :
    tensorPower A n * tensorPower B n = tensorPower (A * B) n := by
  ext x z
  simp only [Matrix.mul_apply, tensorPower]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem tensorPower_one : tensorPower (1 : Matrix (Fin d) (Fin d) ℂ) n = 1 := by
  ext x y
  simp only [tensorPower, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

theorem tensorPower_conjTranspose (A : Matrix (Fin d) (Fin d) ℂ) :
    (tensorPower A n)ᴴ = tensorPower Aᴴ n := by
  ext x y
  simp only [Matrix.conjTranspose_apply, tensorPower]
  rw [star_prod]

theorem tensorRepMat_mulVec (U : Matrix (Fin d) (Fin d) ℂ)
    (T : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    tensorRepMat n n U *ᵥ vecL d n T = vecL d n (tensorPower U n * T * (tensorPower U n)ᴴ) := by
  funext p
  obtain ⟨x, y⟩ := p
  simp only [vecL_apply, Matrix.mulVec, dotProduct, tensorRepMat, Matrix.mul_apply,
    Matrix.conjTranspose_apply, tensorPower, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y' _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x' _ => ?_)
  rw [star_prod]
  ring

theorem tensorPower_unitary_left (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (tensorPower (U : Matrix (Fin d) (Fin d) ℂ) n)ᴴ * tensorPower (U : Matrix (Fin d) (Fin d) ℂ) n
      = 1 := by
  rw [tensorPower_conjTranspose, tensorPower_mul]
  have : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 := by
    have h := U.2
    rw [Matrix.mem_unitaryGroup_iff'] at h
    simpa [Matrix.star_eq_conjTranspose] using h
  rw [this, tensorPower_one]

theorem tensorPower_unitary_right (U : Matrix.unitaryGroup (Fin d) ℂ) :
    tensorPower (U : Matrix (Fin d) (Fin d) ℂ) n * (tensorPower (U : Matrix (Fin d) (Fin d) ℂ) n)ᴴ
      = 1 := by
  rw [tensorPower_conjTranspose, tensorPower_mul]
  have : (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := by
    have h := U.2
    rw [Matrix.mem_unitaryGroup_iff] at h
    simpa [Matrix.star_eq_conjTranspose] using h
  rw [this, tensorPower_one]

theorem pairedPhiPlus_eq (σ : Equiv.Perm (Fin n)) :
    pairedPhiPlus (Fin d) n σ =
      ((((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) ^ n) • vecL d n (permutationOp d n σ.symm) := by
  funext p
  obtain ⟨x, y⟩ := p
  simp only [pairedPhiPlus, phiPlus, vecL_apply, permutationOp, Equiv.symm_symm, Pi.smul_apply,
    smul_eq_mul, Fintype.card_fin]
  rw [Finset.prod_ite_zero]
  by_cases h : ∀ i, x i = y (σ i)
  · have hxy : x = y ∘ σ := funext h
    rw [if_pos (fun i _ => h i), if_pos hxy, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, mul_one]
  · have hxy : ¬ x = y ∘ σ := fun e => h (fun i => by rw [e]; rfl)
    rw [if_neg (fun h' => h (fun i => h' i (Finset.mem_univ i))), if_neg hxy, mul_zero]

end W63L13

open W63L13 IncoherentPurity.Adaptive in
/-- Lemma 13, arXiv:2603.08916v2, p. 13: the space of vectors of `(ℂ^d)^{⊗2n}` invariant under the
representation `U ↦ U^{⊗n} ⊗ Ū^{⊗n}` of `U(d)` is spanned by the states
`⊗_{i=1}^n |ϕ⁺⟩_{i, n+σ(i)}`, `σ ∈ S_n` (equality of subspaces). -/
theorem solution (d : ℕ) (hd : 1 ≤ d) (n : ℕ) :
    {v : (Fin n → Fin d) × (Fin n → Fin d) → ℂ |
        ∀ U : Matrix.unitaryGroup (Fin d) ℂ, tensorRepMat n n (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ v = v} =
      (Submodule.span ℂ (Set.range (pairedPhiPlus (Fin d) n)) :
        Set ((Fin n → Fin d) × (Fin n → Fin d) → ℂ)) := by
  set c : ℂ := (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) with hc_def
  have hc : c ≠ 0 := by
    rw [hc_def]
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have : (Real.sqrt (d : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hd').ne'
    exact_mod_cast this
  -- the invariant vectors form a submodule
  let S : Submodule ℂ ((Fin n → Fin d) × (Fin n → Fin d) → ℂ) :=
    { carrier := {v | ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        tensorRepMat n n (U : Matrix (Fin d) (Fin d) ℂ) *ᵥ v = v}
      add_mem' := by
        intro a b ha hb U
        rw [Matrix.mulVec_add, ha U, hb U]
      zero_mem' := by
        intro U
        exact Matrix.mulVec_zero _
      smul_mem' := by
        intro r a ha U
        rw [Matrix.mulVec_smul, ha U] }
  have hsub : Submodule.span ℂ (Set.range (pairedPhiPlus (Fin d) n)) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨σ, rfl⟩ U
    rw [pairedPhiPlus_eq, Matrix.mulVec_smul, tensorRepMat_mulVec]
    congr 1
    congr 1
    rw [← HKOT23.BHH.permutation_tensorPower_commute, Matrix.mul_assoc,
      tensorPower_unitary_right, Matrix.mul_one]
  ext v
  constructor
  · intro hv
    let T : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ := fun x y => v (x, y)
    have hvT : v = vecL d n T := rfl
    have hT : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        tensorPower U.val n * T = T * tensorPower U.val n := by
      intro U
      have key := hv U
      rw [hvT, tensorRepMat_mulVec] at key
      have h1 : tensorPower (U : Matrix (Fin d) (Fin d) ℂ) n * T *
          (tensorPower (U : Matrix (Fin d) (Fin d) ℂ) n)ᴴ = T := by
        ext x y
        exact congrFun key (x, y)
      calc tensorPower U.val n * T
          = tensorPower U.val n * T * ((tensorPower U.val n)ᴴ * tensorPower U.val n) := by
            rw [tensorPower_unitary_left, Matrix.mul_one]
        _ = (tensorPower U.val n * T * (tensorPower U.val n)ᴴ) * tensorPower U.val n := by
            simp only [Matrix.mul_assoc]
        _ = T * tensorPower U.val n := by rw [h1]
    have hspan := HKOT23.BHH.unitary_tensor_commutant_mem_permutation_span T hT
    have hmap : vecL d n T ∈ (Submodule.span ℂ (Set.range (permutationOp d n))).map (vecL d n) :=
      Submodule.mem_map_of_mem hspan
    rw [Submodule.map_span] at hmap
    rw [hvT]
    refine (Submodule.span_le.mpr ?_) hmap
    rintro _ ⟨_, ⟨π, rfl⟩, rfl⟩
    have e := pairedPhiPlus_eq (d := d) π.symm
    rw [Equiv.symm_symm] at e
    have e2 : vecL d n (permutationOp d n π) = (c ^ n)⁻¹ • pairedPhiPlus (Fin d) n π.symm := by
      rw [e, smul_smul, inv_mul_cancel₀ (pow_ne_zero n hc), one_smul]
    rw [SetLike.mem_coe, e2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨π.symm, rfl⟩)
  · intro hv
    exact hsub hv
