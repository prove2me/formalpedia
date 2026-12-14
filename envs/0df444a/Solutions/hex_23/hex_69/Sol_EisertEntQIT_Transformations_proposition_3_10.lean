-- Prove2me | solution 1 for EisertEntQIT.Transformations.proposition_3_10
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:53:51.664259+00:00
-- url     : https://prove2.me/submissions/d199119c-a4fc-4a8c-ad5a-bbaba6f5822f

import Mathlib
import Definitions.hex_ca.hex_48.Def_EisertEntQIT_Transformations_LOCC

open scoped ComplexConjugate ComplexOrder Matrix Kronecker

open EisertEntQIT.Transformations
open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

namespace P2M_23691895

open Matrix

lemma sum_kron {ι l m n p : Type*} (s : Finset ι) (f : ι → Matrix l m ℂ) (B : Matrix n p ℂ) :
    (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, f i ⊗ₖ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_kronecker, ih]

lemma kron_sum {ι l m n p : Type*} (s : Finset ι) (A : Matrix l m ℂ) (f : ι → Matrix n p ℂ) :
    A ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, A ⊗ₖ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, kronecker_add, ih]

lemma isLOCC_fintype {a b a' b' : Type}
    {Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ}
    (h : WildeQIT.EntManip.IsLOCC Λ) :
    Nonempty (Fintype a) ∧ Nonempty (Fintype b) ∧ Nonempty (Fintype a') ∧
      Nonempty (Fintype b') := by
  induction h with
  | oneWayAB h => exact ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩⟩
  | oneWayBA h => exact ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩⟩
  | comp h₁ h₂ ih₁ ih₂ => exact ⟨ih₁.1, ih₁.2.1, ih₂.2.2.1, ih₂.2.2.2⟩

def KrausRep {a b a' b' : Type} [Fintype a] [Fintype b] [Fintype a'] [Fintype b']
    [DecidableEq a] [DecidableEq b]
    (Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (A : ι → Matrix a' a ℂ) (B : ι → Matrix b' b ℂ),
    ∑ i, (A i ⊗ₖ B i)ᴴ * (A i ⊗ₖ B i) = 1 ∧
    ∀ X, Λ X = ∑ i, (A i ⊗ₖ B i) * X * (A i ⊗ₖ B i)ᴴ

lemma krausRep_of_isLOCC {a b a' b' : Type}
    {Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ}
    (h : WildeQIT.EntManip.IsLOCC Λ) :
    ∀ (ia : Fintype a) (ib : Fintype b) (ia' : Fintype a') (ib' : Fintype b')
      (da : DecidableEq a) (db : DecidableEq b), KrausRep Λ := by
  induction h with
  | @oneWayAB a b a' b' fa dea fb deb fa' fb' Λ h =>
    intro ia ib ia' ib' da db
    obtain rfl : ia = fa := Subsingleton.elim _ _
    obtain rfl : ib = fb := Subsingleton.elim _ _
    obtain rfl : ia' = fa' := Subsingleton.elim _ _
    obtain rfl : ib' = fb' := Subsingleton.elim _ _
    obtain rfl : da = dea := Subsingleton.elim _ _
    obtain rfl : db = deb := Subsingleton.elim _ _
    obtain ⟨X, hX, κ, hκ, F, G, hF, hΛ⟩ := h
    refine ⟨Σ x : X, κ × (G x).ι, inferInstance, fun p => F p.1 p.2.1,
      fun p => (G p.1).K p.2.2, ?_, ?_⟩
    · simp only [Fintype.sum_sigma, Fintype.sum_prod_type, conjTranspose_kronecker,
        ← mul_kronecker_mul]
      simp only [← kron_sum, (G _).complete, ← sum_kron, hF, one_kronecker_one]
    · intro Y
      rw [hΛ, Fintype.sum_sigma]
      simp only [Fintype.sum_prod_type]
  | @oneWayBA a b a' b' fa dea fb deb fa' fb' Λ h =>
    intro ia ib ia' ib' da db
    obtain rfl : ia = fa := Subsingleton.elim _ _
    obtain rfl : ib = fb := Subsingleton.elim _ _
    obtain rfl : ia' = fa' := Subsingleton.elim _ _
    obtain rfl : ib' = fb' := Subsingleton.elim _ _
    obtain rfl : da = dea := Subsingleton.elim _ _
    obtain rfl : db = deb := Subsingleton.elim _ _
    obtain ⟨X, hX, κ, hκ, F, G, hF, hΛ⟩ := h
    refine ⟨Σ x : X, κ × (G x).ι, inferInstance, fun p => (G p.1).K p.2.2,
      fun p => F p.1 p.2.1, ?_, ?_⟩
    · simp only [Fintype.sum_sigma, Fintype.sum_prod_type, conjTranspose_kronecker,
        ← mul_kronecker_mul]
      simp only [← sum_kron, (G _).complete, ← kron_sum, hF, one_kronecker_one]
    · intro Y
      rw [hΛ, Fintype.sum_sigma]
      simp only [Fintype.sum_prod_type]
  | @comp a b a' b' a'' b'' Λ₁ Λ₂ h₁ h₂ ih₁ ih₂ =>
    intro ia ib ia'' ib'' da db
    obtain ⟨-, -, ⟨fa'⟩, ⟨fb'⟩⟩ := isLOCC_fintype h₁
    obtain ⟨ι₁, hι₁, A₁, B₁, hc₁, hΛ₁⟩ := ih₁ ia ib fa' fb' da db
    obtain ⟨ι₂, hι₂, A₂, B₂, hc₂, hΛ₂⟩ :=
      ih₂ fa' fb' ia'' ib'' (Classical.decEq _) (Classical.decEq _)
    refine ⟨ι₁ × ι₂, inferInstance, fun p => A₂ p.2 * A₁ p.1, fun p => B₂ p.2 * B₁ p.1, ?_, ?_⟩
    · have key : ∀ i j, ((A₂ j * A₁ i) ⊗ₖ (B₂ j * B₁ i))ᴴ * ((A₂ j * A₁ i) ⊗ₖ (B₂ j * B₁ i)) =
          (A₁ i ⊗ₖ B₁ i)ᴴ * ((A₂ j ⊗ₖ B₂ j)ᴴ * (A₂ j ⊗ₖ B₂ j)) * (A₁ i ⊗ₖ B₁ i) := by
        intro i j
        rw [mul_kronecker_mul, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [Fintype.sum_prod_type]
      simp only [key, ← Matrix.sum_mul, ← Matrix.mul_sum, hc₂, Matrix.mul_one]
      exact hc₁
    · intro X
      simp only [Function.comp_apply, hΛ₁, hΛ₂, Matrix.mul_sum, Matrix.sum_mul,
        Fintype.sum_prod_type, mul_kronecker_mul, conjTranspose_mul, Matrix.mul_assoc]
      rw [Finset.sum_comm]


lemma pureDensity_eq {ι : Type*} (v : EuclideanSpace ℂ ι) :
    pureDensity v = vecMulVec (WithLp.ofLp v) (star (WithLp.ofLp v)) := by
  ext i j
  simp [pureDensity, vecMulVec_apply]

lemma mul_pureDensity_mul {ι ι' : Type*} [Fintype ι] (M : Matrix ι' ι ℂ)
    (v : EuclideanSpace ℂ ι) :
    M * pureDensity v * Mᴴ = pureDensity (WithLp.toLp 2 (M *ᵥ WithLp.ofLp v)) := by
  rw [pureDensity_eq, pureDensity_eq, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]

lemma catTensor_pureDensity {a b ka kb : Type} (v : EuclideanSpace ℂ (a × b))
    (w : EuclideanSpace ℂ (ka × kb)) :
    catTensor (pureDensity v) (pureDensity w) = pureDensity (catVec v w) := by
  ext p q
  simp [catTensor, pureDensity, catVec]
  ring

lemma catTensor_add_left {a b ka kb : Type} (X Y : Matrix (a × b) (a × b) ℂ)
    (W : Matrix (ka × kb) (ka × kb) ℂ) :
    catTensor (X + Y) W = catTensor X W + catTensor Y W := by
  ext p q
  simp [catTensor, add_mul]

lemma catTensor_smul_left {a b ka kb : Type} (c : ℂ) (X : Matrix (a × b) (a × b) ℂ)
    (W : Matrix (ka × kb) (ka × kb) ℂ) :
    catTensor (c • X) W = c • catTensor X W := by
  ext p q
  simp [catTensor, mul_assoc]

lemma catTensor_sum_left {ι a b ka kb : Type} (s : Finset ι)
    (f : ι → Matrix (a × b) (a × b) ℂ) (W : Matrix (ka × kb) (ka × kb) ℂ) :
    catTensor (∑ i ∈ s, f i) W = ∑ i ∈ s, catTensor (f i) W := by
  classical
  induction s using Finset.induction_on with
  | empty => ext p q; simp [catTensor]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, catTensor_add_left, ih]

lemma mem_range_of_orth {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hM : M.IsHermitian) (v : ι → ℂ) (h : ∀ x, M *ᵥ x = 0 → v ⬝ᵥ star x = 0) :
    v ∈ LinearMap.range (Matrix.toLin' M) := by
  have hT : (Matrix.toEuclideanLin M).adjoint = Matrix.toEuclideanLin M := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]
  have hmem : WithLp.toLp 2 v ∈ (LinearMap.ker (Matrix.toEuclideanLin M))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have hu' : M *ᵥ WithLp.ofLp u = 0 := by
      have := congrArg WithLp.ofLp hu
      simpa using this
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    exact h _ hu'
  rw [LinearMap.orthogonal_ker, hT] at hmem
  obtain ⟨z, hz⟩ := hmem
  refine ⟨WithLp.ofLp z, ?_⟩
  have := congrArg WithLp.ofLp hz
  simpa using this

lemma mem_range_of_sum {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
    (M : Matrix ι ι ℂ) (c : J → ℝ) (v : J → EuclideanSpace ℂ ι)
    (hM : M = ∑ j, (c j : ℂ) • pureDensity (v j)) (hc : ∀ j, 0 ≤ c j) (j0 : J)
    (hj0 : 0 < c j0) : WithLp.ofLp (v j0) ∈ LinearMap.range (Matrix.toLin' M) := by
  have hPD : ∀ j, (pureDensity (v j)).PosSemidef := by
    intro j
    rw [pureDensity_eq]
    exact Matrix.posSemidef_vecMulVec_self_star _
  have hMpsd : M.PosSemidef := by
    rw [hM]
    exact posSemidef_sum _ fun j _ => (hPD j).smul (by exact_mod_cast hc j)
  refine mem_range_of_orth M hMpsd.1 _ fun x hx => ?_
  have h0 : star x ⬝ᵥ (M *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
  rw [hM, Matrix.sum_mulVec, dotProduct_sum] at h0
  simp only [Matrix.smul_mulVec, dotProduct_smul] at h0
  have hnn : ∀ j ∈ Finset.univ,
      0 ≤ (c j : ℂ) • (star x ⬝ᵥ (pureDensity (v j) *ᵥ x)) := by
    intro j _
    rw [smul_eq_mul]
    exact mul_nonneg (Complex.zero_le_real.mpr (hc j)) ((hPD j).dotProduct_mulVec_nonneg x)
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 j0 (Finset.mem_univ _)
  rw [smul_eq_mul, mul_eq_zero] at this
  rcases this with h | h
  · exact absurd h (Complex.ofReal_ne_zero.mpr hj0.ne')
  · have h2 := ((hPD j0).dotProduct_mulVec_zero_iff x).mp h
    rw [pureDensity_eq, vecMulVec_mulVec] at h2
    by_cases hv : WithLp.ofLp (v j0) = 0
    · rw [hv, zero_dotProduct]
    · have h3 : star (WithLp.ofLp (v j0)) ⬝ᵥ x = 0 := by
        by_contra hne
        apply hv
        have := congrFun h2
        ext i
        have hi := this i
        simp only [Pi.smul_apply, Pi.zero_apply] at hi
        rw [MulOpposite.smul_eq_mul_unop] at hi
        simp only [MulOpposite.unop_op] at hi
        exact (mul_eq_zero.mp hi).resolve_right hne
      have : WithLp.ofLp (v j0) ⬝ᵥ star x = star (star (WithLp.ofLp (v j0)) ⬝ᵥ x) := by
        rw [star_dotProduct, star_star, dotProduct_comm]
      rw [this, h3, star_zero]

lemma range_catTensor {a b ka kb : Type} [Fintype a] [Fintype b] [Fintype ka] [Fintype kb]
    [DecidableEq a] [DecidableEq b] [DecidableEq ka] [DecidableEq kb]
    (ρ : Matrix (a × b) (a × b) ℂ) (w : EuclideanSpace ℂ (ka × kb))
    (v : (a × ka) × (b × kb) → ℂ)
    (hv : v ∈ LinearMap.range (Matrix.toLin' (catTensor ρ (pureDensity w)))) :
    ∃ φ : EuclideanSpace ℂ (a × b), WithLp.ofLp φ ∈ LinearMap.range (Matrix.toLin' ρ) ∧
      v = WithLp.ofLp (catVec φ w) := by
  obtain ⟨y, rfl⟩ := hv
  let u : a × b → ℂ := fun p => ∑ k, ∑ l, conj (w (k, l)) * y ((p.1, k), (p.2, l))
  refine ⟨WithLp.toLp 2 (ρ *ᵥ u), ⟨u, rfl⟩, ?_⟩
  ext ⟨⟨i, k⟩, ⟨j, l⟩⟩
  simp only [Matrix.toLin'_apply, catVec, catTensor, pureDensity, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Fintype.sum_prod_type, u]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ =>
    Finset.sum_congr rfl fun x3 _ => ?_
  ring

end P2M_23691895

theorem solution {N : ℕ} (σ ρ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (hσ : IsDensityMatrix σ) (hρ : IsDensityMatrix ρ) (h : ELOCCReach σ ρ) :
    ∃ (ka kb : Type) (_ : Fintype ka) (_ : DecidableEq ka) (_ : Fintype kb) (_ : DecidableEq kb)
      (w : EuclideanSpace ℂ (ka × kb)) (K : ℕ)
      (A : Fin K → Matrix (Fin N × ka) (Fin N × ka) ℂ)
      (B : Fin K → Matrix (Fin N × kb) (Fin N × kb) ℂ),
      ‖w‖ = 1 ∧
      ∑ k, (A k ⊗ₖ B k)ᴴ * (A k ⊗ₖ B k) = 1 ∧
      sepMap A B (catTensor σ (pureDensity w)) = catTensor ρ (pureDensity w) ∧
      ∀ (n : ℕ) (μ : Fin n → ℝ) (ψ : Fin n → EuclideanSpace ℂ (Fin N × Fin N)),
        IsPureDecomp σ μ ψ → ∀ k i, ∃ φ : EuclideanSpace ℂ (Fin N × Fin N),
          φ.ofLp ∈ LinearMap.range (Matrix.toLin' ρ) ∧
          (A k ⊗ₖ B k) *ᵥ (catVec (ψ i) w).ofLp = (catVec φ w).ofLp := by
  obtain ⟨ka, kb, i1, i2, i3, i4, w, hw, E, hE, hEσ⟩ := h
  obtain ⟨ι, hι, A, B, hc, hEA⟩ := P2M_23691895.krausRep_of_isLOCC hE inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance
  let e := Fintype.equivFin ι
  refine ⟨ka, kb, i1, i2, i3, i4, w, Fintype.card ι, fun k => A (e.symm k),
    fun k => B (e.symm k), hw, ?_, ?_, ?_⟩
  · rw [← hc]
    exact Equiv.sum_comp e.symm (fun i => (A i ⊗ₖ B i)ᴴ * (A i ⊗ₖ B i))
  · unfold sepMap
    rw [← hEσ, hEA]
    exact Equiv.sum_comp e.symm
      (fun i => (A i ⊗ₖ B i) * catTensor σ (pureDensity w) * (A i ⊗ₖ B i)ᴴ)
  · intro n μ ψ hdec k i
    obtain ⟨hμpos, hμsum, hψnorm, hσeq⟩ := hdec
    have hM : catTensor ρ (pureDensity w) = ∑ j : ι × Fin n, ((μ j.2 : ℝ) : ℂ) •
        pureDensity (WithLp.toLp 2 ((A j.1 ⊗ₖ B j.1) *ᵥ (catVec (ψ j.2) w).ofLp)) := by
      rw [← hEσ, hEA, hσeq, P2M_23691895.catTensor_sum_left, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i1 _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [P2M_23691895.catTensor_smul_left, P2M_23691895.catTensor_pureDensity,
        Matrix.mul_smul, Matrix.smul_mul, P2M_23691895.mul_pureDensity_mul]
    have hmem := P2M_23691895.mem_range_of_sum _ (fun j : ι × Fin n => μ j.2) _ hM
      (fun j => (hμpos j.2).le) (e.symm k, i) (hμpos i)
    obtain ⟨φ, hφ, hv⟩ := P2M_23691895.range_catTensor ρ w _ hmem
    exact ⟨φ, hφ, hv⟩
