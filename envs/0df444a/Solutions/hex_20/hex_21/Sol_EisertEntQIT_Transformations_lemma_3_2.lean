-- Prove2me | solution 1 for EisertEntQIT.Transformations.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:27:35.588736+00:00
-- url     : https://prove2.me/submissions/262ff612-a86b-4ae9-894d-c433dc759d54

import Mathlib
import Definitions.hex_ca.hex_48.Def_EisertEntQIT_Transformations_LOCC

open scoped ComplexConjugate ComplexOrder Matrix Kronecker

open EisertEntQIT.Transformations
open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

namespace P2M_2021feba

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


lemma catTensor_eq_submatrix {a b ka kb : Type} (X : Matrix (a × b) (a × b) ℂ)
    (W : Matrix (ka × kb) (ka × kb) ℂ) :
    catTensor X W = (X ⊗ₖ W).submatrix (Equiv.prodProdProdComm a ka b kb)
      (Equiv.prodProdProdComm a ka b kb) := by
  ext p q; rfl

lemma key_lift {a b a' b' ka kb : Type} [Fintype a] [Fintype b] [Fintype ka] [Fintype kb]
    [DecidableEq ka] [DecidableEq kb]
    (P : Matrix a' a ℂ) (Q : Matrix b' b ℂ) (X : Matrix (a × b) (a × b) ℂ)
    (W : Matrix (ka × kb) (ka × kb) ℂ) :
    ((P ⊗ₖ (1 : Matrix ka ka ℂ)) ⊗ₖ (Q ⊗ₖ (1 : Matrix kb kb ℂ))) * catTensor X W *
        ((P ⊗ₖ (1 : Matrix ka ka ℂ)) ⊗ₖ (Q ⊗ₖ (1 : Matrix kb kb ℂ)))ᴴ =
      catTensor ((P ⊗ₖ Q) * X * (P ⊗ₖ Q)ᴴ) W := by
  have hC : ((P ⊗ₖ (1 : Matrix ka ka ℂ)) ⊗ₖ (Q ⊗ₖ (1 : Matrix kb kb ℂ))) =
      ((P ⊗ₖ Q) ⊗ₖ ((1 : Matrix ka ka ℂ) ⊗ₖ (1 : Matrix kb kb ℂ))).submatrix
        (Equiv.prodProdProdComm a' ka b' kb) (Equiv.prodProdProdComm a ka b kb) := by
    ext ⟨⟨i, k⟩, ⟨j, l⟩⟩ ⟨⟨i2, k2⟩, ⟨j2, l2⟩⟩
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    show P i i2 * (1 : Matrix ka ka ℂ) k k2 * (Q j j2 * (1 : Matrix kb kb ℂ) l l2) =
      P i i2 * Q j j2 * ((1 : Matrix ka ka ℂ) k k2 * (1 : Matrix kb kb ℂ) l l2)
    ring
  rw [hC, catTensor_eq_submatrix, catTensor_eq_submatrix, conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← mul_kronecker_mul, one_kronecker_one, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]

lemma spectator_lift {ka kb : Type} [Fintype ka] [DecidableEq ka] [Fintype kb] [DecidableEq kb]
    {a b a' b' : Type} {Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ}
    (h : WildeQIT.EntManip.IsLOCC Λ) :
    ∃ Λ' : Matrix ((a × ka) × (b × kb)) ((a × ka) × (b × kb)) ℂ →
        Matrix ((a' × ka) × (b' × kb)) ((a' × ka) × (b' × kb)) ℂ,
      WildeQIT.EntManip.IsLOCC Λ' ∧ ∀ X W, Λ' (catTensor X W) = catTensor (Λ X) W := by
  induction h with
  | @oneWayAB a b a' b' fa dea fb deb fa' fb' Λ h =>
    obtain ⟨X, hX, κ, hκ, F, G, hF, hΛ⟩ := h
    let G' : X → WildeQIT.QChannel (b × kb) (b' × kb) := fun x =>
      { ι := (G x).ι
        K := fun l => (G x).K l ⊗ₖ (1 : Matrix kb kb ℂ)
        complete := by
          simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
            Matrix.one_mul]
          rw [← sum_kron, (G x).complete, one_kronecker_one] }
    refine ⟨fun Y => ∑ x, ∑ k, ∑ l, ((F x k ⊗ₖ (1 : Matrix ka ka ℂ)) ⊗ₖ (G' x).K l) * Y *
      ((F x k ⊗ₖ (1 : Matrix ka ka ℂ)) ⊗ₖ (G' x).K l)ᴴ, ?_, ?_⟩
    · refine WildeQIT.EntManip.IsLOCC.oneWayAB ⟨X, hX, κ, hκ,
        fun x k => F x k ⊗ₖ (1 : Matrix ka ka ℂ), G', ?_, fun Y => rfl⟩
      simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
        Matrix.one_mul]
      simp only [← sum_kron, hF, one_kronecker_one]
    · intro Y W
      rw [hΛ]
      simp only [catTensor_sum_left]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => ?_
      exact key_lift _ _ _ _
  | @oneWayBA a b a' b' fa dea fb deb fa' fb' Λ h =>
    obtain ⟨X, hX, κ, hκ, F, G, hF, hΛ⟩ := h
    let G' : X → WildeQIT.QChannel (a × ka) (a' × ka) := fun x =>
      { ι := (G x).ι
        K := fun l => (G x).K l ⊗ₖ (1 : Matrix ka ka ℂ)
        complete := by
          simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
            Matrix.one_mul]
          rw [← sum_kron, (G x).complete, one_kronecker_one] }
    refine ⟨fun Y => ∑ x, ∑ k, ∑ l, ((G' x).K l ⊗ₖ (F x k ⊗ₖ (1 : Matrix kb kb ℂ))) * Y *
      ((G' x).K l ⊗ₖ (F x k ⊗ₖ (1 : Matrix kb kb ℂ)))ᴴ, ?_, ?_⟩
    · refine WildeQIT.EntManip.IsLOCC.oneWayBA ⟨X, hX, κ, hκ,
        fun x k => F x k ⊗ₖ (1 : Matrix kb kb ℂ), G', ?_, fun Y => rfl⟩
      simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
        Matrix.one_mul]
      simp only [← sum_kron, hF, one_kronecker_one]
    · intro Y W
      rw [hΛ]
      simp only [catTensor_sum_left]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => ?_
      exact key_lift _ _ _ _
  | comp h₁ h₂ ih₁ ih₂ =>
    obtain ⟨Λ₁', h₁', e₁⟩ := ih₁
    obtain ⟨Λ₂', h₂', e₂⟩ := ih₂
    exact ⟨Λ₂' ∘ Λ₁', WildeQIT.EntManip.IsLOCC.comp h₁' h₂', fun X W => by
      simp only [Function.comp_apply, e₁, e₂]⟩


section rounds
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Alice's Kraus operators of the measurement round: `Q k` followed by recording `k`. -/
noncomputable def F1 (Q : Bool → Matrix n n ℂ) (k : Bool) : Matrix (n × Bool) n ℂ :=
  Matrix.of fun p i' => if p.2 = k then Q k p.1 i' else 0

/-- Bob's trivial embedding `n → n × Unit`. -/
noncomputable def embU : Matrix (n × Unit) n ℂ := Matrix.of fun p j => if p.1 = j then 1 else 0

lemma embU_complete : (embU (n := n))ᴴ * embU (n := n) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [embU, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  · simp [embU, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, h, Ne.symm h]

noncomputable def G1 : WildeQIT.QChannel n (n × Unit) :=
  ⟨Unit, fun _ => embU, by simp [embU_complete]⟩

lemma F1_complete (Q : Bool → Matrix n n ℂ) (hQ : ∑ k, (Q k)ᴴ * Q k = 1) :
    ∑ k, (F1 Q k)ᴴ * F1 Q k = 1 := by
  have : ∀ k, (F1 Q k)ᴴ * F1 Q k = (Q k)ᴴ * Q k := by
    intro k
    ext i j
    cases k <;> simp [F1, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [this, hQ]

noncomputable def eflag (k : Bool) : EuclideanSpace ℂ (Bool × Unit) :=
  WithLp.toLp 2 (fun p => if p.1 = k then 1 else 0)

lemma F1_mulVec (Q : Bool → Matrix n n ℂ) (k : Bool) (v : EuclideanSpace ℂ (n × n)) :
    (F1 Q k ⊗ₖ embU) *ᵥ WithLp.ofLp v =
      WithLp.ofLp (catVec (WithLp.toLp 2 (fun p : n × n => ∑ i1, Q k p.1 i1 * v (i1, p.2)))
        (eflag k)) := by
  ext ⟨⟨i, f⟩, ⟨j, u⟩⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, F1,
    embU, Matrix.of_apply, catVec, eflag]
  by_cases hf : f = k
  · subst hf
    simp [Finset.sum_mul]
  · simp [hf]

/-- Alice's Kraus operators of the final round. -/
noncomputable def F2 (ϕ : n → ℂ) : Bool → Option n → Matrix n (n × Bool) ℂ
  | false, none => Matrix.of fun i p => if p.1 = i ∧ p.2 = false then 1 else 0
  | true, some m => Matrix.of fun i p => if p.1 = m ∧ p.2 = true then ϕ i else 0
  | _, _ => 0

lemma F2_complete (ϕ : n → ℂ) (hϕ : ∑ i, conj (ϕ i) * ϕ i = 1) :
    ∑ x, ∑ k, (F2 ϕ x k)ᴴ * F2 ϕ x k = 1 := by
  ext ⟨i1, f1⟩ ⟨i2, f2⟩
  simp only [Fintype.sum_bool, Fintype.sum_option, F2, Matrix.conjTranspose_zero,
    Matrix.zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [Matrix.add_apply, Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  cases f1 <;> cases f2 <;> simp [Prod.ext_iff]
  by_cases h : i1 = i2
  · subst h; simpa using hϕ
  · simp [h]

noncomputable def G2 (ν : n → ℂ) (hν : ∑ i, conj (ν i) * ν i = 1) :
    Bool → WildeQIT.QChannel (n × Unit) n
  | false => ⟨Unit, fun _ => Matrix.of fun j p => if p.1 = j then 1 else 0, by
      ext ⟨i1, u1⟩ ⟨i2, u2⟩
      simp [Matrix.mul_apply, Matrix.one_apply]⟩
  | true => ⟨n, fun m => Matrix.of fun j p => if p.1 = m then ν j else 0, by
      ext ⟨i1, u1⟩ ⟨i2, u2⟩
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.one_apply]
      by_cases h : i1 = i2
      · subst h; simpa [mul_comm] using hν
      · simp [h]⟩


lemma sel_conj {m r : Type} [Fintype r] [DecidableEq r] (C : Matrix m r ℂ) (s : m → r)
    (hC : ∀ i q, C i q = if q = s i then 1 else 0) (Y : Matrix r r ℂ) :
    C * Y * Cᴴ = Y.submatrix s s := by
  ext i i'
  simp [Matrix.mul_apply, hC, Finset.sum_ite_eq']

lemma rank1_conj {m r : Type} [Fintype r] [DecidableEq r] (C : Matrix m r ℂ) (u : m → ℂ)
    (q0 : r) (hC : ∀ i q, C i q = if q = q0 then u i else 0) (Y : Matrix r r ℂ) :
    C * Y * Cᴴ = Y q0 q0 • vecMulVec u (star u) := by
  ext i i'
  simp only [Matrix.mul_apply, hC, Matrix.conjTranspose_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.smul_apply, vecMulVec_apply,
    Pi.star_apply, smul_eq_mul]
  simp only [apply_ite star, star_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  ring

lemma F2_tn (ϕ : n → ℂ) : F2 ϕ true none = 0 := rfl
lemma F2_fs (ϕ : n → ℂ) (m : n) : F2 ϕ false (some m) = 0 := rfl

noncomputable def M2map (ϕ ν : n → ℂ) (hν : ∑ i, conj (ν i) * ν i = 1)
    (Y : Matrix ((n × Bool) × (n × Unit)) ((n × Bool) × (n × Unit)) ℂ) :
    Matrix (n × n) (n × n) ℂ :=
  ∑ x, ∑ k, ∑ l, (F2 ϕ x k ⊗ₖ (G2 ν hν x).K l) * Y * (F2 ϕ x k ⊗ₖ (G2 ν hν x).K l)ᴴ

lemma M2map_isLOCC (ϕ ν : n → ℂ) (hϕ : ∑ i, conj (ϕ i) * ϕ i = 1)
    (hν : ∑ i, conj (ν i) * ν i = 1) : WildeQIT.EntManip.IsLOCC (M2map ϕ ν hν) :=
  WildeQIT.EntManip.IsLOCC.oneWayAB
    ⟨Bool, inferInstance, Option n, inferInstance, F2 ϕ, G2 ν hν, F2_complete ϕ hϕ, fun _ => rfl⟩

lemma M2map_apply (ϕ ν : n → ℂ) (hν : ∑ i, conj (ν i) * ν i = 1)
    (Y : Matrix ((n × Bool) × (n × Unit)) ((n × Bool) × (n × Unit)) ℂ) :
    M2map ϕ ν hν Y = Y.submatrix (fun p => ((p.1, false), (p.2, ())))
        (fun p => ((p.1, false), (p.2, ()))) +
      (∑ m, ∑ m', Y ((m, true), (m', ())) ((m, true), (m', ()))) •
        vecMulVec (fun p : n × n => ϕ p.1 * ν p.2) (star (fun p : n × n => ϕ p.1 * ν p.2)) := by
  unfold M2map
  rw [Fintype.sum_bool, Fintype.sum_option, Fintype.sum_option]
  simp only [F2_tn, F2_fs, zero_kronecker, Matrix.zero_mul, Matrix.conjTranspose_zero,
    Matrix.mul_zero, Finset.sum_const_zero, zero_add, add_zero]
  simp only [G2]
  rw [add_comm]
  congr 1
  · refine (Finset.sum_eq_single_of_mem () (Finset.mem_univ _)
      (fun b _ hb => absurd (Subsingleton.elim b ()) hb)).trans ?_
    refine sel_conj _ _ (fun p q => ?_) Y
    obtain ⟨⟨i1, f1⟩, ⟨j1, u1⟩⟩ := q
    simp only [F2, G2, Matrix.kroneckerMap_apply, Matrix.of_apply, Prod.mk.injEq]
    by_cases h1 : i1 = p.1 <;> by_cases h2 : f1 = false <;> by_cases h3 : j1 = p.2 <;>
      simp [h1, h2, h3]
  · rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun m' _ => ?_
    refine rank1_conj _ _ _ (fun p q => ?_) Y
    obtain ⟨⟨i1, f1⟩, ⟨j1, u1⟩⟩ := q
    simp only [F2, G2, Matrix.kroneckerMap_apply, Matrix.of_apply, Prod.mk.injEq]
    by_cases h1 : i1 = m <;> by_cases h2 : f1 = true <;> by_cases h3 : j1 = m' <;>
      simp [h1, h2, h3]


lemma M2map_flag_false (ϕ ν : n → ℂ) (hν : ∑ i, conj (ν i) * ν i = 1)
    (Z : Matrix (n × n) (n × n) ℂ) :
    M2map ϕ ν hν (catTensor Z (pureDensity (eflag false))) = Z := by
  rw [M2map_apply]
  ext p q
  simp [catTensor, pureDensity, eflag]

lemma M2map_flag_true (ϕ ν : n → ℂ) (hν : ∑ i, conj (ν i) * ν i = 1)
    (Z : Matrix (n × n) (n × n) ℂ) :
    M2map ϕ ν hν (catTensor Z (pureDensity (eflag true))) =
      Z.trace • vecMulVec (fun p : n × n => ϕ p.1 * ν p.2) (star (fun p : n × n => ϕ p.1 * ν p.2)) := by
  rw [M2map_apply]
  have h1 : (catTensor Z (pureDensity (eflag true))).submatrix
      (fun p : n × n => ((p.1, false), (p.2, ()))) (fun p : n × n => ((p.1, false), (p.2, ()))) =
        0 := by
    ext p q
    simp [catTensor, pureDensity, eflag]
  have h2 : (∑ m, ∑ m', (catTensor Z (pureDensity (eflag true))) ((m, true), (m', ()))
      ((m, true), (m', ()))) = Z.trace := by
    simp [catTensor, pureDensity, eflag, Matrix.trace, Fintype.sum_prod_type]
  rw [h1, h2, zero_add]

noncomputable def Qη (η : EuclideanSpace ℂ n) : Bool → Matrix n n ℂ
  | true => pureDensity η
  | false => 1 - pureDensity η

lemma pureDensity_idem (η : EuclideanSpace ℂ n) (hη : ∑ i, conj (η i) * η i = 1) :
    pureDensity η * pureDensity η = pureDensity η := by
  rw [pureDensity_eq, vecMulVec_mul_vecMulVec]
  have : star (WithLp.ofLp η) ⬝ᵥ WithLp.ofLp η = 1 := by
    simpa [dotProduct] using hη
  rw [this, one_smul]

lemma pureDensity_herm (η : EuclideanSpace ℂ n) : (pureDensity η)ᴴ = pureDensity η := by
  rw [pureDensity_eq]
  exact (Matrix.posSemidef_vecMulVec_self_star _).isHermitian.eq

lemma Qη_complete (η : EuclideanSpace ℂ n) (hη : ∑ i, conj (η i) * η i = 1) :
    ∑ k, (Qη η k)ᴴ * Qη η k = 1 := by
  simp only [Fintype.sum_bool, Qη, conjTranspose_sub, conjTranspose_one, pureDensity_herm,
    sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, pureDensity_idem η hη]
  abel

noncomputable def M1map (Q : Bool → Matrix n n ℂ) (Y : Matrix (n × n) (n × n) ℂ) :
    Matrix ((n × Bool) × (n × Unit)) ((n × Bool) × (n × Unit)) ℂ :=
  ∑ x : Unit, ∑ k : Bool, ∑ l : (G1 (n := n)).ι,
    (F1 Q k ⊗ₖ (G1 (n := n)).K l) * Y * (F1 Q k ⊗ₖ (G1 (n := n)).K l)ᴴ

lemma M1map_isLOCC (Q : Bool → Matrix n n ℂ) (hQ : ∑ k, (Q k)ᴴ * Q k = 1) :
    WildeQIT.EntManip.IsLOCC (M1map Q) :=
  WildeQIT.EntManip.IsLOCC.oneWayAB
    ⟨Unit, inferInstance, Bool, inferInstance, fun _ => F1 Q, fun _ => G1,
      by rw [Fintype.sum_unique]; exact F1_complete Q hQ, fun _ => rfl⟩

lemma M1map_pure (Q : Bool → Matrix n n ℂ) (v : EuclideanSpace ℂ (n × n)) :
    M1map Q (pureDensity v) = ∑ k, pureDensity (catVec
      (WithLp.toLp 2 (fun p : n × n => ∑ i1, Q k p.1 i1 * v (i1, p.2))) (eflag k)) := by
  unfold M1map
  rw [Fintype.sum_unique]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [G1]
  refine (Finset.sum_eq_single_of_mem () (Finset.mem_univ _)
      (fun b _ hb => absurd (Subsingleton.elim b ()) hb)).trans ?_
  rw [mul_pureDensity_mul, F1_mulVec, WithLp.toLp_ofLp]

end rounds


def Good {a b a' b' : Type} (Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ) :
    Prop :=
  (∀ X Y, Λ (X + Y) = Λ X + Λ Y) ∧ (∀ (c : ℂ) X, Λ (c • X) = c • Λ X)

lemma good_of_isLOCC {a b a' b' : Type}
    {Λ : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ}
    (h : WildeQIT.EntManip.IsLOCC Λ) : Good Λ := by
  induction h with
  | oneWayAB h =>
    obtain ⟨X, _, κ, _, F, G, _, hΛ⟩ := h
    refine ⟨fun X Y => ?_, fun c X => ?_⟩
    · simp only [hΛ, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
    · simp only [hΛ, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  | oneWayBA h =>
    obtain ⟨X, _, κ, _, F, G, _, hΛ⟩ := h
    refine ⟨fun X Y => ?_, fun c X => ?_⟩
    · simp only [hΛ, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
    · simp only [hΛ, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  | comp h₁ h₂ ih₁ ih₂ =>
    refine ⟨fun X Y => ?_, fun c X => ?_⟩
    · simp [Function.comp, ih₁.1, ih₂.1]
    · simp [Function.comp, ih₁.2, ih₂.2]

lemma sum_conj_mul_self {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) :
    ∑ i, conj (v i) * v i = 1 := by
  have h := EuclideanSpace.norm_eq v
  rw [hv] at h
  have h2 : ∑ i, ‖v i‖ ^ 2 = 1 := by
    have := congrArg (· ^ 2) h
    simp only [one_pow] at this
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at this
    exact this.symm
  simp_rw [Complex.conj_mul']
  exact_mod_cast h2

lemma trace_kraus {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq α]
    (M : ι → Matrix β α ℂ) (hM : ∑ i, (M i)ᴴ * M i = 1) (X : Matrix α α ℂ) :
    (∑ i, M i * X * (M i)ᴴ).trace = X.trace := by
  rw [Matrix.trace_sum]
  simp_rw [Matrix.trace_mul_comm (M _ * X), ← Matrix.mul_assoc]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, hM, Matrix.one_mul]

lemma trace_pureDensity {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    (pureDensity v).trace = ∑ i, conj (v i) * v i := by
  simp [Matrix.trace, pureDensity, mul_comm]

lemma trace_pureDensity_kron {a b : Type} [Fintype a] [Fintype b] (x : EuclideanSpace ℂ a)
    (y : EuclideanSpace ℂ b) (hx : ∑ i, conj (x i) * x i = 1)
    (hy : ∑ i, conj (y i) * y i = 1) : (pureDensity (kronVec x y)).trace = 1 := by
  rw [trace_pureDensity]
  simp only [kronVec, Fintype.sum_prod_type, map_mul]
  calc ∑ i, ∑ j, conj (x i) * conj (y j) * (x i * y j)
      = ∑ i, ∑ j, (conj (x i) * x i) * (conj (y j) * y j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
    _ = (∑ i, conj (x i) * x i) * (∑ j, conj (y j) * y j) := by
        rw [Finset.sum_mul_sum]
    _ = 1 := by rw [hx, hy, one_mul]

lemma contract_left_zero {a b : Type} [Fintype a] [Fintype b] (ψ : EuclideanSpace ℂ (a × b))
    (η : EuclideanSpace ℂ a) (h : fidPure (traceRight (pureDensity ψ)) η = 0) :
    ∀ j, ∑ i, conj (η i) * ψ (i, j) = 0 := by
  have key : (∑ i, ∑ i', conj (η i) * traceRight (pureDensity ψ) i i' * η i') =
      ∑ j, (∑ i, conj (η i) * ψ (i, j)) * conj (∑ i, conj (η i) * ψ (i, j)) := by
    simp only [traceRight, pureDensity, Matrix.of_apply, map_sum, map_mul, Complex.conj_conj,
      Finset.sum_mul, Finset.mul_sum]
    calc _ = ∑ i, ∑ j, ∑ i', conj (η i) * (ψ (i, j) * conj (ψ (i', j))) * η i' := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ j, ∑ i, ∑ i', conj (η i) * (ψ (i, j) * conj (ψ (i', j))) * η i' := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
          ring
  have h' : ∑ j, Complex.normSq (∑ i, conj (η i) * ψ (i, j)) = 0 := by
    unfold fidPure at h
    rw [key] at h
    simp_rw [Complex.mul_conj] at h
    exact_mod_cast h
  intro j
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp h' j
    (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.mp this

lemma contract_right_zero {a b : Type} [Fintype a] [Fintype b] (ψ : EuclideanSpace ℂ (a × b))
    (ν : EuclideanSpace ℂ b) (h : fidPure (traceLeft (pureDensity ψ)) ν = 0) :
    ∀ i, ∑ j, conj (ν j) * ψ (i, j) = 0 := by
  have key : (∑ j, ∑ j', conj (ν j) * traceLeft (pureDensity ψ) j j' * ν j') =
      ∑ i, (∑ j, conj (ν j) * ψ (i, j)) * conj (∑ j, conj (ν j) * ψ (i, j)) := by
    simp only [traceLeft, pureDensity, Matrix.of_apply, map_sum, map_mul, Complex.conj_conj,
      Finset.sum_mul, Finset.mul_sum]
    calc _ = ∑ j, ∑ i, ∑ j', conj (ν j) * (ψ (i, j) * conj (ψ (i, j'))) * ν j' := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, ∑ j', conj (ν j) * (ψ (i, j) * conj (ψ (i, j'))) * ν j' := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
          ring
  have h' : ∑ i, Complex.normSq (∑ j, conj (ν j) * ψ (i, j)) = 0 := by
    unfold fidPure at h
    rw [key] at h
    simp_rw [Complex.mul_conj] at h
    exact_mod_cast h
  intro i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)).mp h' i
    (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.mp this

lemma prod_in_span {a b : Type} [Fintype a] [Fintype b] (φ : EuclideanSpace ℂ (a × b))
    (ϕ : EuclideanSpace ℂ a) (ν : EuclideanSpace ℂ b)
    (hϕ : ∑ i, conj (ϕ i) * ϕ i = 1) (hν : ∑ j, conj (ν j) * ν j = 1)
    (h2' : ∀ j, ∑ i, conj (ϕ i) * φ (i, j) = 0) (h4' : ∀ i, ∑ j, conj (ν j) * φ (i, j) = 0)
    (hent : ¬ IsProductVec φ) (x : a → ℂ) (y : b → ℂ) (α β : ℂ)
    (hxy : ∀ i j, x i * y j = α * φ (i, j) + β * (ϕ i * ν j)) :
    ∀ i j, x i * y j = β * (ϕ i * ν j) := by
  by_cases hβ : β = 0
  · subst hβ
    by_cases hα : α = 0
    · intro i j; rw [hxy]; simp [hα]
    · exfalso
      apply hent
      refine ⟨WithLp.toLp 2 (α⁻¹ • x), WithLp.toLp 2 y, ?_⟩
      ext ⟨i, j⟩
      simp only [kronVec, Pi.smul_apply, smul_eq_mul]
      have := hxy i j
      rw [zero_mul, add_zero] at this
      rw [mul_assoc, this]
      field_simp
  · set A := ∑ i, conj (ϕ i) * x i with hA
    set B := ∑ j, conj (ν j) * y j with hB
    have hAy : ∀ j, A * y j = β * ν j := by
      intro j
      rw [hA, Finset.sum_mul]
      calc ∑ i, conj (ϕ i) * x i * y j = ∑ i, conj (ϕ i) * (x i * y j) := by
            refine Finset.sum_congr rfl fun i _ => ?_; ring
        _ = ∑ i, (α * (conj (ϕ i) * φ (i, j)) + β * ν j * (conj (ϕ i) * ϕ i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_; rw [hxy]; ring
        _ = β * ν j := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2', hϕ]; ring
    have hBx : ∀ i, x i * B = β * ϕ i := by
      intro i
      rw [hB, Finset.mul_sum]
      calc ∑ j, x i * (conj (ν j) * y j) = ∑ j, conj (ν j) * (x i * y j) := by
            refine Finset.sum_congr rfl fun j _ => ?_; ring
        _ = ∑ j, (α * (conj (ν j) * φ (i, j)) + β * ϕ i * (conj (ν j) * ν j)) := by
            refine Finset.sum_congr rfl fun j _ => ?_; rw [hxy]; ring
        _ = β * ϕ i := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h4', hν]; ring
    have hAB : A * B = β := by
      rw [hB, Finset.mul_sum]
      calc ∑ j, A * (conj (ν j) * y j) = ∑ j, conj (ν j) * (A * y j) := by
            refine Finset.sum_congr rfl fun j _ => ?_; ring
        _ = ∑ j, β * (conj (ν j) * ν j) := by
            refine Finset.sum_congr rfl fun j _ => ?_; rw [hAy]; ring
        _ = β := by rw [← Finset.mul_sum, hν, mul_one]
    intro i j
    have e1 : β * (x i * y j) = β * (β * (ϕ i * ν j)) := by
      calc β * (x i * y j) = (x i * B) * (A * y j) := by rw [← hAB]; ring
        _ = β * (β * (ϕ i * ν j)) := by rw [hAy, hBx]; ring
    exact mul_left_cancel₀ hβ e1

lemma range_two {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℝ) (φ κ : EuclideanSpace ℂ ι)
    (u : ι → ℂ) (hu : u ∈ LinearMap.range (Matrix.toLin'
      ((t : ℂ) • pureDensity φ + ((1 - t : ℝ) : ℂ) • pureDensity κ))) :
    ∃ α β : ℂ, ∀ p, u p = α * φ p + β * κ p := by
  obtain ⟨y, rfl⟩ := hu
  refine ⟨(t : ℂ) * ∑ q, conj (φ q) * y q, ((1 - t : ℝ) : ℂ) * ∑ q, conj (κ q) * y q,
    fun p => ?_⟩
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.add_apply,
    Matrix.smul_apply, pureDensity, Matrix.of_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> (rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_; ring)

lemma kron_mulVec_kronVec {a b a' b' : Type} [Fintype a] [Fintype b] (A : Matrix a' a ℂ)
    (B : Matrix b' b ℂ) (x : EuclideanSpace ℂ a) (y : EuclideanSpace ℂ b) (p : a' × b') :
    ((A ⊗ₖ B) *ᵥ WithLp.ofLp (kronVec x y)) p =
      (A *ᵥ WithLp.ofLp x) p.1 * (B *ᵥ WithLp.ofLp y) p.2 := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    kronVec, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma catVec_zero {a b ka kb : Type} (w : EuclideanSpace ℂ (ka × kb)) :
    catVec (0 : EuclideanSpace ℂ (a × b)) w = 0 := by
  ext p; simp [catVec]

lemma pureDensity_zero {ι : Type*} : pureDensity (0 : EuclideanSpace ℂ ι) = 0 := by
  ext p q; simp [pureDensity]

end P2M_2021feba

open P2M_2021feba in
theorem solution {N : ℕ} (t : ℝ) (ht : 0 < t ∧ t < 1)
    (ψ φ : EuclideanSpace ℂ (Fin N × Fin N)) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (hψent : ¬ IsProductVec ψ) (hφent : ¬ IsProductVec φ)
    (η ξ ϕ ν : EuclideanSpace ℂ (Fin N))
    (hη : ‖η‖ = 1) (hξ : ‖ξ‖ = 1) (hϕ : ‖ϕ‖ = 1) (hν : ‖ν‖ = 1)
    (h1 : fidPure (traceRight (pureDensity ψ)) η = 0)
    (h2 : fidPure (traceRight (pureDensity φ)) ϕ = 0)
    (h3 : fidPure (traceLeft (pureDensity ψ)) ξ = 0)
    (h4 : fidPure (traceLeft (pureDensity φ)) ν = 0) :
    LOCCReach ((t : ℂ) • pureDensity ψ + ((1 - t : ℝ) : ℂ) • pureDensity (kronVec η ξ))
        ((t : ℂ) • pureDensity φ + ((1 - t : ℝ) : ℂ) • pureDensity (kronVec ϕ ν)) ↔
      LOCCReach (pureDensity ψ) (pureDensity φ) := by
  have hη1 := sum_conj_mul_self η hη
  have hξ1 := sum_conj_mul_self ξ hξ
  have hϕ1 := sum_conj_mul_self ϕ hϕ
  have hν1 := sum_conj_mul_self ν hν
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  have htr : ∀ {E : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ →
      Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ}, WildeQIT.EntManip.IsLOCC E →
      ∀ X, (E X).trace = X.trace := by
    intro E hE X
    obtain ⟨ι, hι, A, B, hc, hEA⟩ := krausRep_of_isLOCC hE inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
    rw [hEA]
    exact trace_kraus (fun i => A i ⊗ₖ B i) hc X
  constructor
  · rintro ⟨E, hE, hEσ⟩
    refine ⟨E, hE, ?_⟩
    obtain ⟨ι, hι, A, B, hc, hEA⟩ := krausRep_of_isLOCC hE inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance
    have hg := good_of_isLOCC hE
    have h2' := contract_left_zero φ ϕ h2
    have h4' := contract_right_zero φ ν h4
    let c : Bool × ι → ℝ := fun j => cond j.1 t (1 - t)
    let v : Bool × ι → EuclideanSpace ℂ (Fin N × Fin N) := fun j =>
      cond j.1 (WithLp.toLp 2 ((A j.2 ⊗ₖ B j.2) *ᵥ WithLp.ofLp ψ))
        (WithLp.toLp 2 ((A j.2 ⊗ₖ B j.2) *ᵥ WithLp.ofLp (kronVec η ξ)))
    have hρsum : (t : ℂ) • pureDensity φ + ((1 - t : ℝ) : ℂ) • pureDensity (kronVec ϕ ν) =
        ∑ j, (c j : ℂ) • pureDensity (v j) := by
      rw [← hEσ, hEA, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, mul_pureDensity_mul, mul_pureDensity_mul]
      rfl
    have hprod : ∀ i, ∃ β : ℂ, (A i ⊗ₖ B i) *ᵥ WithLp.ofLp (kronVec η ξ) =
        β • WithLp.ofLp (kronVec ϕ ν) := by
      intro i
      have hmem := mem_range_of_sum _ c v hρsum
        (fun j => by obtain ⟨b, i⟩ := j; cases b <;> simp [c, ht.1.le, ht.2.le]) (false, i)
        (by simp [c, ht.2])
      obtain ⟨α, β, hαβ⟩ := range_two t φ (kronVec ϕ ν) _ hmem
      refine ⟨β, ?_⟩
      have hxy : ∀ i' j', (A i *ᵥ WithLp.ofLp η) i' * (B i *ᵥ WithLp.ofLp ξ) j' =
          α * φ (i', j') + β * (ϕ i' * ν j') := by
        intro i' j'
        have e := kron_mulVec_kronVec (A i) (B i) η ξ (i', j')
        simp only at e
        rw [← e]
        exact hαβ (i', j')
      have := prod_in_span φ ϕ ν hϕ1 hν1 h2' h4' hφent _ _ α β hxy
      ext ⟨i', j'⟩
      rw [kron_mulVec_kronVec, this]
      rfl
    choose β hβ using hprod
    have hEηξ : E (pureDensity (kronVec η ξ)) =
        (∑ i, β i * conj (β i)) • pureDensity (kronVec ϕ ν) := by
      rw [hEA, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pureDensity_mul, hβ i]
      ext p q
      simp [pureDensity]
      ring
    have hs : ∑ i, β i * conj (β i) = 1 := by
      have := htr hE (pureDensity (kronVec η ξ))
      rw [hEηξ, Matrix.trace_smul, trace_pureDensity_kron ϕ ν hϕ1 hν1,
        trace_pureDensity_kron η ξ hη1 hξ1, smul_eq_mul, mul_one] at this
      exact this
    rw [hs, one_smul] at hEηξ
    have hEσ' := hEσ
    rw [hg.1, hg.2, hg.2, hEηξ] at hEσ'
    have := add_right_cancel hEσ'
    exact smul_right_injective _ ht0 this
  · rintro ⟨E0, hE0, hE0ψ⟩
    obtain ⟨E0', hE0', hlift⟩ := spectator_lift (ka := Bool) (kb := Unit) hE0
    have hQ := Qη_complete η hη1
    have hL1 := M1map_isLOCC (Qη η) hQ
    have hL2 := M2map_isLOCC (WithLp.ofLp ϕ) (WithLp.ofLp ν) hϕ1 hν1
    refine ⟨M2map (WithLp.ofLp ϕ) (WithLp.ofLp ν) hν1 ∘ (E0' ∘ M1map (Qη η)),
      WildeQIT.EntManip.IsLOCC.comp (WildeQIT.EntManip.IsLOCC.comp hL1 hE0') hL2, ?_⟩
    have hg1 := good_of_isLOCC hL1
    have hg0' := good_of_isLOCC hE0'
    have hg0 := good_of_isLOCC hE0
    have hg2 := good_of_isLOCC hL2
    have h1' := contract_left_zero ψ η h1
    have hM1ψ : M1map (Qη η) (pureDensity ψ) =
        catTensor (pureDensity ψ) (pureDensity (eflag false)) := by
      rw [M1map_pure, Fintype.sum_bool]
      have e1 : (WithLp.toLp 2 (fun p : Fin N × Fin N => ∑ i1, Qη η true p.1 i1 * ψ (i1, p.2)) :
          EuclideanSpace ℂ (Fin N × Fin N)) = 0 := by
        ext p
        have : ∑ i1, Qη η true p.1 i1 * ψ (i1, p.2) =
            η p.1 * ∑ i1, conj (η i1) * ψ (i1, p.2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i1 _ => ?_
          simp only [Qη, pureDensity, Matrix.of_apply]
          ring
        simp only [WithLp.ofLp_toLp, this, h1', mul_zero, PiLp.zero_apply]
      have e2 : (WithLp.toLp 2 (fun p : Fin N × Fin N =>
          ∑ i1, Qη η false p.1 i1 * ψ (i1, p.2)) : EuclideanSpace ℂ (Fin N × Fin N)) = ψ := by
        ext p
        have : ∑ i1, Qη η false p.1 i1 * ψ (i1, p.2) =
            ψ p - η p.1 * ∑ i1, conj (η i1) * ψ (i1, p.2) := by
          rw [Finset.mul_sum]
          simp only [Qη, Matrix.sub_apply, Matrix.one_apply, pureDensity, Matrix.of_apply,
            sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, if_true]
          congr 1
          refine Finset.sum_congr rfl fun i1 _ => ?_
          ring
        simp only [WithLp.ofLp_toLp, this, h1', mul_zero, sub_zero]
      rw [e1, e2, catVec_zero, pureDensity_zero, zero_add, catTensor_pureDensity]
    have hM1ηξ : M1map (Qη η) (pureDensity (kronVec η ξ)) =
        catTensor (pureDensity (kronVec η ξ)) (pureDensity (eflag true)) := by
      rw [M1map_pure, Fintype.sum_bool]
      have e3 : (WithLp.toLp 2 (fun p : Fin N × Fin N =>
          ∑ i1, Qη η true p.1 i1 * (kronVec η ξ) (i1, p.2)) : EuclideanSpace ℂ (Fin N × Fin N)) =
          kronVec η ξ := by
        ext p
        have : ∑ i1, Qη η true p.1 i1 * (kronVec η ξ) (i1, p.2) =
            η p.1 * ξ p.2 * ∑ i1, conj (η i1) * η i1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i1 _ => ?_
          simp only [Qη, pureDensity, Matrix.of_apply, kronVec]
          ring
        simp only [WithLp.ofLp_toLp, this, hη1, mul_one]
        rfl
      have e4 : (WithLp.toLp 2 (fun p : Fin N × Fin N =>
          ∑ i1, Qη η false p.1 i1 * (kronVec η ξ) (i1, p.2)) :
          EuclideanSpace ℂ (Fin N × Fin N)) = 0 := by
        ext p
        have : ∑ i1, Qη η false p.1 i1 * (kronVec η ξ) (i1, p.2) =
            η p.1 * ξ p.2 - η p.1 * ξ p.2 * ∑ i1, conj (η i1) * η i1 := by
          rw [Finset.mul_sum]
          simp only [Qη, Matrix.sub_apply, Matrix.one_apply, pureDensity, Matrix.of_apply,
            sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, if_true, kronVec]
          congr 1
          refine Finset.sum_congr rfl fun i1 _ => ?_
          ring
        simp only [WithLp.ofLp_toLp, this, hη1, mul_one, sub_self, PiLp.zero_apply]
      rw [e3, e4, catVec_zero, pureDensity_zero, add_zero, catTensor_pureDensity]
    show M2map (WithLp.ofLp ϕ) (WithLp.ofLp ν) hν1 (E0' (M1map (Qη η)
      ((t : ℂ) • pureDensity ψ + ((1 - t : ℝ) : ℂ) • pureDensity (kronVec η ξ)))) = _
    rw [hg1.1, hg1.2, hg1.2, hM1ψ, hM1ηξ, ← catTensor_smul_left, ← catTensor_smul_left,
      hg0'.1, hlift, hlift, hg2.1, M2map_flag_false, M2map_flag_true, hg0.2, hg0.2, hE0ψ,
      Matrix.trace_smul, htr hE0, trace_pureDensity_kron η ξ hη1 hξ1, smul_eq_mul, mul_one,
      pureDensity_eq (kronVec ϕ ν)]
    rfl
