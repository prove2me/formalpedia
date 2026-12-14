-- Prove2me | solution 1 for EisertEntQIT.Transformations.proposition_3_15
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:08:10.763609+00:00
-- url     : https://prove2.me/submissions/cc0abf89-420b-46a1-bdc1-9e7b67609493

import Mathlib
import Definitions.hex_3e.hex_57.Def_MadhokDiscord_StateClasses
import Definitions.hex_ca.hex_48.Def_EisertEntQIT_Transformations_LOCC

open scoped ComplexConjugate ComplexOrder Matrix Kronecker

open EisertEntQIT.Transformations
open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

namespace P2M_2447479d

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


lemma pureDensity_zero {ι : Type*} : pureDensity (0 : EuclideanSpace ℂ ι) = 0 := by
  ext p q; simp [pureDensity]


lemma sepMap_add {α β : Type} [Fintype α] [Fintype β] {K : ℕ} (A : Fin K → Matrix α α ℂ)
    (B : Fin K → Matrix β β ℂ) (X Y : Matrix (α × β) (α × β) ℂ) :
    sepMap A B (X + Y) = sepMap A B X + sepMap A B Y := by
  simp only [sepMap, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma sepMap_smul {α β : Type} [Fintype α] [Fintype β] {K : ℕ} (A : Fin K → Matrix α α ℂ)
    (B : Fin K → Matrix β β ℂ) (c : ℂ) (X : Matrix (α × β) (α × β) ℂ) :
    sepMap A B (c • X) = c • sepMap A B X := by
  simp only [sepMap, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

lemma sepMap_psd {α β : Type} [Fintype α] [Fintype β] {K : ℕ} (A : Fin K → Matrix α α ℂ)
    (B : Fin K → Matrix β β ℂ) (X : Matrix (α × β) (α × β) ℂ) (hX : X.PosSemidef) :
    (sepMap A B X).PosSemidef :=
  posSemidef_sum _ fun k _ => hX.mul_mul_conjTranspose_same _

lemma pureDensity_psd {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    (pureDensity v).PosSemidef := by
  rw [pureDensity_eq]; exact Matrix.posSemidef_vecMulVec_self_star _

lemma catTensor_psd {a b ka kb : Type} [Fintype a] [Fintype b] [Fintype ka] [Fintype kb]
    (X : Matrix (a × b) (a × b) ℂ) (hX : X.PosSemidef) (w : EuclideanSpace ℂ (ka × kb)) :
    (catTensor X (pureDensity w)).PosSemidef := by
  have : catTensor X (pureDensity w) = (X ⊗ₖ pureDensity w).submatrix
      (Equiv.prodProdProdComm a ka b kb) (Equiv.prodProdProdComm a ka b kb) := by
    ext p q; rfl
  rw [this]
  exact (hX.kronecker (pureDensity_psd w)).submatrix _

lemma trace_eq_re {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (hM : M.PosSemidef) :
    M.trace = (M.trace.re : ℂ) := by
  have h := hM.trace_nonneg
  rw [Complex.nonneg_iff] at h
  apply Complex.ext
  · simp
  · simp [← h.2]

lemma trace_re_nonneg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (hM : M.PosSemidef) :
    0 ≤ M.trace.re := (Complex.nonneg_iff.mp hM.trace_nonneg).1

lemma fidPure_eq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (φ : EuclideanSpace ℂ ι) :
    fidPure M φ = (star (WithLp.ofLp φ) ⬝ᵥ (M *ᵥ WithLp.ofLp φ)).re := by
  simp only [fidPure, dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, RCLike.star_def,
    mul_assoc]

lemma fidPure_add {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) (φ : EuclideanSpace ℂ ι) :
    fidPure (X + Y) φ = fidPure X φ + fidPure Y φ := by
  simp only [fidPure, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib, Complex.add_re]

lemma fidPure_smul {ι : Type*} [Fintype ι] (r : ℝ) (X : Matrix ι ι ℂ) (φ : EuclideanSpace ℂ ι) :
    fidPure ((r : ℂ) • X) φ = r * fidPure X φ := by
  simp only [fidPure, Matrix.smul_apply, smul_eq_mul]
  rw [← Complex.re_ofReal_mul]
  congr 1
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma fidPure_nonneg {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) (hX : X.PosSemidef)
    (φ : EuclideanSpace ℂ ι) : 0 ≤ fidPure X φ := by
  rw [fidPure_eq]
  exact (Complex.nonneg_iff.mp (hX.dotProduct_mulVec_nonneg _)).1

lemma fidPure_zero {ι : Type*} [Fintype ι] (φ : EuclideanSpace ℂ ι) :
    fidPure (0 : Matrix ι ι ℂ) φ = 0 := by
  simp [fidPure]

lemma fidPure_pureDensity {ι : Type*} [Fintype ι] (φ : EuclideanSpace ℂ ι) (hφ : ‖φ‖ = 1) :
    fidPure (pureDensity φ) φ = 1 := by
  have h := sum_conj_mul_self φ hφ
  have : (∑ i, ∑ j, conj (φ i) * pureDensity φ i j * φ j) =
      (∑ i, conj (φ i) * φ i) * (∑ j, conj (φ j) * φ j) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [pureDensity, Matrix.of_apply]; ring
  rw [fidPure, this, h]; simp

/-- The isometry `v ↦ v ⊗ w` (with the factors interleaved). -/
noncomputable def Vm (a b : Type) {ka kb : Type} [DecidableEq a] [DecidableEq b]
    (w : EuclideanSpace ℂ (ka × kb)) : Matrix ((a × ka) × (b × kb)) (a × b) ℂ :=
  Matrix.of fun p q => if (p.1.1, p.2.1) = q then w (p.1.2, p.2.2) else 0

lemma Vm_ct_apply {a b ka kb : Type} [DecidableEq a] [DecidableEq b]
    (w : EuclideanSpace ℂ (ka × kb)) (q : a × b) (p : (a × ka) × (b × kb)) :
    (Vm a b w)ᴴ q p = if (p.1.1, p.2.1) = q then conj (w (p.1.2, p.2.2)) else 0 := by
  simp only [conjTranspose_apply, Vm, Matrix.of_apply]
  split_ifs <;> simp

lemma catTensor_eq_Vm {a b ka kb : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (X : Matrix (a × b) (a × b) ℂ) (w : EuclideanSpace ℂ (ka × kb)) :
    catTensor X (pureDensity w) = Vm a b w * X * (Vm a b w)ᴴ := by
  ext p q
  simp only [Matrix.mul_apply, Vm_ct_apply]
  simp only [Vm, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    mul_ite, mul_zero]
  simp [catTensor, pureDensity]
  ring

lemma catVec_eq_Vm {a b ka kb : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (v : EuclideanSpace ℂ (a × b)) (w : EuclideanSpace ℂ (ka × kb)) :
    WithLp.ofLp (catVec v w) = Vm a b w *ᵥ WithLp.ofLp v := by
  ext p
  simp only [catVec, Vm, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp [mul_comm]

lemma Vm_iso {a b ka kb : Type} [Fintype a] [Fintype b] [Fintype ka] [Fintype kb]
    [DecidableEq a] [DecidableEq b]
    (w : EuclideanSpace ℂ (ka × kb)) (hw : ‖w‖ = 1) : (Vm a b w)ᴴ * Vm a b w = 1 := by
  have hs := sum_conj_mul_self w hw
  ext q q'
  rw [Matrix.mul_apply, ← Equiv.sum_comp (Equiv.prodProdProdComm a b ka kb),
    Fintype.sum_prod_type]
  simp only [Vm_ct_apply]
  simp only [Vm, Matrix.of_apply, Equiv.prodProdProdComm_apply, Prod.mk.eta]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ _) (fun b _ hb => by simp [hb])]
  rw [Matrix.one_apply]
  by_cases hqq : q = q'
  · subst hqq; simp only [if_true]; exact hs
  · simp [hqq]

lemma fidPure_catTensor {a b ka kb : Type} [Fintype a] [Fintype b] [Fintype ka] [Fintype kb]
    [DecidableEq a] [DecidableEq b] (ρ : Matrix (a × b) (a × b) ℂ) (ψ : EuclideanSpace ℂ (a × b))
    (w : EuclideanSpace ℂ (ka × kb)) (hw : ‖w‖ = 1) :
    fidPure (catTensor ρ (pureDensity w)) (catVec ψ w) = fidPure ρ ψ := by
  have hiso := Vm_iso (a := a) (b := b) w hw
  rw [fidPure_eq, fidPure_eq, catTensor_eq_Vm, catVec_eq_Vm]
  congr 1
  rw [Matrix.mulVec_mulVec, star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have : (Vm a b w)ᴴ * (Vm a b w * ρ * (Vm a b w)ᴴ * Vm a b w) = ρ := by
    calc (Vm a b w)ᴴ * (Vm a b w * ρ * (Vm a b w)ᴴ * Vm a b w)
        = ((Vm a b w)ᴴ * Vm a b w) * ρ * ((Vm a b w)ᴴ * Vm a b w) := by
          simp only [Matrix.mul_assoc]
      _ = ρ := by rw [hiso, Matrix.one_mul, Matrix.mul_one]
  rw [this]

lemma catTensor_inj {a b ka kb : Type} [Fintype a] [Fintype b] [Fintype ka] [Fintype kb]
    [DecidableEq a] [DecidableEq b] (X Y : Matrix (a × b) (a × b) ℂ)
    (w : EuclideanSpace ℂ (ka × kb)) (hw : ‖w‖ = 1)
    (h : catTensor X (pureDensity w) = catTensor Y (pureDensity w)) : X = Y := by
  have hiso := Vm_iso (a := a) (b := b) w hw
  rw [catTensor_eq_Vm, catTensor_eq_Vm] at h
  have key : ∀ Z : Matrix (a × b) (a × b) ℂ,
      (Vm a b w)ᴴ * (Vm a b w * Z * (Vm a b w)ᴴ) * Vm a b w = Z := by
    intro Z
    calc _ = ((Vm a b w)ᴴ * Vm a b w) * Z * ((Vm a b w)ᴴ * Vm a b w) := by
          simp only [Matrix.mul_assoc]
      _ = Z := by rw [hiso, Matrix.one_mul, Matrix.mul_one]
  rw [← key X, h, key Y]

lemma no_split {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix m n ℂ) (P1 P2 : Matrix m m ℂ) (Q1 Q2 : Matrix n n ℂ)
    (h1 : P1 * (X * Q1) = X) (h2 : P2 * (X * Q1) = 0) (h3 : P2 * (X * Q2) = X) : X = 0 := by
  have hr1 : X.rank ≤ (X * Q1).rank := by
    calc X.rank = (P1 * (X * Q1)).rank := by rw [h1]
      _ ≤ (X * Q1).rank := Matrix.rank_mul_le_right _ _
  have hr2 : (X * Q1).rank ≤ X.rank := Matrix.rank_mul_le_left _ _
  have hle : LinearMap.range (X * Q1).mulVecLin ≤ LinearMap.range X.mulVecLin := by
    rw [Matrix.mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _
  have heq : LinearMap.range (X * Q1).mulVecLin = LinearMap.range X.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle (le_antisymm hr2 hr1)
  have hz : ∀ z : n → ℂ, X *ᵥ z = 0 := by
    intro z
    have hmem : X *ᵥ (Q2 *ᵥ z) ∈ LinearMap.range (X * Q1).mulVecLin := by
      rw [heq]; exact ⟨Q2 *ᵥ z, rfl⟩
    obtain ⟨z', hz'⟩ := hmem
    rw [Matrix.mulVecLin_apply] at hz'
    calc X *ᵥ z = (P2 * (X * Q2)) *ᵥ z := by rw [h3]
      _ = P2 *ᵥ (X *ᵥ (Q2 *ᵥ z)) := by simp only [Matrix.mulVec_mulVec]
      _ = P2 *ᵥ ((X * Q1) *ᵥ z') := by rw [hz']
      _ = (P2 * (X * Q1)) *ᵥ z' := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h2, Matrix.zero_mulVec]
  ext i j
  have := congrFun (hz (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

lemma schmidt {a b ka kb : Type} [Fintype a] [Fintype b] [Fintype ka] [Fintype kb]
    [DecidableEq a] [DecidableEq b] [DecidableEq ka] [DecidableEq kb]
    (w : EuclideanSpace ℂ (ka × kb)) (hw : w ≠ 0)
    (Am : Matrix (a × ka) (a × ka) ℂ) (Bm : Matrix (b × kb) (b × kb) ℂ)
    (x : EuclideanSpace ℂ a) (y : EuclideanSpace ℂ b) (φ : EuclideanSpace ℂ (a × b))
    (h : WithLp.ofLp (catVec φ w) = (Am ⊗ₖ Bm) *ᵥ WithLp.ofLp (catVec (kronVec x y) w)) :
    ∃ x' : EuclideanSpace ℂ a, ∃ y' : EuclideanSpace ℂ b, φ = kronVec x' y' := by
  let Cw : Matrix ka kb ℂ := Matrix.of fun k l => w (k, l)
  have hCw0 : Cw ≠ 0 := by
    intro h0; apply hw; ext ⟨k, l⟩
    have := congrFun (congrFun h0 k) l
    simpa [Cw] using this
  let P : a → Matrix ka ka ℂ := fun i => Matrix.of fun k k' => ∑ i', Am (i, k) (i', k') * x i'
  let Q : b → Matrix kb kb ℂ := fun j => Matrix.of fun l l' => ∑ j', Bm (j, l) (j', l') * y j'
  have key : ∀ i j, P i * (Cw * (Q j)ᵀ) = φ (i, j) • Cw := by
    intro i j
    ext k l
    have hkl := congrFun h ((i, k), (j, l))
    simp only [catVec, kronVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply] at hkl
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, P, Q, Cw]
    rw [hkl]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    ring
  have minor : ∀ i1 i2 j1 j2, φ (i1, j1) * φ (i2, j2) = φ (i1, j2) * φ (i2, j1) := by
    intro i1 i2 j1 j2
    by_contra hd
    obtain ⟨d, hd_def⟩ : ∃ d, d = φ (i1, j1) * φ (i2, j2) - φ (i1, j2) * φ (i2, j1) := ⟨_, rfl⟩
    have hd0 : d ≠ 0 := by rw [hd_def]; exact sub_ne_zero.mpr hd
    apply hCw0
    refine no_split Cw (d⁻¹ • (φ (i2, j2) • P i1 - φ (i1, j2) • P i2))
      (d⁻¹ • (φ (i1, j1) • P i2 - φ (i2, j1) • P i1)) (Q j1)ᵀ (Q j2)ᵀ ?_ ?_ ?_
    · rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, key, key, smul_smul,
        smul_smul, ← sub_smul, smul_smul,
        show φ (i2, j2) * φ (i1, j1) - φ (i1, j2) * φ (i2, j1) = d by rw [hd_def]; ring,
        inv_mul_cancel₀ hd0, one_smul]
    · rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, key, key, smul_smul,
        smul_smul, ← sub_smul, smul_smul,
        show φ (i1, j1) * φ (i2, j1) - φ (i2, j1) * φ (i1, j1) = 0 by ring, mul_zero, zero_smul]
    · rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, key, key, smul_smul,
        smul_smul, ← sub_smul, smul_smul,
        show φ (i1, j1) * φ (i2, j2) - φ (i2, j1) * φ (i1, j2) = d by rw [hd_def]; ring,
        inv_mul_cancel₀ hd0, one_smul]
  by_cases hφ : φ = 0
  · refine ⟨0, 0, ?_⟩
    rw [hφ]; ext p; simp [kronVec]
  · obtain ⟨⟨i0, j0⟩, hij⟩ : ∃ p, φ p ≠ 0 := by
      by_contra hcon; push_neg at hcon; exact hφ (by ext p; simp [hcon p])
    refine ⟨WithLp.toLp 2 (fun i => φ (i, j0)), WithLp.toLp 2 (fun j => φ (i0, j) / φ (i0, j0)), ?_⟩
    ext ⟨i, j⟩
    simp only [kronVec]
    have := minor i i0 j j0
    field_simp
    linear_combination this

lemma pd_kronVec {a b : Type} (x : EuclideanSpace ℂ a) (y : EuclideanSpace ℂ b) :
    pureDensity (kronVec x y) = pureDensity x ⊗ₖ pureDensity y := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [pureDensity, kronVec, kroneckerMap_apply]
  ring

lemma sep_pure {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (S : Matrix (a × b) (a × b) ℂ) (hS : MadhokDiscord.IsSeparable S) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℝ) (x : J → EuclideanSpace ℂ a)
      (y : J → EuclideanSpace ℂ b),
      (∀ j, 0 ≤ c j) ∧ S = ∑ j, (c j : ℂ) • pureDensity (kronVec (x j) (y j)) := by
  obtain ⟨m, q, σ, τ, hq, -, hσ, hτ, rfl⟩ := hS
  choose mσ vσ hvσ using fun k => Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (hσ k).1
  choose mτ vτ hvτ using fun k => Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (hτ k).1
  refine ⟨Σ k : Fin m, Fin (mσ k) × Fin (mτ k), inferInstance, fun j => q j.1,
    fun j => WithLp.toLp 2 (vσ j.1 j.2.1), fun j => WithLp.toLp 2 (vτ j.1 j.2.2),
    fun j => hq j.1, ?_⟩
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.kronecker]
  rw [hvσ k, hvτ k, sum_kron, Finset.smul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [kron_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [pd_kronVec, pureDensity_eq, pureDensity_eq]

lemma pd_smul_real {ι : Type*} (r : ℝ) (v : EuclideanSpace ℂ ι) :
    pureDensity ((r : ℂ) • v) = ((r ^ 2 : ℝ) : ℂ) • pureDensity v := by
  ext i j
  simp [pureDensity]
  ring

lemma isDensity_pd {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) :
    IsDensityMatrix (pureDensity v) :=
  ⟨pureDensity_psd v, by rw [trace_pureDensity, sum_conj_mul_self v hv]⟩

open Classical in
noncomputable def nz {ι : Type} [Fintype ι] [DecidableEq ι] (i0 : ι) (v : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  if v = 0 then EuclideanSpace.single i0 1 else ((‖v‖⁻¹ : ℝ) : ℂ) • v

lemma nz_norm {ι : Type} [Fintype ι] [DecidableEq ι] (i0 : ι) (v : EuclideanSpace ℂ ι) :
    ‖nz i0 v‖ = 1 := by
  unfold nz
  split_ifs with hv
  · simp
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)

lemma nz_pd {ι : Type} [Fintype ι] [DecidableEq ι] (i0 : ι) (v : EuclideanSpace ℂ ι) :
    ((‖v‖ ^ 2 : ℝ) : ℂ) • pureDensity (nz i0 v) = pureDensity v := by
  unfold nz
  split_ifs with hv
  · subst hv; simp [pureDensity_zero]
  · rw [pd_smul_real, smul_smul]
    have : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    rw [show ((‖v‖ ^ 2 : ℝ) : ℂ) * ((‖v‖⁻¹ ^ 2 : ℝ) : ℂ) = 1 by
      push_cast; field_simp, one_smul]

lemma pure_sep {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (S : Matrix (a × b) (a × b) ℂ) (hS1 : S.trace = 1) {J : Type} [Fintype J] (c : J → ℝ)
    (x : J → EuclideanSpace ℂ a) (y : J → EuclideanSpace ℂ b) (hc : ∀ j, 0 ≤ c j)
    (hS : S = ∑ j, (c j : ℂ) • pureDensity (kronVec (x j) (y j))) :
    MadhokDiscord.IsSeparable S := by
  have hne : Nonempty (a × b) := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at hS1
    exact zero_ne_one hS1
  obtain ⟨⟨a0, b0⟩⟩ := hne
  let q : J → ℝ := fun j => c j * ‖x j‖ ^ 2 * ‖y j‖ ^ 2
  let σ' : J → Matrix a a ℂ := fun j => pureDensity (nz a0 (x j))
  let τ' : J → Matrix b b ℂ := fun j => pureDensity (nz b0 (y j))
  have hterm : ∀ j, (q j : ℂ) • (σ' j ⊗ₖ τ' j) =
      (c j : ℂ) • pureDensity (kronVec (x j) (y j)) := by
    intro j
    rw [pd_kronVec, ← nz_pd a0 (x j), ← nz_pd b0 (y j), smul_kronecker, kronecker_smul, smul_smul,
      smul_smul]
    congr 1
    simp only [q]; push_cast; ring
  have hS' : S = ∑ j, (q j : ℂ) • (σ' j ⊗ₖ τ' j) := by
    rw [hS]; exact Finset.sum_congr rfl fun j _ => (hterm j).symm
  have htrσ : ∀ j, (σ' j).trace = 1 := fun j => (isDensity_pd _ (nz_norm a0 _)).2
  have htrτ : ∀ j, (τ' j).trace = 1 := fun j => (isDensity_pd _ (nz_norm b0 _)).2
  have hsum : ∑ j, q j = 1 := by
    have h1 := hS1
    rw [hS', Matrix.trace_sum] at h1
    simp only [Matrix.trace_smul, Matrix.trace_kronecker, htrσ, htrτ, mul_one, smul_eq_mul] at h1
    exact_mod_cast h1
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J, fun k => q (e.symm k), fun k => σ' (e.symm k), fun k => τ' (e.symm k),
    fun k => ?_, ?_, fun k => isDensity_pd _ (nz_norm a0 _), fun k => isDensity_pd _ (nz_norm b0 _),
    ?_⟩
  · exact mul_nonneg (mul_nonneg (hc _) (sq_nonneg _)) (sq_nonneg _)
  · rw [Equiv.sum_comp e.symm (fun j => q j)]; exact hsum
  · rw [hS']; exact (Equiv.sum_comp e.symm (fun j => (q j : ℂ) • (σ' j ⊗ₖ τ' j))).symm

lemma sep_transfer {a b ka kb : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype ka] [DecidableEq ka] [Fintype kb] [DecidableEq kb]
    (w : EuclideanSpace ℂ (ka × kb)) (hw : ‖w‖ = 1) {K : ℕ}
    (A : Fin K → Matrix (a × ka) (a × ka) ℂ) (B : Fin K → Matrix (b × kb) (b × kb) ℂ)
    (S σ' : Matrix (a × b) (a × b) ℂ) (hS : MadhokDiscord.IsSeparable S)
    (hp : 0 < (sepMap A B (catTensor S (pureDensity w))).trace.re)
    (h : sepMap A B (catTensor S (pureDensity w)) =
      (sepMap A B (catTensor S (pureDensity w))).trace • catTensor σ' (pureDensity w))
    (htr : σ'.trace = 1) : MadhokDiscord.IsSeparable σ' := by
  obtain ⟨J, hJ, c, x, y, hc, hSeq⟩ := sep_pure S hS
  have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw; exact zero_ne_one hw
  set LS := sepMap A B (catTensor S (pureDensity w)) with hLS_def
  let v : Fin K × J → EuclideanSpace ℂ ((a × ka) × (b × kb)) := fun ij =>
    WithLp.toLp 2 ((A ij.1 ⊗ₖ B ij.1) *ᵥ WithLp.ofLp (catVec (kronVec (x ij.2) (y ij.2)) w))
  have hLS : LS = ∑ ij : Fin K × J, (c ij.2 : ℂ) • pureDensity (v ij) := by
    rw [hLS_def, hSeq, catTensor_sum_left]
    simp only [catTensor_smul_left, catTensor_pureDensity]
    unfold sepMap
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_pureDensity_mul]
    rfl
  have hLSpsd : LS.PosSemidef := by
    rw [hLS]
    exact posSemidef_sum _ fun j _ => (pureDensity_psd _).smul (by exact_mod_cast hc j.2)
  set P := LS.trace.re with hP
  have hLS2 : LS = catTensor ((P : ℂ) • σ') (pureDensity w) := by
    rw [catTensor_smul_left, hP, ← trace_eq_re LS hLSpsd]; exact h
  have hterm : ∀ ij : Fin K × J, ∃ x' : EuclideanSpace ℂ a, ∃ y' : EuclideanSpace ℂ b,
      (c ij.2 : ℂ) • pureDensity (v ij) =
        (c ij.2 : ℂ) • catTensor (pureDensity (kronVec x' y')) (pureDensity w) := by
    intro ij
    rcases (hc ij.2).lt_or_eq with hpos | hzero
    · have hmem := mem_range_of_sum LS (fun ij => c ij.2) v hLS (fun ij => hc ij.2) ij hpos
      rw [hLS2] at hmem
      obtain ⟨φ, -, hφ⟩ := range_catTensor _ w _ hmem
      have hφ' : WithLp.ofLp (catVec φ w) =
          (A ij.1 ⊗ₖ B ij.1) *ᵥ WithLp.ofLp (catVec (kronVec (x ij.2) (y ij.2)) w) := by
        rw [← hφ]
      obtain ⟨x', y', hxy⟩ := schmidt w hw0 _ _ _ _ φ hφ'
      refine ⟨x', y', ?_⟩
      have hv : v ij = catVec φ w := by
        ext p; exact congrFun hφ p
      rw [hv, ← hxy, catTensor_pureDensity]
    · refine ⟨0, 0, ?_⟩
      rw [← hzero]; simp
  choose X' Y' hXY using hterm
  have hfin : (P : ℂ) • σ' =
      ∑ ij : Fin K × J, (c ij.2 : ℂ) • pureDensity (kronVec (X' ij) (Y' ij)) := by
    apply catTensor_inj _ _ w hw
    rw [← hLS2, hLS, catTensor_sum_left]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [hXY ij, catTensor_smul_left]
  have hPpos : P ≠ 0 := hp.ne'
  apply pure_sep σ' htr (fun ij : Fin K × J => c ij.2 / P) X' Y'
    (fun ij => div_nonneg (hc ij.2) hp.le)
  have hσ : σ' = (P : ℂ)⁻¹ • ((P : ℂ) • σ') := by
    rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hPpos), one_smul]
  rw [hσ, hfin, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [smul_smul]
  congr 1
  push_cast
  ring

end P2M_2447479d

open P2M_2447479d in
theorem solution {N : ℕ} (ψ : EuclideanSpace ℂ (Fin N × Fin N)) (hψ : ‖ψ‖ = 1)
    (χ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (hχ : IsDensityMatrix χ)
    (hψχ : fidPure χ ψ = 0) (t0 : ℝ) (ht0 : 0 < t0 ∧ t0 < 1)
    (hsep : MadhokDiscord.IsSeparable ((t0 : ℂ) • pureDensity ψ + ((1 - t0 : ℝ) : ℂ) • χ))
    (hent : ∀ t : ℝ, t0 < t → t ≤ 1 →
      ¬ MadhokDiscord.IsSeparable ((t : ℂ) • pureDensity ψ + ((1 - t : ℝ) : ℂ) • χ))
    {ka kb : Type} [Fintype ka] [DecidableEq ka] [Fintype kb] [DecidableEq kb]
    (w : EuclideanSpace ℂ (ka × kb)) (hw : ‖w‖ = 1) (K : ℕ)
    (A : Fin K → Matrix (Fin N × ka) (Fin N × ka) ℂ)
    (B : Fin K → Matrix (Fin N × kb) (Fin N × kb) ℂ)
    (hA : (1 - ∑ i, (A i)ᴴ * A i).PosSemidef) (hB : (1 - ∑ i, (B i)ᴴ * B i).PosSemidef)
    (hfam : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      0 < (sepMap A B (catTensor ((t : ℂ) • pureDensity ψ + ((1 - t : ℝ) : ℂ) • χ)
        (pureDensity w))).trace.re →
      ∃ t' : ℝ, 0 ≤ t' ∧ t' ≤ 1 ∧
        sepMap A B (catTensor ((t : ℂ) • pureDensity ψ + ((1 - t : ℝ) : ℂ) • χ) (pureDensity w)) =
          (sepMap A B (catTensor ((t : ℂ) • pureDensity ψ + ((1 - t : ℝ) : ℂ) • χ)
            (pureDensity w))).trace •
          catTensor ((t' : ℂ) • pureDensity ψ + ((1 - t' : ℝ) : ℂ) • χ) (pureDensity w)) :
    ∀ t : ℝ, t0 ≤ t → t ≤ 1 →
      0 < (sepMap A B (catTensor ((t : ℂ) • pureDensity ψ + ((1 - t : ℝ) : ℂ) • χ)
        (pureDensity w))).trace.re →
      ∀ ρ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ,
        sepMap A B (catTensor ((t : ℂ) • pureDensity ψ + ((1 - t : ℝ) : ℂ) • χ) (pureDensity w)) =
          (sepMap A B (catTensor ((t : ℂ) • pureDensity ψ + ((1 - t : ℝ) : ℂ) • χ)
            (pureDensity w))).trace • catTensor ρ (pureDensity w) →
        fidPure ρ ψ ≤ fidPure ((t : ℂ) • pureDensity ψ + ((1 - t : ℝ) : ℂ) • χ) ψ := by
  intro t ht0t ht1 hpt ρ hρ
  have hLs : ∀ s : ℝ, sepMap A B (catTensor ((s : ℂ) • pureDensity ψ + ((1 - s : ℝ) : ℂ) • χ)
      (pureDensity w)) = (s : ℂ) • sepMap A B (catTensor (pureDensity ψ) (pureDensity w)) +
        ((1 - s : ℝ) : ℂ) • sepMap A B (catTensor χ (pureDensity w)) := by
    intro s
    rw [catTensor_add_left, catTensor_smul_left, catTensor_smul_left, sepMap_add, sepMap_smul,
      sepMap_smul]
  have hσtr : ∀ s : ℝ, ((s : ℂ) • pureDensity ψ + ((1 - s : ℝ) : ℂ) • χ).trace = 1 := by
    intro s
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_pureDensity,
      sum_conj_mul_self ψ hψ, hχ.2]
    simp only [smul_eq_mul, mul_one]; push_cast; ring
  have hfidσ : ∀ s : ℝ, fidPure ((s : ℂ) • pureDensity ψ + ((1 - s : ℝ) : ℂ) • χ) ψ = s := by
    intro s; rw [fidPure_add, fidPure_smul, fidPure_smul, fidPure_pureDensity ψ hψ, hψχ]; ring
  have hsep_end : ∀ t' : ℝ,
      0 < (sepMap A B (catTensor ((t0 : ℂ) • pureDensity ψ + ((1 - t0 : ℝ) : ℂ) • χ)
        (pureDensity w))).trace.re →
      sepMap A B (catTensor ((t0 : ℂ) • pureDensity ψ + ((1 - t0 : ℝ) : ℂ) • χ) (pureDensity w)) =
        (sepMap A B (catTensor ((t0 : ℂ) • pureDensity ψ + ((1 - t0 : ℝ) : ℂ) • χ)
          (pureDensity w))).trace •
          catTensor ((t' : ℂ) • pureDensity ψ + ((1 - t' : ℝ) : ℂ) • χ) (pureDensity w) →
      MadhokDiscord.IsSeparable ((t' : ℂ) • pureDensity ψ + ((1 - t' : ℝ) : ℂ) • χ) :=
    fun t' hp h => sep_transfer w hw A B _ _ hsep hp h (hσtr t')
  set L1 := sepMap A B (catTensor (pureDensity ψ) (pureDensity w)) with hL1
  set L0 := sepMap A B (catTensor χ (pureDensity w)) with hL0
  have hL1psd : L1.PosSemidef := sepMap_psd _ _ _ (catTensor_psd _ (pureDensity_psd ψ) w)
  have hL0psd : L0.PosSemidef := sepMap_psd _ _ _ (catTensor_psd _ hχ.1 w)
  set p1 := L1.trace.re with hp1_def
  set p0 := L0.trace.re with hp0_def
  have hp1 : 0 ≤ p1 := trace_re_nonneg _ hL1psd
  have hp0 : 0 ≤ p0 := trace_re_nonneg _ hL0psd
  set f1 := fidPure L1 (catVec ψ w) with hf1_def
  set f0 := fidPure L0 (catVec ψ w) with hf0_def
  have hf0 : 0 ≤ f0 := fidPure_nonneg _ hL0psd _
  have htr : ∀ s : ℝ, ((s : ℂ) • L1 + ((1 - s : ℝ) : ℂ) • L0).trace =
      ((s * p1 + (1 - s) * p0 : ℝ) : ℂ) := by
    intro s
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_eq_re L1 hL1psd,
      trace_eq_re L0 hL0psd, ← hp1_def, ← hp0_def]
    simp only [smul_eq_mul]; push_cast; ring
  have hrel : ∀ s : ℝ, ∀ ρ' : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ,
      (s : ℂ) • L1 + ((1 - s : ℝ) : ℂ) • L0 =
        ((s : ℂ) • L1 + ((1 - s : ℝ) : ℂ) • L0).trace • catTensor ρ' (pureDensity w) →
      s * f1 + (1 - s) * f0 = (s * p1 + (1 - s) * p0) * fidPure ρ' ψ := by
    intro s ρ' h
    have h2 := congrArg (fun M => fidPure M (catVec ψ w)) h
    rw [fidPure_add, fidPure_smul, fidPure_smul, htr s, fidPure_smul,
      fidPure_catTensor ρ' ψ w hw] at h2
    exact h2
  rw [hLs t] at hpt hρ
  rw [htr t, Complex.ofReal_re] at hpt
  have hft := hrel t ρ hρ
  rw [hfidσ t]
  -- the endpoint `λ = 1`
  have hG1 : f1 ≤ p1 := by
    rcases hp1.lt_or_eq with h | h
    · have hp1' : 0 < (sepMap A B (catTensor (((1 : ℝ) : ℂ) • pureDensity ψ +
          ((1 - 1 : ℝ) : ℂ) • χ) (pureDensity w))).trace.re := by
        rw [hLs 1, htr 1, Complex.ofReal_re]; linarith
      obtain ⟨t1, -, ht1b, ht1eq⟩ := hfam 1 zero_le_one le_rfl hp1'
      rw [hLs 1] at ht1eq
      have := hrel 1 _ ht1eq
      rw [hfidσ t1] at this
      nlinarith
    · have htr0 : L1.trace = 0 := by
        rw [trace_eq_re L1 hL1psd, ← hp1_def, ← h]; simp
      have hL10 : L1 = 0 := hL1psd.trace_eq_zero_iff.mp htr0
      have : f1 = 0 := by rw [hf1_def, hL10, fidPure_zero]
      linarith
  -- positivity of the success probability at `λ_0`
  have hpt0 : 0 < t0 * p1 + (1 - t0) * p0 := by
    by_contra hcon
    push_neg at hcon
    have hA1 : 0 ≤ t0 * p1 := mul_nonneg ht0.1.le hp1
    have hA0 : 0 ≤ (1 - t0) * p0 := mul_nonneg (by linarith) hp0
    have h1 : t0 * p1 = 0 := by linarith
    have h0 : (1 - t0) * p0 = 0 := by linarith
    have hp1z : p1 = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · linarith [ht0.1]
      · exact h
    have hp0z : p0 = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · linarith [ht0.2]
      · exact h
    rw [hp1z, hp0z] at hpt
    simp at hpt
  -- the endpoint `λ_0`
  have hp_t0 : 0 < (sepMap A B (catTensor ((t0 : ℂ) • pureDensity ψ +
      ((1 - t0 : ℝ) : ℂ) • χ) (pureDensity w))).trace.re := by
    rw [hLs t0, htr t0, Complex.ofReal_re]; exact hpt0
  obtain ⟨t0', -, ht0'b, ht0'eq⟩ := hfam t0 ht0.1.le ht0.2.le hp_t0
  have hsep' := hsep_end t0' hp_t0 ht0'eq
  have ht0'le : t0' ≤ t0 := by
    by_contra hcon
    push_neg at hcon
    exact hent t0' hcon ht0'b hsep'
  rw [hLs t0] at ht0'eq
  have hG0 := hrel t0 _ ht0'eq
  rw [hfidσ t0'] at hG0
  have hG0' : t0 * f1 + (1 - t0) * f0 ≤ t0 * (t0 * p1 + (1 - t0) * p0) := by
    rw [hG0]; nlinarith
  -- the quadratic interpolation
  have key : t * f1 + (1 - t) * f0 ≤ t * (t * p1 + (1 - t) * p0) := by
    rcases le_or_gt p0 p1 with hconv | hconc
    · have e1 : t0 * (t * (t * p1 + (1 - t) * p0) - (t * f1 + (1 - t) * f0)) =
          t * (t0 * (t0 * p1 + (1 - t0) * p0) - (t0 * f1 + (1 - t0) * f0)) +
            (t - t0) * (t * t0 * (p1 - p0) + f0) := by ring
      have h1 : 0 ≤ t * (t0 * (t0 * p1 + (1 - t0) * p0) - (t0 * f1 + (1 - t0) * f0)) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ (t - t0) * (t * t0 * (p1 - p0) + f0) :=
        mul_nonneg (by linarith)
          (add_nonneg (mul_nonneg (mul_nonneg (by linarith) ht0.1.le) (by linarith)) hf0)
      have h3 : 0 ≤ t0 * (t * (t * p1 + (1 - t) * p0) - (t * f1 + (1 - t) * f0)) := by
        rw [e1]; linarith
      have h4 := (mul_nonneg_iff_of_pos_left ht0.1).mp h3
      linarith
    · have e2 : (1 - t0) * (t * (t * p1 + (1 - t) * p0) - (t * f1 + (1 - t) * f0)) =
          (1 - t) * (t0 * (t0 * p1 + (1 - t0) * p0) - (t0 * f1 + (1 - t0) * f0)) +
            (t - t0) * (p1 - f1) + (1 - t0) * ((p0 - p1) * ((t - t0) * (1 - t))) := by ring
      have h1 : 0 ≤ (1 - t) * (t0 * (t0 * p1 + (1 - t0) * p0) - (t0 * f1 + (1 - t0) * f0)) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ (t - t0) * (p1 - f1) := mul_nonneg (by linarith) (by linarith)
      have h3 : 0 ≤ (1 - t0) * ((p0 - p1) * ((t - t0) * (1 - t))) :=
        mul_nonneg (by linarith)
          (mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
      have h4 : 0 ≤ (1 - t0) * (t * (t * p1 + (1 - t) * p0) - (t * f1 + (1 - t) * f0)) := by
        rw [e2]; linarith
      have h5 := (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < 1 - t0)).mp h4
      linarith
  rw [hft] at key
  by_contra hcon
  push_neg at hcon
  have h6 := mul_lt_mul_of_pos_left hcon hpt
  nlinarith

