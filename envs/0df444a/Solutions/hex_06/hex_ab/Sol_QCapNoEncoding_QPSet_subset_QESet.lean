-- Prove2me | solution 1 for QCapNoEncoding.QPSet_subset_QESet
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-09T19:36:19.435795+00:00
-- url     : https://prove2.me/submissions/0ce4b98f-8e49-48b5-95ce-22b2956c0e9a

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic
import Definitions.hex_13.hex_2d.Def_QCapNoEncoding_Capacity

open Matrix
open scoped ComplexOrder

open BNSNoisyChannel QCapNoEncoding

namespace QPSetSubsetQESetProof

/-! ## Section 1: Basic matrix helpers, `erasureChannel`, and `postErase` monotonicity -/

private lemma proj_isHermitian {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (proj v).IsHermitian := by
  ext i j
  simp [proj, Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]

private lemma proj_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (proj v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨proj_isHermitian v, fun x => ?_⟩
  have h : star x ⬝ᵥ (proj v *ᵥ x) = star (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
    simp only [proj, mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul,
      star_sum, star_mul', Pi.star_apply, star_star]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  exact star_mul_self_nonneg _

private lemma posSemidef_sum {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset κ) (f : κ → Matrix ι ι ℂ) (hf : ∀ k ∈ s, (f k).PosSemidef) :
    (∑ k ∈ s, f k).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private lemma real_smul_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • M).PosSemidef := by
  have h : (c : ℂ) • M = c • M := by ext i j; simp [Complex.real_smul]
  rw [h]
  exact hM.smul hc

private lemma proj_mulVec {ι : Type} [Fintype ι] [DecidableEq ι] (v w : ι → ℂ) :
    proj v *ᵥ w = (star v ⬝ᵥ w) • v := by
  ext i
  simp only [proj, mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma proj_mul_proj {ι : Type} [Fintype ι] [DecidableEq ι] (v w : ι → ℂ) :
    proj v * proj w = (star v ⬝ᵥ w) • vecMulVec v (star w) := by
  ext i j
  simp only [proj, Matrix.mul_apply, dotProduct, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.star_apply]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma trace_proj {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    (proj v).trace = star v ⬝ᵥ v := by
  simp [Matrix.trace, Matrix.diag, proj, vecMulVec_apply, dotProduct, mul_comm]

private lemma cfc_spectral_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    cfc f M = ∑ k : ι, (f (hM.eigenvalues k) : ℂ) • proj (hM.eigenvectorBasis k).ofLp := by
  have hcfc : cfc f M =
      (hM.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ f ∘ hM.eigenvalues) *
        (star hM.eigenvectorUnitary : Matrix ι ι ℂ) := by
    rw [hM.cfc_eq]; rfl
  ext i j
  have hij := congr_fun (congr_fun hcfc i) j
  rw [hij]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, proj,
    vecMulVec_apply, smul_eq_mul, Matrix.star_apply, Pi.star_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.IsHermitian.eigenvectorUnitary_apply,
    RCLike.ofReal_eq_complex_ofReal, Function.comp_apply]
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma eigenvector_orthonormal {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (k l : ι) :
    star (hM.eigenvectorBasis k).ofLp ⬝ᵥ (hM.eigenvectorBasis l).ofLp = if k = l then 1 else 0 := by
  have h := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal k l
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

private lemma cfc_of_orthonormal_expansion {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (s : Finset κ) (c : κ → ℝ) (u : κ → ι → ℂ)
    (hu : ∀ k ∈ s, ∀ l ∈ s, star (u k) ⬝ᵥ u l = if k = l then 1 else 0)
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    cfc f (∑ k ∈ s, (c k : ℂ) • proj (u k)) = ∑ k ∈ s, (f (c k) : ℂ) • proj (u k) := by
  set M : Matrix ι ι ℂ := ∑ k ∈ s, (c k : ℂ) • proj (u k)
  set N : Matrix ι ι ℂ := ∑ k ∈ s, (f (c k) : ℂ) • proj (u k)
  have hMH : M.IsHermitian := by
    change Mᴴ = M
    simp only [M, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (proj_isHermitian (u k)).eq]
  have hPkM : ∀ k ∈ s, proj (u k) * M = (c k : ℂ) • proj (u k) := by
    intro k hk
    simp only [M, Finset.mul_sum]
    rw [Finset.sum_eq_single k]
    · rw [Matrix.mul_smul, proj_mul_proj, hu k hk k hk]; simp [proj]
    · intro l hl hlk
      rw [Matrix.mul_smul, proj_mul_proj, hu k hk l hl]; simp [Ne.symm hlk]
    · intro h; exact absurd hk h
  have hPrestM : (1 - ∑ k ∈ s, proj (u k)) * M = 0 := by
    rw [sub_mul, one_mul, Finset.sum_mul]
    have hsum : ∑ k ∈ s, proj (u k) * M = M := Finset.sum_congr rfl fun k hk => hPkM k hk
    rw [hsum, sub_self]
  let U : Matrix ι ι ℂ := hMH.eigenvectorUnitary
  have hU_mul_star : U * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_mul_star_self hMH.eigenvectorUnitary
  have heig : ∀ j : ι,
      cfc f M *ᵥ (hMH.eigenvectorBasis j).ofLp = N *ᵥ (hMH.eigenvectorBasis j).ofLp := by
    intro j
    set v : ι → ℂ := (hMH.eigenvectorBasis j).ofLp
    set lam : ℝ := hMH.eigenvalues j
    have hv_eig : M *ᵥ v = (lam : ℂ) • v := by
      simpa [v, lam, Complex.real_smul] using hMH.mulVec_eigenvectorBasis j
    have hcfc_v : cfc f M *ᵥ v = (f lam : ℂ) • v := by
      rw [cfc_spectral_sum hMH f, Matrix.sum_mulVec, Finset.sum_eq_single j]
      · rw [Matrix.smul_mulVec, proj_mulVec, eigenvector_orthonormal hMH j j]; simp [v, lam]
      · intro l _ hlj
        rw [Matrix.smul_mulVec, proj_mulVec, eigenvector_orthonormal hMH l j]; simp [hlj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hcfc_v]
    have hfk : ∀ k ∈ s, (f lam : ℂ) • (proj (u k) *ᵥ v) = (f (c k) : ℂ) • (proj (u k) *ᵥ v) := by
      intro k hk
      by_cases hPv : proj (u k) *ᵥ v = 0
      · simp [hPv]
      · have hcl : (c k : ℂ) • (proj (u k) *ᵥ v) = (lam : ℂ) • (proj (u k) *ᵥ v) := by
          calc (c k : ℂ) • (proj (u k) *ᵥ v)
              = ((c k : ℂ) • proj (u k)) *ᵥ v := by rw [Matrix.smul_mulVec]
            _ = (proj (u k) * M) *ᵥ v := by rw [hPkM k hk]
            _ = proj (u k) *ᵥ (M *ᵥ v) := by rw [Matrix.mulVec_mulVec]
            _ = proj (u k) *ᵥ ((lam : ℂ) • v) := by rw [hv_eig]
            _ = (lam : ℂ) • (proj (u k) *ᵥ v) := by rw [Matrix.mulVec_smul]
        have hsub : ((c k : ℂ) - (lam : ℂ)) • (proj (u k) *ᵥ v) = 0 := by
          rw [sub_smul, hcl, sub_self]
        rcases smul_eq_zero.mp hsub with h | h
        · rw [Complex.ofReal_injective (sub_eq_zero.mp h)]
        · exact absurd h hPv
    have hfrest : (f lam : ℂ) • ((1 - ∑ k ∈ s, proj (u k)) *ᵥ v) = 0 := by
      by_cases hPv : (1 - ∑ k ∈ s, proj (u k)) *ᵥ v = 0
      · simp [hPv]
      · have h0 : (lam : ℂ) • ((1 - ∑ k ∈ s, proj (u k)) *ᵥ v) = 0 := by
          calc (lam : ℂ) • ((1 - ∑ k ∈ s, proj (u k)) *ᵥ v)
              = (1 - ∑ k ∈ s, proj (u k)) *ᵥ ((lam : ℂ) • v) := by rw [Matrix.mulVec_smul]
            _ = (1 - ∑ k ∈ s, proj (u k)) *ᵥ (M *ᵥ v) := by rw [hv_eig]
            _ = ((1 - ∑ k ∈ s, proj (u k)) * M) *ᵥ v := by rw [← Matrix.mulVec_mulVec]
            _ = 0 *ᵥ v := by rw [hPrestM]
            _ = 0 := Matrix.zero_mulVec v
        rcases smul_eq_zero.mp h0 with h | h
        · simp [Complex.ofReal_eq_zero.mp h, hf0]
        · exact absurd h hPv
    have hv_decomp : v = (∑ k ∈ s, proj (u k) *ᵥ v) + (1 - ∑ k ∈ s, proj (u k)) *ᵥ v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, add_sub_cancel]
    calc (f lam : ℂ) • v
        = (f lam : ℂ) • ((∑ k ∈ s, proj (u k) *ᵥ v) + (1 - ∑ k ∈ s, proj (u k)) *ᵥ v) := by
            rw [← hv_decomp]
      _ = (∑ k ∈ s, (f lam : ℂ) • (proj (u k) *ᵥ v)) +
            (f lam : ℂ) • ((1 - ∑ k ∈ s, proj (u k)) *ᵥ v) := by
            rw [smul_add, Finset.smul_sum]
      _ = (∑ k ∈ s, (f (c k) : ℂ) • (proj (u k) *ᵥ v)) + 0 := by
            rw [hfrest, Finset.sum_congr rfl hfk]
      _ = N *ᵥ v := by
            rw [add_zero, Matrix.sum_mulVec]
            refine Finset.sum_congr rfl fun k _ => by rw [Matrix.smul_mulVec]
  have hmul : cfc f M * U = N * U := by
    ext i j
    have hj := congr_fun (heig j) i
    simpa [U, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.IsHermitian.eigenvectorUnitary_apply] using hj
  calc cfc f M = cfc f M * (U * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ)) := by
        rw [hU_mul_star, Matrix.mul_one]
    _ = (cfc f M * U) * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ) := by rw [Matrix.mul_assoc]
    _ = (N * U) * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ) := by rw [hmul]
    _ = N * (U * (star hMH.eigenvectorUnitary : Matrix ι ι ℂ)) := by rw [Matrix.mul_assoc]
    _ = N := by rw [hU_mul_star, Matrix.mul_one]

private lemma entropy_of_orthonormal_expansion {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] (s : Finset κ) (c : κ → ℝ) (u : κ → ι → ℂ)
    (hu : ∀ k ∈ s, ∀ l ∈ s, star (u k) ⬝ᵥ u l = if k = l then 1 else 0) :
    entropy (∑ k ∈ s, (c k : ℂ) • proj (u k)) =
      (∑ k ∈ s, Real.negMulLog (c k)) / Real.log 2 := by
  unfold entropy
  rw [cfc_of_orthonormal_expansion s c u hu Real.negMulLog Real.negMulLog_zero]
  rw [Matrix.trace_sum]
  have htr : ∑ k ∈ s, ((Real.negMulLog (c k) : ℂ) • proj (u k)).trace =
      ((∑ k ∈ s, Real.negMulLog (c k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Matrix.trace_smul, trace_proj, hu k hk k hk]; simp
  rw [htr, Complex.ofReal_re]

private lemma isChannel_id {c : Type} [Fintype c] [DecidableEq c] : IsChannel (id : Op c c) :=
  ⟨1, fun _ => 1, fun X => by simp, by simp⟩

private lemma isChannel_comp {a b c : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    {F : Op b c} {G : Op a b} (hF : IsChannel F) (hG : IsChannel G) :
    IsChannel (F ∘ G) := by
  obtain ⟨k₁, A, hA_eq, hA_tp⟩ := hF
  obtain ⟨k₂, B, hB_eq, hB_tp⟩ := hG
  refine ⟨k₁ * k₂, fun idx => A (finProdFinEquiv.symm idx).1 * B (finProdFinEquiv.symm idx).2, ?_, ?_⟩
  · intro X
    simp only [Function.comp_apply, hA_eq, hB_eq]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Matrix.conjTranspose_mul]
    rw [Finset.sum_comm]
    calc ∑ j : Fin k₂, ∑ i : Fin k₁, (B j)ᴴ * (A i)ᴴ * (A i * B j)
        = ∑ j : Fin k₂, (B j)ᴴ * (∑ i : Fin k₁, (A i)ᴴ * A i) * B j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by simp [Matrix.mul_assoc]
      _ = 1 := by simp_rw [hA_tp, Matrix.mul_one]; exact hB_tp

private lemma isChannel_trace {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {F : Op a b} (hF : IsChannel F) (X : Matrix a a ℂ) :
    (F X).trace = X.trace := by
  obtain ⟨k, A, hA_eq, hA_tp⟩ := hF
  rw [hA_eq, Matrix.trace_sum]
  calc ∑ i : Fin k, (A i * X * (A i)ᴴ).trace
      = ∑ i : Fin k, ((A i)ᴴ * A i * X).trace :=
        Finset.sum_congr rfl fun i _ => by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ i : Fin k, (A i)ᴴ * A i) * X).trace := by rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = X.trace := by rw [hA_tp, Matrix.one_mul]

private lemma tensorPow_apply {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n : ℕ) (N : Op a b) (X : Matrix (Fin n → a) (Fin n → a) ℂ)
    (u v : Fin n → b) :
    tensorPow n N X u v =
      ∑ x : Fin n → a, ∑ y : Fin n → a,
        X x y * ∏ i : Fin n, N (Matrix.single (x i) (y i) 1) (u i) (v i) := by
  let M : (Fin n → a) → (Fin n → a) → Matrix (Fin n → b) (Fin n → b) ℂ :=
    fun x y u' v' => ∏ i : Fin n, N (Matrix.single (x i) (y i) 1) (u' i) (v' i)
  have h : tensorPow n N X = ∑ x : Fin n → a, ∑ y : Fin n → a, X x y • M x y := rfl
  rw [h, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]

private lemma isChannel_tensorPow {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (n : ℕ) {χ : Op a b} (hχ : IsChannel χ) :
    IsChannel (tensorPow n χ) := by
  obtain ⟨mχ, Kχ, hKχ_eq, hKχ_tp⟩ := hχ
  let eF := (Fintype.equivFin (Fin n → Fin mχ)).symm
  let A : (Fin n → Fin mχ) → Matrix (Fin n → b) (Fin n → a) ℂ :=
    fun f u v => ∏ t : Fin n, Kχ (f t) (u t) (v t)
  refine ⟨_, fun idx => A (eF idx), ?_, ?_⟩
  · intro X; dsimp only
    rw [Equiv.sum_comp eF (fun f => A f * X * (A f)ᴴ)]
    ext u v; rw [tensorPow_apply]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hKs : ∀ (x y : Fin n → a) (t : Fin n),
        χ (Matrix.single (x t) (y t) 1) (u t) (v t) =
        ∑ j : Fin mχ, Kχ j (u t) (x t) * star (Kχ j (v t) (y t)) := by
      intro x y t; rw [hKχ_eq]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (y t)]
      · rw [Finset.sum_eq_single (x t)]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc
        have h0 : ∑ r : a, Kχ j (u t) r * (if x t = r ∧ y t = c then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by simp [Ne.symm hc]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hKs]
    have hprod : ∀ x y : Fin n → a,
        ∏ t : Fin n, ∑ j : Fin mχ, Kχ j (u t) (x t) * star (Kχ j (v t) (y t)) =
        ∑ f : Fin n → Fin mχ, A f u x * star (A f v y) := by
      intro x y; rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun f _ => by simp only [A, Finset.prod_mul_distrib, star_prod]
    simp_rw [hprod, Finset.mul_sum]
    calc ∑ x, ∑ y, ∑ f, X x y * (A f u x * star (A f v y))
        = ∑ x, ∑ f, ∑ y, X x y * (A f u x * star (A f v y)) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ f, ∑ x, ∑ y, X x y * (A f u x * star (A f v y)) :=
          Finset.sum_comm
      _ = ∑ f, ∑ y, (∑ x, A f u x * X x y) * star (A f v y) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
  · dsimp only
    rw [Equiv.sum_comp eF (fun f => (A f)ᴴ * A f)]
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [A]
    have h1 : ∀ f : Fin n → Fin mχ, ∑ u : Fin n → b,
        star (∏ t, Kχ (f t) (u t) (x t)) * (∏ t, Kχ (f t) (u t) (y t)) =
        ∏ t, ∑ u_t : b, star (Kχ (f t) u_t (x t)) * Kχ (f t) u_t (y t) := by
      intro f; rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun u _ => by rw [star_prod, ← Finset.prod_mul_distrib]
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun t j => ∑ u_t : b, star (Kχ j u_t (x t)) * Kχ j u_t (y t))]
    have htp_e : ∀ t : Fin n, ∑ j : Fin mχ, ∑ u_t : b,
        star (Kχ j u_t (x t)) * Kχ j u_t (y t) = if x t = y t then 1 else 0 := by
      intro t
      have := congr_fun (congr_fun hKχ_tp (x t)) (y t)
      simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    simp_rw [htp_e, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [if_neg hxy]
      have hex : ∃ t : Fin n, x t ≠ y t := by by_contra h; push Not at h; exact hxy (funext h)
      obtain ⟨t, ht⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])


/-! ## Section 2: `QPSet` properties and `QP χ ≤ QE χ` via the 4-vector parallelogram identity -/

private lemma expect_channel_proj_kraus {c : Type} [Fintype c] [DecidableEq c]
    {Φ : Op c c} {m : ℕ} {K : Fin m → Matrix c c ℂ}
    (hK_eq : ∀ X, Φ X = ∑ k, K k * X * (K k)ᴴ) (ψ : c → ℂ) :
    expect ψ (Φ (proj ψ)) = ∑ k : Fin m, Complex.normSq (star ψ ⬝ᵥ (K k *ᵥ ψ)) := by
  unfold expect
  have hval : star ψ ⬝ᵥ (Φ (proj ψ) *ᵥ ψ) =
      ∑ k : Fin m, ((Complex.normSq (star ψ ⬝ᵥ (K k *ᵥ ψ)) : ℝ) : ℂ) := by
    rw [hK_eq, Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hterm : star ψ ⬝ᵥ ((K k * proj ψ * (K k)ᴴ) *ᵥ ψ) =
        (star ψ ⬝ᵥ (K k *ᵥ ψ)) * star (star ψ ⬝ᵥ (K k *ᵥ ψ)) := by
      simp only [dotProduct, mulVec, proj, vecMulVec_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, star_sum, star_mul', star_star, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul]
      calc ∑ x, ∑ y, ∑ i, ∑ j, star (ψ x) * (K k x j * (ψ j * star (ψ i)) * star (K k y i) * ψ y)
          = ∑ y, ∑ x, ∑ i, ∑ j, star (ψ x) * (K k x j * (ψ j * star (ψ i)) * star (K k y i) * ψ y) :=
            Finset.sum_comm
        _ = ∑ y, ∑ i, ∑ x, ∑ j, star (ψ x) * (K k x j * ψ j) * (ψ y * (star (K k y i) * star (ψ i))) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
              Finset.sum_congr rfl fun j _ => by ring
    rw [hterm, Complex.star_def, Complex.mul_conj]
  rw [hval, ← Complex.ofReal_sum, Complex.ofReal_re]

private lemma entFidelity_kraus {c : Type} [Fintype c] [DecidableEq c]
    {ρ : Matrix c c ℂ} (hρ : IsDensity ρ) {F : Op c c}
    {k : ℕ} {K : Fin k → Matrix c c ℂ} (hK_eq : ∀ X, F X = ∑ i, K i * X * (K i)ᴴ)
    (hK_tp : ∑ i, (K i)ᴴ * K i = 1) :
    entFidelity ρ F = ∑ i : Fin k, Complex.normSq (K i * ρ).trace := by
  have htr : (F ρ).trace = 1 := by rw [isChannel_trace ⟨k, K, hK_eq, hK_tp⟩, hρ.2]
  have hF_single : ∀ j j' l l' : c,
      F (Matrix.single j j' 1) l l' = ∑ i : Fin k, K i l j * star (K i l' j') := by
    intro j j' l l'; rw [hK_eq]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single j']
    · rw [Finset.sum_eq_single j]
      · simp
      · intro u _ hu; simp [Ne.symm hu]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro v _ hv
      have h0 : ∑ u : c, K i l u * (if j = u ∧ j' = v then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun u _ => by simp [Ne.symm hv]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j') h
  unfold entFidelity
  rw [htr, Complex.one_re, div_one]
  have hnum : (∑ j : c, ∑ l : c, ∑ j' : c, ∑ l' : c,
      ρ j l * star (ρ j' l') * F (Matrix.single j j' 1) l l') =
      ∑ i : Fin k, ((Complex.normSq (K i * ρ).trace : ℝ) : ℂ) := by
    simp_rw [hF_single, Finset.mul_sum]
    calc ∑ j : c, ∑ l : c, ∑ j' : c, ∑ l' : c, ∑ i : Fin k,
          ρ j l * star (ρ j' l') * (K i l j * star (K i l' j'))
        = ∑ i : Fin k, ∑ l : c, ∑ j : c, ∑ l' : c, ∑ j' : c,
          (K i l j * ρ j l) * (star (K i l' j') * star (ρ j' l')) := by
            trans ∑ j, ∑ l, ∑ j', ∑ i, ∑ l', ρ j l * star (ρ j' l') * (K i l j * star (K i l' j'))
            · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
                Finset.sum_congr rfl fun j' _ => Finset.sum_comm
            trans ∑ j, ∑ l, ∑ i, ∑ j', ∑ l', ρ j l * star (ρ j' l') * (K i l j * star (K i l' j'))
            · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_comm
            trans ∑ j, ∑ i, ∑ l, ∑ j', ∑ l', ρ j l * star (ρ j' l') * (K i l j * star (K i l' j'))
            · exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun j' _ => by ring
      _ = ∑ i : Fin k, ((K i * ρ).trace * star ((K i * ρ).trace)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, star_sum, star_mul']
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l' _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ i : Fin k, ((Complex.normSq (K i * ρ).trace : ℝ) : ℂ) :=
            Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.mul_conj]
  rw [hnum, ← Complex.ofReal_sum, Complex.ofReal_re]

private lemma bessel_orthonormal {c : Type} [Fintype c] [DecidableEq c] {d : ℕ}
    (e : Fin d → c → ℂ) (he : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0)
    (v : c → ℂ) :
    ∑ i : Fin d, Complex.normSq (star (e i) ⬝ᵥ v) ≤ (star v ⬝ᵥ v).re := by
  let w : c → ℂ := v - ∑ i : Fin d, (star (e i) ⬝ᵥ v) • e i
  have hw_nn : 0 ≤ (star w ⬝ᵥ w).re := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun x _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have hw_exp : star w ⬝ᵥ w = star v ⬝ᵥ v - ∑ i : Fin d, (Complex.normSq (star (e i) ⬝ᵥ v) : ℂ) := by
    simp only [w, star_sub, sub_dotProduct, dotProduct_sub, star_sum, star_smul,
      sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have h1 : ∑ i : Fin d, star (star (e i) ⬝ᵥ v) * (star (e i) ⬝ᵥ v) =
        ∑ i : Fin d, (Complex.normSq (star (e i) ⬝ᵥ v) : ℂ) :=
      Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have h2 : ∑ i : Fin d, (star (e i) ⬝ᵥ v) * (star v ⬝ᵥ e i) =
        ∑ i : Fin d, (Complex.normSq (star (e i) ⬝ᵥ v) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hconj : star v ⬝ᵥ e i = star (star (e i) ⬝ᵥ v) := by
        simp [dotProduct, star_sum, star_mul', mul_comm]
      rw [hconj, Complex.star_def, Complex.mul_conj]
    have h3 : ∑ i : Fin d, ∑ j : Fin d,
        (star (e i) ⬝ᵥ v) * (star (star (e j) ⬝ᵥ v) * (star (e j) ⬝ᵥ e i)) =
        ∑ i : Fin d, (Complex.normSq (star (e i) ⬝ᵥ v) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [he i i]; simp [Complex.star_def, Complex.mul_conj]
      · intro j _ hji; rw [he j i, if_neg hji]; simp
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [h1, h2, h3]; ring
  have hre := congr_arg Complex.re hw_exp
  simp only [Complex.sub_re, Complex.re_sum, Complex.ofReal_re] at hre
  linarith

private lemma subspace_entFidelity_ge {c : Type} [Fintype c] [DecidableEq c]
    {V : Submodule ℂ (c → ℂ)} {d : ℕ} (hd : 0 < d)
    (e : Fin d → c → ℂ) (he_mem : ∀ i, e i ∈ V)
    (he_ortho : ∀ i j, star (e i) ⬝ᵥ e j = if i = j then 1 else 0)
    {Φ : Op c c} (hΦ : IsChannel Φ) {η : ℝ}
    (hfid : ∀ ψ ∈ V, IsUnitVec ψ → 1 - η < expect ψ (Φ (proj ψ))) :
    let ρV : Matrix c c ℂ := (((d : ℝ)⁻¹ : ℝ) : ℂ) • ∑ i : Fin d, proj (e i)
    1 - 2 * η < entFidelity ρV Φ := by
  intro ρV
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hρV_dens : IsDensity ρV := by
    refine ⟨real_smul_posSemidef (posSemidef_sum Finset.univ _ fun i _ => proj_posSemidef _)
      (inv_nonneg.mpr (le_of_lt hd_pos)), ?_⟩
    simp only [ρV, Matrix.trace_smul, Matrix.trace_sum, trace_proj, smul_eq_mul]
    have htr : ∑ i : Fin d, star (e i) ⬝ᵥ e i = (d : ℂ) := by
      simp [he_ortho]
    rw [htr]; push_cast; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt hd))
  obtain ⟨m, K, hK_eq, hK_tp⟩ := hΦ
  rw [entFidelity_kraus hρV_dens hK_eq hK_tp]
  let B : Fin m → Fin d → Fin d → ℂ := fun k i j => star (e i) ⬝ᵥ (K k *ᵥ e j)
  have htr_Kρ : ∀ k : Fin m, (K k * ρV).trace = (((d : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin d, B k i i := by
    intro k
    simp only [ρV, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum,
      smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [B, Matrix.trace, Matrix.diag, Matrix.mul_apply, proj, vecMulVec_apply,
      dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hFe_eq : ∑ k : Fin m, Complex.normSq (K k * ρV).trace =
      ((d : ℝ) ^ 2)⁻¹ * ∑ k : Fin m, Complex.normSq (∑ i : Fin d, B k i i) := by
    simp_rw [htr_Kρ, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
    congr 1; field_simp [ne_of_gt hd_pos]
  rw [hFe_eq]
  have hB_diag : ∀ i : Fin d, 1 - η < ∑ k : Fin m, Complex.normSq (B k i i) := by
    intro i
    have hunit : IsUnitVec (e i) := by unfold IsUnitVec; simpa using he_ortho i i
    have := hfid (e i) (he_mem i) hunit
    rwa [expect_channel_proj_kraus hK_eq] at this
  have hB_diag_le1 : ∀ i : Fin d, ∑ k : Fin m, Complex.normSq (B k i i) ≤ 1 := by
    intro i
    have hle : ∑ k : Fin m, Complex.normSq (B k i i) ≤
        ∑ k : Fin m, (star (K k *ᵥ e i) ⬝ᵥ (K k *ᵥ e i)).re := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hb := bessel_orthonormal e he_ortho (K k *ᵥ e i)
      exact le_trans (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (B k j i)) (Finset.mem_univ i)) hb
    have hsum_K : ∑ k : Fin m, (star (K k *ᵥ e i) ⬝ᵥ (K k *ᵥ e i)).re = 1 := by
      have h1 : ∑ k : Fin m, star (K k *ᵥ e i) ⬝ᵥ (K k *ᵥ e i) =
          star (e i) ⬝ᵥ ((∑ k : Fin m, (K k)ᴴ * K k) *ᵥ e i) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          star_sum, star_mul', Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        trans ∑ x, ∑ a, ∑ b, star (e i a) * (star (K k x a) * K k x b * e i b)
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [hK_tp, Matrix.one_mulVec, he_ortho i i, if_pos rfl] at h1
      have hre := congr_arg Complex.re h1
      simpa using hre
    linarith
  have hB_frob : ∑ k : Fin m, ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (B k i j) ≤ (d : ℝ) := by
    calc ∑ k : Fin m, ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (B k i j)
        = ∑ j : Fin d, ∑ k : Fin m, ∑ i : Fin d, Complex.normSq (B k i j) := by
          trans ∑ k, ∑ j, ∑ i, Complex.normSq (B k i j)
          · exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
          · exact Finset.sum_comm
      _ ≤ ∑ j : Fin d, ∑ k : Fin m, (star (K k *ᵥ e j) ⬝ᵥ (K k *ᵥ e j)).re :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
            bessel_orthonormal e he_ortho (K k *ᵥ e j)
      _ = ∑ j : Fin d, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : ∑ k : Fin m, star (K k *ᵥ e j) ⬝ᵥ (K k *ᵥ e j) =
              star (e j) ⬝ᵥ ((∑ k : Fin m, (K k)ᴴ * K k) *ᵥ e j) := by
            rw [Matrix.sum_mulVec, dotProduct_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
              star_sum, star_mul', Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
            trans ∑ x, ∑ a, ∑ b, star (e j a) * (star (K k x a) * K k x b * e j b)
            · refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
          rw [hK_tp, Matrix.one_mulVec, he_ortho j j, if_pos rfl] at h1
          simpa using congr_arg Complex.re h1
      _ = (d : ℝ) := by simp
  by_cases hd1 : d = 1
  · subst hd1
    have h0 := hB_diag (0 : Fin 1)
    have hη_pos : 0 < η := by linarith [hB_diag_le1 (0 : Fin 1)]
    simp only [Nat.cast_one, one_pow, inv_one, one_mul, Fin.sum_univ_one]
    linarith
  have hd2 : 2 ≤ d := by omega
  -- 4-vector parallelogram bound for every pair i ≠ j
  have hpair_bound : ∀ i j : Fin d, i ≠ j →
      4 * (1 - η) < ∑ k : Fin m,
        (Complex.normSq (B k i i + B k j j) + Complex.normSq (B k i j) + Complex.normSq (B k j i)) := by
    intro i j hij
    let s2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    have hs2_sq : s2 * s2 = (1 / 2 : ℂ) := by
      simp only [s2]; norm_cast
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hs2_star : star s2 = s2 := by simp [s2]
    let vec : ℂ → c → ℂ := fun ω => s2 • (e i + ω • e j)
    have hvec_mem : ∀ ω : ℂ, vec ω ∈ V := fun ω =>
      V.smul_mem s2 (V.add_mem (he_mem i) (V.smul_mem ω (he_mem j)))
    have hvec_unit : ∀ ω : ℂ, star ω * ω = 1 → IsUnitVec (vec ω) := by
      intro ω hω
      unfold IsUnitVec
      simp only [vec, star_smul, star_add, star_mul', hs2_star, smul_dotProduct, dotProduct_smul,
        add_dotProduct, dotProduct_add, he_ortho i i, he_ortho i j, he_ortho j i, he_ortho j j,
        ↓reduceIte, if_neg hij, if_neg (Ne.symm hij), smul_eq_mul, mul_zero, zero_mul, add_zero,
        zero_add, mul_one]
      calc _ = (s2 * s2) * (1 + star ω * ω) := by ring
        _ = 1 := by rw [hs2_sq, hω]; norm_num
    have hvec_val : ∀ (k : Fin m) (ω : ℂ),
        star (vec ω) ⬝ᵥ (K k *ᵥ vec ω) =
          (1 / 2 : ℂ) * (B k i i + star ω * ω * B k j j + ω * B k i j + star ω * B k j i) := by
      intro k ω
      simp only [vec, star_smul, star_add, hs2_star, Matrix.mulVec_smul, Matrix.mulVec_add,
        smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, smul_eq_mul, B]
      calc _ = (s2 * s2) * (star (e i) ⬝ᵥ K k *ᵥ e i + star ω * ω * (star (e j) ⬝ᵥ K k *ᵥ e j) +
            ω * (star (e i) ⬝ᵥ K k *ᵥ e j) + star ω * (star (e j) ⬝ᵥ K k *ᵥ e i)) := by ring
        _ = _ := by rw [hs2_sq]
    have h4 : ∀ k : Fin m,
        Complex.normSq (star (vec 1) ⬝ᵥ (K k *ᵥ vec 1)) +
        Complex.normSq (star (vec (-1)) ⬝ᵥ (K k *ᵥ vec (-1))) +
        Complex.normSq (star (vec Complex.I) ⬝ᵥ (K k *ᵥ vec Complex.I)) +
        Complex.normSq (star (vec (-Complex.I)) ⬝ᵥ (K k *ᵥ vec (-Complex.I))) =
        Complex.normSq (B k i i + B k j j) + Complex.normSq (B k i j) + Complex.normSq (B k j i) := by
      intro k
      rw [hvec_val k 1, hvec_val k (-1), hvec_val k Complex.I, hvec_val k (-Complex.I)]
      have hsI : star Complex.I = -Complex.I := by simp [Complex.star_def]
      have hsnegI : star (-Complex.I) = Complex.I := by simp [Complex.star_def]
      simp only [star_one, one_mul, star_neg, neg_mul, mul_neg, neg_neg, hsI, hsnegI,
        Complex.I_mul_I]
      have hpar : ∀ x y : ℂ, Complex.normSq ((1 / 2 : ℂ) * (x + y)) +
          Complex.normSq ((1 / 2 : ℂ) * (x - y)) =
          (1 / 2 : ℝ) * (Complex.normSq x + Complex.normSq y) := by
        intro x y
        have h1 : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by
          rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.normSq_ofReal]; norm_num
        rw [map_mul, map_mul, h1, ← mul_add, Complex.normSq_add, Complex.normSq_sub]
        ring
      set a := B k i i + B k j j
      set c := B k i j
      set f := B k j i
      have e1 : a + c + f = a + (c + f) := by ring
      have e2 : a + -c + -f = a - (c + f) := by ring
      have e3 : a + Complex.I * c + -(Complex.I * f) = a + Complex.I * (c - f) := by ring
      have e4 : a + -(Complex.I * c) + Complex.I * f = a - Complex.I * (c - f) := by ring
      rw [e1, e2, e3, e4, add_assoc (Complex.normSq _ + Complex.normSq _), hpar a (c + f),
        hpar a (Complex.I * (c - f)), map_mul, Complex.normSq_I, one_mul]
      have hcf : Complex.normSq (c + f) + Complex.normSq (c - f) =
          2 * (Complex.normSq c + Complex.normSq f) := by
        rw [Complex.normSq_add, Complex.normSq_sub]; ring
      linarith
    have h1 := hfid (vec 1) (hvec_mem 1) (hvec_unit 1 (by simp))
    have h2 := hfid (vec (-1)) (hvec_mem (-1)) (hvec_unit (-1) (by simp))
    have h3 := hfid (vec Complex.I) (hvec_mem Complex.I) (hvec_unit Complex.I (by simp [Complex.star_def]))
    have h5 := hfid (vec (-Complex.I)) (hvec_mem (-Complex.I))
      (hvec_unit (-Complex.I) (by simp [Complex.star_def]))
    rw [expect_channel_proj_kraus hK_eq] at h1 h2 h3 h5
    have hsum4 : ∑ k : Fin m, (Complex.normSq (star (vec 1) ⬝ᵥ (K k *ᵥ vec 1)) +
        Complex.normSq (star (vec (-1)) ⬝ᵥ (K k *ᵥ vec (-1))) +
        Complex.normSq (star (vec Complex.I) ⬝ᵥ (K k *ᵥ vec Complex.I)) +
        Complex.normSq (star (vec (-Complex.I)) ⬝ᵥ (K k *ᵥ vec (-Complex.I)))) =
        ∑ k : Fin m, (Complex.normSq (B k i i + B k j j) + Complex.normSq (B k i j) +
          Complex.normSq (B k j i)) := Finset.sum_congr rfl fun k _ => h4 k
    simp only [Finset.sum_add_distrib] at hsum4 ⊢
    linarith
  -- Sum hpair_bound over all (i, j) with i ≠ j
  let offDiag : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hoff_card : offDiag.card = d * (d - 1) := by
    have hcomp : offDiag.card + (Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2)).card =
        d * d := by
      have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d × Fin d))
        (fun p : Fin d × Fin d => p.1 ≠ p.2) (fun _ => (1 : ℕ))
      simp only [ne_eq, not_not, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin] at this
      exact this
    have hdiag : (Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2)).card = d := by
      conv_rhs => rw [show d = (Finset.univ : Finset (Fin d)).card by simp]
      refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        have hb₁ := (Finset.mem_filter.mp h₁).2
        have hb₂ := (Finset.mem_filter.mp h₂).2
        ext <;> simp_all
      · intro a _; exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [hdiag] at hcomp
    have : d * (d - 1) + d = d * d := by
      cases d with | zero => omega | succ n => simp [Nat.mul_succ]
    omega
  have hoff_ne : offDiag.Nonempty := by
    rw [← Finset.card_pos, hoff_card]; exact Nat.mul_pos (by omega) (by omega)
  have hsum_off : (d : ℝ) * ((d : ℝ) - 1) * (4 * (1 - η)) <
      ∑ k : Fin m, ∑ p ∈ offDiag,
        (Complex.normSq (B k p.1 p.1 + B k p.2 p.2) + Complex.normSq (B k p.1 p.2) +
          Complex.normSq (B k p.2 p.1)) := by
    rw [Finset.sum_comm]
    have hlt := Finset.sum_lt_sum_of_nonempty hoff_ne
      (fun p hp => hpair_bound p.1 p.2 (Finset.mem_filter.mp hp).2)
    simp only [Finset.sum_const, nsmul_eq_mul, hoff_card, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hlt
    exact hlt
  -- Exact algebraic identity for each k
  have halg : ∀ k : Fin m,
      ∑ p ∈ offDiag,
        (Complex.normSq (B k p.1 p.1 + B k p.2 p.2) + Complex.normSq (B k p.1 p.2) +
          Complex.normSq (B k p.2 p.1)) =
      2 * Complex.normSq (∑ i : Fin d, B k i i) +
      2 * (∑ i : Fin d, ∑ j : Fin d, Complex.normSq (B k i j)) +
      (2 * (d : ℝ) - 6) * (∑ i : Fin d, Complex.normSq (B k i i)) := by
    intro k
    have hsplit : ∀ f : Fin d × Fin d → ℝ,
        ∑ p ∈ offDiag, f p = (∑ i : Fin d, ∑ j : Fin d, f (i, j)) - ∑ i : Fin d, f (i, i) := by
      intro f
      have h1 : (∑ p : Fin d × Fin d, f p) =
          (∑ p ∈ offDiag, f p) + (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2), f p) := by
        have := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun p : Fin d × Fin d => p.1 ≠ p.2) f
        simp only [ne_eq, not_not] at this
        exact this.symm
      have h2 : ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2), f p =
          ∑ i : Fin d, f (i, i) := by
        refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
          have hb₁ := (Finset.mem_filter.mp h₁).2; have hb₂ := (Finset.mem_filter.mp h₂).2
          ext <;> simp_all
        · intro a _; exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro ⟨a, b⟩ h; have hb : a = b := (Finset.mem_filter.mp h).2; subst hb; rfl
      rw [Fintype.sum_prod_type] at h1
      linarith
    rw [hsplit]
    have hpart1 : ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (B k i i + B k j j) =
        2 * (d : ℝ) * (∑ i : Fin d, Complex.normSq (B k i i)) +
        2 * Complex.normSq (∑ i : Fin d, B k i i) := by
      have hexp : ∀ z w : ℂ, (Complex.normSq (z + w) : ℂ) =
          (Complex.normSq z : ℂ) + (Complex.normSq w : ℂ) + z * star w + star z * w := by
        intro z w
        rw [← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj, Complex.star_def]
        simp only [map_add]; ring
      have hc : ∑ i : Fin d, ∑ j : Fin d, (Complex.normSq (B k i i + B k j j) : ℂ) =
          ((2 * (d : ℝ) * (∑ i : Fin d, Complex.normSq (B k i i)) +
            2 * Complex.normSq (∑ i : Fin d, B k i i) : ℝ) : ℂ) := by
        simp_rw [hexp, Finset.sum_add_distrib]
        have s1 : ∑ i : Fin d, ∑ _j : Fin d, (Complex.normSq (B k i i) : ℂ) =
            (d : ℂ) * ∑ i : Fin d, (Complex.normSq (B k i i) : ℂ) := by
          simp [Finset.mul_sum, mul_comm]
        have s2 : ∑ _i : Fin d, ∑ j : Fin d, (Complex.normSq (B k j j) : ℂ) =
            (d : ℂ) * ∑ j : Fin d, (Complex.normSq (B k j j) : ℂ) := by
          simp
        have s3 : ∑ i : Fin d, ∑ j : Fin d, B k i i * star (B k j j) =
            (Complex.normSq (∑ i : Fin d, B k i i) : ℂ) := by
          rw [← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        have s4 : ∑ i : Fin d, ∑ j : Fin d, star (B k i i) * B k j j =
            (Complex.normSq (∑ i : Fin d, B k i i) : ℂ) := by
          rw [← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul, Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [s1, s2, s3, s4]; push_cast; ring
      have hre := congr_arg Complex.re hc
      simpa [Complex.re_sum] using hre
    have hpart2 : ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (B k j i) =
        ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (B k i j) := Finset.sum_comm
    have hdiag_term : ∀ i : Fin d,
        Complex.normSq (B k i i + B k i i) + Complex.normSq (B k i i) + Complex.normSq (B k i i) =
        6 * Complex.normSq (B k i i) := by
      intro i
      rw [show B k i i + B k i i = (2 : ℂ) * B k i i by ring, map_mul,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.normSq_ofReal]
      ring
    have hd_sum : ∑ i : Fin d,
        (Complex.normSq (B k i i + B k i i) + Complex.normSq (B k i i) + Complex.normSq (B k i i)) =
        6 * ∑ i : Fin d, Complex.normSq (B k i i) := by
      rw [Finset.sum_congr rfl fun i _ => hdiag_term i, ← Finset.mul_sum]
    simp only [Finset.sum_add_distrib]
    rw [hpart1, hpart2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, hd_sum]
    ring
  simp_rw [halg, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_off
  have hdiag_sum_comm : ∑ k : Fin m, ∑ i : Fin d, Complex.normSq (B k i i) =
      ∑ i : Fin d, ∑ k : Fin m, Complex.normSq (B k i i) := Finset.sum_comm
  rw [hdiag_sum_comm] at hsum_off
  have hFe_final : 1 - 2 * η < ((d : ℝ) ^ 2)⁻¹ * ∑ k : Fin m, Complex.normSq (∑ i : Fin d, B k i i) := by
    have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := sq_pos_of_pos hd_pos
    rw [lt_inv_mul_iff₀ hd2_pos]
    by_cases hd_eq2 : d = 2
    · subst hd_eq2
      have hlb : (2 : ℝ) * (1 - η) < ∑ i : Fin 2, ∑ k : Fin m, Complex.normSq (B k i i) := by
        have h := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 2)))
          Finset.univ_nonempty (fun i _ => hB_diag i)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat] at h
        exact h
      norm_num at hsum_off hB_frob hlb ⊢
      have hη_pos : 0 < η := by linarith [hB_diag ⟨0, by omega⟩, hB_diag_le1 ⟨0, by omega⟩]
      linarith
    · have hd3 : 3 ≤ d := by omega
      have h2d6 : 0 ≤ 2 * (d : ℝ) - 6 := by
        have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
        linarith
      have hub : ∑ i : Fin d, ∑ k : Fin m, Complex.normSq (B k i i) ≤ (d : ℝ) := by
        calc ∑ i : Fin d, ∑ k : Fin m, Complex.normSq (B k i i)
            ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => hB_diag_le1 i
          _ = (d : ℝ) := by simp
      have hterm3 : (2 * (d : ℝ) - 6) * ∑ i : Fin d, ∑ k : Fin m, Complex.normSq (B k i i) ≤
          (2 * (d : ℝ) - 6) * (d : ℝ) := mul_le_mul_of_nonneg_left hub h2d6
      have hη_pos : 0 < η := by linarith [hB_diag ⟨0, hd⟩, hB_diag_le1 ⟨0, hd⟩]
      nlinarith
  exact hFe_final

private lemma QPSet_subset_QESet {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {χ : Op a b} (hχ : IsChannel χ) :
    QPSet χ ⊆ QESet χ := by
  intro q hq ε hε
  obtain ⟨N, hN, V, D, hV_pos, hD, hq_eq, hfid⟩ := hq (ε / 2) (by linarith)
  let d := Module.finrank ℂ V
  let eEuc : ((Fin N → a) → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin N → a) :=
    (EuclideanSpace.equiv (Fin N → a) ℂ).symm.toLinearEquiv
  let V' : Submodule ℂ (EuclideanSpace ℂ (Fin N → a)) := V.map eEuc.toLinearMap
  have hdim : Module.finrank ℂ V' = d := LinearEquiv.finrank_map_eq eEuc V
  let ob := stdOrthonormalBasis ℂ V'
  let e : Fin d → (Fin N → a) → ℂ := fun i => (ob (finCongr hdim.symm i)).val.ofLp
  have he_mem : ∀ i : Fin d, e i ∈ V := by
    intro i
    have hm : (ob (finCongr hdim.symm i)).val ∈ V' := (ob (finCongr hdim.symm i)).property
    rcases Submodule.mem_map.mp hm with ⟨x, hx, hxe⟩
    have : e i = x := by
      have := congr_arg WithLp.ofLp hxe
      simpa [e, eEuc] using this.symm
    rwa [this]
  have he_ortho : ∀ i j : Fin d, star (e i) ⬝ᵥ e j = if i = j then 1 else 0 := by
    intro i j
    have h := orthonormal_iff_ite.mp ob.orthonormal (finCongr hdim.symm i) (finCongr hdim.symm j)
    have hinner : @inner ℂ _ _ (ob (finCongr hdim.symm i)) (ob (finCongr hdim.symm j)) =
        star (e i) ⬝ᵥ e j := by
      change @inner ℂ (EuclideanSpace ℂ (Fin N → a)) _
        (ob (finCongr hdim.symm i)).val (ob (finCongr hdim.symm j)).val = _
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [← hinner, h]
    by_cases hij : i = j <;> simp [hij]
  let ρV : Matrix (Fin N → a) (Fin N → a) ℂ := (((d : ℝ)⁻¹ : ℝ) : ℂ) • ∑ i : Fin d, proj (e i)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hV_pos
  have hρV_dens : IsDensity ρV := by
    refine ⟨real_smul_posSemidef (posSemidef_sum Finset.univ _ fun i _ => proj_posSemidef _)
      (inv_nonneg.mpr (le_of_lt hd_pos)), ?_⟩
    simp only [ρV, Matrix.trace_smul, Matrix.trace_sum, trace_proj, smul_eq_mul]
    have htr : ∑ i : Fin d, star (e i) ⬝ᵥ e i = (d : ℂ) := by simp [he_ortho]
    rw [htr]; push_cast; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt hV_pos))
  have hρV_ent : entropy ρV = Real.logb 2 d := by
    have hsum : ρV = ∑ i : Fin d, (((d : ℝ)⁻¹ : ℝ) : ℂ) • proj (e i) := by
      simp [ρV, Finset.smul_sum]
    rw [hsum, entropy_of_orthonormal_expansion Finset.univ _ e (fun i _ j _ => he_ortho i j)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.negMulLog, Real.log_inv, Real.logb]
    field_simp [ne_of_gt hd_pos, ne_of_gt (Real.log_pos one_lt_two)]
  have hfid_V := subspace_entFidelity_ge hV_pos e he_mem he_ortho
    (isChannel_comp hD (isChannel_tensorPow N hχ)) hfid
  refine ⟨N, hN, ρV, id, D, hρV_dens, isChannel_id, hD, by rw [hρV_ent, hq_eq], ?_⟩
  have hcomp_id : D ∘ tensorPow N χ ∘ id = D ∘ tensorPow N χ := rfl
  rw [hcomp_id]
  linarith


end QPSetSubsetQESetProof

/-- Subspace-to-entanglement capacity inclusion (Barnum--Smolin--Terhal, Sec. I/III, pp. 4--5;
Barnum--Knill--Nielsen 2000): every rate achievable with protected subspaces (`QPSet χ`) is
also achievable with entanglement fidelity (`QESet χ`) for any trace-preserving completely
positive quantum channel `χ`. -/
theorem solution {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (χ : Op a b) (hχ : IsChannel χ) :
    QPSet χ ⊆ QESet χ :=
  QPSetSubsetQESetProof.QPSet_subset_QESet hχ
