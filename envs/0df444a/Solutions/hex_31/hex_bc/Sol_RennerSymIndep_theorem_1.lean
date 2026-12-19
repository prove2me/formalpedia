-- Prove2me | solution 1 for RennerSymIndep.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-18T16:29:38.406654+00:00
-- url     : https://prove2.me/submissions/d551554c-9874-4a48-a0ec-c635c2f87143

import Mathlib
import Definitions.hex_13.hex_7a.Def_RennerSymIndep_Operators
import Definitions.hex_6d.hex_ee.Def_RennerSymIndep_SymSubspace
import Definitions.hex_3a.hex_63.Def_RennerSymIndep_IIDVectors
import Definitions.hex_d2.hex_8c.Def_RennerSymIndep_TypeClasses
import Definitions.hex_2d.hex_5e.Def_RennerSymIndep_Twirl
import Theorems.hex_4d.hex_f8.Thm_RennerSymIndep_lemma_3
import Theorems.hex_bd.hex_02.Thm_RennerSymIndep_lemma_4
import Theorems.hex_e2.hex_65.Thm_RennerSymIndep_lemma_5
import Theorems.hex_dd.hex_8a.Thm_RennerSymIndep_sym_iid_tail_trace_bound

set_option autoImplicit false

open scoped Matrix ComplexOrder
open MeasureTheory
open RennerSymIndep

/-! ## Section 1: Euclidean / Matrix / Rank / Trace-Norm Helpers -/

private lemma inner_toEuclideanLin_conjTranspose {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℂ) (u v : EuclideanSpace ℂ J) :
    @inner ℂ _ _ (Matrix.toEuclideanLin A u) v =
      @inner ℂ _ _ u (Matrix.toEuclideanLin Aᴴ v) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Matrix.conjTranspose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma toEuclideanLin_mul_apply {J : Type*} [Fintype J] [DecidableEq J]
    (A B : Matrix J J ℂ) (u : EuclideanSpace ℂ J) :
    Matrix.toEuclideanLin (A * B) u = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B u) := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma posSemidef_eq_of_sq_eq {J : Type*} [Fintype J] [DecidableEq J]
    {A B : Matrix J J ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) (hsq : A * A = B * B) :
    A = B := by
  let eA := hA.isHermitian.eigenvectorBasis
  let eB := hB.isHermitian.eigenvectorBasis
  let a := hA.isHermitian.eigenvalues
  let b := hB.isHermitian.eigenvalues
  have hAe : ∀ i, Matrix.toEuclideanLin A (eA i) = (a i : ℂ) • eA i := by
    intro i
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toLpLin_apply] using hA.isHermitian.mulVec_eigenvectorBasis i
  have hBe : ∀ j, Matrix.toEuclideanLin B (eB j) = (b j : ℂ) • eB j := by
    intro j
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toLpLin_apply] using hB.isHermitian.mulVec_eigenvectorBasis j
  have hA_sym : ∀ u v : EuclideanSpace ℂ J,
      @inner ℂ _ _ (Matrix.toEuclideanLin A u) v = @inner ℂ _ _ u (Matrix.toEuclideanLin A v) :=
    fun u v => by rw [inner_toEuclideanLin_conjTranspose, hA.isHermitian.eq]
  have hB_sym : ∀ u v : EuclideanSpace ℂ J,
      @inner ℂ _ _ (Matrix.toEuclideanLin B u) v = @inner ℂ _ _ u (Matrix.toEuclideanLin B v) :=
    fun u v => by rw [inner_toEuclideanLin_conjTranspose, hB.isHermitian.eq]
  have hinner_eq : ∀ i j,
      @inner ℂ _ _ (eA i) (Matrix.toEuclideanLin A (eB j)) =
      @inner ℂ _ _ (eA i) (Matrix.toEuclideanLin B (eB j)) := by
    intro i j
    have hsq_inner :
        ((a i : ℂ) ^ 2) * @inner ℂ _ _ (eA i) (eB j) =
        ((b j : ℂ) ^ 2) * @inner ℂ _ _ (eA i) (eB j) := by
      have h1 : @inner ℂ _ _ (Matrix.toEuclideanLin (A * A) (eA i)) (eB j) =
          ((a i : ℂ) ^ 2) * @inner ℂ _ _ (eA i) (eB j) := by
        rw [toEuclideanLin_mul_apply, hAe i, map_smul, hAe i, smul_smul, inner_smul_left]
        simp [sq]
      have h2 : @inner ℂ _ _ (Matrix.toEuclideanLin (B * B) (eA i)) (eB j) =
          ((b j : ℂ) ^ 2) * @inner ℂ _ _ (eA i) (eB j) := by
        rw [toEuclideanLin_mul_apply, hB_sym, hB_sym, hBe j, map_smul, hBe j, smul_smul,
          inner_smul_right]
        simp [sq]
      rw [← h1, hsq, h2]
    have hdiff : ((a i : ℂ) ^ 2 - (b j : ℂ) ^ 2) * @inner ℂ _ _ (eA i) (eB j) = 0 := by
      linear_combination hsq_inner
    have hlin : ((a i : ℂ) - (b j : ℂ)) * @inner ℂ _ _ (eA i) (eB j) = 0 := by
      rcases mul_eq_zero.mp hdiff with h0 | h0
      · have hsq_r : (a i) ^ 2 = (b j) ^ 2 := by
          have h1 : ((a i ^ 2 - b j ^ 2 : ℝ) : ℂ) = 0 := by push_cast; exact h0
          have h2 : a i ^ 2 - b j ^ 2 = 0 := Complex.ofReal_eq_zero.mp h1
          linarith
        have hab : a i = b j := by nlinarith [hA.eigenvalues_nonneg i, hB.eigenvalues_nonneg j]
        simp [hab]
      · simp [h0]
    have hL : @inner ℂ _ _ (eA i) (Matrix.toEuclideanLin A (eB j)) =
        (a i : ℂ) * @inner ℂ _ _ (eA i) (eB j) := by
      rw [← hA_sym, hAe i, inner_smul_left]; simp
    have hR : @inner ℂ _ _ (eA i) (Matrix.toEuclideanLin B (eB j)) =
        (b j : ℂ) * @inner ℂ _ _ (eA i) (eB j) := by
      rw [hBe j, inner_smul_right]
    rw [hL, hR]
    linear_combination hlin
  apply Matrix.toEuclideanLin.injective
  apply eB.toBasis.ext
  intro j
  apply ext_inner_left ℂ
  intro u
  rw [← eA.sum_repr' u]
  simp only [sum_inner, inner_smul_left, OrthonormalBasis.coe_toBasis]
  exact Finset.sum_congr rfl fun i _ => by rw [hinner_eq i j]

private lemma traceNorm_posSemidef {J : Type*} [Fintype J] [DecidableEq J]
    {C : Matrix J J ℂ} (hC : C.PosSemidef) :
    traceNorm C = (C.trace).re := by
  let hH := Matrix.isHermitian_conjTranspose_mul_self C
  let U : Matrix J J ℂ := (hH.eigenvectorUnitary : Matrix J J ℂ)
  let D : Matrix J J ℂ := Matrix.diagonal fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)
  let S : Matrix J J ℂ := U * D * Uᴴ
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hD_psd : D.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [Complex.le_def]
    exact ⟨Real.sqrt_nonneg _, rfl⟩
  have hS_psd : S.PosSemidef := by
    simpa [S, Matrix.conjTranspose_conjTranspose] using hD_psd.conjTranspose_mul_mul_same Uᴴ
  have hD_sq : D * D = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    rw [← Complex.ofReal_mul,
      Real.mul_self_sqrt ((Matrix.posSemidef_conjTranspose_mul_self C).eigenvalues_nonneg i)]
  have hS_sq : S * S = C * C := by
    calc S * S = U * D * (Uᴴ * U) * D * Uᴴ := by simp [S, Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hU1]; simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by rw [hD_sq]
      _ = Cᴴ * C := by
          have hspec := hH.spectral_theorem
          simpa [U, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using hspec.symm
      _ = C * C := by rw [hC.isHermitian.eq]
  have hCS : C = S := posSemidef_eq_of_sq_eq hC hS_psd hS_sq.symm
  have htr : C.trace = (traceNorm C : ℂ) := by
    conv_lhs => rw [hCS]
    calc (U * D * Uᴴ).trace = (Uᴴ * (U * D)).trace := Matrix.trace_mul_comm (U * D) Uᴴ
      _ = (Uᴴ * U * D).trace := by rw [Matrix.mul_assoc]
      _ = D.trace := by rw [hU1, Matrix.one_mul]
      _ = (traceNorm C : ℂ) := by
            simp [D, Matrix.trace_diagonal, traceNorm, Complex.ofReal_sum]
  rw [htr, Complex.ofReal_re]

private lemma posSemidef_eq_zero_of_trace_re_eq_zero {J : Type*} [Fintype J] [DecidableEq J]
    {C : Matrix J J ℂ} (hC : C.PosSemidef) (htr : (C.trace).re = 0) :
    C = 0 := by
  let hH := hC.isHermitian
  let U : Matrix J J ℂ := (hH.eigenvectorUnitary : Matrix J J ℂ)
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hspec : C = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using hH.spectral_theorem
  have hsum : ∑ i : J, hH.eigenvalues i = 0 := by
    have h1 : C.trace = ∑ i : J, (hH.eigenvalues i : ℂ) := by
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_cycle]
      simp [hU1, Matrix.trace_diagonal]
    have h2 := congr_arg Complex.re h1
    simpa [Complex.re_sum, htr] using h2.symm
  have hall : ∀ i : J, hH.eigenvalues i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hC.eigenvalues_nonneg j).mp hsum i (Finset.mem_univ i)
  rw [hspec]
  have hdiag0 : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) = (0 : Matrix J J ℂ) := by
    ext i j
    simp [Matrix.diagonal, hall]
  rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul]

private lemma posSemidef_smul_nonneg {J : Type*} [Fintype J] [DecidableEq J]
    {C : Matrix J J ℂ} (hC : C.PosSemidef) {α : ℝ} (hα : 0 ≤ α) :
    ((α : ℂ) • C).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    congr 1
    exact congr_fun (congr_fun hC.isHermitian.eq i) j
  · intro v
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC).2 v
    have hmul : star v ⬝ᵥ ((α : ℂ) • C) *ᵥ v = (α : ℂ) * (star v ⬝ᵥ C *ᵥ v) := by
      simp [Matrix.smul_mulVec, dotProduct_smul]
    rw [hmul, Complex.le_def]
    have hre := (Complex.le_def.mp hv).1
    have him := (Complex.le_def.mp hv).2
    constructor
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg hα hre
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [← him]; simp

private lemma density_entry_norm_le_one {J : Type*} [Fintype J] [DecidableEq J]
    {C : Matrix J J ℂ} (hC : C.PosSemidef) (htr : C.trace = 1) (x y : J) :
    ‖C x y‖ ≤ 1 := by
  let hH := hC.isHermitian
  let U : Matrix J J ℂ := (hH.eigenvectorUnitary : Matrix J J ℂ)
  let lam := hH.eigenvalues
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hU2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hspec : C = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using hH.spectral_theorem
  have hU_le : ∀ a b : J, ‖U a b‖ ≤ 1 := by
    intro a b
    have hdiag := congr_fun (congr_fun hU2 a) a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
    have hre := congr_arg Complex.re hdiag
    have hsum : ∑ c : J, ‖U a c‖ ^ 2 = 1 := by
      have hterm : ∀ c : J, (U a c * star (U a c)).re = ‖U a c‖ ^ 2 := fun c => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [Complex.re_sum] at hre
      simp_rw [hterm] at hre
      simpa using hre
    have hle : ‖U a b‖ ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun c _ => sq_nonneg ‖U a c‖) (Finset.mem_univ b)
    nlinarith [norm_nonneg (U a b)]
  have hCxy : C x y = ∑ i : J, (lam i : ℂ) * U x i * star (U y i) := by
    conv_lhs => rw [hspec]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finset.sum_ite_eq', mul_comm, mul_left_comm]
  have hsum_lam : ∑ i : J, lam i = 1 := by
    have h1 : C.trace = ∑ i : J, (lam i : ℂ) := by
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_cycle]
      simp [hU1, Matrix.trace_diagonal]
    have h2 := congr_arg Complex.re (htr.symm.trans h1)
    simpa [Complex.re_sum] using h2.symm
  rw [hCxy]
  refine le_trans (norm_sum_le _ _) ?_
  rw [← hsum_lam]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hC.eigenvalues_nonneg i),
    norm_star]
  have h1 := hU_le x i
  have h2 := hU_le y i
  have hprod : ‖U x i‖ * ‖U y i‖ ≤ 1 := by nlinarith [norm_nonneg (U x i), norm_nonneg (U y i)]
  have hnonneg := hC.eigenvalues_nonneg i
  nlinarith

private lemma rank_vecMulVec_self {J : Type*} [Fintype J] [DecidableEq J]
    (v : J → ℂ) (hv : v ≠ 0) :
    (Matrix.vecMulVec v (star v)).rank = 1 := by
  have hrange : LinearMap.range (Matrix.vecMulVec v (star v)).mulVecLin =
      Submodule.span ℂ {v} := by
    apply le_antisymm
    · rintro y ⟨w, rfl⟩
      have hmw : (Matrix.vecMulVec v (star v)).mulVecLin w = (star v ⬝ᵥ w) • v := by
        ext i
        simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
          Finset.mul_sum, mul_comm, mul_left_comm]
      rw [hmw]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
    · rw [Submodule.span_singleton_le_iff_mem]
      have hdot : star v ⬝ᵥ v ≠ 0 := by
        intro h0
        apply hv
        ext i
        have hre : (star v ⬝ᵥ v).re = 0 := by rw [h0]; simp
        have hsum : ∑ j : J, Complex.normSq (v j) = 0 := by
          simpa [dotProduct, Complex.mul_conj, mul_comm] using hre
        have hi : Complex.normSq (v i) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (v j)).mp hsum i
            (Finset.mem_univ i)
        exact Complex.normSq_eq_zero.mp hi
      refine ⟨(star v ⬝ᵥ v)⁻¹ • v, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
        Pi.smul_apply, smul_eq_mul, Pi.star_apply]
      have hfact : ∑ j : J, v i * star (v j) * ((∑ x : J, star (v x) * v x)⁻¹ * v j) =
          v i * ((∑ x : J, star (v x) * v x)⁻¹ * ∑ x : J, star (v x) * v x) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfact]
      have hdot' : ∑ x : J, star (v x) * v x ≠ 0 := by
        simpa [dotProduct, Pi.star_apply] using hdot
      rw [inv_mul_cancel₀ hdot', mul_one]
  rw [Matrix.rank, hrange, finrank_span_singleton hv]

private lemma posSemidef_vecMulVec_self {J : Type*} [Fintype J] [DecidableEq J]
    (v : J → ℂ) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · intro w
    have hq : star w ⬝ᵥ Matrix.vecMulVec v (star v) *ᵥ w =
        star (star v ⬝ᵥ w) * (star v ⬝ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hq, Complex.star_def, Complex.conj_mul']
    have hpow : ((‖star v ⬝ᵥ w‖ : ℂ) ^ 2) = (((‖star v ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
    rw [hpow, Complex.le_def, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sq_nonneg _, rfl⟩

private lemma posSemidef_rank_one_exists_vec {J : Type*} [Fintype J] [DecidableEq J]
    {ρ : Matrix J J ℂ} (hρ : ρ.PosSemidef) (hrank : ρ.rank = 1) :
    ∃ Ψ : EuclideanSpace ℂ J, ρ = Matrix.vecMulVec Ψ.ofLp (star Ψ.ofLp) := by
  let hH := hρ.isHermitian
  let U : Matrix J J ℂ := (hH.eigenvectorUnitary : Matrix J J ℂ)
  let lam := hH.eigenvalues
  let D : Matrix J J ℂ := Matrix.diagonal (RCLike.ofReal ∘ lam)
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hspec : ρ = U * D * Uᴴ := by
    simpa [U, D, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using hH.spectral_theorem
  have hrankD : D.rank = 1 := by
    have hle1 : ρ.rank ≤ D.rank := by
      rw [hspec]
      exact le_trans (Matrix.rank_mul_le_left (U * D) Uᴴ) (Matrix.rank_mul_le_right U D)
    have hle2 : D.rank ≤ ρ.rank := by
      have hD : D = Uᴴ * ρ * U := by
        calc D = 1 * D * 1 := by simp
          _ = (Uᴴ * U) * D * (Uᴴ * U) := by rw [hU1]
          _ = Uᴴ * (U * D * Uᴴ) * U := by simp [Matrix.mul_assoc]
          _ = Uᴴ * ρ * U := by rw [← hspec]
      rw [hD]
      exact le_trans (Matrix.rank_mul_le_left (Uᴴ * ρ) U) (Matrix.rank_mul_le_right Uᴴ ρ)
    omega
  let S : Finset J := Finset.univ.filter fun i => lam i ≠ 0
  have hrangeD : LinearMap.range D.mulVecLin =
      Submodule.span ℂ ((fun i : J => Pi.single i (1 : ℂ)) '' (S : Set J)) := by
    apply le_antisymm
    · rintro y ⟨w, rfl⟩
      have hy : D.mulVecLin w = ∑ i ∈ S, (lam i * w i) • (Pi.single i (1 : ℂ) : J → ℂ) := by
        ext j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, D, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply, mul_ite, mul_one, mul_zero]
        by_cases hj : j ∈ S
        · simp [hj]
        · have h0 : lam j = 0 := by
            by_contra hne
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          simp [hj, h0]
      rw [hy]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hne : (lam i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp hi).2
      refine ⟨Pi.single i (lam i : ℂ)⁻¹, ?_⟩
      ext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, D, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal, Pi.single_apply]
      by_cases hji : j = i
      · subst hji; simp [mul_inv_cancel₀ hne]
      · simp [hji]
  have hli : LinearIndependent ℂ (fun i : S => (Pi.single i.1 (1 : ℂ) : J → ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi := congr_fun hg i.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Pi.zero_apply] at hi
    simpa [show ∃ x : S, x.1 = i.1 from ⟨i, rfl⟩] using hi
  have hcardS : S.card = 1 := by
    have hset : ((fun i : J => Pi.single i (1 : ℂ)) '' (S : Set J)) =
        Set.range (fun i : S => (Pi.single i.1 (1 : ℂ) : J → ℂ)) := by
      ext y; simp
    have hfin : D.rank = S.card := by
      rw [Matrix.rank, hrangeD, hset, finrank_span_eq_card hli, Fintype.card_coe]
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcardS
  have hlam0 : ∀ i : J, i ≠ i₀ → lam i = 0 := by
    intro i hne
    by_contra h
    have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
    rw [hi₀, Finset.mem_singleton] at hm
    exact hne hm
  let Ψ : EuclideanSpace ℂ J :=
    WithLp.toLp 2 fun x => (Real.sqrt (lam i₀) : ℂ) * U x i₀
  refine ⟨Ψ, ?_⟩
  rw [hspec]
  ext x y
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, D,
    Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Matrix.vecMulVec_apply,
    Pi.star_apply, Ψ]
  have hsum1 : ∑ j : J, (∑ k : J, U x k * (if k = j then (lam k : ℂ) else 0)) * star (U y j) =
      ∑ j : J, U x j * (lam j : ℂ) * star (U y j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Finset.sum_ite_eq']
  rw [hsum1, Finset.sum_eq_single i₀]
  · have hsq : (Real.sqrt (lam i₀) : ℂ) * star (Real.sqrt (lam i₀) : ℂ) = (lam i₀ : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hρ.eigenvalues_nonneg i₀)]
    rw [star_mul']
    linear_combination U x i₀ * star (U y i₀) * hsq.symm
  · intro j _ hne
    simp [hlam0 j hne]
  · intro h; exact absurd (Finset.mem_univ i₀) h

private lemma rankOneProj_exists_unit_vec {I : Type*} [Fintype I] [DecidableEq I]
    (ν : RankOneProj I) :
    ∃ φ : EuclideanSpace ℂ I, ‖φ‖ = 1 ∧ ν.1 = Matrix.vecMulVec φ.ofLp (star φ.ofLp) := by
  have hpsd : ν.1.PosSemidef := by
    have h : ν.1 = ν.1ᴴ * ν.1 := by rw [ν.2.1.eq, ν.2.2.1]
    rw [h]
    exact Matrix.posSemidef_conjTranspose_mul_self ν.1
  obtain ⟨φ, hφ⟩ := posSemidef_rank_one_exists_vec hpsd ν.2.2.2
  have hmul : ν.1 * ν.1 = ((‖φ‖ ^ 2 : ℝ) : ℂ) • ν.1 := by
    rw [hφ]
    ext x y
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
      smul_eq_mul]
    have h1 : ∑ z : I, φ.ofLp x * star (φ.ofLp z) * (φ.ofLp z * star (φ.ofLp y)) =
        (∑ z : I, star (φ.ofLp z) * φ.ofLp z) * (φ.ofLp x * star (φ.ofLp y)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [h1]
    have hnorm : ∑ z : I, star (φ.ofLp z) * φ.ofLp z = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
      have hi : ∑ z : I, star (φ.ofLp z) * φ.ofLp z = @inner ℂ _ _ φ φ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
        exact Finset.sum_congr rfl fun z _ => mul_comm _ _
      rw [hi]
      simp [inner_self_eq_norm_sq_to_K]
    rw [hnorm]
  rw [ν.2.2.1] at hmul
  have hν_ne : ν.1 ≠ 0 := by
    intro h0
    have hrank0 : ν.1.rank = 0 := by rw [h0]; simp [Matrix.rank]
    have hr1 : ν.1.rank = 1 := ν.2.2.2
    omega
  have hsc : ((‖φ‖ ^ 2 : ℝ) : ℂ) = 1 := by
    by_contra hne
    apply hν_ne
    have hdiff : (((‖φ‖ ^ 2 : ℝ) : ℂ) - 1) • ν.1 = 0 := by
      rw [sub_smul, one_smul, ← hmul, sub_self]
    rcases smul_eq_zero.mp hdiff with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hne
    · exact h2
  have hnorm1 : ‖φ‖ = 1 := by
    have hsq : ‖φ‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hsc)
    nlinarith [norm_nonneg φ]
  exact ⟨φ, hnorm1, hφ⟩

/-! ## Section 2: Tensor Power, Block Tensor Product, and Partial Trace Algebra -/

private lemma tensorPow_mul {I : Type*} [Fintype I] (A B : Matrix I I ℂ) (m : ℕ) :
    tensorPow (A * B) m = tensorPow A m * tensorPow B m := by
  ext x y
  simp only [tensorPow, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun (i : Fin m) (z : I) => A (x i) z * B z (y i))]
  exact Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib

private lemma tensorPow_conjTranspose {I : Type*} (A : Matrix I I ℂ) (m : ℕ) :
    (tensorPow A m)ᴴ = tensorPow Aᴴ m := by
  ext x y
  simp [tensorPow, Matrix.conjTranspose_apply, star_prod]

private lemma tensorPow_one {I : Type*} [DecidableEq I] (m : ℕ) :
    tensorPow (1 : Matrix I I ℂ) m = 1 := by
  ext x y
  simp only [tensorPow, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [if_neg hxy]
    have hex : ∃ i : Fin m, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)

private lemma tensorPow_unitary_mul_conj {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) (m : ℕ) :
    tensorPow (U : Matrix I I ℂ) m * (tensorPow (U : Matrix I I ℂ) m)ᴴ = 1 := by
  have hU : (U : Matrix I I ℂ) * (U : Matrix I I ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  rw [tensorPow_conjTranspose, ← tensorPow_mul, hU, tensorPow_one]

private lemma tensorPow_unitary_conj_mul {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) (m : ℕ) :
    (tensorPow (U : Matrix I I ℂ) m)ᴴ * tensorPow (U : Matrix I I ℂ) m = 1 := by
  have hU : (U : Matrix I I ℂ)ᴴ * (U : Matrix I I ℂ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [tensorPow_conjTranspose, ← tensorPow_mul, hU, tensorPow_one]

private lemma tensorPow_vecMulVec {I : Type*} (v : I → ℂ) (m : ℕ) :
    tensorPow (Matrix.vecMulVec v (star v)) m =
      Matrix.vecMulVec (fun x : Fin m → I => ∏ i, v (x i))
        (star fun x : Fin m → I => ∏ i, v (x i)) := by
  ext x y
  simp [tensorPow, Matrix.vecMulVec_apply, Pi.star_apply, star_prod, Finset.prod_mul_distrib]

private def tensorBlock {I : Type*} {n k : ℕ}
    (A : Matrix (Fin n → I) (Fin n → I) ℂ) (B : Matrix (Fin k → I) (Fin k → I) ℂ) :
    Matrix (Fin (n + k) → I) (Fin (n + k) → I) ℂ :=
  fun x y =>
    A (fun i => x (Fin.castAdd k i)) (fun i => y (Fin.castAdd k i)) *
      B (fun j => x (Fin.natAdd n j)) (fun j => y (Fin.natAdd n j))

private def splitEquiv (I : Type*) (n k : ℕ) :
    (Fin (n + k) → I) ≃ (Fin n → I) × (Fin k → I) where
  toFun x := (fun i => x (Fin.castAdd k i), fun j => x (Fin.natAdd n j))
  invFun p := Fin.append p.1 p.2
  left_inv x := by
    funext t
    refine Fin.addCases (fun i => ?_) (fun j => ?_) t
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

private lemma tensorBlock_mul {I : Type*} [Fintype I] {n k : ℕ}
    (A₁ A₂ : Matrix (Fin n → I) (Fin n → I) ℂ)
    (B₁ B₂ : Matrix (Fin k → I) (Fin k → I) ℂ) :
    tensorBlock (A₁ * A₂) (B₁ * B₂) = tensorBlock A₁ B₁ * tensorBlock A₂ B₂ := by
  ext x y
  simp only [tensorBlock, Matrix.mul_apply]
  rw [Finset.sum_mul_sum]
  symm
  refine (Equiv.sum_comp (splitEquiv I n k).symm _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [splitEquiv, Equiv.coe_fn_symm_mk, Fin.append_left, Fin.append_right]
  ring

private lemma tensorBlock_conjTranspose {I : Type*} {n k : ℕ}
    (A : Matrix (Fin n → I) (Fin n → I) ℂ) (B : Matrix (Fin k → I) (Fin k → I) ℂ) :
    (tensorBlock A B)ᴴ = tensorBlock Aᴴ Bᴴ := by
  ext x y
  simp [tensorBlock, Matrix.conjTranspose_apply]

private lemma tensorBlock_tensorPow {I : Type*} (U : Matrix I I ℂ) (n k : ℕ) :
    tensorBlock (tensorPow U n) (tensorPow U k) = tensorPow U (n + k) := by
  ext x y
  simp only [tensorBlock, tensorPow, Fin.prod_univ_add]

private lemma ptraceLast_posSemidef {I : Type*} [Fintype I] [DecidableEq I] {n k : ℕ}
    {X : Matrix (Fin (n + k) → I) (Fin (n + k) → I) ℂ} (hX : X.PosSemidef) :
    (ptraceLast n k X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext x y
    simp only [Matrix.conjTranspose_apply, ptraceLast, star_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact congr_fun (congr_fun hX.isHermitian (Fin.append x z)) (Fin.append y z)
  · intro v
    have hsum : star v ⬝ᵥ ptraceLast n k X *ᵥ v =
        ∑ z : Fin k → I,
          star (fun w : Fin (n + k) → I => if (fun j => w (Fin.natAdd n j)) = z then
            v (fun i => w (Fin.castAdd k i)) else 0) ⬝ᵥ
          X *ᵥ (fun w : Fin (n + k) → I => if (fun j => w (Fin.natAdd n j)) = z then
            v (fun i => w (Fin.castAdd k i)) else 0) := by
      have hterm : ∀ z : Fin k → I,
          star (fun w : Fin (n + k) → I => if (fun j => w (Fin.natAdd n j)) = z then
            v (fun i => w (Fin.castAdd k i)) else 0) ⬝ᵥ
          X *ᵥ (fun w : Fin (n + k) → I => if (fun j => w (Fin.natAdd n j)) = z then
            v (fun i => w (Fin.castAdd k i)) else 0) =
          ∑ x : Fin n → I, ∑ y : Fin n → I,
            star (v x) * X (Fin.append x z) (Fin.append y z) * v y := by
        intro z
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        refine (Equiv.sum_comp (splitEquiv I n k).symm _).symm.trans ?_
        rw [Fintype.sum_prod_type]
        simp only [splitEquiv, Equiv.coe_fn_symm_mk, Fin.append_left, Fin.append_right]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single z]
        · rw [if_pos rfl]
          have hinner : ∑ w : Fin (n + k) → I, X (Fin.append x z) w *
              (if (fun j => w (Fin.natAdd n j)) = z then v (fun i => w (Fin.castAdd k i)) else 0) =
              ∑ y : Fin n → I, X (Fin.append x z) (Fin.append y z) * v y := by
            refine (Equiv.sum_comp (splitEquiv I n k).symm _).symm.trans ?_
            rw [Fintype.sum_prod_type]
            simp only [splitEquiv, Equiv.coe_fn_symm_mk, Fin.append_left, Fin.append_right]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_eq_single z]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ z) h
          rw [hinner, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ z) h
      simp_rw [hterm]
      simp only [dotProduct, Matrix.mulVec, ptraceLast, Pi.star_apply, Finset.mul_sum,
        Finset.sum_mul]
      conv_lhs =>
        arg 2; ext x
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hsum]
    exact Finset.sum_nonneg fun z _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 _

private lemma ptraceLast_trace {I : Type*} [Fintype I] {n k : ℕ}
    (X : Matrix (Fin (n + k) → I) (Fin (n + k) → I) ℂ) :
    (ptraceLast n k X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, ptraceLast]
  have h1 : ∑ x : Fin n → I, ∑ z : Fin k → I, X (Fin.append x z) (Fin.append x z) =
      ∑ p : (Fin n → I) × (Fin k → I), X (Fin.append p.1 p.2) (Fin.append p.1 p.2) :=
    (Fintype.sum_prod_type (fun p : (Fin n → I) × (Fin k → I) =>
      X (Fin.append p.1 p.2) (Fin.append p.1 p.2))).symm
  rw [h1]
  exact Equiv.sum_comp (splitEquiv I n k).symm (fun w => X w w)

private lemma ptraceLast_tensorBlock_left {I : Type*} [Fintype I] [DecidableEq I] {n k : ℕ}
    (A : Matrix (Fin n → I) (Fin n → I) ℂ)
    (X : Matrix (Fin (n + k) → I) (Fin (n + k) → I) ℂ) :
    ptraceLast n k (tensorBlock A 1 * X) = A * ptraceLast n k X := by
  ext x y
  simp only [ptraceLast, Matrix.mul_apply, tensorBlock, Matrix.one_apply,
    Fin.append_left, Fin.append_right]
  have hL : ∀ z : Fin k → I,
      ∑ w : Fin (n + k) → I,
        (A x (fun i => w (Fin.castAdd k i)) *
          (if z = (fun j => w (Fin.natAdd n j)) then (1 : ℂ) else 0)) * X w (Fin.append y z) =
      ∑ u : Fin n → I, A x u * X (Fin.append u z) (Fin.append y z) := by
    intro z
    refine (Equiv.sum_comp (splitEquiv I n k).symm _).symm.trans ?_
    rw [Fintype.sum_prod_type]
    simp only [splitEquiv, Equiv.coe_fn_symm_mk, Fin.append_left, Fin.append_right]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single z]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ z) h
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm

private lemma ptraceLast_tensorBlock_right_cycle {I : Type*} [Fintype I] [DecidableEq I] {n k : ℕ}
    (B : Matrix (Fin k → I) (Fin k → I) ℂ)
    (X : Matrix (Fin (n + k) → I) (Fin (n + k) → I) ℂ) :
    ptraceLast n k (X * tensorBlock 1 B) = ptraceLast n k (tensorBlock 1 B * X) := by
  ext x y
  simp only [ptraceLast, Matrix.mul_apply, tensorBlock, Matrix.one_apply,
    Fin.append_left, Fin.append_right]
  have hL : ∀ z : Fin k → I,
      ∑ w : Fin (n + k) → I,
        X (Fin.append x z) w *
          ((if (fun i => w (Fin.castAdd k i)) = y then (1 : ℂ) else 0) *
            B (fun j => w (Fin.natAdd n j)) z) =
      ∑ b : Fin k → I, X (Fin.append x z) (Fin.append y b) * B b z := by
    intro z
    refine (Equiv.sum_comp (splitEquiv I n k).symm _).symm.trans ?_
    rw [Fintype.sum_prod_type]
    simp only [splitEquiv, Equiv.coe_fn_symm_mk, Fin.append_left, Fin.append_right]
    rw [Finset.sum_eq_single y]
    · simp
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hR : ∀ z : Fin k → I,
      ∑ w : Fin (n + k) → I,
        ((if x = (fun i => w (Fin.castAdd k i)) then (1 : ℂ) else 0) *
          B z (fun j => w (Fin.natAdd n j))) * X w (Fin.append y z) =
      ∑ b : Fin k → I, B z b * X (Fin.append x b) (Fin.append y z) := by
    intro z
    refine (Equiv.sum_comp (splitEquiv I n k).symm _).symm.trans ?_
    rw [Fintype.sum_prod_type]
    simp only [splitEquiv, Equiv.coe_fn_symm_mk, Fin.append_left, Fin.append_right]
    rw [Finset.sum_eq_single x]
    · simp
    · intro u _ hu; simp [Ne.symm hu]
    · intro h; exact absurd (Finset.mem_univ x) h
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

private lemma ptraceLast_smul {I : Type*} [Fintype I] {n k : ℕ} (c : ℂ)
    (X : Matrix (Fin (n + k) → I) (Fin (n + k) → I) ℂ) :
    ptraceLast n k (c • X) = c • ptraceLast n k X := by
  ext x y
  simp [ptraceLast, Finset.mul_sum]

/-! ## Section 3: Symmetric Subspace, IID Subspace, and Orthogonal Projectors -/

private noncomputable def subspaceProj {J : Type*} [Fintype J] [DecidableEq J]
    (S : Submodule ℂ (EuclideanSpace ℂ J)) : Matrix J J ℂ :=
  Matrix.toEuclideanLin.symm (S.starProjection : EuclideanSpace ℂ J →ₗ[ℂ] _)

private lemma toEuclideanLin_subspaceProj {J : Type*} [Fintype J] [DecidableEq J]
    (S : Submodule ℂ (EuclideanSpace ℂ J)) (v : EuclideanSpace ℂ J) :
    Matrix.toEuclideanLin (subspaceProj S) v = S.starProjection v := by
  simp [subspaceProj]

private lemma starProjection_eq_zero_of_mem_orth {J : Type*} [Fintype J] [DecidableEq J]
    (S : Submodule ℂ (EuclideanSpace ℂ J)) {w : EuclideanSpace ℂ J} (hw : w ∈ Sᗮ) :
    S.starProjection w = 0 := by
  have h1 : @inner ℂ _ _ (S.starProjection w) w = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.coe_mem _) hw
  have h2 : @inner ℂ _ _ (S.starProjection w) (Sᗮ.starProjection w) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.coe_mem _) (Submodule.coe_mem _)
  have hsplit := Submodule.starProjection_add_starProjection_orthogonal (K := S) w
  have hself : @inner ℂ _ _ (S.starProjection w) (S.starProjection w) = 0 := by
    have hsum : @inner ℂ _ _ (S.starProjection w) (S.starProjection w) +
        @inner ℂ _ _ (S.starProjection w) (Sᗮ.starProjection w) =
        @inner ℂ _ _ (S.starProjection w) w := by
      rw [← inner_add_right, hsplit]
    rw [h1, h2, add_zero] at hsum
    exact hsum
  exact inner_self_eq_zero.mp hself

private lemma subspaceProj_isHermitian {J : Type*} [Fintype J] [DecidableEq J]
    (S : Submodule ℂ (EuclideanSpace ℂ J)) :
    (subspaceProj S).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff]
  intro u v
  rw [toEuclideanLin_subspaceProj, toEuclideanLin_subspaceProj]
  have hu := Submodule.starProjection_add_starProjection_orthogonal (K := S) u
  have hv := Submodule.starProjection_add_starProjection_orthogonal (K := S) v
  conv_lhs => rw [← hv]
  conv_rhs => rw [← hu]
  rw [inner_add_right, inner_add_left]
  have h1 : @inner ℂ _ _ (S.starProjection u) (Sᗮ.starProjection v) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.coe_mem _) (Submodule.coe_mem _)
  have h2 : @inner ℂ _ _ (Sᗮ.starProjection u) (S.starProjection v) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.coe_mem _) (Submodule.coe_mem _)
  rw [h1, h2, add_zero]

private lemma subspaceProj_idem {J : Type*} [Fintype J] [DecidableEq J]
    (S : Submodule ℂ (EuclideanSpace ℂ J)) :
    subspaceProj S * subspaceProj S = subspaceProj S := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun v => ?_
  rw [toEuclideanLin_mul_apply, toEuclideanLin_subspaceProj, toEuclideanLin_subspaceProj]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.coe_mem _)

private lemma subspaceProj_conj_unitary {J : Type*} [Fintype J] [DecidableEq J]
    (T : Matrix J J ℂ) (hT1 : T * Tᴴ = 1) (hT2 : Tᴴ * T = 1)
    (S₁ S₂ : Submodule ℂ (EuclideanSpace ℂ J))
    (hmap : ∀ v : EuclideanSpace ℂ J, v ∈ S₁ ↔ Matrix.toEuclideanLin T v ∈ S₂) :
    T * subspaceProj S₁ * Tᴴ = subspaceProj S₂ := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun v => ?_
  have hsplit := Submodule.starProjection_add_starProjection_orthogonal (K := S₂) v
  rw [← hsplit, map_add, map_add]
  congr 1
  · set w := (S₂.starProjection v : EuclideanSpace ℂ J)
    have hw : w ∈ S₂ := Submodule.coe_mem _
    have hTw : Matrix.toEuclideanLin Tᴴ w ∈ S₁ := by
      rw [hmap, ← toEuclideanLin_mul_apply, hT1]
      simpa using hw
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_subspaceProj,
      Submodule.starProjection_eq_self_iff.mpr hTw, ← toEuclideanLin_mul_apply, hT1,
      toEuclideanLin_subspaceProj, Submodule.starProjection_eq_self_iff.mpr hw]
    simp
  · set w := (S₂ᗮ.starProjection v : EuclideanSpace ℂ J)
    have hw : w ∈ S₂ᗮ := Submodule.coe_mem _
    have hTw : Matrix.toEuclideanLin Tᴴ w ∈ S₁ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [← inner_toEuclideanLin_conjTranspose]
      exact hw (Matrix.toEuclideanLin T u) ((hmap u).mp hu)
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_subspaceProj,
      starProjection_eq_zero_of_mem_orth S₁ hTw, map_zero, toEuclideanLin_subspaceProj,
      starProjection_eq_zero_of_mem_orth S₂ hw]

private lemma mem_symSubspace_iff {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (Ψ : EuclideanSpace ℂ (Fin m → I)) :
    Ψ ∈ symSubspace I m ↔ ∀ (π : Equiv.Perm (Fin m)) (x : Fin m → I),
      Ψ.ofLp (x ∘ π) = Ψ.ofLp x := by
  simp only [symSubspace, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_apply, permLin]
  constructor
  · intro h π x
    have hπ := congr_arg (fun v : EuclideanSpace ℂ (Fin m → I) => v.ofLp x) (h π)
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, permMatrix] using hπ
  · intro h π
    apply WithLp.ofLp_injective 2
    ext x
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, permMatrix] using h π x

private lemma symProj_mul_of_opRange_le {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    {X : Matrix (Fin m → I) (Fin m → I) ℂ} (hX : opRange X ≤ symSubspace I m) :
    symProj I m * X = X := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun v => ?_
  rw [toEuclideanLin_mul_apply, show symProj I m = subspaceProj (symSubspace I m) from rfl,
    toEuclideanLin_subspaceProj]
  have hv : Matrix.toEuclideanLin X v ∈ symSubspace I m := hX ⟨v, rfl⟩
  exact Submodule.starProjection_eq_self_iff.mpr hv

private lemma permMatrix_mul_of_opRange_le {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    {X : Matrix (Fin m → I) (Fin m → I) ℂ} (hX : opRange X ≤ symSubspace I m)
    (π : Equiv.Perm (Fin m)) :
    permMatrix (I := I) π * X = X := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun v => ?_
  rw [toEuclideanLin_mul_apply]
  have hv : Matrix.toEuclideanLin X v ∈ symSubspace I m := hX ⟨v, rfl⟩
  simp only [symSubspace, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_apply,
    permLin] at hv
  exact hv π

private lemma opRange_le_symSubspace_of_permMatrix_mul {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    {X : Matrix (Fin m → I) (Fin m → I) ℂ}
    (hX : ∀ π : Equiv.Perm (Fin m), permMatrix (I := I) π * X = X) :
    opRange X ≤ symSubspace I m := by
  rintro _ ⟨v, rfl⟩
  simp only [symSubspace, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_apply, permLin]
  intro π
  rw [← toEuclideanLin_mul_apply, hX π]

private lemma tensorBlock_one_symProj_mul_eq {I : Type*} [Fintype I] [DecidableEq I] {n k : ℕ}
    {ρ : Matrix (Fin (n + k) → I) (Fin (n + k) → I) ℂ}
    (hρ : opRange ρ ≤ symSubspace I (n + k)) :
    tensorBlock (1 : Matrix (Fin n → I) (Fin n → I) ℂ) (symProj I k) * ρ = ρ := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun v => ?_
  rw [toEuclideanLin_mul_apply]
  set w := Matrix.toEuclideanLin ρ v
  have hw : w ∈ symSubspace I (n + k) := hρ ⟨v, rfl⟩
  apply WithLp.ofLp_injective 2
  ext x
  have hx : x = Fin.append (fun i => x (Fin.castAdd k i)) (fun j => x (Fin.natAdd n j)) :=
    ((splitEquiv I n k).left_inv x).symm
  set x1 : Fin n → I := fun i => x (Fin.castAdd k i)
  set x2 : Fin k → I := fun j => x (Fin.natAdd n j)
  let slice : EuclideanSpace ℂ (Fin k → I) := WithLp.toLp 2 fun z => w.ofLp (Fin.append x1 z)
  have hslice : slice ∈ symSubspace I k := by
    rw [mem_symSubspace_iff]
    intro π z
    let π' : Equiv.Perm (Fin (n + k)) :=
      finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin n)) π).trans finSumFinEquiv)
    have hπ' := (mem_symSubspace_iff w).mp hw π' (Fin.append x1 z)
    have hcomp : Fin.append x1 z ∘ ⇑π' = Fin.append x1 (z ∘ ⇑π) := by
      funext t
      refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · simp [π', finSumFinEquiv_symm_apply_castAdd, Fin.append_left]
      · simp [π', finSumFinEquiv_symm_apply_natAdd, Fin.append_right]
    dsimp only [slice]
    rw [← hcomp]
    exact hπ'
  have hproj : Matrix.toEuclideanLin (symProj I k) slice = slice := by
    rw [show symProj I k = subspaceProj (symSubspace I k) from rfl, toEuclideanLin_subspaceProj]
    exact Submodule.starProjection_eq_self_iff.mpr hslice
  have hproj_x2 := congr_arg (fun u : EuclideanSpace ℂ (Fin k → I) => u.ofLp x2) hproj
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, slice] at hproj_x2 ⊢
  rw [hx]
  refine (Equiv.sum_comp (splitEquiv I n k).symm _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  simp only [splitEquiv, Equiv.coe_fn_symm_mk, tensorBlock, Matrix.one_apply,
    Fin.append_left, Fin.append_right]
  rw [Finset.sum_eq_single x1]
  · simp [hproj_x2]
  · intro u _ hu; simp [Ne.symm hu]
  · intro h; exact absurd (Finset.mem_univ x1) h

private lemma tensorBlock_perm_one_mul_eq {I : Type*} [Fintype I] [DecidableEq I] {n k : ℕ}
    {ρ : Matrix (Fin (n + k) → I) (Fin (n + k) → I) ℂ}
    (hρ : opRange ρ ≤ symSubspace I (n + k)) (π : Equiv.Perm (Fin n)) :
    tensorBlock (permMatrix (I := I) π) (1 : Matrix (Fin k → I) (Fin k → I) ℂ) * ρ = ρ := by
  let π' : Equiv.Perm (Fin (n + k)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr π (Equiv.refl (Fin k))).trans finSumFinEquiv)
  have htb : tensorBlock (permMatrix (I := I) π) (1 : Matrix (Fin k → I) (Fin k → I) ℂ) =
      permMatrix (I := I) π' := by
    ext x y
    simp only [tensorBlock, permMatrix, Matrix.one_apply]
    have hiff : ((fun i => y (Fin.castAdd k i)) = (fun i => x (Fin.castAdd k i)) ∘ ⇑π ∧
        (fun j => x (Fin.natAdd n j)) = (fun j => y (Fin.natAdd n j))) ↔ y = x ∘ ⇑π' := by
      constructor
      · rintro ⟨h1, h2⟩
        funext t
        refine Fin.addCases (fun i => ?_) (fun j => ?_) t
        · simp [π', finSumFinEquiv_symm_apply_castAdd, congr_fun h1 i]
        · simp [π', finSumFinEquiv_symm_apply_natAdd, (congr_fun h2 j).symm]
      · intro h
        subst h
        refine ⟨?_, ?_⟩
        · funext i; simp [π', finSumFinEquiv_symm_apply_castAdd]
        · funext j; simp [π', finSumFinEquiv_symm_apply_natAdd]
    by_cases hy : y = x ∘ ⇑π'
    · rw [if_pos hy]
      rcases hiff.mpr hy with ⟨h1, h2⟩
      simp [h1, h2]
    · rw [if_neg hy]
      have hnot := fun h => hy (hiff.mp h)
      by_cases h1 : (fun i => y (Fin.castAdd k i)) = (fun i => x (Fin.castAdd k i)) ∘ ⇑π
      · have h2 : (fun j => x (Fin.natAdd n j)) ≠ (fun j => y (Fin.natAdd n j)) :=
          fun h2 => hnot ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
  rw [htb]
  exact permMatrix_mul_of_opRange_le hρ π'

private lemma tensorPow_comm_permMatrix {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (A : Matrix I I ℂ) (π : Equiv.Perm (Fin m)) :
    tensorPow A m * permMatrix (I := I) π = permMatrix (I := I) π * tensorPow A m := by
  ext x y
  simp only [Matrix.mul_apply, permMatrix, tensorPow]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have h1 : ∑ z : Fin m → I, (if y = z ∘ ⇑π then ∏ i : Fin m, A (x i) (z i) else 0) =
      ∏ i : Fin m, A (x i) (y (π⁻¹ i)) := by
    rw [Finset.sum_eq_single (y ∘ ⇑π⁻¹)]
    · have hy : y = (y ∘ ⇑π⁻¹) ∘ ⇑π := by funext i; simp
      rw [if_pos hy]; rfl
    · intro z _ hz
      have hne : y ≠ z ∘ ⇑π := by
        intro h; apply hz; funext i; have := congr_fun h (π⁻¹ i); simpa using this.symm
      rw [if_neg hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  exact (Equiv.prod_comp π (fun i => A (x i) (y (π⁻¹ i)))).symm.trans (by
    refine Finset.prod_congr rfl fun i _ => by simp)

private lemma tensorPow_conj_iidOp {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) (ν : Matrix I I ℂ) (n m : ℕ) :
    tensorPow (U : Matrix I I ℂ) n * iidOp ν n m * (tensorPow (U : Matrix I I ℂ) n)ᴴ =
      iidOp ((U : Matrix I I ℂ) * ν * (U : Matrix I I ℂ)ᴴ) n m := by
  have hU : (U : Matrix I I ℂ) * (U : Matrix I I ℂ)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have h1 : ∀ x y : Fin n → I,
      (tensorPow (U : Matrix I I ℂ) n * iidOp ν n m) x y =
      ∏ i : Fin n, if (i : ℕ) < m then ((U : Matrix I I ℂ) * ν) (x i) (y i)
        else (U : Matrix I I ℂ) (x i) (y i) := by
    intro x y
    simp only [Matrix.mul_apply, tensorPow, iidOp]
    have hsum_eq : ∑ z : Fin n → I,
        (∏ i : Fin n, (U : Matrix I I ℂ) (x i) (z i)) *
        (∏ i : Fin n, if (i : ℕ) < m then ν (z i) (y i) else if z i = y i then 1 else 0) =
        ∑ z : Fin n → I, ∏ i : Fin n, (U : Matrix I I ℂ) (x i) (z i) *
          (if (i : ℕ) < m then ν (z i) (y i) else if z i = y i then 1 else 0) :=
      Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm
    rw [hsum_eq, ← Fintype.prod_sum (fun (i : Fin n) (z : I) =>
      (U : Matrix I I ℂ) (x i) z *
        (if (i : ℕ) < m then ν z (y i) else if z = y i then 1 else 0))]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : (i : ℕ) < m
    · simp [hi, Matrix.mul_apply]
    · simp [hi]
  ext x y
  rw [Matrix.mul_apply]
  simp_rw [h1, tensorPow_conjTranspose, tensorPow]
  have hsum_eq : ∑ z : Fin n → I,
      (∏ i : Fin n, if (i : ℕ) < m then ((U : Matrix I I ℂ) * ν) (x i) (z i)
        else (U : Matrix I I ℂ) (x i) (z i)) *
      (∏ i : Fin n, (U : Matrix I I ℂ)ᴴ (z i) (y i)) =
      ∑ z : Fin n → I, ∏ i : Fin n,
        (if (i : ℕ) < m then ((U : Matrix I I ℂ) * ν) (x i) (z i)
          else (U : Matrix I I ℂ) (x i) (z i)) *
        (U : Matrix I I ℂ)ᴴ (z i) (y i) :=
    Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm
  rw [hsum_eq, ← Fintype.prod_sum (fun (i : Fin n) (z : I) =>
    (if (i : ℕ) < m then ((U : Matrix I I ℂ) * ν) (x i) z else (U : Matrix I I ℂ) (x i) z) *
      (U : Matrix I I ℂ)ᴴ z (y i))]
  simp only [iidOp]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : (i : ℕ) < m
  · simp [hi, Matrix.mul_apply]
  · simp only [if_neg hi]
    have hUxy := congr_fun (congr_fun hU (x i)) (y i)
    simpa [Matrix.mul_apply, Matrix.one_apply] using hUxy

private lemma tensorPow_maps_iidSpan {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) (ν : Matrix I I ℂ) (n m : ℕ) (v : EuclideanSpace ℂ (Fin n → I)) :
    v ∈ iidSpan ν n m ↔
      Matrix.toEuclideanLin (tensorPow (U : Matrix I I ℂ) n) v ∈
        iidSpan ((U : Matrix I I ℂ) * ν * (U : Matrix I I ℂ)ᴴ) n m := by
  have hfwd : ∀ (V : Matrix.unitaryGroup I ℂ) (μ : Matrix I I ℂ) (u : EuclideanSpace ℂ (Fin n → I)),
      u ∈ iidSpan μ n m →
      Matrix.toEuclideanLin (tensorPow (V : Matrix I I ℂ) n) u ∈
        iidSpan ((V : Matrix I I ℂ) * μ * (V : Matrix I I ℂ)ᴴ) n m := by
    intro V μ u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro w ⟨π, hπ⟩
      apply Submodule.subset_span
      refine ⟨π, ?_⟩
      rw [← tensorPow_conj_iidOp V μ n m]
      have hcomm : permLin π (Matrix.toEuclideanLin (tensorPow (V : Matrix I I ℂ) n) w) =
          Matrix.toEuclideanLin (tensorPow (V : Matrix I I ℂ) n) (permLin π w) := by
        simp only [permLin, ← toEuclideanLin_mul_apply, tensorPow_comm_permMatrix]
      rw [hcomm, ← toEuclideanLin_mul_apply, Matrix.mul_assoc,
        tensorPow_unitary_conj_mul V n, Matrix.mul_one, toEuclideanLin_mul_apply, hπ]
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  constructor
  · exact hfwd U ν v
  · intro h
    have hback := hfwd U⁻¹ ((U : Matrix I I ℂ) * ν * (U : Matrix I I ℂ)ᴴ)
      (Matrix.toEuclideanLin (tensorPow (U : Matrix I I ℂ) n) v) h
    have hU2 : (U : Matrix I I ℂ)ᴴ * (U : Matrix I I ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
    have hUinv : ((U⁻¹ : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ) = (U : Matrix I I ℂ)ᴴ := rfl
    have hconj : (U : Matrix I I ℂ)ᴴ * ((U : Matrix I I ℂ) * ν * (U : Matrix I I ℂ)ᴴ) *
        ((U : Matrix I I ℂ)ᴴ)ᴴ = ν := by
      rw [Matrix.conjTranspose_conjTranspose]
      calc (U : Matrix I I ℂ)ᴴ * ((U : Matrix I I ℂ) * ν * (U : Matrix I I ℂ)ᴴ) * (U : Matrix I I ℂ)
          = ((U : Matrix I I ℂ)ᴴ * (U : Matrix I I ℂ)) * ν *
              ((U : Matrix I I ℂ)ᴴ * (U : Matrix I I ℂ)) := by simp [Matrix.mul_assoc]
        _ = 1 * ν * 1 := by rw [hU2]
        _ = ν := by simp
    rw [hUinv, hconj, ← toEuclideanLin_mul_apply, ← tensorPow_conjTranspose,
      tensorPow_unitary_conj_mul U n] at hback
    simpa using hback

private lemma permMatrix_maps_iidSpan {I : Type*} [Fintype I] [DecidableEq I]
    (ν : Matrix I I ℂ) (n m : ℕ) (σ : Equiv.Perm (Fin n)) (v : EuclideanSpace ℂ (Fin n → I)) :
    v ∈ iidSpan ν n m ↔ permLin σ v ∈ iidSpan ν n m := by
  have hfwd : ∀ (τ : Equiv.Perm (Fin n)) (u : EuclideanSpace ℂ (Fin n → I)),
      u ∈ iidSpan ν n m → permLin τ u ∈ iidSpan ν n m := by
    intro τ u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro w ⟨π, hπ⟩
      apply Submodule.subset_span
      refine ⟨π * τ⁻¹, ?_⟩
      have hcomp : permLin (π * τ⁻¹) (permLin τ w) = permLin π w := by
        apply WithLp.ofLp_injective 2
        ext x
        simp only [permLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, permMatrix]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have h : (x ∘ ⇑(π * τ⁻¹)) ∘ ⇑τ = x ∘ ⇑π := by funext i; simp
        rw [h]
      rw [hcomp, hπ]
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
  constructor
  · exact hfwd σ v
  · intro h
    have hback := hfwd σ⁻¹ (permLin σ v) h
    have hid : permLin σ⁻¹ (permLin σ v) = v := by
      apply WithLp.ofLp_injective 2
      ext x
      simp only [permLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, permMatrix]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h1 : (x ∘ ⇑σ⁻¹) ∘ ⇑σ = x := by funext i; simp
      rw [h1]
    rwa [hid] at hback

private lemma tensorPow_rankOneProj_props {I : Type*} [Fintype I] [DecidableEq I]
    (ν : RankOneProj I) (n m : ℕ) :
    IsDensityOnSym (tensorPow ν.1 n) ∧
      opRange (tensorPow ν.1 n) ≤ iidSpan ν.1 n m ∧
      (tensorPow ν.1 n).rank = 1 := by
  obtain ⟨φ, hφ_norm, hφ⟩ := rankOneProj_exists_unit_vec ν
  let ψ : EuclideanSpace ℂ (Fin n → I) := WithLp.toLp 2 fun x => ∏ i : Fin n, φ.ofLp (x i)
  have htp : tensorPow ν.1 n = Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by
    rw [hφ, tensorPow_vecMulVec]
  have hφ1 : ∑ y : I, star (φ.ofLp y) * φ.ofLp y = 1 := by
    have hi : ∑ y : I, star (φ.ofLp y) * φ.ofLp y = @inner ℂ _ _ φ φ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
      exact Finset.sum_congr rfl fun y _ => mul_comm _ _
    rw [hi, inner_self_eq_norm_sq_to_K, hφ_norm]; simp
  have hnorm_sq : ∑ x : Fin n → I, star (ψ.ofLp x) * ψ.ofLp x = 1 := by
    have h1 : ∑ x : Fin n → I, star (ψ.ofLp x) * ψ.ofLp x =
        ∑ x : Fin n → I, ∏ i : Fin n, star (φ.ofLp (x i)) * φ.ofLp (x i) :=
      Finset.sum_congr rfl fun x _ => by simp [ψ, star_prod, Finset.prod_mul_distrib]
    rw [h1, ← Fintype.prod_sum (fun (_ : Fin n) (y : I) => star (φ.ofLp y) * φ.ofLp y)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hφ1, one_pow]
  have hψ_ne : ψ.ofLp ≠ 0 := by
    intro h0
    have : ∑ x : Fin n → I, star (ψ.ofLp x) * ψ.ofLp x = 0 := by simp [h0]
    rw [hnorm_sq] at this
    exact one_ne_zero this
  have htr : (tensorPow ν.1 n).trace = 1 := by
    rw [htp, Matrix.trace]
    simpa [Matrix.vecMulVec_apply, Pi.star_apply, mul_comm] using hnorm_sq
  have hsym : ψ ∈ symSubspace I n := by
    rw [mem_symSubspace_iff]
    intro π x
    exact Equiv.prod_comp π (fun i => φ.ofLp (x i))
  have hiid : ψ ∈ iidSpan ν.1 n m := by
    apply Submodule.subset_span
    refine ⟨1, ?_⟩
    have hperm1 : permLin (1 : Equiv.Perm (Fin n)) ψ = ψ := by
      apply WithLp.ofLp_injective 2
      ext x
      simp [permLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, permMatrix]
    rw [hperm1]
    apply WithLp.ofLp_injective 2
    ext x
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, iidOp, ψ]
    have hsum : ∑ y : Fin n → I,
        (∏ i : Fin n, if (i : ℕ) < m then ν.1 (x i) (y i) else if x i = y i then 1 else 0) *
        (∏ i : Fin n, φ.ofLp (y i)) =
        ∑ y : Fin n → I, ∏ i : Fin n,
          (if (i : ℕ) < m then ν.1 (x i) (y i) else if x i = y i then 1 else 0) * φ.ofLp (y i) :=
      Finset.sum_congr rfl fun y _ => (Finset.prod_mul_distrib).symm
    rw [hsum, ← Fintype.prod_sum (fun (i : Fin n) (y : I) =>
      (if (i : ℕ) < m then ν.1 (x i) y else if x i = y then 1 else 0) * φ.ofLp y)]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : (i : ℕ) < m
    · simp only [if_pos hi, hφ]
      simp only [Matrix.vecMulVec_apply, Pi.star_apply]
      have hfac : ∑ y : I, φ.ofLp (x i) * star (φ.ofLp y) * φ.ofLp y =
          φ.ofLp (x i) * ∑ y : I, star (φ.ofLp y) * φ.ofLp y := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
      rw [hfac, hφ1, mul_one]
    · simp [hi]
  have hrange_le : ∀ S : Submodule ℂ (EuclideanSpace ℂ (Fin n → I)),
      ψ ∈ S → opRange (tensorPow ν.1 n) ≤ S := by
    intro S hψS
    rintro _ ⟨v, rfl⟩
    have hlin : Matrix.toEuclideanLin (tensorPow ν.1 n) v = (star ψ.ofLp ⬝ᵥ v.ofLp) • ψ := by
      apply WithLp.ofLp_injective 2
      ext x
      rw [htp]
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
        Finset.mul_sum, mul_comm, mul_left_comm]
    rw [hlin]
    exact Submodule.smul_mem S _ hψS
  exact ⟨⟨⟨htp ▸ posSemidef_vecMulVec_self ψ.ofLp, htr⟩, hrange_le _ hsym⟩,
    hrange_le _ hiid, htp ▸ rank_vecMulVec_self ψ.ofLp hψ_ne⟩

private lemma compactSpace_unitaryGroup (I : Type*) [Fintype I] [DecidableEq I] :
    CompactSpace (Matrix.unitaryGroup I ℂ) := by
  let S : Set (Matrix I I ℂ) := {U | U ∈ Matrix.unitaryGroup I ℂ}
  have hclosed : IsClosed S := by
    have hEq : S = {U : Matrix I I ℂ | U * Uᴴ = 1 ∧ Uᴴ * U = 1} := by
      ext U
      simp only [S, Set.mem_setOf_eq, Matrix.mem_unitaryGroup_iff, Matrix.mem_unitaryGroup_iff',
        Matrix.star_eq_conjTranspose]
      exact ⟨fun h => ⟨h, mul_eq_one_comm.mp h⟩, fun h => h.1⟩
    rw [hEq]
    have hcont1 : Continuous (fun U : Matrix I I ℂ => U * Uᴴ) :=
      continuous_id.mul continuous_id.matrix_conjTranspose
    have hcont2 : Continuous (fun U : Matrix I I ℂ => Uᴴ * U) :=
      continuous_id.matrix_conjTranspose.mul continuous_id
    exact (isClosed_eq hcont1 continuous_const).inter (isClosed_eq hcont2 continuous_const)
  let B : Set (Matrix I I ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1
  have hB_compact : IsCompact B := by
    change IsCompact (Set.univ.pi fun _ : I => Set.univ.pi fun _ : I => Metric.closedBall (0 : ℂ) 1)
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  have hsub : S ⊆ B := by
    intro U hU a _ b _
    have hU2 : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
    have hdiag := congr_fun (congr_fun hU2 a) a
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
    have hre := congr_arg Complex.re hdiag
    have hsum : ∑ c : I, ‖U a c‖ ^ 2 = 1 := by
      have hterm : ∀ c : I, (U a c * star (U a c)).re = ‖U a c‖ ^ 2 := fun c => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [Complex.re_sum] at hre
      simp_rw [hterm] at hre
      simpa using hre
    have hle : ‖U a b‖ ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun c _ => sq_nonneg ‖U a c‖) (Finset.mem_univ b)
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg (U a b)]
  exact isCompact_iff_compactSpace.mp (hB_compact.of_isClosed_subset hclosed hsub)

/-! ## Section 4: Main Proof of Theorem 1 -/

theorem solution {I : Type*} [Fintype I] [DecidableEq I] (n k r : ℕ) (hk : 0 < k)
    (ρ : Matrix (Fin (n + k) → I) (Fin (n + k) → I) ℂ) (hρ : IsDensityOnSym ρ) :
    ∃ (μ : Measure (RankOneProj I)) (σ : RankOneProj I → Matrix (Fin n → I) (Fin n → I) ℂ),
      MatIntegrable μ σ ∧
      (∀ ν : RankOneProj I, IsDensityOnSym (σ ν) ∧ opRange (σ ν) ≤ iidSpan ν.1 n (n - r)) ∧
      traceNorm (ptraceLast n k ρ - matIntegral μ σ) ≤
        3 * Real.exp (-((k : ℝ) * ((r : ℝ) + 1)) / ((n : ℝ) + (k : ℝ)) +
          (Fintype.card I : ℝ) * Real.log (k : ℝ)) ∧
      (ρ.rank = 1 → ∀ ν : RankOneProj I, (σ ν).rank = 1) := by
  classical
  have hI_nonempty : Nonempty I := by
    by_contra hemp
    have : IsEmpty I := not_nonempty_iff.mp hemp
    have : IsEmpty (Fin (n + k) → I) := ⟨fun f => IsEmpty.false (f ⟨0, by omega⟩)⟩
    have htr0 : ρ.trace = 0 := by simp [Matrix.trace]
    rw [hρ.1.2] at htr0
    exact one_ne_zero htr0
  have hd_pos : 0 < Fintype.card I := Fintype.card_pos
  have hpt_psd : (ptraceLast n k ρ).PosSemidef := ptraceLast_posSemidef hρ.1.1
  have hpt_tr : (ptraceLast n k ρ).trace = 1 := by rw [ptraceLast_trace, hρ.1.2]
  -- Subcase k = 1 ∧ r < n: the bound exceeds 3/e > 1, so the zero measure suffices.
  by_cases hk1 : k = 1 ∧ r < n
  · rcases hk1 with ⟨rfl, hrn⟩
    refine ⟨0, fun ν => tensorPow ν.1 n, fun _ _ => integrable_zero_measure, ?_, ?_, ?_⟩
    · intro ν
      exact ⟨(tensorPow_rankOneProj_props ν n (n - r)).1,
        (tensorPow_rankOneProj_props ν n (n - r)).2.1⟩
    · have hint0 : matIntegral (0 : Measure (RankOneProj I)) (fun ν => tensorPow ν.1 n) = 0 := by
        ext x y; simp [matIntegral]
      rw [hint0, sub_zero, traceNorm_posSemidef hpt_psd, hpt_tr, Complex.one_re]
      simp only [Nat.cast_one, one_mul, Real.log_one, mul_zero, add_zero]
      have hexp_ge : Real.exp (-1) ≤ Real.exp (-((r : ℝ) + 1) / ((n : ℝ) + 1)) := by
        apply Real.exp_le_exp.mpr
        have hle : (r : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : r + 1 ≤ n + 1)
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [le_div_iff₀ hpos]
        linarith
      have h3e : (1 : ℝ) ≤ 3 * Real.exp (-1) := by
        rw [Real.exp_neg]
        have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hpos : 0 < Real.exp 1 := Real.exp_pos 1
        rw [← div_eq_mul_inv, one_le_div hpos]
        linarith
      linarith
    · intro _ ν
      exact (tensorPow_rankOneProj_props ν n (n - r)).2.2
  -- Main case: k ≥ 2 ∨ n ≤ r.
  let d := Fintype.card I
  let i₀ : I := Classical.arbitrary I
  let e₀ : Fin d ≃ I := (Fintype.equivFin I).symm
  let eI : Fin d ≃ I := e₀.trans (Equiv.swap (e₀ ⟨0, hd_pos⟩) i₀)
  have heI0 : eI ⟨0, hd_pos⟩ = i₀ := by simp [eI]
  let ω : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ I) :=
    (EuclideanSpace.basisFun I ℂ).reindex eI.symm
  have hω_apply : ∀ (c : Fin d) (x : I), (ω c).ofLp x = if x = eI c then 1 else 0 := by
    intro c x
    simp [ω, EuclideanSpace.basisFun_apply]
  let φ₀ : EuclideanSpace ℂ I := ω ⟨0, hd_pos⟩
  let ν₀ : Matrix I I ℂ := Matrix.vecMulVec φ₀.ofLp (star φ₀.ofLp)
  have hν₀_mem : ν₀.IsHermitian ∧ ν₀ * ν₀ = ν₀ ∧ ν₀.rank = 1 := by
    have hφ₀_norm : ‖φ₀‖ = 1 := ω.orthonormal.1 ⟨0, hd_pos⟩
    have hφ₀_ne : φ₀.ofLp ≠ 0 := by
      intro h0
      have : φ₀ = 0 := WithLp.ofLp_injective 2 h0
      rw [this, norm_zero] at hφ₀_norm
      exact zero_ne_one hφ₀_norm
    refine ⟨(posSemidef_vecMulVec_self φ₀.ofLp).isHermitian, ?_, rank_vecMulVec_self φ₀.ofLp hφ₀_ne⟩
    ext x y
    simp only [ν₀, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have h1 : ∑ z : I, φ₀.ofLp x * star (φ₀.ofLp z) * (φ₀.ofLp z * star (φ₀.ofLp y)) =
        (∑ z : I, star (φ₀.ofLp z) * φ₀.ofLp z) * (φ₀.ofLp x * star (φ₀.ofLp y)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => by ring
    rw [h1]
    have hdot : ∑ z : I, star (φ₀.ofLp z) * φ₀.ofLp z = 1 := by
      have hi : ∑ z : I, star (φ₀.ofLp z) * φ₀.ofLp z = @inner ℂ _ _ φ₀ φ₀ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
        exact Finset.sum_congr rfl fun z _ => mul_comm _ _
      rw [hi, inner_self_eq_norm_sq_to_K, hφ₀_norm]; simp
    rw [hdot, one_mul]
  let ν₀_proj : RankOneProj I := ⟨ν₀, hν₀_mem⟩
  -- Haar measure on U(H) = Matrix.unitaryGroup I ℂ.
  haveI : CompactSpace (Matrix.unitaryGroup I ℂ) := compactSpace_unitaryGroup I
  letI : MeasurableSpace (Matrix.unitaryGroup I ℂ) := borel (Matrix.unitaryGroup I ℂ)
  haveI : BorelSpace (Matrix.unitaryGroup I ℂ) := ⟨rfl⟩
  let K_univ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup I ℂ) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by rw [interior_univ]; exact Set.univ_nonempty⟩
  let μ_H : Measure (Matrix.unitaryGroup I ℂ) := Measure.haarMeasure K_univ
  haveI : IsProbabilityMeasure μ_H :=
    ⟨by simpa [K_univ] using Measure.haarMeasure_self (K₀ := K_univ)⟩
  have hμ_H : IsNormalizedHaar μ_H :=
    ⟨inferInstance, Measure.isMulLeftInvariant_haarMeasure K_univ⟩
  -- Continuous surjection q : U(H) → RankOneProj I.
  let q : Matrix.unitaryGroup I ℂ → RankOneProj I := fun U =>
    ⟨(U : Matrix I I ℂ) * ν₀ * (U : Matrix I I ℂ)ᴴ, by
      have hU2 : (U : Matrix I I ℂ)ᴴ * (U : Matrix I I ℂ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
      refine ⟨?_, ?_, ?_⟩
      · show ((U : Matrix I I ℂ) * ν₀ * (U : Matrix I I ℂ)ᴴ)ᴴ =
            (U : Matrix I I ℂ) * ν₀ * (U : Matrix I I ℂ)ᴴ
        simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hν₀_mem.1.eq,
          Matrix.mul_assoc]
      · calc ((U : Matrix I I ℂ) * ν₀ * (U : Matrix I I ℂ)ᴴ) *
              ((U : Matrix I I ℂ) * ν₀ * (U : Matrix I I ℂ)ᴴ)
            = (U : Matrix I I ℂ) * ν₀ * ((U : Matrix I I ℂ)ᴴ * (U : Matrix I I ℂ)) * ν₀ *
                (U : Matrix I I ℂ)ᴴ := by simp [Matrix.mul_assoc]
          _ = (U : Matrix I I ℂ) * (ν₀ * ν₀) * (U : Matrix I I ℂ)ᴴ := by
                rw [hU2]; simp [Matrix.mul_assoc]
          _ = (U : Matrix I I ℂ) * ν₀ * (U : Matrix I I ℂ)ᴴ := by rw [hν₀_mem.2.1]
      · have hle1 : ((U : Matrix I I ℂ) * ν₀ * (U : Matrix I I ℂ)ᴴ).rank ≤ ν₀.rank :=
          le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
        have hle2 : ν₀.rank ≤ ((U : Matrix I I ℂ) * ν₀ * (U : Matrix I I ℂ)ᴴ).rank := by
          have hback : ν₀ = (U : Matrix I I ℂ)ᴴ *
              ((U : Matrix I I ℂ) * ν₀ * (U : Matrix I I ℂ)ᴴ) * (U : Matrix I I ℂ) := by
            calc ν₀ = 1 * ν₀ * 1 := by simp
              _ = ((U : Matrix I I ℂ)ᴴ * (U : Matrix I I ℂ)) * ν₀ *
                    ((U : Matrix I I ℂ)ᴴ * (U : Matrix I I ℂ)) := by rw [hU2]
              _ = (U : Matrix I I ℂ)ᴴ * ((U : Matrix I I ℂ) * ν₀ * (U : Matrix I I ℂ)ᴴ) *
                    (U : Matrix I I ℂ) := by simp [Matrix.mul_assoc]
          conv_lhs => rw [hback]
          exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
        have hr1 : ν₀.rank = 1 := hν₀_mem.2.2
        omega⟩
  have hq_cont : Continuous q := by
    refine Continuous.subtype_mk ?_ _
    have hval : Continuous (fun U : Matrix.unitaryGroup I ℂ => (U : Matrix I I ℂ)) :=
      continuous_subtype_val
    exact (hval.mul continuous_const).mul hval.matrix_conjTranspose
  have hq_surj : Function.Surjective q := by
    intro ν
    obtain ⟨φ, hφ_norm, hφ⟩ := rankOneProj_exists_unit_vec ν
    let W : Submodule ℂ (EuclideanSpace ℂ I) := Submodule.span ℂ {φ}
    let g := stdOrthonormalBasis ℂ Wᗮ
    have hφ_ne : φ ≠ 0 := by intro h; rw [h, norm_zero] at hφ_norm; exact zero_ne_one hφ_norm
    have hcard_W : Module.finrank ℂ W = 1 := finrank_span_singleton hφ_ne
    have hcard_compl : Fintype.card {x : I // x ≠ i₀} = Module.finrank ℂ Wᗮ := by
      have h1 := Submodule.finrank_add_finrank_orthogonal W
      rw [hcard_W, finrank_euclideanSpace] at h1
      have h2 : Fintype.card {x : I // x ≠ i₀} + 1 = Fintype.card I := by
        have hcompl : Fintype.card {x : I // x ≠ i₀} = Fintype.card I - 1 := by
          have hc := Fintype.card_subtype_compl (fun x : I => x = i₀)
          have hsub : Fintype.card {x : I // x = i₀} = 1 := Fintype.card_unique
          simpa [hsub] using hc
        omega
      omega
    let e_c : {x : I // x ≠ i₀} ≃ Fin (Module.finrank ℂ Wᗮ) := Fintype.equivFinOfCardEq hcard_compl
    let cols : I → EuclideanSpace ℂ I := fun j =>
      if h : j = i₀ then φ else (g (e_c ⟨j, h⟩) : EuclideanSpace ℂ I)
    have hcols : Orthonormal ℂ cols := by
      rw [orthonormal_iff_ite]
      intro j₁ j₂
      by_cases h1 : j₁ = i₀ <;> by_cases h2 : j₂ = i₀
      · subst h1; subst h2
        simp [cols, inner_self_eq_norm_sq_to_K, hφ_norm]
      · subst h1
        simp only [cols, dif_pos rfl, dif_neg h2, if_neg (Ne.symm h2)]
        exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_singleton φ))
          (g (e_c ⟨j₂, h2⟩)).2
      · subst h2
        simp only [cols, dif_neg h1, dif_pos rfl, if_neg h1]
        exact Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_singleton φ))
          (g (e_c ⟨j₁, h1⟩)).2
      · simp only [cols, dif_neg h1, dif_neg h2]
        change @inner ℂ _ _ (g (e_c ⟨j₁, h1⟩)) (g (e_c ⟨j₂, h2⟩)) = _
        rw [orthonormal_iff_ite.mp g.orthonormal]
        by_cases h12 : j₁ = j₂
        · subst h12; simp
        · have : e_c ⟨j₁, h1⟩ ≠ e_c ⟨j₂, h2⟩ := fun h =>
            h12 (congr_arg Subtype.val (e_c.injective h))
          simp [h12, this]
    let Umat : Matrix I I ℂ := Matrix.of fun x j => (cols j).ofLp x
    have hU1 : Umatᴴ * Umat = 1 := by
      ext j₁ j₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hi : ∑ x : I, Umatᴴ j₁ x * Umat x j₂ = @inner ℂ _ _ (cols j₁) (cols j₂) := by
        simp only [Matrix.conjTranspose_apply, Umat, Matrix.of_apply,
          EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [hi, orthonormal_iff_ite.mp hcols]
    have hU_mem : Umat ∈ Matrix.unitaryGroup I ℂ :=
      Matrix.mem_unitaryGroup_iff.mpr (by simpa [Matrix.star_eq_conjTranspose] using mul_eq_one_comm.mp hU1)
    refine ⟨⟨Umat, hU_mem⟩, Subtype.ext ?_⟩
    show Umat * ν₀ * Umatᴴ = ν.1
    rw [hφ]
    ext x y
    simp only [Matrix.mul_apply, ν₀, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.conjTranspose_apply, φ₀, hω_apply, heI0]
    have h1 : ∑ z : I, (∑ w : I, Umat x w * ((if w = i₀ then 1 else 0) * star (if z = i₀ then 1 else 0))) *
        star (Umat y z) = Umat x i₀ * star (Umat y i₀) := by
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single i₀]
        · simp
        · intro w _ hw; simp [hw]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [h1]
    simp [Umat, cols]
  haveI : T2Space (RankOneProj I) :=
    inferInstanceAs (T2Space {ν : Matrix I I ℂ // ν.IsHermitian ∧ ν * ν = ν ∧ ν.rank = 1})
  have hq_quot : Topology.IsQuotientMap q :=
    hq_cont.isClosedMap.isQuotientMap hq_cont hq_surj
  -- Define P_ν, ρ̃_ν, τ_ν, w_ν, μ₀, μ, σ.
  let P : RankOneProj I → Matrix (Fin n → I) (Fin n → I) ℂ :=
    fun ν => subspaceProj (iidSpan ν.1 n (n - r))
  have hP_cov : ∀ U : Matrix.unitaryGroup I ℂ,
      P (q U) = tensorPow (U : Matrix I I ℂ) n * P ν₀_proj * (tensorPow (U : Matrix I I ℂ) n)ᴴ := by
    intro U
    exact (subspaceProj_conj_unitary (tensorPow (U : Matrix I I ℂ) n)
      (tensorPow_unitary_mul_conj U n) (tensorPow_unitary_conj_mul U n)
      (iidSpan ν₀ n (n - r)) (iidSpan (q U).1 n (n - r))
      (tensorPow_maps_iidSpan U ν₀ n (n - r))).symm
  have hP_cont : Continuous P := by
    rw [hq_quot.continuous_iff]
    have hcomp : P ∘ q = fun U : Matrix.unitaryGroup I ℂ =>
        tensorPow (U : Matrix I I ℂ) n * P ν₀_proj * (tensorPow (U : Matrix I I ℂ) n)ᴴ :=
      funext hP_cov
    rw [hcomp]
    have htp_cont : Continuous (fun U : Matrix.unitaryGroup I ℂ => tensorPow (U : Matrix I I ℂ) n) := by
      refine continuous_matrix fun x y => ?_
      exact continuous_finsetProd _ fun i _ =>
        ((continuous_apply (y i)).comp ((continuous_apply (x i)).comp continuous_subtype_val))
    exact (htp_cont.mul continuous_const).mul htp_cont.matrix_conjTranspose
  have hν_val_cont : Continuous (fun ν : RankOneProj I => ν.1) := continuous_subtype_val
  have htp_k_cont : Continuous (fun ν : RankOneProj I => tensorPow ν.1 k) := by
    refine continuous_matrix fun x y => ?_
    exact continuous_finsetProd _ fun i _ =>
      ((continuous_apply (y i)).comp ((continuous_apply (x i)).comp hν_val_cont))
  let ρt : RankOneProj I → Matrix (Fin n → I) (Fin n → I) ℂ := fun ν =>
    ptraceLast n k (tensorBlock 1 (tensorPow ν.1 k) * ρ * tensorBlock 1 (tensorPow ν.1 k))
  let τ : RankOneProj I → Matrix (Fin n → I) (Fin n → I) ℂ := fun ν =>
    P ν * ρt ν * P ν
  let w : RankOneProj I → ℝ := fun ν => ((τ ν).trace).re
  have hρt_cont : Continuous ρt := by
    refine continuous_matrix fun x y => ?_
    refine continuous_finset_sum _ fun z _ => ?_
    have htb_cont : Continuous (fun ν : RankOneProj I =>
        tensorBlock (1 : Matrix (Fin n → I) (Fin n → I) ℂ) (tensorPow ν.1 k)) := by
      refine continuous_matrix fun a b => ?_
      exact continuous_const.mul ((continuous_apply _).comp ((continuous_apply _).comp htp_k_cont))
    have hmul_cont : Continuous (fun ν : RankOneProj I =>
        tensorBlock (1 : Matrix (Fin n → I) (Fin n → I) ℂ) (tensorPow ν.1 k) * ρ *
        tensorBlock (1 : Matrix (Fin n → I) (Fin n → I) ℂ) (tensorPow ν.1 k)) :=
      (htb_cont.mul continuous_const).mul htb_cont
    exact (continuous_apply _).comp ((continuous_apply _).comp hmul_cont)
  have hτ_cont : Continuous τ := (hP_cont.mul hρt_cont).mul hP_cont
  have hw_cont : Continuous w :=
    Complex.continuous_re.comp
      (continuous_finset_sum _ fun x _ => (continuous_apply x).comp ((continuous_apply x).comp hτ_cont))
  have hρt_psd : ∀ ν, (ρt ν).PosSemidef := by
    intro ν
    apply ptraceLast_posSemidef
    have hB_herm : (tensorBlock (1 : Matrix (Fin n → I) (Fin n → I) ℂ) (tensorPow ν.1 k))ᴴ =
        tensorBlock 1 (tensorPow ν.1 k) := by
      rw [tensorBlock_conjTranspose, Matrix.conjTranspose_one, tensorPow_conjTranspose, ν.2.1.eq]
    have h := hρ.1.1.conjTranspose_mul_mul_same (tensorBlock 1 (tensorPow ν.1 k))
    simpa [hB_herm, Matrix.mul_assoc] using h
  have hτ_psd : ∀ ν, (τ ν).PosSemidef := by
    intro ν
    have h := (hρt_psd ν).conjTranspose_mul_mul_same (P ν)
    rw [(subspaceProj_isHermitian _).eq] at h
    exact h
  have hw_nonneg : ∀ ν, 0 ≤ w ν := by
    intro ν
    have h := traceNorm_posSemidef (hτ_psd ν)
    change 0 ≤ (τ ν).trace.re
    rw [← h, traceNorm]
    exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hP_comm_perm : ∀ (ν : RankOneProj I) (π : Equiv.Perm (Fin n)),
      permMatrix (I := I) π * P ν = P ν * permMatrix (I := I) π := by
    intro ν π
    have hU1 : permMatrix (I := I) π * (permMatrix (I := I) π)ᴴ = 1 := by
      ext x y
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMatrix, Matrix.one_apply]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hiff : x ∘ ⇑π = y ∘ ⇑π ↔ x = y := by
        constructor
        · intro h; funext i; have := congr_fun h (π⁻¹ i); simpa using this
        · intro h; rw [h]
      by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy, mt hiff.mp hxy]
    have hU2 : (permMatrix (I := I) π)ᴴ * permMatrix (I := I) π = 1 := mul_eq_one_comm.mp hU1
    have hconj := subspaceProj_conj_unitary (permMatrix (I := I) π) hU1 hU2
      (iidSpan ν.1 n (n - r)) (iidSpan ν.1 n (n - r)) (permMatrix_maps_iidSpan ν.1 n (n - r) π)
    calc permMatrix (I := I) π * P ν
        = permMatrix (I := I) π * P ν * ((permMatrix (I := I) π)ᴴ * permMatrix (I := I) π) := by
            rw [hU2, Matrix.mul_one]
      _ = (permMatrix (I := I) π * P ν * (permMatrix (I := I) π)ᴴ) * permMatrix (I := I) π := by
            simp [Matrix.mul_assoc]
      _ = P ν * permMatrix (I := I) π := by rw [hconj]
  have hρt_sym : ∀ ν, opRange (ρt ν) ≤ symSubspace I n := by
    intro ν
    apply opRange_le_symSubspace_of_permMatrix_mul
    intro π
    rw [← ptraceLast_tensorBlock_left]
    simp only [ρt]
    congr 1
    calc tensorBlock (permMatrix (I := I) π) 1 *
          (tensorBlock 1 (tensorPow ν.1 k) * ρ * tensorBlock 1 (tensorPow ν.1 k))
        = (tensorBlock (permMatrix (I := I) π) 1 * tensorBlock 1 (tensorPow ν.1 k)) * ρ *
            tensorBlock 1 (tensorPow ν.1 k) := by simp [Matrix.mul_assoc]
      _ = (tensorBlock 1 (tensorPow ν.1 k) * tensorBlock (permMatrix (I := I) π) 1) * ρ *
            tensorBlock 1 (tensorPow ν.1 k) := by
            rw [← tensorBlock_mul, ← tensorBlock_mul, Matrix.mul_one, Matrix.one_mul,
              Matrix.one_mul, Matrix.mul_one]
      _ = tensorBlock 1 (tensorPow ν.1 k) * (tensorBlock (permMatrix (I := I) π) 1 * ρ) *
            tensorBlock 1 (tensorPow ν.1 k) := by simp [Matrix.mul_assoc]
      _ = tensorBlock 1 (tensorPow ν.1 k) * ρ * tensorBlock 1 (tensorPow ν.1 k) := by
            rw [tensorBlock_perm_one_mul_eq hρ.2 π]
  have hτ_sym : ∀ ν, opRange (τ ν) ≤ symSubspace I n := by
    intro ν
    apply opRange_le_symSubspace_of_permMatrix_mul
    intro π
    calc permMatrix (I := I) π * (P ν * ρt ν * P ν)
        = (permMatrix (I := I) π * P ν) * ρt ν * P ν := by simp [Matrix.mul_assoc]
      _ = (P ν * permMatrix (I := I) π) * ρt ν * P ν := by rw [hP_comm_perm ν π]
      _ = P ν * (permMatrix (I := I) π * ρt ν) * P ν := by simp [Matrix.mul_assoc]
      _ = P ν * ρt ν * P ν := by rw [permMatrix_mul_of_opRange_le (hρt_sym ν) π]
  have hτ_iid : ∀ ν, opRange (τ ν) ≤ iidSpan ν.1 n (n - r) := by
    intro ν
    rintro _ ⟨v, rfl⟩
    simp only [τ, P, Matrix.mul_assoc, toEuclideanLin_mul_apply, toEuclideanLin_subspaceProj]
    exact Submodule.coe_mem _
  -- Rank-one preservation when ρ.rank = 1.
  have hτ_rank_one : ρ.rank = 1 → ∀ ν, w ν ≠ 0 → (τ ν).rank = 1 := by
    intro hrank ν hw_ne
    obtain ⟨Ψ, hΨ⟩ := posSemidef_rank_one_exists_vec hρ.1.1 hrank
    obtain ⟨φ, hφ_norm, hφ⟩ := rankOneProj_exists_unit_vec ν
    let uν : EuclideanSpace ℂ (Fin n → I) := WithLp.toLp 2 fun x =>
      ∑ z : Fin k → I, star (∏ j : Fin k, φ.ofLp (z j)) * Ψ.ofLp (Fin.append x z)
    have hρt_eq : ρt ν = Matrix.vecMulVec uν.ofLp (star uν.ofLp) := by
      have hφ1 : ∑ y : I, star (φ.ofLp y) * φ.ofLp y = 1 := by
        have hi : ∑ y : I, star (φ.ofLp y) * φ.ofLp y = @inner ℂ _ _ φ φ := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
          exact Finset.sum_congr rfl fun y _ => mul_comm _ _
        rw [hi, inner_self_eq_norm_sq_to_K, hφ_norm]; simp
      have hφk_norm : ∑ z : Fin k → I, star (∏ j : Fin k, φ.ofLp (z j)) *
          (∏ j : Fin k, φ.ofLp (z j)) = 1 := by
        have h1 : ∑ z : Fin k → I, star (∏ j : Fin k, φ.ofLp (z j)) *
            (∏ j : Fin k, φ.ofLp (z j)) =
            ∑ z : Fin k → I, ∏ j : Fin k, star (φ.ofLp (z j)) * φ.ofLp (z j) :=
          Finset.sum_congr rfl fun z _ => by simp [star_prod, Finset.prod_mul_distrib]
        rw [h1, ← Fintype.prod_sum (fun (_ : Fin k) (y : I) => star (φ.ofLp y) * φ.ofLp y)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hφ1, one_pow]
      have hmid : tensorBlock (1 : Matrix (Fin n → I) (Fin n → I) ℂ) (tensorPow ν.1 k) * ρ *
          tensorBlock 1 (tensorPow ν.1 k) =
          Matrix.vecMulVec
            (fun w : Fin (n + k) → I =>
              uν.ofLp (fun i => w (Fin.castAdd k i)) * ∏ j : Fin k, φ.ofLp (w (Fin.natAdd n j)))
            (star fun w : Fin (n + k) → I =>
              uν.ofLp (fun i => w (Fin.castAdd k i)) * ∏ j : Fin k, φ.ofLp (w (Fin.natAdd n j))) := by
        have hleft : ∀ w : Fin (n + k) → I,
            (tensorBlock (1 : Matrix (Fin n → I) (Fin n → I) ℂ) (tensorPow ν.1 k) *ᵥ Ψ.ofLp) w =
            uν.ofLp (fun i => w (Fin.castAdd k i)) * ∏ j : Fin k, φ.ofLp (w (Fin.natAdd n j)) := by
          intro w
          simp only [Matrix.mulVec, dotProduct, tensorBlock, Matrix.one_apply, hφ,
            tensorPow_vecMulVec, Matrix.vecMulVec_apply, Pi.star_apply]
          refine (Equiv.sum_comp (splitEquiv I n k).symm _).symm.trans ?_
          rw [Fintype.sum_prod_type]
          simp only [splitEquiv, Equiv.coe_fn_symm_mk, Fin.append_left, Fin.append_right]
          rw [Finset.sum_eq_single (fun i => w (Fin.castAdd k i))]
          · simp only [↓reduceIte, one_mul, uν]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun z _ => by ring
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        ext a b
        let Bmat : Matrix (Fin (n + k) → I) (Fin (n + k) → I) ℂ :=
          tensorBlock (1 : Matrix (Fin n → I) (Fin n → I) ℂ) (tensorPow ν.1 k)
        have h1 : (Bmat * Matrix.vecMulVec Ψ.ofLp (star Ψ.ofLp) * Bmat) a b =
            (Bmat *ᵥ Ψ.ofLp) a * star ((Bmat *ᵥ Ψ.ofLp) b) := by
          have hBh : Bmatᴴ = Bmat := by
            simp only [Bmat]
            rw [tensorBlock_conjTranspose, Matrix.conjTranspose_one, tensorPow_conjTranspose, ν.2.1.eq]
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
            Pi.star_apply, star_sum, star_mul']
          have hsymB : ∀ c, star (Bmat b c) = Bmat c b := fun c =>
            congr_fun (congr_fun hBh c) b
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
          rw [hsymB c]
          ring
        rw [hΨ]
        change (Bmat * Matrix.vecMulVec Ψ.ofLp (star Ψ.ofLp) * Bmat) a b = _
        rw [h1, hleft a, hleft b]
        simp [Matrix.vecMulVec_apply, Pi.star_apply]
      ext x y
      simp only [ρt, hmid, ptraceLast, Matrix.vecMulVec_apply, Pi.star_apply,
        Fin.append_left, Fin.append_right, star_mul']
      have hfac : ∑ z : Fin k → I,
          (uν.ofLp x * ∏ j : Fin k, φ.ofLp (z j)) *
            (star (uν.ofLp y) * star (∏ j : Fin k, φ.ofLp (z j))) =
          (∑ z : Fin k → I, star (∏ j : Fin k, φ.ofLp (z j)) * (∏ j : Fin k, φ.ofLp (z j))) *
            (uν.ofLp x * star (uν.ofLp y)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => by ring
      change ∑ z : Fin k → I,
          (uν.ofLp x * ∏ j : Fin k, φ.ofLp (z j)) *
            (star (uν.ofLp y) * star (∏ j : Fin k, φ.ofLp (z j))) = _
      rw [hfac, hφk_norm, one_mul]
    let v_proj : EuclideanSpace ℂ (Fin n → I) := Matrix.toEuclideanLin (P ν) uν
    have hτ_eq : τ ν = Matrix.vecMulVec v_proj.ofLp (star v_proj.ofLp) := by
      ext x y
      simp only [τ, hρt_eq, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, v_proj,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, star_sum, star_mul']
      have hPh : ∀ a, star (P ν y a) = P ν a y := fun a =>
        congr_fun (congr_fun (subspaceProj_isHermitian _).eq a) y
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hPh b]
      ring
    have hv_ne : v_proj.ofLp ≠ 0 := by
      intro h0
      apply hw_ne
      have hτ0 : τ ν = 0 := by rw [hτ_eq, h0]; ext a b; simp [Matrix.vecMulVec_apply]
      simp [w, hτ0]
    rw [hτ_eq]
    exact rank_vecMulVec_self v_proj.ofLp hv_ne
  -- Measure μ₀ = c_k • map q μ_H on RankOneProj I, and μ = μ₀.withDensity w.
  let c_k : ℝ := (Module.finrank ℂ (symSubspace I k) : ℝ)
  have hck_pos : 0 < c_k := by
    have hcard := (lemma_5 ω k).2.2
    have h1 : c_k = ((k + Fintype.card I - 1).choose k : ℝ) := by
      simp only [c_k, hcard.1, hcard.2]
    rw [h1]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  let μ₀ : Measure (RankOneProj I) := ENNReal.ofReal c_k • Measure.map q μ_H
  haveI : IsFiniteMeasure μ₀ := by
    constructor
    simp [μ₀, Measure.map_apply hq_cont.measurable MeasurableSet.univ]
  haveI : CompactSpace (RankOneProj I) := by
    rw [← isCompact_univ_iff]
    have hrange : (Set.univ : Set (RankOneProj I)) = Set.range q := by
      ext ν; exact ⟨fun _ => hq_surj ν, fun _ => Set.mem_univ _⟩
    rw [hrange]
    exact isCompact_range hq_cont
  let μ : Measure (RankOneProj I) := μ₀.withDensity (fun ν => ENNReal.ofReal (w ν))
  let σ : RankOneProj I → Matrix (Fin n → I) (Fin n → I) ℂ := fun ν =>
    if w ν = 0 then tensorPow ν.1 n else ((w ν : ℂ)⁻¹ • τ ν)
  have hw_smul_σ : ∀ ν, ((w ν : ℝ) : ℂ) • σ ν = τ ν := by
    intro ν
    by_cases hw0 : w ν = 0
    · simp only [σ, if_pos hw0, hw0, Complex.ofReal_zero, zero_smul]
      exact (posSemidef_eq_zero_of_trace_re_eq_zero (hτ_psd ν) hw0).symm
    · simp only [σ, if_neg hw0, smul_smul]
      rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hw0), one_smul]
  have hσ_props : ∀ ν : RankOneProj I,
      IsDensityOnSym (σ ν) ∧ opRange (σ ν) ≤ iidSpan ν.1 n (n - r) := by
    intro ν
    by_cases hw0 : w ν = 0
    · simp only [σ, if_pos hw0]
      exact ⟨(tensorPow_rankOneProj_props ν n (n - r)).1,
        (tensorPow_rankOneProj_props ν n (n - r)).2.1⟩
    · simp only [σ, if_neg hw0]
      have hw_pos : 0 < w ν := lt_of_le_of_ne (hw_nonneg ν) (Ne.symm hw0)
      have hpsd : (((w ν : ℝ)⁻¹ : ℂ) • τ ν).PosSemidef := by
        simpa [Complex.ofReal_inv] using posSemidef_smul_nonneg (hτ_psd ν) (inv_nonneg.mpr hw_pos.le)
      have htr_im : (τ ν).trace.im = 0 := by
        have hconj : star (τ ν).trace = (τ ν).trace := by
          rw [← Matrix.trace_conjTranspose, (hτ_psd ν).isHermitian.eq]
        exact Complex.conj_eq_iff_im.mp hconj
      have htr : (((w ν : ℂ)⁻¹ • τ ν).trace) = 1 := by
        rw [Matrix.trace_smul, smul_eq_mul]
        have hτ_tr : (τ ν).trace = (w ν : ℂ) := Complex.ext rfl (by simpa using htr_im)
        rw [hτ_tr, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hw0)]
      have hrange : opRange ((w ν : ℂ)⁻¹ • τ ν) ≤ opRange (τ ν) := by
        rintro _ ⟨v, rfl⟩
        exact ⟨(w ν : ℂ)⁻¹ • v, by simp [map_smul]⟩
      exact ⟨⟨⟨by simpa using hpsd, htr⟩, le_trans hrange (hτ_sym ν)⟩,
        le_trans hrange (hτ_iid ν)⟩
  have hσ_rank : ρ.rank = 1 → ∀ ν : RankOneProj I, (σ ν).rank = 1 := by
    intro hrank ν
    by_cases hw0 : w ν = 0
    · simp only [σ, if_pos hw0]
      exact (tensorPow_rankOneProj_props ν n (n - r)).2.2
    · simp only [σ, if_neg hw0]
      have hrange : LinearMap.range ((w ν : ℂ)⁻¹ • τ ν).mulVecLin =
          LinearMap.range (τ ν).mulVecLin := by
        ext y
        simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
        constructor
        · rintro ⟨v, rfl⟩; exact ⟨(w ν : ℂ)⁻¹ • v, by simp [Matrix.mulVec_smul]⟩
        · rintro ⟨v, rfl⟩
          refine ⟨(w ν : ℂ) • v, ?_⟩
          rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hw0),
            one_smul]
      rw [Matrix.rank, hrange, ← Matrix.rank]
      exact hτ_rank_one hrank ν hw0
  haveI : IsFiniteMeasure μ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hfi : HasFiniteIntegral w μ₀ :=
      (hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2
    have hlin : (∫⁻ ν : RankOneProj I, ENNReal.ofReal (w ν) ∂μ₀) = ∫⁻ ν : RankOneProj I, ‖w ν‖ₑ ∂μ₀ :=
      lintegral_congr fun ν => (Real.enorm_eq_ofReal (hw_nonneg ν)).symm
    rw [hlin]
    exact hfi
  have hσ_int : MatIntegrable μ σ := by
    intro x y
    have hmeas : Measurable (fun ν : RankOneProj I => σ ν x y) := by
      have hset : MeasurableSet {ν : RankOneProj I | w ν = 0} :=
        (isClosed_eq hw_cont continuous_const).measurableSet
      have h1 : Measurable (fun ν : RankOneProj I => tensorPow ν.1 n x y) :=
        (continuous_finsetProd _ fun i _ =>
          ((continuous_apply (y i)).comp ((continuous_apply (x i)).comp hν_val_cont))).measurable
      have h2 : Measurable (fun ν : RankOneProj I => ((w ν : ℂ)⁻¹ • τ ν) x y) := by
        have hc1 : Measurable (fun ν : RankOneProj I => ((w ν : ℂ)⁻¹)) :=
          (Complex.continuous_ofReal.comp hw_cont).measurable.inv
        have hc2 : Measurable (fun ν : RankOneProj I => τ ν x y) :=
          ((continuous_apply y).comp ((continuous_apply x).comp hτ_cont)).measurable
        exact hc1.mul hc2
      have hfun_eq : (fun ν : RankOneProj I => σ ν x y) =
          fun ν => if w ν = 0 then tensorPow ν.1 n x y else ((w ν : ℂ)⁻¹ • τ ν) x y := by
        funext ν; dsimp only [σ]; split_ifs <;> rfl
      rw [hfun_eq]
      exact Measurable.ite hset h1 h2
    have hbound : ∀ ν : RankOneProj I, ‖σ ν x y‖ ≤ 1 := fun ν =>
      density_entry_norm_le_one (hσ_props ν).1.1.1 (hσ_props ν).1.1.2 x y
    exact Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hbound)
  have hmatInt_μ_eq : matIntegral μ σ = matIntegral μ₀ τ := by
    ext x y
    simp only [matIntegral, μ]
    have h1 := integral_withDensity_eq_integral_toReal_smul
      (μ := μ₀) (f := fun ν => ENNReal.ofReal (w ν))
      (g := fun ν => σ ν x y)
      (ENNReal.continuous_ofReal.comp hw_cont).measurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    rw [h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ν => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hw_nonneg ν), Complex.real_smul]
    exact congr_fun (congr_fun (hw_smul_σ ν) x) y
  -- Step 1: Apply Lemma 4 on Sym^k(H) to get ptraceLast n k ρ = matIntegral μ₀ ρt.
  have htr_k : (symProj I k * tensorPow ν₀ k).trace = 1 := by
    have hrange := (tensorPow_rankOneProj_props ν₀_proj k 0).1.2
    have htr := (tensorPow_rankOneProj_props ν₀_proj k 0).1.1.2
    rw [symProj_mul_of_opRange_le hrange, htr]
  have hlem4_k := lemma_4 μ_H hμ_H k (tensorPow ν₀ k) (by rw [htr_k]; exact one_ne_zero)
  dsimp only at hlem4_k
  rw [htr_k, div_one] at hlem4_k
  have hΓk_eq : matIntegral μ₀ (fun ν => tensorPow ν.1 k) * symProj I k = symProj I k := by
    have hint_eq : matIntegral μ₀ (fun ν => tensorPow ν.1 k) =
        (c_k : ℂ) • matIntegral μ_H (fun U =>
          tensorPow (U : Matrix I I ℂ) k * tensorPow ν₀ k *
          tensorPow (U : Matrix I I ℂ)ᴴ k) := by
      ext x y
      simp only [matIntegral, Matrix.smul_apply, smul_eq_mul, μ₀]
      have hxy : Continuous (fun ν : RankOneProj I => tensorPow ν.1 k x y) :=
        (continuous_apply y).comp ((continuous_apply x).comp htp_k_cont)
      rw [integral_smul_measure, ENNReal.toReal_ofReal hck_pos.le,
        integral_map hq_cont.measurable.aemeasurable hxy.aestronglyMeasurable, Complex.real_smul]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      dsimp only
      have htp_conj : tensorPow (q U).1 k =
          tensorPow (U : Matrix I I ℂ) k * tensorPow ν₀ k * tensorPow (U : Matrix I I ℂ)ᴴ k := by
        show tensorPow ((U : Matrix I I ℂ) * ν₀ * (U : Matrix I I ℂ)ᴴ) k = _
        rw [tensorPow_mul, tensorPow_mul]
      rw [htp_conj]
    rw [hint_eq]
    simpa [c_k] using hlem4_k
  have hptrace_eq_int : ptraceLast n k ρ = matIntegral μ₀ ρt := by
    have hρt_simp : ∀ ν : RankOneProj I,
        ρt ν = ptraceLast n k (tensorBlock 1 (tensorPow ν.1 k) * ρ) := by
      intro ν
      simp only [ρt]
      rw [ptraceLast_tensorBlock_right_cycle, ← Matrix.mul_assoc, ← tensorBlock_mul,
        Matrix.one_mul, ← tensorPow_mul, ν.2.2.1]
    have hpull : matIntegral μ₀ ρt =
        ptraceLast n k (tensorBlock 1 (matIntegral μ₀ (fun ν => tensorPow ν.1 k)) * ρ) := by
      ext x y
      simp only [matIntegral, hρt_simp, ptraceLast, Matrix.mul_apply, tensorBlock, Matrix.one_apply,
        Fin.append_left, Fin.append_right]
      have hint_tp : MatIntegrable μ₀ (fun ν : RankOneProj I => tensorPow ν.1 k) := fun a b =>
        ((continuous_apply b).comp ((continuous_apply a).comp htp_k_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_term : ∀ (z : Fin k → I) (w : Fin (n + k) → I),
          Integrable (fun ν : RankOneProj I =>
            ((if x = (fun i => w (Fin.castAdd k i)) then (1 : ℂ) else 0) *
              tensorPow ν.1 k z (fun j => w (Fin.natAdd n j))) * ρ w (Fin.append y z)) μ₀ :=
        fun z w => ((hint_tp z (fun j => w (Fin.natAdd n j))).const_mul _).mul_const _
      rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun w _ => hint_term z w]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [integral_finsetSum _ fun w _ => hint_term z w]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [integral_mul_const, integral_const_mul]
    rw [hpull, ← tensorBlock_one_symProj_mul_eq hρ.2, ← Matrix.mul_assoc, ← tensorBlock_mul,
      Matrix.one_mul, hΓk_eq, tensorBlock_one_symProj_mul_eq hρ.2]
  -- Step 2: Apply Lemma 3 on (RankOneProj I, μ₀).
  have hint_ρt : MatIntegrable μ₀ ρt := fun a b =>
    ((continuous_apply b).comp ((continuous_apply a).comp hρt_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_τ : MatIntegrable μ₀ τ := fun a b =>
    ((continuous_apply b).comp ((continuous_apply a).comp hτ_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_diff : MatIntegrable μ₀ (fun ν => ρt ν - P ν * ρt ν * P ν) := fun a b =>
    (hint_ρt a b).sub (hint_τ a b)
  have hint_rem : MatIntegrable μ₀ (fun ν => (1 - P ν) * ρt ν) := by
    have hc : Continuous (fun ν : RankOneProj I => (1 - P ν) * ρt ν) :=
      (continuous_const.sub hP_cont).mul hρt_cont
    exact fun a b => ((continuous_apply b).comp ((continuous_apply a).comp hc)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdiff_eq : ptraceLast n k ρ - matIntegral μ σ =
      matIntegral μ₀ (fun ν => ρt ν - P ν * ρt ν * P ν) := by
    rw [hptrace_eq_int, hmatInt_μ_eq]
    ext x y
    simp only [Matrix.sub_apply, matIntegral, τ]
    exact (integral_sub (hint_ρt x y) (hint_τ x y)).symm
  have hlem3 := lemma_3 μ₀ ρt P hρt_psd
    (fun ν => ⟨subspaceProj_isHermitian _, subspaceProj_idem _⟩) hint_diff hint_rem
  -- Step 3: Evaluate matIntegral μ₀ (fun ν => (1 - P ν) * ρt ν) via Lemma 4 on Sym^{n+k}(H).
  let A₀ : Matrix (Fin (n + k) → I) (Fin (n + k) → I) ℂ :=
    tensorBlock (1 - P ν₀_proj) (tensorPow ν₀ k)
  let M_nk : Matrix (Fin (n + k) → I) (Fin (n + k) → I) ℂ :=
    matIntegral μ_H fun U =>
      tensorPow (U : Matrix I I ℂ) (n + k) * A₀ * tensorPow (U : Matrix I I ℂ)ᴴ (n + k)
  have hrem_eq_Δ : matIntegral μ₀ (fun ν => (1 - P ν) * ρt ν) =
      ptraceLast n k (((c_k : ℂ) • M_nk) * ρ) := by
    have hpoint : ∀ ν : RankOneProj I,
        (1 - P ν) * ρt ν = ptraceLast n k (tensorBlock (1 - P ν) (tensorPow ν.1 k) * ρ) := by
      intro ν
      rw [← ptraceLast_tensorBlock_left]
      change ptraceLast n k (tensorBlock (1 - P ν) 1 *
          (tensorBlock 1 (tensorPow ν.1 k) * ρ * tensorBlock 1 (tensorPow ν.1 k))) = _
      rw [← Matrix.mul_assoc, ptraceLast_tensorBlock_right_cycle, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, ← tensorBlock_mul, ← tensorBlock_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one, ← tensorPow_mul, ν.2.2.1]
    have htb_cov : ∀ U : Matrix.unitaryGroup I ℂ,
        tensorBlock (1 - P (q U)) (tensorPow (q U).1 k) =
        tensorPow (U : Matrix I I ℂ) (n + k) * A₀ * tensorPow (U : Matrix I I ℂ)ᴴ (n + k) := by
      intro U
      have h1P : 1 - P (q U) =
          tensorPow (U : Matrix I I ℂ) n * (1 - P ν₀_proj) *
          (tensorPow (U : Matrix I I ℂ) n)ᴴ := by
        rw [hP_cov U, mul_sub, sub_mul, Matrix.mul_one, tensorPow_unitary_mul_conj U n]
      have hνk : tensorPow (q U).1 k =
          tensorPow (U : Matrix I I ℂ) k * tensorPow ν₀ k *
          (tensorPow (U : Matrix I I ℂ) k)ᴴ := by
        show tensorPow ((U : Matrix I I ℂ) * ν₀ * (U : Matrix I I ℂ)ᴴ) k = _
        rw [tensorPow_mul, tensorPow_mul, tensorPow_conjTranspose]
      rw [h1P, hνk, tensorBlock_mul, tensorBlock_mul, tensorBlock_tensorPow,
        tensorPow_conjTranspose, tensorPow_conjTranspose, tensorBlock_tensorPow]
    have htb_cont : Continuous (fun ν : RankOneProj I =>
        tensorBlock (1 - P ν) (tensorPow ν.1 k)) := by
      refine continuous_matrix fun a b => ?_
      exact ((continuous_apply _).comp ((continuous_apply _).comp (continuous_const.sub hP_cont))).mul
        ((continuous_apply _).comp ((continuous_apply _).comp htp_k_cont))
    have hpull : matIntegral μ₀ (fun ν => (1 - P ν) * ρt ν) =
        ptraceLast n k (matIntegral μ₀ (fun ν => tensorBlock (1 - P ν) (tensorPow ν.1 k)) * ρ) := by
      ext x y
      have hfun_eq : (fun ν : RankOneProj I => ((1 - P ν) * ρt ν) x y) =
          fun ν => ∑ z : Fin k → I, ∑ w : Fin (n + k) → I,
            tensorBlock (1 - P ν) (tensorPow ν.1 k) (Fin.append x z) w * ρ w (Fin.append y z) := by
        funext ν
        rw [hpoint ν]
        simp [ptraceLast, Matrix.mul_apply]
      change ∫ ν, ((1 - P ν) * ρt ν) x y ∂μ₀ = _
      rw [hfun_eq]
      simp only [ptraceLast, Matrix.mul_apply, matIntegral]
      have hint_tb : MatIntegrable μ₀ (fun ν : RankOneProj I =>
          tensorBlock (1 - P ν) (tensorPow ν.1 k)) := fun a b =>
        ((continuous_apply b).comp ((continuous_apply a).comp htb_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun w _ =>
        (hint_tb (Fin.append x z) w).mul_const _]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [integral_finsetSum _ fun w _ => (hint_tb (Fin.append x z) w).mul_const _]
      refine Finset.sum_congr rfl fun w _ => integral_mul_const _ _
    have hM_eq : matIntegral μ₀ (fun ν => tensorBlock (1 - P ν) (tensorPow ν.1 k)) =
        (c_k : ℂ) • M_nk := by
      ext a b
      simp only [matIntegral, Matrix.smul_apply, smul_eq_mul, μ₀, M_nk]
      have hab : Continuous (fun ν : RankOneProj I =>
          tensorBlock (1 - P ν) (tensorPow ν.1 k) a b) :=
        (continuous_apply b).comp ((continuous_apply a).comp htb_cont)
      rw [integral_smul_measure, ENNReal.toReal_ofReal hck_pos.le,
        integral_map hq_cont.measurable.aemeasurable hab.aestronglyMeasurable, Complex.real_smul]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      dsimp only
      rw [htb_cov U]
    rw [hpull, hM_eq]
  let c_nk : ℝ := (Module.finrank ℂ (symSubspace I (n + k)) : ℝ)
  have hcnk_pos : 0 < c_nk := by
    have hcard := (lemma_5 ω (n + k)).2.2
    have h1 : c_nk = ((n + k + Fintype.card I - 1).choose (n + k) : ℝ) := by
      simp only [c_nk, hcard.1, hcard.2]
    rw [h1]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  let t : ℂ := (symProj I (n + k) * A₀).trace
  have hA₀_herm : A₀.IsHermitian := by
    show (tensorBlock (1 - P ν₀_proj) (tensorPow ν₀ k))ᴴ = _
    rw [tensorBlock_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (subspaceProj_isHermitian _).eq, tensorPow_conjTranspose, hν₀_mem.1.eq]
  have hA₀_idem : A₀ * A₀ = A₀ := by
    show tensorBlock (1 - P ν₀_proj) (tensorPow ν₀ k) *
        tensorBlock (1 - P ν₀_proj) (tensorPow ν₀ k) = _
    rw [← tensorBlock_mul, ← tensorPow_mul, hν₀_mem.2.1]
    congr 1
    have hPid : P ν₀_proj * P ν₀_proj = P ν₀_proj := subspaceProj_idem _
    simp [sub_mul, mul_sub, hPid]
  have hA₀_psd : A₀.PosSemidef := by
    have h : A₀ = A₀ᴴ * A₀ := by rw [hA₀_herm.eq, hA₀_idem]
    rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self A₀
  have hsym_herm : (symProj I (n + k)).IsHermitian := subspaceProj_isHermitian _
  have hsym_idem : symProj I (n + k) * symProj I (n + k) = symProj I (n + k) := subspaceProj_idem _
  have ht_real : t.im = 0 ∧ 0 ≤ t.re := by
    have hpsd : (symProj I (n + k) * A₀ * symProj I (n + k)).PosSemidef := by
      have h := hA₀_psd.conjTranspose_mul_mul_same (symProj I (n + k))
      simpa [hsym_herm.eq, Matrix.mul_assoc] using h
    have ht_eq : t = (symProj I (n + k) * A₀ * symProj I (n + k)).trace := by
      simp only [t]
      rw [Matrix.trace_mul_cycle, hsym_idem]
    rw [ht_eq]
    refine ⟨?_, ?_⟩
    · have hconj : star (symProj I (n + k) * A₀ * symProj I (n + k)).trace =
          (symProj I (n + k) * A₀ * symProj I (n + k)).trace := by
        rw [← Matrix.trace_conjTranspose, hpsd.isHermitian.eq]
      exact Complex.conj_eq_iff_im.mp hconj
    · rw [← traceNorm_posSemidef hpsd, traceNorm]
      exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hM_sym : M_nk * symProj I (n + k) = (t / (c_nk : ℂ)) • symProj I (n + k) := by
    by_cases ht0 : t = 0
    · rw [ht0, zero_div, zero_smul]
      have hpsd : (symProj I (n + k) * A₀ * symProj I (n + k)).PosSemidef := by
        have h := hA₀_psd.conjTranspose_mul_mul_same (symProj I (n + k))
        simpa [hsym_herm.eq, Matrix.mul_assoc] using h
      have htr0 : (symProj I (n + k) * A₀ * symProj I (n + k)).trace.re = 0 := by
        have ht_eq : t = (symProj I (n + k) * A₀ * symProj I (n + k)).trace := by
          simp only [t]; rw [Matrix.trace_mul_cycle, hsym_idem]
        rw [← ht_eq, ht0]; simp
      have hPAP0 : symProj I (n + k) * A₀ * symProj I (n + k) = 0 :=
        posSemidef_eq_zero_of_trace_re_eq_zero hpsd htr0
      have hAP0 : A₀ * symProj I (n + k) = 0 := by
        have hsq0 : (A₀ * symProj I (n + k))ᴴ * (A₀ * symProj I (n + k)) = 0 := by
          rw [Matrix.conjTranspose_mul, hA₀_herm.eq, hsym_herm.eq]
          calc symProj I (n + k) * A₀ * (A₀ * symProj I (n + k))
              = symProj I (n + k) * (A₀ * A₀) * symProj I (n + k) := by simp [Matrix.mul_assoc]
            _ = symProj I (n + k) * A₀ * symProj I (n + k) := by rw [hA₀_idem]
            _ = 0 := hPAP0
        ext x y
        let Q := A₀ * symProj I (n + k)
        have hdiag : (Qᴴ * Q) y y = 0 := by
          simpa [Q] using congr_fun (congr_fun hsq0 y) y
        rw [Matrix.mul_apply] at hdiag
        simp only [Matrix.conjTranspose_apply] at hdiag
        have hsum0 : ∑ z, Complex.normSq (Q z y) = 0 := by
          have hre := congr_arg Complex.re hdiag
          have hterm : ∀ z, (star (Q z y) * Q z y).re = Complex.normSq (Q z y) := by
            intro z
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
              Complex.normSq_eq_norm_sq]
          rw [Complex.re_sum] at hre
          simp_rw [hterm] at hre
          rw [Complex.zero_re] at hre
          exact hre
        have hx0 : Complex.normSq (Q x y) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun z _ => Complex.normSq_nonneg _).mp hsum0 x
            (Finset.mem_univ x)
        exact Complex.normSq_eq_zero.mp hx0
      have hU_comm : ∀ U : Matrix.unitaryGroup I ℂ,
          tensorPow (U : Matrix I I ℂ)ᴴ (n + k) * symProj I (n + k) =
          symProj I (n + k) * tensorPow (U : Matrix I I ℂ)ᴴ (n + k) := by
        intro U
        have hmaps : ∀ v : EuclideanSpace ℂ (Fin (n + k) → I),
            v ∈ symSubspace I (n + k) ↔
            Matrix.toEuclideanLin (tensorPow (U : Matrix I I ℂ)ᴴ (n + k)) v ∈ symSubspace I (n + k) := by
          have hfwd : ∀ (V : Matrix I I ℂ) (v : EuclideanSpace ℂ (Fin (n + k) → I)),
              v ∈ symSubspace I (n + k) →
              Matrix.toEuclideanLin (tensorPow V (n + k)) v ∈ symSubspace I (n + k) := by
            intro V v hv
            simp only [symSubspace, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_apply,
              permLin] at hv ⊢
            intro π
            rw [← toEuclideanLin_mul_apply, ← tensorPow_comm_permMatrix, toEuclideanLin_mul_apply,
              hv π]
          intro v
          constructor
          · exact hfwd (U : Matrix I I ℂ)ᴴ v
          · intro hv
            have hback := hfwd (U : Matrix I I ℂ) _ hv
            rw [← toEuclideanLin_mul_apply, ← tensorPow_conjTranspose,
              tensorPow_unitary_mul_conj U (n + k)] at hback
            simpa using hback
        have hconj := subspaceProj_conj_unitary (tensorPow (U : Matrix I I ℂ)ᴴ (n + k))
          (by rw [← tensorPow_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact tensorPow_unitary_conj_mul U (n + k))
          (by rw [← tensorPow_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact tensorPow_unitary_mul_conj U (n + k))
          (symSubspace I (n + k)) (symSubspace I (n + k)) hmaps
        change tensorPow (U : Matrix I I ℂ)ᴴ (n + k) * subspaceProj (symSubspace I (n + k)) =
          subspaceProj (symSubspace I (n + k)) * tensorPow (U : Matrix I I ℂ)ᴴ (n + k)
        have hU_tp : (tensorPow (U : Matrix I I ℂ)ᴴ (n + k))ᴴ = tensorPow (U : Matrix I I ℂ) (n + k) := by
          rw [← tensorPow_conjTranspose, Matrix.conjTranspose_conjTranspose]
        calc tensorPow (U : Matrix I I ℂ)ᴴ (n + k) * subspaceProj (symSubspace I (n + k))
            = tensorPow (U : Matrix I I ℂ)ᴴ (n + k) * subspaceProj (symSubspace I (n + k)) *
                ((tensorPow (U : Matrix I I ℂ)ᴴ (n + k))ᴴ * tensorPow (U : Matrix I I ℂ)ᴴ (n + k)) := by
                  rw [hU_tp, ← tensorPow_conjTranspose, tensorPow_unitary_mul_conj U (n + k), Matrix.mul_one]
          _ = (tensorPow (U : Matrix I I ℂ)ᴴ (n + k) * subspaceProj (symSubspace I (n + k)) *
                (tensorPow (U : Matrix I I ℂ)ᴴ (n + k))ᴴ) *
                tensorPow (U : Matrix I I ℂ)ᴴ (n + k) := by
                  simp [Matrix.mul_assoc]
          _ = subspaceProj (symSubspace I (n + k)) * tensorPow (U : Matrix I I ℂ)ᴴ (n + k) := by
                  rw [hconj]
      have hcont_M : Continuous (fun U : Matrix.unitaryGroup I ℂ =>
          tensorPow (U : Matrix I I ℂ) (n + k) * A₀ * tensorPow (U : Matrix I I ℂ)ᴴ (n + k)) := by
        have htp : Continuous (fun U : Matrix.unitaryGroup I ℂ => tensorPow (U : Matrix I I ℂ) (n + k)) := by
          refine continuous_matrix fun a b => ?_
          exact continuous_finsetProd _ fun i _ =>
            ((continuous_apply (b i)).comp ((continuous_apply (a i)).comp continuous_subtype_val))
        have htph : Continuous (fun U : Matrix.unitaryGroup I ℂ => tensorPow (U : Matrix I I ℂ)ᴴ (n + k)) := by
          simpa [tensorPow_conjTranspose] using htp.matrix_conjTranspose
        exact (htp.mul continuous_const).mul htph
      ext x y
      rw [Matrix.mul_apply, Matrix.zero_apply]
      have hint_M : ∀ z, Integrable (fun U : Matrix.unitaryGroup I ℂ =>
          (tensorPow (U : Matrix I I ℂ) (n + k) * A₀ * tensorPow (U : Matrix I I ℂ)ᴴ (n + k)) x z *
          symProj I (n + k) z y) μ_H := fun z =>
        (((continuous_apply z).comp ((continuous_apply x).comp hcont_M)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).mul_const _
      have hpull : ∑ z, (∫ U, (tensorPow (U : Matrix I I ℂ) (n + k) * A₀ *
          tensorPow (U : Matrix I I ℂ)ᴴ (n + k)) x z ∂μ_H) * symProj I (n + k) z y =
          ∫ U, (tensorPow (U : Matrix I I ℂ) (n + k) * A₀ *
            tensorPow (U : Matrix I I ℂ)ᴴ (n + k) * symProj I (n + k)) x y ∂μ_H := by
        simp_rw [← integral_mul_const]
        rw [← integral_finsetSum _ fun z _ => hint_M z]
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        dsimp only
        rw [Matrix.mul_apply]
      change ∑ z, (∫ U, (tensorPow (U : Matrix I I ℂ) (n + k) * A₀ *
          tensorPow (U : Matrix I I ℂ)ᴴ (n + k)) x z ∂μ_H) * symProj I (n + k) z y = 0
      rw [hpull]
      have hzero : ∀ U : Matrix.unitaryGroup I ℂ,
          tensorPow (U : Matrix I I ℂ) (n + k) * A₀ *
            tensorPow (U : Matrix I I ℂ)ᴴ (n + k) * symProj I (n + k) = 0 := by
        intro U
        rw [Matrix.mul_assoc, hU_comm U, ← Matrix.mul_assoc, Matrix.mul_assoc (tensorPow _ _),
          hAP0, Matrix.mul_zero, Matrix.zero_mul]
      simp [hzero]
    · have hlem4_nk := lemma_4 μ_H hμ_H (n + k) A₀ ht0
      dsimp only at hlem4_nk
      change ((c_nk : ℂ) / t) • M_nk * symProj I (n + k) = symProj I (n + k) at hlem4_nk
      have hcnk_ne : (c_nk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcnk_pos.ne'
      calc M_nk * symProj I (n + k)
          = ((t / (c_nk : ℂ)) * ((c_nk : ℂ) / t)) • (M_nk * symProj I (n + k)) := by
              rw [div_mul_div_cancel₀ hcnk_ne, div_self ht0, one_smul]
        _ = (t / (c_nk : ℂ)) • (((c_nk : ℂ) / t) • M_nk * symProj I (n + k)) := by
              rw [smul_mul_assoc, smul_smul]
        _ = (t / (c_nk : ℂ)) • symProj I (n + k) := by rw [hlem4_nk]
  let α : ℝ := c_k * t.re / c_nk
  have hα_nonneg : 0 ≤ α := div_nonneg (mul_nonneg hck_pos.le ht_real.2) hcnk_pos.le
  have hα_eq : (α : ℂ) = (c_k : ℂ) * (t / (c_nk : ℂ)) := by
    have ht_cast : t = (t.re : ℂ) := Complex.ext rfl (by simpa using ht_real.1)
    rw [ht_cast]
    simp only [α, Complex.ofReal_div, Complex.ofReal_mul]
    ring
  have hrem_eval : matIntegral μ₀ (fun ν => (1 - P ν) * ρt ν) = (α : ℂ) • ptraceLast n k ρ := by
    rw [hrem_eq_Δ, ← symProj_mul_of_opRange_le hρ.2, smul_mul_assoc, ← Matrix.mul_assoc,
      hM_sym, smul_mul_assoc, smul_smul, ← hα_eq, symProj_mul_of_opRange_le hρ.2, ptraceLast_smul]
  have hrem_norm : traceNorm (matIntegral μ₀ (fun ν => (1 - P ν) * ρt ν)) = α := by
    rw [hrem_eval, traceNorm_posSemidef (posSemidef_smul_nonneg hpt_psd hα_nonneg),
      Matrix.trace_smul, hpt_tr, smul_eq_mul, mul_one, Complex.ofReal_re]
  -- Step 4: Bound α via sym_iid_tail_trace_bound (or α = 0 when n ≤ r).
  have hα_le : α ≤ Real.exp (-((k : ℝ) * ((r : ℝ) + 1)) / ((n : ℝ) + (k : ℝ)) +
      (Fintype.card I : ℝ) * Real.log (k : ℝ)) := by
    by_cases hrn : n ≤ r
    · have hsub0 : n - r = 0 := Nat.sub_eq_zero_of_le hrn
      have hiid0 : iidOp ν₀ n 0 = 1 := by
        ext a b
        simp only [iidOp, Nat.not_lt_zero, ↓reduceIte, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp
        · rw [if_neg hab]
          have hex : ∃ i : Fin n, a i ≠ b i := by
            by_contra hall; push Not at hall; exact hab (funext hall)
          obtain ⟨i₁, hi₁⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ i₁) (if_neg hi₁)
      have hiid_top : iidSpan ν₀ n (n - r) = ⊤ := by
        rw [hsub0, eq_top_iff]
        intro v _
        apply Submodule.subset_span
        refine ⟨1, ?_⟩
        rw [hiid0]
        apply WithLp.ofLp_injective 2
        ext x
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, permLin, permMatrix]
      have hP1 : P ν₀_proj = 1 := by
        apply Matrix.toEuclideanLin.injective
        refine LinearMap.ext fun v => ?_
        rw [show P ν₀_proj = subspaceProj (iidSpan ν₀ n (n - r)) from rfl,
          toEuclideanLin_subspaceProj, hiid_top, Submodule.starProjection_top]
        apply WithLp.ofLp_injective 2
        simp [Matrix.toLpLin_apply]
      have hA0 : A₀ = 0 := by
        ext x y; simp [A₀, tensorBlock, hP1]
      have ht0 : t = 0 := by simp [t, hA0]
      have hα0 : α = 0 := by simp [α, ht0]
      rw [hα0]
      exact (Real.exp_pos _).le
    · have hrn_lt : r < n := not_le.mp hrn
      have hk2 : 2 ≤ k := by omega
      exact @sym_iid_tail_trace_bound I _ _ hI_nonempty n k r hk2 hrn_lt ν₀_proj
  refine ⟨μ, σ, hσ_int, hσ_props, ?_, hσ_rank⟩
  rw [hdiff_eq]
  calc traceNorm (matIntegral μ₀ fun ν => ρt ν - P ν * ρt ν * P ν)
      ≤ 3 * traceNorm (matIntegral μ₀ fun ν => (1 - P ν) * ρt ν) := hlem3
    _ = 3 * α := by rw [hrem_norm]
    _ ≤ 3 * Real.exp (-((k : ℝ) * ((r : ℝ) + 1)) / ((n : ℝ) + (k : ℝ)) +
          (Fintype.card I : ℝ) * Real.log (k : ℝ)) := by linarith
