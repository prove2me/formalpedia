-- Prove2me | solution 1 for LindbladShallow.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:07:45.371041+00:00
-- url     : https://prove2.me/submissions/1319ec34-a14b-4386-9e30-2fe0b57d38b3

import Mathlib
import Definitions.hex_f9.hex_60.Def_LindbladShallow_dnorm

open scoped Matrix ComplexOrder ENNReal

open LindbladShallow
open QAlgorithms

namespace TN

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Euclidean norm of a vector -/
noncomputable def vn {κ : Type*} [Fintype κ] (v : κ → ℂ) : ℝ := ‖(EuclideanSpace.equiv κ ℂ).symm v‖

theorem vn_nonneg {κ : Type*} [Fintype κ] (v : κ → ℂ) : 0 ≤ vn v := norm_nonneg _

theorem vn_mulVec {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ] (A : Matrix κ μ ℂ) (v : μ → ℂ) :
    vn (A *ᵥ v) ≤ ‖A‖ * vn v :=
  Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv μ ℂ).symm v)

theorem dot_self {κ : Type*} [Fintype κ] (v : κ → ℂ) : star v ⬝ᵥ v = ((vn v ^ 2 : ℝ) : ℂ) := by
  unfold vn
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Complex.conj_mul']

theorem norm_dot_le {κ : Type*} [Fintype κ] (u v : κ → ℂ) : ‖star u ⬝ᵥ v‖ ≤ vn u * vn v := by
  have h := norm_inner_le_norm (𝕜 := ℂ) ((EuclideanSpace.equiv κ ℂ).symm u)
    ((EuclideanSpace.equiv κ ℂ).symm v)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  have e : ((EuclideanSpace.equiv κ ℂ).symm v).ofLp ⬝ᵥ star ((EuclideanSpace.equiv κ ℂ).symm u).ofLp =
      star u ⬝ᵥ v := by
    rw [dotProduct_comm]; rfl
  rw [e] at h
  exact h

/-- trace through the columns of a unitary -/
theorem trace_eq_sum_col (U M : Matrix ι ι ℂ) (hU : star U * U = 1) (hU' : U * star U = 1) :
    M.trace = ∑ i, star (fun k => U k i) ⬝ᵥ (M *ᵥ fun k => U k i) := by
  have h1 : M.trace = (star U * M * U).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hU', Matrix.mul_one]
  rw [h1, Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.star_apply, dotProduct, Pi.star_apply,
    Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  ring

theorem traceNorm_eq (Y : Matrix ι ι ℂ) :
    traceNorm Y = ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self Y).eigenvalues i) := by
  set hQ := Matrix.isHermitian_conjTranspose_mul_self Y
  unfold traceNorm
  rw [hQ.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  simp

/-- the column data of `Y†Y` -/
theorem col_facts (Y : Matrix ι ι ℂ) (i : ι) :
    let hQ := Matrix.isHermitian_conjTranspose_mul_self Y
    let c : ι → ℂ := fun k => (hQ.eigenvectorUnitary : Matrix ι ι ℂ) k i
    vn c = 1 ∧ vn (Y *ᵥ c) = Real.sqrt (hQ.eigenvalues i) := by
  intro hQ c
  set U := (hQ.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hc1 : star c ⬝ᵥ c = 1 := by
    have := congrFun (congrFun hUU i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    simp only [Matrix.star_apply] at this
    simp only [dotProduct, Pi.star_apply, c]
    exact this
  have hvn1 : vn c = 1 := by
    have h := dot_self c
    rw [hc1] at h
    have h2 : vn c ^ 2 = 1 := by exact_mod_cast h.symm
    have h0 := vn_nonneg c
    nlinarith
  refine ⟨hvn1, ?_⟩
  have hceq : c = ⇑(hQ.eigenvectorBasis i) := by
    funext k; simp [c]
  have heig : (Yᴴ * Y) *ᵥ c = (hQ.eigenvalues i : ℂ) • c := by
    rw [hceq, Matrix.IsHermitian.mulVec_eigenvectorBasis]
    rfl
  have hsq : star (Y *ᵥ c) ⬝ᵥ (Y *ᵥ c) = (hQ.eigenvalues i : ℂ) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, heig,
      dotProduct_smul, hc1]
    simp
  have h := dot_self (Y *ᵥ c)
  rw [hsq] at h
  have h2 : vn (Y *ᵥ c) ^ 2 = hQ.eigenvalues i := by exact_mod_cast h.symm
  rw [← h2, Real.sqrt_sq (vn_nonneg _)]

/-- `Re Tr(WY) ≤ ‖W‖ ‖Y‖₁` -/
theorem re_trace_le (W Y : Matrix ι ι ℂ) : (W * Y).trace.re ≤ ‖W‖ * traceNorm Y := by
  set hQ := Matrix.isHermitian_conjTranspose_mul_self Y
  set U := (hQ.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  rw [trace_eq_sum_col U (W * Y) hUU hUU', traceNorm_eq, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  obtain ⟨h1, h2⟩ := col_facts Y i
  set c : ι → ℂ := fun k => U k i
  rw [← Matrix.mulVec_mulVec]
  calc (star c ⬝ᵥ (W *ᵥ (Y *ᵥ c))).re ≤ ‖star c ⬝ᵥ (W *ᵥ (Y *ᵥ c))‖ := Complex.re_le_norm _
    _ ≤ vn c * vn (W *ᵥ (Y *ᵥ c)) := norm_dot_le _ _
    _ ≤ 1 * (‖W‖ * vn (Y *ᵥ c)) := by
        rw [h1]; exact mul_le_mul_of_nonneg_left (vn_mulVec W _) zero_le_one
    _ = ‖W‖ * Real.sqrt (hQ.eigenvalues i) := by rw [h2, one_mul]

theorem norm_diag_le (v : ι → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1) : ‖(Matrix.diagonal v : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  exact pi_norm_le_iff_of_nonneg zero_le_one |>.mpr hv

theorem norm_unitary_le (U : Matrix ι ι ℂ) (hU : star U * U = 1) : ‖U‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self U
  rw [← Matrix.star_eq_conjTranspose, hU] at h
  have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one]
    exact norm_diag_le _ (fun i => by simp)
  have h0 := norm_nonneg U
  nlinarith

/-- a contraction attaining the trace norm -/
theorem exists_dual (Y : Matrix ι ι ℂ) :
    ∃ W : Matrix ι ι ℂ, ‖W‖ ≤ 1 ∧ (W * Y).trace.re = traceNorm Y := by
  set hQ := Matrix.isHermitian_conjTranspose_mul_self Y
  set U := (hQ.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set μ := hQ.eigenvalues
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => (Matrix.posSemidef_conjTranspose_mul_self Y).eigenvalues_nonneg i
  have hD : star U * (Yᴴ * Y) * U = Matrix.diagonal (fun i => (μ i : ℂ)) := by
    have := hQ.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    exact this
  set lam : ι → ℝ := fun i => if μ i = 0 then 0 else 1 / Real.sqrt (μ i) with hlam
  set Λ : Matrix ι ι ℂ := Matrix.diagonal (fun i => (lam i : ℂ)) with hΛ
  refine ⟨U * Λ * star U * Yᴴ, ?_, ?_⟩
  · -- norm bound
    have hWW : (U * Λ * star U * Yᴴ) * (U * Λ * star U * Yᴴ)ᴴ =
        U * Matrix.diagonal (fun i => ((lam i * μ i * lam i : ℝ) : ℂ)) * star U := by
      have hΛh : Λᴴ = Λ := by
        rw [hΛ, Matrix.diagonal_conjTranspose]
        congr 1; funext i; simp
      have hsU : (star U)ᴴ = U := by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hΛh, hsU, ← Matrix.star_eq_conjTranspose]
      calc U * Λ * star U * Yᴴ * (Y * (U * (Λ * star U)))
          = U * Λ * (star U * (Yᴴ * Y) * U) * Λ * star U := by simp only [Matrix.mul_assoc]
        _ = U * Λ * Matrix.diagonal (fun i => (μ i : ℂ)) * Λ * star U := by rw [hD]
        _ = U * Matrix.diagonal (fun i => ((lam i * μ i * lam i : ℝ) : ℂ)) * star U := by
            rw [hΛ, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal, Matrix.mul_assoc U,
              Matrix.diagonal_mul_diagonal]
            congr 3
            funext i
            push_cast; ring
    have hv : ∀ i, ‖((lam i * μ i * lam i : ℝ) : ℂ)‖ ≤ 1 := by
      intro i
      rw [Complex.norm_real, Real.norm_eq_abs]
      simp only [hlam]
      split_ifs with h
      · simp
      · have hpos : 0 < μ i := lt_of_le_of_ne (hμ0 i) (Ne.symm h)
        have hs : Real.sqrt (μ i) * Real.sqrt (μ i) = μ i := Real.mul_self_sqrt (hμ0 i)
        have hs0 : 0 < Real.sqrt (μ i) := Real.sqrt_pos.mpr hpos
        have : 1 / Real.sqrt (μ i) * μ i * (1 / Real.sqrt (μ i)) = 1 := by
          field_simp; linarith
        rw [this]; simp
    have hn : ‖(U * Λ * star U * Yᴴ) * (U * Λ * star U * Yᴴ)ᴴ‖ ≤ 1 := by
      rw [hWW]
      have hsU : star (star U) * star U = 1 := by rw [star_star]; exact hUU'
      calc ‖U * Matrix.diagonal (fun i => ((lam i * μ i * lam i : ℝ) : ℂ)) * star U‖
          ≤ ‖U * Matrix.diagonal (fun i => ((lam i * μ i * lam i : ℝ) : ℂ))‖ * ‖star U‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ (‖U‖ * ‖Matrix.diagonal (fun i => ((lam i * μ i * lam i : ℝ) : ℂ))‖) * ‖star U‖ := by
            gcongr; exact Matrix.l2_opNorm_mul _ _
        _ ≤ (1 * 1) * 1 := by
            gcongr
            · exact norm_unitary_le U hUU
            · exact norm_diag_le _ hv
            · exact norm_unitary_le (star U) hsU
        _ = 1 := by ring
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (U * Λ * star U * Yᴴ)ᴴ
    rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h
    rw [h] at hn
    have h0 := norm_nonneg (U * Λ * star U * Yᴴ)
    nlinarith
  · -- trace identity
    have htr : (U * Λ * star U * Yᴴ * Y).trace = (Λ * (star U * (Yᴴ * Y) * U)).trace := by
      rw [show U * Λ * star U * Yᴴ * Y = U * (Λ * star U * Yᴴ * Y) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      congr 1
      simp only [Matrix.mul_assoc]
    rw [htr, hD, hΛ, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum,
      traceNorm_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    change lam i * μ i = Real.sqrt (μ i)
    simp only [hlam]
    split_ifs with h
    · rw [h, Real.sqrt_zero, zero_mul]
    · have hpos : 0 < μ i := lt_of_le_of_ne (hμ0 i) (Ne.symm h)
      have hs : Real.sqrt (μ i) * Real.sqrt (μ i) = μ i := Real.mul_self_sqrt (hμ0 i)
      have hs0 : 0 < Real.sqrt (μ i) := Real.sqrt_pos.mpr hpos
      field_simp
      linarith

theorem traceNorm_nonneg (Y : Matrix ι ι ℂ) : 0 ≤ traceNorm Y := by
  rw [traceNorm_eq]
  exact Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)

theorem traceNorm_le_of (Y : Matrix ι ι ℂ) (c : ℝ)
    (h : ∀ W : Matrix ι ι ℂ, ‖W‖ ≤ 1 → (W * Y).trace.re ≤ c) : traceNorm Y ≤ c := by
  obtain ⟨W, hW, hWY⟩ := exists_dual Y
  rw [← hWY]; exact h W hW

theorem traceNorm_eq_zero {Y : Matrix ι ι ℂ} (h : traceNorm Y = 0) : Y = 0 := by
  set hQ := Matrix.isHermitian_conjTranspose_mul_self Y
  have hμ0 : ∀ i, 0 ≤ hQ.eigenvalues i := fun i =>
    (Matrix.posSemidef_conjTranspose_mul_self Y).eigenvalues_nonneg i
  rw [traceNorm_eq] at h
  have hall : ∀ i, Real.sqrt (hQ.eigenvalues i) = 0 := by
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Real.sqrt_nonneg (hQ.eigenvalues j))).mp h
    exact this i (Finset.mem_univ i)
  have hz : ∀ i, hQ.eigenvalues i = 0 := by
    intro i
    have := hall i
    rwa [Real.sqrt_eq_zero (hμ0 i)] at this
  have hQ0 : Yᴴ * Y = 0 := by
    rw [hQ.spectral_theorem]
    have : (RCLike.ofReal ∘ hQ.eigenvalues : ι → ℂ) = 0 := by
      funext i; simp [hz i]
    rw [this]
    simp
  exact Matrix.conjTranspose_mul_self_eq_zero.mp hQ0

theorem opNorm_le_of_vn {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ] (M : Matrix κ μ ℂ)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ y, vn (M *ᵥ y) ≤ c * vn y) : ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc (fun x => h (WithLp.ofLp x))

theorem vn_sq {κ : Type*} [Fintype κ] (v : κ → ℂ) : vn v ^ 2 = ∑ k, ‖v k‖ ^ 2 := by
  unfold vn
  rw [EuclideanSpace.norm_sq_eq]
  rfl

theorem star_dot_conjTranspose_mulVec {κ μ : Type*} [Fintype κ] [Fintype μ] (A : Matrix κ μ ℂ)
    (x : μ → ℂ) (v : κ → ℂ) : star x ⬝ᵥ (Aᴴ *ᵥ v) = star (A *ᵥ x) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec]

/-- generalized Kraus duality bound -/
theorem norm_sum_conj_le {κ μ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    [Fintype ν]
    (A B : ν → Matrix κ μ ℂ) (W : Matrix κ κ ℂ) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hA : ∀ x, ∑ a, vn (A a *ᵥ x) ^ 2 ≤ α ^ 2 * vn x ^ 2)
    (hB : ∀ y, ∑ a, vn (B a *ᵥ y) ^ 2 ≤ β ^ 2 * vn y ^ 2) :
    ‖∑ a, (A a)ᴴ * W * B a‖ ≤ ‖W‖ * α * β := by
  apply opNorm_le_of_vn _ _ (by positivity)
  intro y
  set M := ∑ a, (A a)ᴴ * W * B a
  set z := M *ᵥ y
  have hz_expand : z = ∑ a, (A a)ᴴ *ᵥ (W *ᵥ (B a *ᵥ y)) := by
    simp only [z, M, Matrix.sum_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hz : star z ⬝ᵥ z = ∑ a, star (A a *ᵥ z) ⬝ᵥ (W *ᵥ (B a *ᵥ y)) := by
    calc star z ⬝ᵥ z = star z ⬝ᵥ (∑ a, (A a)ᴴ *ᵥ (W *ᵥ (B a *ᵥ y))) := by rw [← hz_expand]
      _ = ∑ a, star (A a *ᵥ z) ⬝ᵥ (W *ᵥ (B a *ᵥ y)) := by
        rw [dotProduct_sum]
        exact Finset.sum_congr rfl (fun a _ => star_dot_conjTranspose_mulVec _ _ _)
  have h1 : vn z ^ 2 ≤ ‖W‖ * (Real.sqrt (∑ a, vn (A a *ᵥ z) ^ 2) * Real.sqrt (∑ a, vn (B a *ᵥ y) ^ 2)) := by
    have e := dot_self z
    rw [hz] at e
    have e2 : vn z ^ 2 = (∑ a, star (A a *ᵥ z) ⬝ᵥ (W *ᵥ (B a *ᵥ y))).re := by
      rw [e, Complex.ofReal_re]
    rw [e2, Complex.re_sum]
    calc ∑ a, (star (A a *ᵥ z) ⬝ᵥ (W *ᵥ (B a *ᵥ y))).re
        ≤ ∑ a, ‖W‖ * (vn (A a *ᵥ z) * vn (B a *ᵥ y)) := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          calc (star (A a *ᵥ z) ⬝ᵥ (W *ᵥ (B a *ᵥ y))).re
              ≤ ‖star (A a *ᵥ z) ⬝ᵥ (W *ᵥ (B a *ᵥ y))‖ := Complex.re_le_norm _
            _ ≤ vn (A a *ᵥ z) * vn (W *ᵥ (B a *ᵥ y)) := norm_dot_le _ _
            _ ≤ vn (A a *ᵥ z) * (‖W‖ * vn (B a *ᵥ y)) :=
                mul_le_mul_of_nonneg_left (vn_mulVec _ _) (vn_nonneg _)
            _ = ‖W‖ * (vn (A a *ᵥ z) * vn (B a *ᵥ y)) := by ring
      _ = ‖W‖ * ∑ a, vn (A a *ᵥ z) * vn (B a *ᵥ y) := by rw [Finset.mul_sum]
      _ ≤ ‖W‖ * (Real.sqrt (∑ a, vn (A a *ᵥ z) ^ 2) * Real.sqrt (∑ a, vn (B a *ᵥ y) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (norm_nonneg _)
  have h2 : Real.sqrt (∑ a, vn (A a *ᵥ z) ^ 2) ≤ α * vn z := by
    rw [Real.sqrt_le_left (mul_nonneg hα (vn_nonneg z))]
    calc ∑ a, vn (A a *ᵥ z) ^ 2 ≤ α ^ 2 * vn z ^ 2 := hA z
      _ = (α * vn z) ^ 2 := by ring
  have h3 : Real.sqrt (∑ a, vn (B a *ᵥ y) ^ 2) ≤ β * vn y := by
    rw [Real.sqrt_le_left (mul_nonneg hβ (vn_nonneg y))]
    calc ∑ a, vn (B a *ᵥ y) ^ 2 ≤ β ^ 2 * vn y ^ 2 := hB y
      _ = (β * vn y) ^ 2 := by ring
  have h4 : vn z ^ 2 ≤ ‖W‖ * ((α * vn z) * (β * vn y)) := by
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact mul_le_mul h2 h3 (Real.sqrt_nonneg _) (by have := vn_nonneg z; positivity)
  have hz0 := vn_nonneg z
  have hy0 := vn_nonneg y
  have hW0 := norm_nonneg W
  rcases eq_or_lt_of_le hz0 with h | h
  · rw [← h]; positivity
  · have : vn z ≤ ‖W‖ * α * β * vn y := by
      have h5 : vn z * vn z ≤ vn z * (‖W‖ * α * β * vn y) := by nlinarith
      exact le_of_mul_le_mul_left h5 h
    exact this

theorem trace_sandwich {κ μ : Type*} [Fintype κ] [Fintype μ] (W : Matrix κ κ ℂ) (C : Matrix κ μ ℂ)
    (Z : Matrix μ μ ℂ) (D : Matrix κ μ ℂ) :
    (W * (C * Z * Dᴴ)).trace = (Dᴴ * W * C * Z).trace := by
  rw [show W * (C * Z * Dᴴ) = (W * C * Z) * Dᴴ by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- contraction of the trace norm under a Kraus-type sum -/
theorem traceNorm_kraus_le {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν]
    (A : ν → Matrix κ ι ℂ) (hA : ∀ x, ∑ a, vn (A a *ᵥ x) ^ 2 ≤ 1 ^ 2 * vn x ^ 2) (Z : Matrix ι ι ℂ) :
    traceNorm (∑ a, A a * Z * (A a)ᴴ) ≤ traceNorm Z := by
  apply traceNorm_le_of
  intro W hW
  have e : (W * ∑ a, A a * Z * (A a)ᴴ).trace = ((∑ a, (A a)ᴴ * W * A a) * Z).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [trace_sandwich]
  rw [e]
  calc ((∑ a, (A a)ᴴ * W * A a) * Z).trace.re ≤ ‖∑ a, (A a)ᴴ * W * A a‖ * traceNorm Z :=
        re_trace_le _ _
    _ ≤ (‖W‖ * 1 * 1) * traceNorm Z := by
        gcongr
        · exact traceNorm_nonneg Z
        · exact norm_sum_conj_le A A W 1 1 zero_le_one zero_le_one hA hA
    _ ≤ traceNorm Z := by
        have := traceNorm_nonneg Z
        nlinarith

/-- difference of two Kraus-type sums -/
theorem traceNorm_kraus_sub_le {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν]
    (C D : ν → Matrix κ ι ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hC : ∀ x, ∑ a, vn (C a *ᵥ x) ^ 2 ≤ 1 ^ 2 * vn x ^ 2)
    (hD : ∀ x, ∑ a, vn (D a *ᵥ x) ^ 2 ≤ 1 ^ 2 * vn x ^ 2)
    (hΔ : ∀ x, ∑ a, vn ((C a - D a) *ᵥ x) ^ 2 ≤ ε ^ 2 * vn x ^ 2) (Z : Matrix ι ι ℂ) :
    traceNorm (∑ a, C a * Z * (C a)ᴴ - ∑ a, D a * Z * (D a)ᴴ) ≤ 2 * ε * traceNorm Z := by
  apply traceNorm_le_of
  intro W hW
  have e : (W * (∑ a, C a * Z * (C a)ᴴ - ∑ a, D a * Z * (D a)ᴴ)).trace =
      ((∑ a, (C a)ᴴ * W * (C a - D a)) * Z).trace + ((∑ a, (C a - D a)ᴴ * W * D a) * Z).trace := by
    rw [← Finset.sum_sub_distrib, Matrix.mul_sum, Matrix.trace_sum, Matrix.sum_mul, Matrix.trace_sum,
      Matrix.sum_mul, Matrix.trace_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have : C a * Z * (C a)ᴴ - D a * Z * (D a)ᴴ = (C a - D a) * Z * (C a)ᴴ + D a * Z * (C a - D a)ᴴ := by
      rw [Matrix.conjTranspose_sub]
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [this, Matrix.mul_add, Matrix.trace_add, trace_sandwich, trace_sandwich]
  rw [e, Complex.add_re]
  have h1 := re_trace_le (∑ a, (C a)ᴴ * W * (C a - D a)) Z
  have h2 := re_trace_le (∑ a, (C a - D a)ᴴ * W * D a) Z
  have n1 : ‖∑ a, (C a)ᴴ * W * (C a - D a)‖ ≤ ‖W‖ * 1 * ε :=
    norm_sum_conj_le C (fun a => C a - D a) W 1 ε zero_le_one hε hC hΔ
  have n2 : ‖∑ a, (C a - D a)ᴴ * W * D a‖ ≤ ‖W‖ * ε * 1 :=
    norm_sum_conj_le (fun a => C a - D a) D W ε 1 hε zero_le_one hΔ hD
  have ht := traceNorm_nonneg Z
  have hW0 := norm_nonneg W
  have m1 : ‖∑ a, (C a)ᴴ * W * (C a - D a)‖ * traceNorm Z ≤ ε * traceNorm Z := by
    apply mul_le_mul_of_nonneg_right _ ht
    nlinarith
  have m2 : ‖∑ a, (C a - D a)ᴴ * W * D a‖ * traceNorm Z ≤ ε * traceNorm Z := by
    apply mul_le_mul_of_nonneg_right _ ht
    nlinarith
  linarith

theorem traceNorm_add_le (X Y : Matrix ι ι ℂ) : traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  apply traceNorm_le_of
  intro W hW
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have h1 := re_trace_le W X
  have h2 := re_trace_le W Y
  have := traceNorm_nonneg X
  have := traceNorm_nonneg Y
  have hW0 := norm_nonneg W
  nlinarith

end TN

namespace L22

open TN
open scoped Matrix.Norms.L2Operator

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

/-- `I_r ⊗ (I ⊗ ⟨a|) E` -/
def tilde (r : ℕ) (E : Matrix (S × A) S ℂ) (a : A) : Matrix (Fin r × S) (Fin r × S) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then E (p.2, a) q.2 else 0

theorem tilde_mulVec (r : ℕ) (E : Matrix (S × A) S ℂ) (a : A) (x : Fin r × S → ℂ) (p : Fin r × S) :
    (tilde r E a *ᵥ x) p = (E *ᵥ fun j => x (p.1, j)) (p.2, a) := by
  simp only [Matrix.mulVec, dotProduct, tilde, Matrix.of_apply, Fintype.sum_prod_type, ite_mul,
    zero_mul]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem tilde_sq (r : ℕ) (E : Matrix (S × A) S ℂ) (x : Fin r × S → ℂ) :
    ∑ a, vn (tilde r E a *ᵥ x) ^ 2 ≤ ‖E‖ ^ 2 * vn x ^ 2 := by
  simp only [vn_sq, tilde_mulVec]
  have h1 : ∀ p1 : Fin r, ∑ ia : S × A, ‖(E *ᵥ fun j => x (p1, j)) ia‖ ^ 2 ≤
      ‖E‖ ^ 2 * ∑ j, ‖x (p1, j)‖ ^ 2 := by
    intro p1
    have h := vn_mulVec E (fun j => x (p1, j))
    have h0 := vn_nonneg (E *ᵥ fun j => x (p1, j))
    have h2 : vn (E *ᵥ fun j => x (p1, j)) ^ 2 ≤ (‖E‖ * vn (fun j => x (p1, j))) ^ 2 := by
      gcongr
    rw [vn_sq, mul_pow, vn_sq] at h2
    exact h2
  calc ∑ a, ∑ p : Fin r × S, ‖(E *ᵥ fun j => x (p.1, j)) (p.2, a)‖ ^ 2
      = ∑ p1 : Fin r, ∑ ia : S × A, ‖(E *ᵥ fun j => x (p1, j)) ia‖ ^ 2 := by
        rw [Finset.sum_comm]
        simp only [Fintype.sum_prod_type]
    _ ≤ ∑ p1 : Fin r, ‖E‖ ^ 2 * ∑ j, ‖x (p1, j)‖ ^ 2 := Finset.sum_le_sum (fun p1 _ => h1 p1)
    _ = ‖E‖ ^ 2 * ∑ p : Fin r × S, ‖x p‖ ^ 2 := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]

theorem tilde_sub (r : ℕ) (E F : Matrix (S × A) S ℂ) (a : A) :
    tilde r E a - tilde r F a = tilde r (E - F) a := by
  ext p q
  simp only [tilde, Matrix.sub_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem idTensor_iso (r : ℕ) (E : Matrix (S × A) S ℂ) (Z : Matrix (Fin r × S) (Fin r × S) ℂ) :
    idTensorSuperop (R := Fin r) (isoChannel E) Z = ∑ a, tilde r E a * Z * (tilde r E a)ᴴ := by
  ext p q
  simp only [idTensorSuperop, isoChannel, ptrace, Matrix.of_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tilde, Matrix.of_apply,
    Fintype.sum_prod_type]
  have hst : ∀ (x : Fin r) (x1 : S), star (if q.1 = x then E (q.2, a) x1 else 0) =
      if q.1 = x then star (E (q.2, a) x1) else 0 := by
    intro x x1; split_ifs <;> simp
  have inner : ∀ (x : Fin r) (x1 : S), (∑ x2 : Fin r, ∑ x3 : S, (if p.1 = x2 then E (p.2, a) x3 else 0) *
      Z (x2, x3) (x, x1)) = ∑ x3 : S, E (p.2, a) x3 * Z (p.1, x3) (x, x1) := by
    intro x x1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x3 _ => ?_)
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have outer : ∀ G : Fin r → S → ℂ, (∑ x : Fin r, ∑ x1 : S, (if q.1 = x then G x x1 else 0)) =
      ∑ x1 : S, G q.1 x1 := by
    intro G
    rw [Finset.sum_eq_single q.1]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp only [inner, hst, mul_ite, mul_zero]
  rw [outer]

theorem norm_isometry_le {κ : Type*} [Fintype κ] [DecidableEq κ] (E : Matrix κ S ℂ) (hE : Eᴴ * E = 1) :
    ‖E‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self E
  rw [hE] at h
  have h1 : ‖(1 : Matrix S S ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one]
    exact norm_diag_le _ (fun i => by simp)
  have h0 := norm_nonneg E
  nlinarith

theorem part4 (EC ED : Matrix (S × A) S ℂ) (hC : ECᴴ * EC = 1) (hD : EDᴴ * ED = 1) :
    dnorm (isoChannel EC - isoChannel ED) ≤ ENNReal.ofReal (2 * opNorm (EC - ED)) := by
  unfold dnorm
  refine iSup_le (fun r => iSup_le (fun _ => iSup_le (fun Z => iSup_le (fun _ => ?_))))
  apply ENNReal.ofReal_le_ofReal
  have hCn := norm_isometry_le EC hC
  have hDn := norm_isometry_le ED hD
  have key : traceNorm (idTensorSuperop (R := Fin r) (isoChannel EC - isoChannel ED) Z) ≤
      2 * ‖EC - ED‖ * traceNorm Z := by
    have e : idTensorSuperop (R := Fin r) (isoChannel EC - isoChannel ED) Z =
        idTensorSuperop (R := Fin r) (isoChannel EC) Z - idTensorSuperop (R := Fin r) (isoChannel ED) Z := by
      ext p q; rfl
    rw [e, idTensor_iso, idTensor_iso]
    apply traceNorm_kraus_sub_le (tilde r EC) (tilde r ED) ‖EC - ED‖ (norm_nonneg _)
    · intro x
      refine (tilde_sq r EC x).trans ?_
      have : ‖EC‖ ^ 2 ≤ 1 ^ 2 := by gcongr
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    · intro x
      refine (tilde_sq r ED x).trans ?_
      have : ‖ED‖ ^ 2 ≤ 1 ^ 2 := by gcongr
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    · intro x
      simp only [tilde_sub]
      exact tilde_sq r (EC - ED) x
  exact div_le_of_le_mul₀ (traceNorm_nonneg Z) (mul_nonneg zero_le_two (norm_nonneg (EC - ED))) key

/-- `I_r ⊗ M` -/
def tildeK (r : ℕ) (M : Matrix S S ℂ) : Matrix (Fin r × S) (Fin r × S) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then M p.2 q.2 else 0

theorem tildeK_mulVec (r : ℕ) (M : Matrix S S ℂ) (x : Fin r × S → ℂ) (p : Fin r × S) :
    (tildeK r M *ᵥ x) p = (M *ᵥ fun j => x (p.1, j)) p.2 := by
  simp only [Matrix.mulVec, dotProduct, tildeK, Matrix.of_apply, Fintype.sum_prod_type, ite_mul,
    zero_mul]
  rw [Finset.sum_eq_single p.1]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem kraus_vn_sq {m : ℕ} (E : Fin m → Matrix S S ℂ) (hE : ∑ j, (E j)ᴴ * E j = 1) (y : S → ℂ) :
    ∑ j, vn (E j *ᵥ y) ^ 2 = vn y ^ 2 := by
  have h : ∀ v : S → ℂ, ((vn v ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := fun v => (dot_self v).symm
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, h y]
  simp only [h]
  have : ∑ j, star (E j *ᵥ y) ⬝ᵥ (E j *ᵥ y) = star y ⬝ᵥ ((∑ j, (E j)ᴴ * E j) *ᵥ y) := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Matrix.mulVec_mulVec, star_dot_conjTranspose_mulVec]
  rw [this, hE, Matrix.one_mulVec]

theorem tildeK_sq (r : ℕ) {m : ℕ} (E : Fin m → Matrix S S ℂ) (hE : ∑ j, (E j)ᴴ * E j = 1)
    (x : Fin r × S → ℂ) : ∑ j, vn (tildeK r (E j) *ᵥ x) ^ 2 ≤ 1 ^ 2 * vn x ^ 2 := by
  rw [one_pow, one_mul]
  simp only [vn_sq, tildeK_mulVec]
  apply le_of_eq
  calc ∑ j, ∑ p : Fin r × S, ‖(E j *ᵥ fun k => x (p.1, k)) p.2‖ ^ 2
      = ∑ p1 : Fin r, ∑ j, ∑ i : S, ‖(E j *ᵥ fun k => x (p1, k)) i‖ ^ 2 := by
        rw [Finset.sum_comm]
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun p1 _ => ?_)
        rw [Finset.sum_comm]
    _ = ∑ p1 : Fin r, ∑ i : S, ‖x (p1, i)‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun p1 _ => ?_)
        have := kraus_vn_sq E hE (fun k => x (p1, k))
        simp only [vn_sq] at this
        exact this
    _ = ∑ p : Fin r × S, ‖x p‖ ^ 2 := by rw [Fintype.sum_prod_type]

theorem idTensor_kraus (r : ℕ) {m : ℕ} (E : Fin m → Matrix S S ℂ) (Z : Matrix (Fin r × S) (Fin r × S) ℂ) :
    idTensorSuperop (R := Fin r) (krausApply E) Z = ∑ j, tildeK r (E j) * Z * (tildeK r (E j))ᴴ := by
  ext p q
  simp only [idTensorSuperop, krausApply, Matrix.of_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tildeK, Matrix.of_apply,
    Fintype.sum_prod_type]
  have hst : ∀ (x : Fin r) (x1 : S), star (if q.1 = x then E j q.2 x1 else 0) =
      if q.1 = x then star (E j q.2 x1) else 0 := by
    intro x x1; split_ifs <;> simp
  have inner : ∀ (x : Fin r) (x1 : S), (∑ x2 : Fin r, ∑ x3 : S, (if p.1 = x2 then E j p.2 x3 else 0) *
      Z (x2, x3) (x, x1)) = ∑ x3 : S, E j p.2 x3 * Z (p.1, x3) (x, x1) := by
    intro x x1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x3 _ => ?_)
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have outer : ∀ G : Fin r → S → ℂ, (∑ x : Fin r, ∑ x1 : S, (if q.1 = x then G x x1 else 0)) =
      ∑ x1 : S, G q.1 x1 := by
    intro G
    rw [Finset.sum_eq_single q.1]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp only [inner, hst, mul_ite, mul_zero]
  rw [outer]

theorem traceNorm_zero (r : ℕ) : traceNorm (0 : Matrix (Fin r × S) (Fin r × S) ℂ) = 0 := by
  simp [traceNorm, cfc_zero]

/-- the telescoping estimate for iterates -/
theorem iterate_bound (r : ℕ) (T1 T2 : Matrix (Fin r × S) (Fin r × S) ℂ → Matrix (Fin r × S) (Fin r × S) ℂ)
    (δ : ℝ) (hδ0 : 0 ≤ δ)
    (c1 : ∀ Y, traceNorm (T1 Y) ≤ traceNorm Y) (c2 : ∀ Y, traceNorm (T2 Y) ≤ traceNorm Y)
    (lin1 : ∀ Y1 Y2, T1 (Y1 - Y2) = T1 Y1 - T1 Y2)
    (hδ : ∀ Y, traceNorm (T1 Y - T2 Y) ≤ δ * traceNorm Y) :
    ∀ m : ℕ, ∀ Y, traceNorm (T1^[m] Y - T2^[m] Y) ≤ m * δ * traceNorm Y := by
  have linm : ∀ m : ℕ, ∀ Y1 Y2, T1^[m] (Y1 - Y2) = T1^[m] Y1 - T1^[m] Y2 := by
    intro m
    induction m with
    | zero => intro Y1 Y2; rfl
    | succ m ih =>
      intro Y1 Y2
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
        lin1, ih]
  have cm : ∀ m : ℕ, ∀ Y, traceNorm (T1^[m] Y) ≤ traceNorm Y := by
    intro m
    induction m with
    | zero => intro Y; rfl
    | succ m ih =>
      intro Y
      rw [Function.iterate_succ_apply]
      exact (ih _).trans (c1 Y)
  intro m
  induction m with
  | zero =>
    intro Y
    simp [traceNorm_zero r]
  | succ m ih =>
    intro Y
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have e : T1^[m] (T1 Y) - T2^[m] (T2 Y) =
        T1^[m] (T1 Y - T2 Y) + (T1^[m] (T2 Y) - T2^[m] (T2 Y)) := by
      rw [linm]; abel
    rw [e]
    have h1 := cm m (T1 Y - T2 Y)
    have h2 := ih (T2 Y)
    have h3 := c2 Y
    have h4 := hδ Y
    have ht := TN.traceNorm_add_le (T1^[m] (T1 Y - T2 Y)) (T1^[m] (T2 Y) - T2^[m] (T2 Y))
    have hm : (0 : ℝ) ≤ m * δ := by positivity
    have h5 : (m : ℝ) * δ * traceNorm (T2 Y) ≤ m * δ * traceNorm Y :=
      mul_le_mul_of_nonneg_left h3 hm
    push_cast
    nlinarith

theorem idTensor_iterate (r : ℕ) (Φ : Superop S S) :
    ∀ m : ℕ, ∀ Z, idTensorSuperop (R := Fin r) (Φ^[m]) Z = (idTensorSuperop (R := Fin r) Φ)^[m] Z := by
  intro m
  induction m with
  | zero => intro Z; ext p q; rfl
  | succ m ih =>
    intro Z
    rw [Function.iterate_succ_apply, ← ih]
    rfl

theorem part5 : ∀ Φ Ψ : Superop S S, IsChannel Φ → IsChannel Ψ → ∀ m : ℕ, 1 ≤ m →
    dnorm (Φ^[m] - Ψ^[m]) ≤ (m : ℝ≥0∞) * dnorm (Φ - Ψ) := by
  intro Φ Ψ hΦ hΨ m hm
  obtain ⟨k1, E1, hE1, hΦE⟩ := hΦ
  obtain ⟨k2, E2, hE2, hΨE⟩ := hΨ
  have hΦeq : Φ = krausApply E1 := funext hΦE
  have hΨeq : Ψ = krausApply E2 := funext hΨE
  by_cases htop : dnorm (Φ - Ψ) = ⊤
  · rw [htop, ENNReal.mul_top (by exact_mod_cast (show m ≠ 0 by omega))]
    exact le_top
  · set δ := (dnorm (Φ - Ψ)).toReal with hδdef
    have hδ0 : 0 ≤ δ := ENNReal.toReal_nonneg
    have hfinal : dnorm (Φ^[m] - Ψ^[m]) ≤ ENNReal.ofReal (m * δ) := by
      have hsup : ∀ (r : ℕ) (hr : 1 ≤ r) (Y : Matrix (Fin r × S) (Fin r × S) ℂ) (hY : Y ≠ 0),
          ENNReal.ofReal (traceNorm (idTensorSuperop (R := Fin r) (Φ - Ψ) Y) / traceNorm Y) ≤
            dnorm (Φ - Ψ) := by
        intro r hr Y hY
        unfold dnorm
        exact le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le Y (le_iSup_of_le hY le_rfl)))
      unfold dnorm
      refine iSup_le (fun r => iSup_le (fun hr => iSup_le (fun Z => iSup_le (fun _ => ?_))))
      apply ENNReal.ofReal_le_ofReal
      set T1 := idTensorSuperop (R := Fin r) Φ with hT1def
      set T2 := idTensorSuperop (R := Fin r) Ψ with hT2def
      have hT1 : ∀ Y, T1 Y = ∑ j, tildeK r (E1 j) * Y * (tildeK r (E1 j))ᴴ := by
        intro Y; rw [hT1def, hΦeq]; exact idTensor_kraus r E1 Y
      have hT2 : ∀ Y, T2 Y = ∑ j, tildeK r (E2 j) * Y * (tildeK r (E2 j))ᴴ := by
        intro Y; rw [hT2def, hΨeq]; exact idTensor_kraus r E2 Y
      have c1 : ∀ Y, traceNorm (T1 Y) ≤ traceNorm Y := by
        intro Y; rw [hT1]; exact traceNorm_kraus_le _ (tildeK_sq r E1 hE1) Y
      have c2 : ∀ Y, traceNorm (T2 Y) ≤ traceNorm Y := by
        intro Y; rw [hT2]; exact traceNorm_kraus_le _ (tildeK_sq r E2 hE2) Y
      have lin : ∀ (K : Fin k1 → Matrix (Fin r × S) (Fin r × S) ℂ) (Y1 Y2 : Matrix (Fin r × S) (Fin r × S) ℂ),
          ∑ j, K j * (Y1 - Y2) * (K j)ᴴ = ∑ j, K j * Y1 * (K j)ᴴ - ∑ j, K j * Y2 * (K j)ᴴ := by
        intro K Y1 Y2
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Matrix.mul_sub, Matrix.sub_mul]
      have lin1 : ∀ Y1 Y2, T1 (Y1 - Y2) = T1 Y1 - T1 Y2 := by
        intro Y1 Y2; rw [hT1, hT1, hT1]; exact lin _ Y1 Y2
      have hzero1 : T1 0 = 0 := by rw [hT1]; simp
      have hzero2 : T2 0 = 0 := by rw [hT2]; simp
      have hδ : ∀ Y, traceNorm (T1 Y - T2 Y) ≤ δ * traceNorm Y := by
        intro Y
        by_cases hY : Y = 0
        · rw [hY, hzero1, hzero2, sub_zero, traceNorm_zero r, mul_zero]
        · have hle := hsup r hr Y hY
          have h2 : traceNorm (idTensorSuperop (R := Fin r) (Φ - Ψ) Y) / traceNorm Y ≤ δ :=
            (ENNReal.ofReal_le_iff_le_toReal htop).mp hle
          have hpos : 0 < traceNorm Y :=
            lt_of_le_of_ne (traceNorm_nonneg Y) (fun h => hY (traceNorm_eq_zero h.symm))
          have e : idTensorSuperop (R := Fin r) (Φ - Ψ) Y = T1 Y - T2 Y := by ext p q; rfl
          rw [e, div_le_iff₀ hpos] at h2
          exact h2
      have key := iterate_bound r T1 T2 δ hδ0 c1 c2 lin1 hδ m Z
      have e : idTensorSuperop (R := Fin r) (Φ^[m] - Ψ^[m]) Z = T1^[m] Z - T2^[m] Z := by
        have h1 := idTensor_iterate r Φ m Z
        have h2 := idTensor_iterate r Ψ m Z
        rw [← h1, ← h2]
        ext p q; rfl
      rw [e]
      exact div_le_of_le_mul₀ (traceNorm_nonneg Z) (by positivity) key
    calc dnorm (Φ^[m] - Ψ^[m]) ≤ ENNReal.ofReal (m * δ) := hfinal
      _ = (m : ℝ≥0∞) * dnorm (Φ - Ψ) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast, hδdef,
          ENNReal.ofReal_toReal htop]

end L22

theorem L22.vacIso_iso {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A] (a₀ : A) :
    (vacIso (S := S) a₀ : Matrix (S × A) S ℂ)ᴴ * (vacIso a₀ : Matrix (S × A) S ℂ) = (1 : Matrix S S ℂ) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vacIso, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (k, a₀)]
  · by_cases h : j = k
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro b _ hb
    simp [hb]
  · simp

theorem L22.iso_of_unitary {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (a₀ : A) (U : Matrix (S × A) (S × A) ℂ) (hU : U ∈ Matrix.unitaryGroup (S × A) ℂ) :
    ((U * (vacIso a₀ : Matrix (S × A) S ℂ) : Matrix (S × A) S ℂ))ᴴ *
      (U * (vacIso a₀ : Matrix (S × A) S ℂ) : Matrix (S × A) S ℂ) = (1 : Matrix S S ℂ) := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, ← Matrix.star_eq_conjTranspose,
    Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul, L22.vacIso_iso]

/-- **Lemma 2.2** (Channel transfer and composition; arXiv:2610.05362, held version
sha256 8f4637ef…, p.11). Let `U_C`, `U_D` be unitaries on system `S` ⊗ auxiliary register `A`,
`E_Cψ := U_C(ψ ⊗ |0⟩_A)`, `E_Dψ := U_D(ψ ⊗ |0⟩_A)`.
(3) The induced channel is `Φ_C(Z) = Tr_A(E_C Z E_C†) = Σ_a K_a Z K_a†` with
`K_a := (I_S ⊗ ⟨a|_A)E_C` and `Σ_a K_a†K_a = I`;
(4) `‖Φ_C − Φ_D‖_⋄ ≤ 2‖E_C − E_D‖` (same environment space);
(5) for any two channels `Φ, Ψ` on a common space and every integer `m ≥ 1`,
`‖Φ^m − Ψ^m‖_⋄ ≤ m‖Φ − Ψ‖_⋄`.

**Formalization Note** "Unitary circuit" is read as any unitary on `S ⊗ A` (a circuit's unitary
is one). Channels are `QAlgorithms.IsChannel` (finite normalized Kraus families = CPTP maps in
finite dimension). `|0⟩_A` is a fixed basis vector `a₀`. -/
theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (a₀ : A) (UC UD : Matrix (S × A) (S × A) ℂ)
    (hUC : UC ∈ Matrix.unitaryGroup (S × A) ℂ) (hUD : UD ∈ Matrix.unitaryGroup (S × A) ℂ) :
    let EC : Matrix (S × A) S ℂ := UC * vacIso a₀
    let ED : Matrix (S × A) S ℂ := UD * vacIso a₀
    let K : A → Matrix S S ℂ := fun a => Matrix.of fun i j => EC (i, a) j
    (∀ Z : Matrix S S ℂ, isoChannel EC Z = ∑ a : A, K a * Z * Matrix.conjTranspose (K a)) ∧
      (∑ a : A, Matrix.conjTranspose (K a) * K a = 1) ∧
      dnorm (isoChannel EC - isoChannel ED) ≤ ENNReal.ofReal (2 * opNorm (EC - ED)) ∧
      (∀ Φ Ψ : Superop S S, IsChannel Φ → IsChannel Ψ → ∀ m : ℕ, 1 ≤ m →
        dnorm (Φ^[m] - Ψ^[m]) ≤ (m : ℝ≥0∞) * dnorm (Φ - Ψ)) 
:= by
  intro EC ED K
  have hC : ECᴴ * EC = 1 := L22.iso_of_unitary a₀ UC hUC
  have hD : EDᴴ * ED = 1 := L22.iso_of_unitary a₀ UD hUD
  refine ⟨?_, ?_, L22.part4 EC ED hC hD, L22.part5⟩
  · intro Z
    ext i j
    simp only [isoChannel, ptrace, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, K]
  · ext j k
    have := congrFun (congrFun hC j) k
    rw [← this]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
