-- Prove2me | solution 1 for LindbladShallow.lemma_A_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:46:30.272725+00:00
-- url     : https://prove2.me/submissions/2b4018b8-f993-46e1-b90f-d577db3d9d55

import Mathlib
import Definitions.hex_7e.hex_b5.Def_LindbladShallow_gen
import Definitions.hex_f3.hex_05.Def_LindbladShallow_lam
import Definitions.hex_92.hex_a9.Def_LindbladShallow_collision
import Theorems.hex_59.hex_c2.Thm_LindbladShallow_lemma_A_1
import Theorems.hex_a8.hex_01.Thm_LindbladShallow_lemma_A_2
import Theorems.hex_8e.hex_69.Thm_LindbladShallow_lemma_A_3
import Theorems.hex_0b.hex_53.Thm_LindbladShallow_lemma_2_2

open scoped Matrix ComplexOrder ENNReal

open LindbladShallow

namespace TN

open QAlgorithms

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

namespace KR

open TN QAlgorithms
open scoped Matrix.Norms.L2Operator

variable {S : Type*} [Fintype S] [DecidableEq S]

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


theorem tildeK_norm_sq (r : ℕ) (M : Matrix S S ℂ) (x : Fin r × S → ℂ) :
    vn (tildeK r M *ᵥ x) ^ 2 ≤ ‖M‖ ^ 2 * vn x ^ 2 := by
  simp only [vn_sq, tildeK_mulVec]
  have h1 : ∀ p1 : Fin r, ∑ i : S, ‖(M *ᵥ fun j => x (p1, j)) i‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ j, ‖x (p1, j)‖ ^ 2 := by
    intro p1
    have h := vn_mulVec M (fun j => x (p1, j))
    have h0 := vn_nonneg (M *ᵥ fun j => x (p1, j))
    have h2 : vn (M *ᵥ fun j => x (p1, j)) ^ 2 ≤ (‖M‖ * vn (fun j => x (p1, j))) ^ 2 := by gcongr
    rw [vn_sq, mul_pow, vn_sq] at h2
    exact h2
  calc ∑ p : Fin r × S, ‖(M *ᵥ fun j => x (p.1, j)) p.2‖ ^ 2
      = ∑ p1 : Fin r, ∑ i : S, ‖(M *ᵥ fun j => x (p1, j)) i‖ ^ 2 := by rw [Fintype.sum_prod_type]
    _ ≤ ∑ p1 : Fin r, ‖M‖ ^ 2 * ∑ j, ‖x (p1, j)‖ ^ 2 := Finset.sum_le_sum (fun p1 _ => h1 p1)
    _ = ‖M‖ ^ 2 * ∑ p : Fin r × S, ‖x p‖ ^ 2 := by rw [← Finset.mul_sum, Fintype.sum_prod_type]

theorem tildeK_sub (r : ℕ) (M N : Matrix S S ℂ) : tildeK r M - tildeK r N = tildeK r (M - N) := by
  ext p q
  simp only [tildeK, Matrix.sub_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem conj_eq_kraus (M : Matrix S S ℂ) : conjSuperop M = krausApply (fun _ : Fin 1 => M) := by
  funext ρ
  simp [conjSuperop, krausApply]

theorem dnorm_conj_sub (C E : Matrix S S ℂ) (hC : Cᴴ * C = 1) (hE : Eᴴ * E = 1) :
    dnorm (conjSuperop C - conjSuperop E) ≤ ENNReal.ofReal (2 * ‖C - E‖) := by
  unfold dnorm
  refine iSup_le (fun r => iSup_le (fun _ => iSup_le (fun Z => iSup_le (fun _ => ?_))))
  apply ENNReal.ofReal_le_ofReal
  have key : traceNorm (idTensorSuperop (R := Fin r) (conjSuperop C - conjSuperop E) Z) ≤
      2 * ‖C - E‖ * traceNorm Z := by
    have e : idTensorSuperop (R := Fin r) (conjSuperop C - conjSuperop E) Z =
        idTensorSuperop (R := Fin r) (conjSuperop C) Z - idTensorSuperop (R := Fin r) (conjSuperop E) Z := by
      ext p q; rfl
    rw [e, conj_eq_kraus, conj_eq_kraus, idTensor_kraus, idTensor_kraus]
    have hKC : ∑ j : Fin 1, ((fun _ : Fin 1 => C) j)ᴴ * (fun _ : Fin 1 => C) j = 1 := by simp [hC]
    have hKE : ∑ j : Fin 1, ((fun _ : Fin 1 => E) j)ᴴ * (fun _ : Fin 1 => E) j = 1 := by simp [hE]
    apply traceNorm_kraus_sub_le (fun j => tildeK r ((fun _ : Fin 1 => C) j))
      (fun j => tildeK r ((fun _ : Fin 1 => E) j)) ‖C - E‖ (norm_nonneg _)
    · exact tildeK_sq r _ hKC
    · exact tildeK_sq r _ hKE
    · intro x
      simp only [tildeK_sub, Finset.univ_unique, Finset.sum_singleton]
      exact tildeK_norm_sq r (C - E) x
  exact div_le_of_le_mul₀ (traceNorm_nonneg Z) (mul_nonneg zero_le_two (norm_nonneg _)) key

end KR

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}

lemma sum_jblock (J : Matrix (Fin d × σ) σ ℂ) :
    ∑ μ, (jblock J μ)ᴴ * jblock J μ = Jᴴ * J := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, jblock,
    Matrix.of_apply, Fintype.sum_prod_type]

lemma vn_le_N1 (J : Matrix (Fin d × σ) σ ℂ) (c : ℝ) (hc : 0 ≤ c) (v : σ → ℂ) :
    vn v ≤ vn ((1 + (c : ℂ) • (Jᴴ * J)) *ᵥ v) := by
  set N := (1 : Matrix σ σ ℂ) + (c : ℂ) • (Jᴴ * J)
  have h1 : star v ⬝ᵥ (N *ᵥ v) = star v ⬝ᵥ v + (c : ℂ) * (star (J *ᵥ v) ⬝ᵥ (J *ᵥ v)) := by
    simp only [N, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, star_dot_conjTranspose_mulVec]
  rw [dot_self, dot_self] at h1
  have h2 : (star v ⬝ᵥ (N *ᵥ v)).re = vn v ^ 2 + c * vn (J *ᵥ v) ^ 2 := by
    rw [h1, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  have h3 : (star v ⬝ᵥ (N *ᵥ v)).re ≤ vn v * vn (N *ᵥ v) :=
    (Complex.re_le_norm _).trans (norm_dot_le _ _)
  have h4 : vn v ^ 2 ≤ vn v * vn (N *ᵥ v) := by
    nlinarith [mul_nonneg hc (sq_nonneg (vn (J *ᵥ v)))]
  have h5 := vn_nonneg v
  have h6 := vn_nonneg (N *ᵥ v)
  rcases eq_or_lt_of_le h5 with h | h
  · rw [← h]; exact h6
  · nlinarith

lemma isUnit_N1 (J : Matrix (Fin d × σ) σ ℂ) (c : ℝ) (hc : 0 ≤ c) :
    IsUnit (1 + (c : ℂ) • (Jᴴ * J)).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have h0 : (1 + (c : ℂ) • (Jᴴ * J)) *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hvw
  have h1 := vn_le_N1 J c hc (v - w)
  rw [h0] at h1
  have h2 : vn (0 : σ → ℂ) = 0 := by unfold vn; simp
  rw [h2] at h1
  have h3 : vn (v - w) = 0 := le_antisymm h1 (vn_nonneg _)
  have h4 : ∑ k, ‖(v - w) k‖ ^ 2 = 0 := by rw [← vn_sq, h3]; ring
  funext k
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖(v - w) i‖)).mp h4 k
    (Finset.mem_univ k)
  have : (v - w) k = 0 := by simpa using h5
  exact sub_eq_zero.mp this

lemma norm_R_le (J : Matrix (Fin d × σ) σ ℂ) (c : ℝ) (hc : 0 ≤ c) :
    ‖(1 + (c : ℂ) • (Jᴴ * J))⁻¹‖ ≤ 1 := by
  refine opNorm_le_of_vn _ 1 zero_le_one fun w => ?_
  have h1 := vn_le_N1 J c hc ((1 + (c : ℂ) • (Jᴴ * J))⁻¹ *ᵥ w)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_N1 J c hc), Matrix.one_mulVec] at h1
  linarith

lemma R_herm (J : Matrix (Fin d × σ) σ ℂ) (c : ℝ) :
    ((1 + (c : ℂ) • (Jᴴ * J))⁻¹)ᴴ = (1 + (c : ℂ) • (Jᴴ * J))⁻¹ := by
  have hH : (1 + (c : ℂ) • (Jᴴ * J)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp
  exact hH.inv.eq

lemma norm_one_sub_R (J : Matrix (Fin d × σ) σ ℂ) (c : ℝ) (hc : 0 ≤ c) :
    ‖1 - (1 + (c : ℂ) • (Jᴴ * J))⁻¹‖ ≤ c * ‖Jᴴ * J‖ := by
  set N := (1 : Matrix σ σ ℂ) + (c : ℂ) • (Jᴴ * J)
  have hNR : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N (isUnit_N1 J c hc)
  have e : (1 : Matrix σ σ ℂ) - N⁻¹ = ((c : ℂ) • (Jᴴ * J)) * N⁻¹ := by
    calc (1 : Matrix σ σ ℂ) - N⁻¹ = N * N⁻¹ - N⁻¹ := by rw [hNR]
      _ = ((c : ℂ) • (Jᴴ * J)) * N⁻¹ := by
        simp only [N, Matrix.add_mul, Matrix.one_mul]; abel
  rw [e]
  calc ‖((c : ℂ) • (Jᴴ * J)) * N⁻¹‖ ≤ ‖(c : ℂ) • (Jᴴ * J)‖ * ‖N⁻¹‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖(c : ℂ) • (Jᴴ * J)‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_R_le J c hc) (norm_nonneg _)
    _ = c * ‖Jᴴ * J‖ := by
        rw [mul_one, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]

end A1

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator

section Cay
variable {T : Type*} [Fintype T] [DecidableEq T]

lemma vn_eq_zero {κ : Type*} [Fintype κ] (v : κ → ℂ) (h : vn v = 0) : v = 0 := by
  have h2 : ∑ k, ‖v k‖ ^ 2 = 0 := by rw [← vn_sq, h]; ring
  funext k
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖v i‖)).mp h2 k
    (Finset.mem_univ k)
  simpa using h3

lemma vn_le_cayley_den (A : Matrix T T ℂ) (hA : A.IsHermitian) (v : T → ℂ) :
    vn v ≤ vn ((1 + (Complex.I / 2) • A) *ᵥ v) := by
  set N : Matrix T T ℂ := 1 + (Complex.I / 2) • A with hN
  have hNN : Nᴴ * N = 1 + ((1 / 4 : ℝ) : ℂ) • (Aᴴ * A) := by
    rw [hN, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hA.eq]
    have hc : star (Complex.I / 2) = -(Complex.I / 2) := by
      simp [Complex.ext_iff]; norm_num
    rw [hc, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hI : Complex.I / 2 * -(Complex.I / 2) = ((1 / 4 : ℝ) : ℂ) := by
      push_cast
      rw [show Complex.I / 2 * -(Complex.I / 2) = -(Complex.I * Complex.I) / 4 by ring,
        Complex.I_mul_I]
      ring
    rw [hI, neg_smul]
    abel
  have h1 : star (N *ᵥ v) ⬝ᵥ (N *ᵥ v) = star v ⬝ᵥ v +
      ((1 / 4 : ℝ) : ℂ) * (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := by
    rw [← star_dot_conjTranspose_mulVec, Matrix.mulVec_mulVec, hNN, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      ← Matrix.mulVec_mulVec, star_dot_conjTranspose_mulVec, smul_eq_mul]
  rw [dot_self, dot_self, dot_self] at h1
  have h2 : vn (N *ᵥ v) ^ 2 = vn v ^ 2 + (1 / 4) * vn (A *ᵥ v) ^ 2 := by
    have := h1
    exact_mod_cast this
  have h3 : vn v ^ 2 ≤ vn (N *ᵥ v) ^ 2 := by
    rw [h2]; nlinarith [sq_nonneg (vn (A *ᵥ v))]
  exact (pow_le_pow_iff_left₀ (vn_nonneg v) (vn_nonneg _) two_ne_zero).mp h3

lemma isUnit_cayley_den (A : Matrix T T ℂ) (hA : A.IsHermitian) :
    IsUnit (1 + (Complex.I / 2) • A).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have h0 : (1 + (Complex.I / 2) • A) *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub]
    exact sub_eq_zero.mpr hvw
  have h1 := vn_le_cayley_den A hA (v - w)
  rw [h0] at h1
  have h2 : vn (0 : T → ℂ) = 0 := by unfold vn; simp
  rw [h2] at h1
  have h3 : vn (v - w) = 0 := le_antisymm h1 (vn_nonneg _)
  exact sub_eq_zero.mp (vn_eq_zero _ h3)

end Cay

section Occ
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}

lemma occ_zero : occ (0 : Fin (d + 1)) = none := rfl

lemma occ_succ (k : Fin d) : occ k.succ = some k := rfl

lemma gJ_isHermitian (J : Matrix (Fin d × σ) σ ℂ) : (gJ J).IsHermitian := by
  ext ⟨i, μ⟩ ⟨j, ν⟩
  simp only [Matrix.conjTranspose_apply, gJ, Matrix.of_apply]
  cases μ using Fin.cases <;> cases ν using Fin.cases <;> simp [occ_zero, occ_succ]

end Occ

end A1

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}

/-- `R_h = (I + hA_J/4)⁻¹`. -/
noncomputable def Rm (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) : Matrix σ σ ℂ :=
  (1 + ((h / 4 : ℝ) : ℂ) • (Jᴴ * J))⁻¹

/-- The coefficient `−i√h/2`. -/
noncomputable def cq (h : ℝ) : ℂ := -(Complex.I * ((Real.sqrt h : ℝ) : ℂ) / 2)

/-- The vacuum column of `(I + i√h G_J/2)⁻¹`. -/
noncomputable def Cand (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) : Matrix (σ × Fin (d + 1)) σ ℂ :=
  Matrix.of fun p j => Fin.cases (motive := fun _ => ℂ) (Rm J h p.1 j)
    (fun μ => cq h * (jblock J μ * Rm J h) p.1 j) p.2

lemma Cand_zero (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (i j : σ) :
    Cand J h (i, 0) j = Rm J h i j := by
  simp [Cand]

lemma Cand_succ (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (i j : σ) (μ : Fin d) :
    Cand J h (i, μ.succ) j = cq h * (jblock J μ * Rm J h) i j := by
  simp [Cand]

lemma gJ_mul_Cand_zero (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (i j : σ) :
    (gJ J * Cand J h) (i, 0) j = cq h * ((Jᴴ * J) * Rm J h) i j := by
  rw [← sum_jblock, Matrix.sum_mul]
  simp only [Matrix.mul_assoc]
  rw [Matrix.sum_apply, Finset.mul_sum]
  have hL : (gJ J * Cand J h) (i, 0) j =
      ∑ l : σ, ∑ k : Fin d, star (J (k, l) i) * (cq h * (jblock J k * Rm J h) l j) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fin.sum_univ_succ, Cand_zero]
    simp only [Cand_succ, gJ, Matrix.of_apply, occ_zero, occ_succ, zero_mul, zero_add]
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.conjTranspose_apply, jblock, Matrix.of_apply]
  ring

lemma gJ_mul_Cand_succ (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (i j : σ) (μ : Fin d) :
    (gJ J * Cand J h) (i, μ.succ) j = (jblock J μ * Rm J h) i j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, Cand_zero, Cand_succ]
  simp only [gJ, Matrix.of_apply, occ_zero, occ_succ, zero_mul, Finset.sum_const_zero,
    add_zero, jblock]

lemma N_mul_Cand (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) :
    (1 + (Complex.I / 2) • (((Real.sqrt h : ℝ) : ℂ) • gJ J)) * Cand J h =
      vacIso (S := σ) (0 : Fin (d + 1)) := by
  have hu := isUnit_N1 J (h / 4) (by linarith)
  have hR := Matrix.mul_nonsing_inv (1 + ((h / 4 : ℝ) : ℂ) • (Jᴴ * J)) hu
  have hcoef : Complex.I / 2 * (((Real.sqrt h : ℝ) : ℂ) * cq h) = ((h / 4 : ℝ) : ℂ) := by
    unfold cq
    have hs : ((Real.sqrt h : ℝ) : ℂ) * ((Real.sqrt h : ℝ) : ℂ) = (h : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hh]
    have : Complex.I / 2 * (((Real.sqrt h : ℝ) : ℂ) * -(Complex.I * ((Real.sqrt h : ℝ) : ℂ) / 2))
        = -(Complex.I * Complex.I) * (((Real.sqrt h : ℝ) : ℂ) * ((Real.sqrt h : ℝ) : ℂ)) / 4 := by
      ring
    rw [this, hs, Complex.I_mul_I]
    push_cast
    ring
  ext ⟨i, ν⟩ j
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  cases ν using Fin.cases with
  | zero =>
    rw [Cand_zero, gJ_mul_Cand_zero, ← mul_assoc, ← mul_assoc, mul_assoc (Complex.I / 2), hcoef]
    have e := congrFun (congrFun hR i) j
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] at e
    unfold Rm
    rw [e]
    simp [vacIso, Matrix.one_apply]
  | succ μ =>
    rw [Cand_succ, gJ_mul_Cand_succ]
    have : vacIso (S := σ) (0 : Fin (d + 1)) (i, μ.succ) j = 0 := by
      simp [vacIso, Fin.succ_ne_zero]
    rw [this]
    unfold cq
    ring

lemma cayleyJ_eq (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) :
    cayleyJ h J * vacIso (S := σ) (0 : Fin (d + 1)) =
      (2 : ℂ) • Cand J h - vacIso (S := σ) (0 : Fin (d + 1)) := by
  set A : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ := ((Real.sqrt h : ℝ) : ℂ) • gJ J with hA
  have hAH : A.IsHermitian := by
    rw [hA, Matrix.IsHermitian, Matrix.conjTranspose_smul, (gJ_isHermitian J).eq]
    simp
  set N : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ := 1 + (Complex.I / 2) • A with hN
  have hu := isUnit_cayley_den A hAH
  have hNB : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N hu
  have hBN : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul N hu
  have hW : cayleyJ h J = (2 : ℂ) • N⁻¹ - 1 := by
    show cayley A = _
    unfold cayley
    have : (1 : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ) - (Complex.I / 2) • A =
        (2 : ℂ) • 1 - N := by
      rw [hN, two_smul]; abel
    rw [this, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hNB]
  have hC : N⁻¹ * vacIso (S := σ) (0 : Fin (d + 1)) = Cand J h := by
    rw [← N_mul_Cand J h hh, ← Matrix.mul_assoc, hBN, Matrix.one_mul]
  rw [hW, Matrix.sub_mul, Matrix.smul_mul, hC, Matrix.one_mul]

end A1

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}

/-- `Tr_A(E Z E†) = Σ_a K_a Z K_a†` with `K_a = (I ⊗ ⟨a|)E`. -/
lemma isoChannel_eq_kraus {A : Type*} [Fintype A] (E : Matrix (σ × A) σ ℂ) (Z : Matrix σ σ ℂ) :
    isoChannel E Z = ∑ a : A, (Matrix.of fun i k => E (i, a) k) * Z *
      (Matrix.of fun i k => E (i, a) k)ᴴ := by
  ext i j
  simp only [isoChannel, ptrace, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]

/-- The vacuum Kraus operator `K₀ = 2R_h − I`. -/
noncomputable def K0 (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) : Matrix σ σ ℂ := (2 : ℂ) • Rm J h - 1

/-- The jump Kraus operators `K_µ = −i√h L_µ R_h`. -/
noncomputable def Kμ (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (μ : Fin d) : Matrix σ σ ℂ :=
  (2 * cq h) • (jblock J μ * Rm J h)

lemma reducedJ_eq (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) (Z : Matrix σ σ ℂ) :
    reducedJ h J Z = K0 J h * Z * (K0 J h)ᴴ + ∑ μ, Kμ J h μ * Z * (Kμ J h μ)ᴴ := by
  have hdef : reducedJ h J Z = isoChannel (cayleyJ h J * vacIso (S := σ) (0 : Fin (d + 1))) Z := rfl
  rw [hdef, cayleyJ_eq J h hh, isoChannel_eq_kraus, Fin.sum_univ_succ]
  have h0 : (Matrix.of fun i k => ((2 : ℂ) • Cand J h - vacIso (S := σ) (0 : Fin (d + 1))) (i, 0) k)
      = K0 J h := by
    ext i k
    simp [K0, Cand_zero, vacIso, Matrix.one_apply]
  have hs : ∀ μ : Fin d, (Matrix.of fun i k =>
      ((2 : ℂ) • Cand J h - vacIso (S := σ) (0 : Fin (d + 1))) (i, μ.succ) k) = Kμ J h μ := by
    intro μ
    ext i k
    simp [Kμ, Cand_succ, vacIso, Fin.succ_ne_zero, mul_assoc]
  rw [h0]
  simp only [hs]

lemma Rm_mul (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) :
    Rm J h * (1 + ((h / 4 : ℝ) : ℂ) • (Jᴴ * J)) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_N1 J (h / 4) (by linarith))

lemma mul_Rm (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) :
    (1 + ((h / 4 : ℝ) : ℂ) • (Jᴴ * J)) * Rm J h = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_N1 J (h / 4) (by linarith))

lemma jumpSup_apply (L Y : Matrix σ σ ℂ) :
    jumpSup L Y = L * Y * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * Y + Y * (Lᴴ * L)) := by
  simp only [jumpSup, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, LinearMap.smul_apply, LinearMap.add_apply]
  simp only [Matrix.mul_assoc]

lemma dissJ_apply (J : Matrix (Fin d × σ) σ ℂ) (Y : Matrix σ σ ℂ) :
    dissJ J Y = ∑ μ, jblock J μ * Y * (jblock J μ)ᴴ -
      (1 / 2 : ℂ) • ((Jᴴ * J) * Y + Y * (Jᴴ * J)) := by
  rw [dissJ, LinearMap.sum_apply]
  simp only [jumpSup_apply]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, ← Matrix.sum_mul,
    ← Matrix.mul_sum, sum_jblock]

/-- **Eq. (57)**: `Φ_{J,h} = id + h 𝒟_J S_{R_h}`. -/
theorem part1 (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) (Z : Matrix σ σ ℂ) :
    reducedJ h J Z = Z + (h : ℂ) • dissJ J (Rm J h * Z * Rm J h) := by
  rw [reducedJ_eq J h hh, dissJ_apply]
  set R := Rm J h with hRdef
  set A := Jᴴ * J with hAdef
  set Ac : Matrix σ σ ℂ := ((h / 4 : ℝ) : ℂ) • A with hAc
  set Y := R * Z * R with hY
  have hRN : R * (1 + Ac) = 1 := Rm_mul J h hh
  have hNR : (1 + Ac) * R = 1 := mul_Rm J h hh
  have hRH : Rᴴ = R := R_herm J (h / 4)
  have hZ : Z = (1 + Ac) * Y * (1 + Ac) := by
    rw [hY, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hNR, Matrix.one_mul, Matrix.mul_assoc,
      hRN, Matrix.mul_one]
  have hK0H : (K0 J h)ᴴ = K0 J h := by
    simp only [K0, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    rw [← hRdef, hRH]
    congr 1
    simp
  have hK0N : K0 J h * (1 + Ac) = 1 - Ac := by
    simp only [K0, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [← hRdef, hRN, two_smul]; abel
  have hNK0 : (1 + Ac) * K0 J h = 1 - Ac := by
    simp only [K0, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
    rw [← hRdef, hNR, two_smul]; abel
  have hT0 : K0 J h * Z * (K0 J h)ᴴ = (1 - Ac) * Y * (1 - Ac) := by
    rw [hK0H]
    conv_lhs => rw [hZ]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hK0N, Matrix.mul_assoc, Matrix.mul_assoc,
      hNK0, ← Matrix.mul_assoc]
  have hcq : (2 * cq h) * star (2 * cq h) = (h : ℂ) := by
    unfold cq
    have hs : ((Real.sqrt h : ℝ) : ℂ) * ((Real.sqrt h : ℝ) : ℂ) = (h : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hh]
    have e1 : star (2 * -(Complex.I * ((Real.sqrt h : ℝ) : ℂ) / 2)) =
        Complex.I * ((Real.sqrt h : ℝ) : ℂ) := by
      simp [Complex.conj_ofReal]
      ring
    rw [e1]
    have e2 : 2 * -(Complex.I * ((Real.sqrt h : ℝ) : ℂ) / 2) * (Complex.I * ((Real.sqrt h : ℝ) : ℂ))
        = -(Complex.I * Complex.I) * (((Real.sqrt h : ℝ) : ℂ) * ((Real.sqrt h : ℝ) : ℂ)) := by ring
    rw [e2, hs, Complex.I_mul_I]
    ring
  have hTμ : ∀ μ, Kμ J h μ * Z * (Kμ J h μ)ᴴ = (h : ℂ) • (jblock J μ * Y * (jblock J μ)ᴴ) := by
    intro μ
    simp only [Kμ, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    rw [← hRdef, hRH, mul_comm (star (2 * cq h)), ← mul_assoc, ← mul_assoc, hcq]
    simp only [hY, Matrix.mul_assoc]
  simp only [hTμ, hT0]
  rw [← Finset.smul_sum]
  conv_rhs => rw [hZ]
  have hAc2 : (h : ℂ) • ((1 / 2 : ℂ) • (A * Y + Y * A)) = (2 : ℂ) • (Ac * Y + Y * Ac) := by
    rw [hAc, smul_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_smul]
    congr 1
    push_cast
    ring
  rw [smul_sub, hAc2]
  have expand : (1 + Ac) * Y * (1 + Ac) - (2 : ℂ) • (Ac * Y + Y * Ac) =
      (1 - Ac) * Y * (1 - Ac) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, two_smul]
    abel
  rw [← expand]
  abel

end A1

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}

/-- The block `(p₁, q₁)` of a reference-extended matrix. -/
def blk {r : ℕ} (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) (a b : Fin r) : Matrix σ σ ℂ :=
  Matrix.of fun i i' => W (a, i) (b, i')

lemma tildeK_mul_apply {r : ℕ} (M : Matrix σ σ ℂ) (W : Matrix (Fin r × σ) (Fin r × σ) ℂ)
    (p q : Fin r × σ) : (tildeK r M * W) p q = (M * blk W p.1 q.1) p.2 q.2 := by
  obtain ⟨a, i⟩ := p
  obtain ⟨b, k⟩ := q
  simp only [Matrix.mul_apply, tildeK, blk, Matrix.of_apply, Fintype.sum_prod_type, ite_mul,
    zero_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hx; simp [Ne.symm hx]
  · simp

lemma mul_tildeK_apply {r : ℕ} (M : Matrix σ σ ℂ) (W : Matrix (Fin r × σ) (Fin r × σ) ℂ)
    (p q : Fin r × σ) : (W * tildeK r M) p q = (blk W p.1 q.1 * M) p.2 q.2 := by
  obtain ⟨a, i⟩ := p
  obtain ⟨b, k⟩ := q
  simp only [Matrix.mul_apply, tildeK, blk, Matrix.of_apply, Fintype.sum_prod_type, mul_ite,
    mul_zero]
  rw [Finset.sum_eq_single b]
  · simp
  · intro x _ hx; simp [hx]
  · simp

lemma sandwich_apply {r : ℕ} (M N : Matrix σ σ ℂ) (W : Matrix (Fin r × σ) (Fin r × σ) ℂ)
    (p q : Fin r × σ) :
    (tildeK r M * W * tildeK r N) p q = (M * blk W p.1 q.1 * N) p.2 q.2 := by
  rw [mul_tildeK_apply]
  have : blk (tildeK r M * W) p.1 q.1 = M * blk W p.1 q.1 := by
    ext i i'
    simp only [blk, Matrix.of_apply]
    rw [tildeK_mul_apply]
    rfl
  rw [this]

lemma tildeK_conjTranspose {r : ℕ} (M : Matrix σ σ ℂ) : (tildeK r M)ᴴ = tildeK r Mᴴ := by
  ext p q
  simp only [Matrix.conjTranspose_apply, tildeK, Matrix.of_apply]
  by_cases h : p.1 = q.1
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

lemma tildeK_one {r : ℕ} : tildeK r (1 : Matrix σ σ ℂ) = 1 := by
  ext p q
  simp only [tildeK, Matrix.of_apply, Matrix.one_apply]
  by_cases h : p.1 = q.1
  · rw [if_pos h]
    by_cases h2 : p.2 = q.2
    · rw [if_pos h2, if_pos (Prod.ext h h2)]
    · rw [if_neg h2, if_neg (fun e => h2 (congrArg Prod.snd e))]
  · rw [if_neg h, if_neg (fun e => h (congrArg Prod.fst e))]

lemma norm_tildeK_le {r : ℕ} (M : Matrix σ σ ℂ) : ‖tildeK r M‖ ≤ ‖M‖ := by
  refine opNorm_le_of_vn _ _ (norm_nonneg _) fun x => ?_
  have h := tildeK_norm_sq r M x
  have h0 := vn_nonneg (tildeK r M *ᵥ x)
  have h1 : 0 ≤ ‖M‖ * vn x := mul_nonneg (norm_nonneg _) (vn_nonneg _)
  rw [← mul_pow] at h
  exact (pow_le_pow_iff_left₀ h0 h1 two_ne_zero).mp h

/-- The reference extension of the dissipator. -/
noncomputable def dT (r : ℕ) (J : Matrix (Fin d × σ) σ ℂ) (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    Matrix (Fin r × σ) (Fin r × σ) ℂ :=
  ∑ μ, tildeK r (jblock J μ) * W * tildeK r (jblock J μ)ᴴ -
    (1 / 2 : ℂ) • (tildeK r (Jᴴ * J) * W * tildeK r 1 + tildeK r 1 * W * tildeK r (Jᴴ * J))

lemma idTensor_dissJ (r : ℕ) (J : Matrix (Fin d × σ) σ ℂ) (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    idTensorSuperop (R := Fin r) (dissJ J) W = dT r J W := by
  ext p q
  simp only [idTensorSuperop, Matrix.of_apply, dissJ_apply, dT, Matrix.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.add_apply, sandwich_apply, Matrix.mul_one, Matrix.one_mul]
  rfl

/-- `id_r ⊗ (Z ↦ M Z N)` is `W ↦ M̃ W Ñ`. -/
lemma idTensor_sandwich (r : ℕ) (M N : Matrix σ σ ℂ) (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    idTensorSuperop (R := Fin r) (fun Y => M * Y * N) W = tildeK r M * W * tildeK r N := by
  ext p q
  rw [sandwich_apply]
  rfl

end A1

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator

section TNB
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma traceNorm_smul_le (c : ℂ) (X : Matrix ι ι ℂ) : traceNorm (c • X) ≤ ‖c‖ * traceNorm X := by
  apply traceNorm_le_of
  intro W hW
  rw [Matrix.mul_smul, ← Matrix.smul_mul]
  refine (re_trace_le _ _).trans ?_
  rw [norm_smul]
  have := traceNorm_nonneg X
  have hc := norm_nonneg c
  have h2 : ‖c‖ * ‖W‖ ≤ ‖c‖ := by nlinarith
  exact mul_le_mul_of_nonneg_right h2 this

lemma traceNorm_mul_left_le (M X : Matrix ι ι ℂ) : traceNorm (M * X) ≤ ‖M‖ * traceNorm X := by
  apply traceNorm_le_of
  intro W hW
  rw [← Matrix.mul_assoc]
  refine (re_trace_le _ _).trans ?_
  have h1 := Matrix.l2_opNorm_mul W M
  have := traceNorm_nonneg X
  have hM := norm_nonneg M
  have h2 : ‖W * M‖ ≤ ‖M‖ := h1.trans (by nlinarith [norm_nonneg W])
  exact mul_le_mul_of_nonneg_right h2 this

lemma traceNorm_mul_right_le (X M : Matrix ι ι ℂ) : traceNorm (X * M) ≤ ‖M‖ * traceNorm X := by
  apply traceNorm_le_of
  intro W hW
  have e : (W * (X * M)).trace = ((M * W) * X).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [e]
  refine (re_trace_le _ _).trans ?_
  have h1 := Matrix.l2_opNorm_mul M W
  have := traceNorm_nonneg X
  have hM := norm_nonneg M
  have h2 : ‖M * W‖ ≤ ‖M‖ := h1.trans (by nlinarith [norm_nonneg W])
  exact mul_le_mul_of_nonneg_right h2 this

lemma traceNorm_neg (X : Matrix ι ι ℂ) : traceNorm (-X) ≤ traceNorm X := by
  have := traceNorm_smul_le (-1 : ℂ) X
  simpa using this

lemma traceNorm_sub_le (X Y : Matrix ι ι ℂ) : traceNorm (X - Y) ≤ traceNorm X + traceNorm Y := by
  rw [sub_eq_add_neg]
  exact (traceNorm_add_le _ _).trans (add_le_add (le_refl _) (traceNorm_neg Y))

/-- Kraus-type bound with a general operator bound. -/
lemma traceNorm_kraus_gen {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν]
    (A : ν → Matrix κ ι ℂ) (α : ℝ) (hα : 0 ≤ α) (hA : ∀ x, ∑ a, vn (A a *ᵥ x) ^ 2 ≤ α ^ 2 * vn x ^ 2)
    (Z : Matrix ι ι ℂ) : traceNorm (∑ a, A a * Z * (A a)ᴴ) ≤ α ^ 2 * traceNorm Z := by
  apply traceNorm_le_of
  intro W hW
  have e : (W * ∑ a, A a * Z * (A a)ᴴ).trace = ((∑ a, (A a)ᴴ * W * A a) * Z).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [trace_sandwich]
  rw [e]
  refine (re_trace_le _ _).trans ?_
  have n1 := norm_sum_conj_le A A W α α hα hα hA hA
  have := traceNorm_nonneg Z
  have hW0 := norm_nonneg W
  have h2 : ‖∑ a, (A a)ᴴ * W * A a‖ ≤ α ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right h2 this

end TNB

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}

lemma vn_sum_jblock (J : Matrix (Fin d × σ) σ ℂ) (y : σ → ℂ) :
    ∑ μ, vn (jblock J μ *ᵥ y) ^ 2 = vn (J *ᵥ y) ^ 2 := by
  simp only [vn_sq]
  rw [Fintype.sum_prod_type]
  rfl

lemma vn_sum_tildeK (r : ℕ) (J : Matrix (Fin d × σ) σ ℂ) (x : Fin r × σ → ℂ) :
    ∑ μ, vn (tildeK r (jblock J μ) *ᵥ x) ^ 2 ≤ ‖J‖ ^ 2 * vn x ^ 2 := by
  simp only [vn_sq, tildeK_mulVec]
  have h1 : ∀ μ, ∑ p : Fin r × σ, ‖(jblock J μ *ᵥ fun j => x (p.1, j)) p.2‖ ^ 2 =
      ∑ a : Fin r, vn (jblock J μ *ᵥ fun j => x (a, j)) ^ 2 := by
    intro μ
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [vn_sq]
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ a : Fin r, ∑ μ, vn (jblock J μ *ᵥ fun j => x (a, j)) ^ 2 ≤
      ‖J‖ ^ 2 * vn (fun j => x (a, j)) ^ 2 := by
    intro a
    rw [vn_sum_jblock]
    have := vn_mulVec J (fun j => x (a, j))
    have h0 := vn_nonneg (J *ᵥ fun j => x (a, j))
    have h3 := pow_le_pow_left₀ h0 this 2
    rw [mul_pow] at h3
    exact h3
  calc ∑ a : Fin r, ∑ μ, vn (jblock J μ *ᵥ fun j => x (a, j)) ^ 2
      ≤ ∑ a : Fin r, ‖J‖ ^ 2 * vn (fun j => x (a, j)) ^ 2 := Finset.sum_le_sum fun a _ => h2 a
    _ = ‖J‖ ^ 2 * ∑ p : Fin r × σ, ‖x p‖ ^ 2 := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [vn_sq]

/-- `‖id_r ⊗ 𝒟_J‖_{1→1} ≤ 2 a_J`. -/
lemma traceNorm_dT_le (r : ℕ) (J : Matrix (Fin d × σ) σ ℂ) (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    traceNorm (dT r J W) ≤ 2 * ‖Jᴴ * J‖ * traceNorm W := by
  have hJ : ‖Jᴴ * J‖ = ‖J‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose_mul_self]; ring
  have hW := traceNorm_nonneg W
  have h1 : traceNorm (∑ μ, tildeK r (jblock J μ) * W * tildeK r (jblock J μ)ᴴ) ≤
      ‖J‖ ^ 2 * traceNorm W := by
    have := traceNorm_kraus_gen (fun μ => tildeK r (jblock J μ)) ‖J‖ (norm_nonneg _)
      (vn_sum_tildeK r J) W
    simpa [tildeK_conjTranspose] using this
  have hA := norm_tildeK_le (r := r) (Jᴴ * J)
  have h2 : traceNorm (tildeK r (Jᴴ * J) * W * tildeK r 1) ≤ ‖Jᴴ * J‖ * traceNorm W := by
    rw [tildeK_one, Matrix.mul_one]
    exact (traceNorm_mul_left_le _ _).trans (mul_le_mul_of_nonneg_right hA hW)
  have h3 : traceNorm (tildeK r 1 * W * tildeK r (Jᴴ * J)) ≤ ‖Jᴴ * J‖ * traceNorm W := by
    rw [tildeK_one, Matrix.one_mul]
    exact (traceNorm_mul_right_le _ _).trans (mul_le_mul_of_nonneg_right hA hW)
  unfold dT
  refine (traceNorm_sub_le _ _).trans ?_
  have h4 := traceNorm_smul_le (1 / 2 : ℂ) (tildeK r (Jᴴ * J) * W * tildeK r 1 +
    tildeK r 1 * W * tildeK r (Jᴴ * J))
  have h5 := traceNorm_add_le (tildeK r (Jᴴ * J) * W * tildeK r 1)
    (tildeK r 1 * W * tildeK r (Jᴴ * J))
  have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hn] at h4
  rw [hJ] at h2 h3 ⊢
  nlinarith

end A1

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator

lemma dnorm_le_of {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ : Superop ι ι) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ r : ℕ, ∀ Z : Matrix (Fin r × ι) (Fin r × ι) ℂ,
      traceNorm (idTensorSuperop (R := Fin r) Φ Z) ≤ c * traceNorm Z) :
    dnorm Φ ≤ ENNReal.ofReal c := by
  unfold dnorm
  refine iSup_le (fun r => iSup_le (fun _ => iSup_le (fun Z => iSup_le (fun _ => ?_))))
  apply ENNReal.ofReal_le_ofReal
  exact div_le_of_le_mul₀ (traceNorm_nonneg Z) hc (h r Z)

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}

lemma traceNorm_S_le (r : ℕ) (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h)
    (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    traceNorm (tildeK r (Rm J h) * W * tildeK r (Rm J h) - W) ≤
      (h / 2 * ‖Jᴴ * J‖) * traceNorm W := by
  set R := Rm J h with hR
  have hRn : ‖R‖ ≤ 1 := norm_R_le J (h / 4) (by linarith)
  have h1R : ‖1 - R‖ ≤ h / 4 * ‖Jᴴ * J‖ := norm_one_sub_R J (h / 4) (by linarith)
  have hT1 : ‖tildeK r R - 1‖ ≤ h / 4 * ‖Jᴴ * J‖ := by
    have e : tildeK r R - 1 = tildeK r (R - 1) := by
      rw [← tildeK_one (r := r), tildeK_sub]
    rw [e]
    refine (norm_tildeK_le _).trans ?_
    rw [norm_sub_rev]; exact h1R
  have hT2 : ‖tildeK r R‖ ≤ 1 := (norm_tildeK_le _).trans hRn
  have e : tildeK r R * W * tildeK r R - W =
      (tildeK r R - 1) * (W * tildeK r R) + W * (tildeK r R - 1) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [e]
  have hW := traceNorm_nonneg W
  have hA := norm_nonneg (Jᴴ * J)
  have a1 : traceNorm ((tildeK r R - 1) * (W * tildeK r R)) ≤ h / 4 * ‖Jᴴ * J‖ * traceNorm W := by
    refine (traceNorm_mul_left_le _ _).trans ?_
    have a2 : traceNorm (W * tildeK r R) ≤ traceNorm W := by
      refine (traceNorm_mul_right_le _ _).trans ?_
      nlinarith
    have hn := norm_nonneg (tildeK r R - 1)
    calc ‖tildeK r R - 1‖ * traceNorm (W * tildeK r R) ≤ ‖tildeK r R - 1‖ * traceNorm W :=
          mul_le_mul_of_nonneg_left a2 hn
      _ ≤ h / 4 * ‖Jᴴ * J‖ * traceNorm W := mul_le_mul_of_nonneg_right hT1 hW
  have a3 : traceNorm (W * (tildeK r R - 1)) ≤ h / 4 * ‖Jᴴ * J‖ * traceNorm W :=
    (traceNorm_mul_right_le _ _).trans (mul_le_mul_of_nonneg_right hT1 hW)
  refine (traceNorm_add_le _ _).trans ?_
  linarith

lemma idTensor_part2 (r : ℕ) (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h)
    (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    idTensorSuperop (R := Fin r) (fun Z => reducedJ h J Z - Z - (h : ℂ) • dissJ J Z) W =
      (h : ℂ) • dT r J (tildeK r (Rm J h) * W * tildeK r (Rm J h) - W) := by
  have hpt : ∀ Y : Matrix σ σ ℂ, reducedJ h J Y - Y - (h : ℂ) • dissJ J Y =
      (h : ℂ) • dissJ J (Rm J h * Y * Rm J h - Y) := by
    intro Y
    rw [part1 J h hh, map_sub, smul_sub]
    abel
  rw [← idTensor_dissJ]
  ext p q
  have hb : (Matrix.of fun i i' =>
      (tildeK r (Rm J h) * W * tildeK r (Rm J h) - W) (p.1, i) (q.1, i')) =
      Rm J h * (Matrix.of fun i i' => W (p.1, i) (q.1, i')) * Rm J h -
        Matrix.of fun i i' => W (p.1, i) (q.1, i') := by
    ext i i'
    simp only [Matrix.sub_apply, Matrix.of_apply]
    rw [sandwich_apply]
    rfl
  simp only [idTensorSuperop, Matrix.of_apply, hpt, Matrix.smul_apply, hb]

lemma part2_bound (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) (r : ℕ)
    (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    traceNorm (idTensorSuperop (R := Fin r)
      (fun Z => reducedJ h J Z - Z - (h : ℂ) • dissJ J Z) W) ≤
      h ^ 2 * ‖Jᴴ * J‖ ^ 2 * traceNorm W := by
  rw [idTensor_part2 r J h hh]
  have hA := norm_nonneg (Jᴴ * J)
  have hW := traceNorm_nonneg W
  have b1 := traceNorm_smul_le (h : ℂ) (dT r J (tildeK r (Rm J h) * W * tildeK r (Rm J h) - W))
  have b2 := traceNorm_dT_le r J (tildeK r (Rm J h) * W * tildeK r (Rm J h) - W)
  have b3 := traceNorm_S_le r J h hh W
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh] at b1
  have b4 : 2 * ‖Jᴴ * J‖ * traceNorm (tildeK r (Rm J h) * W * tildeK r (Rm J h) - W) ≤
      2 * ‖Jᴴ * J‖ * ((h / 2 * ‖Jᴴ * J‖) * traceNorm W) :=
    mul_le_mul_of_nonneg_left b3 (by positivity)
  calc traceNorm ((h : ℂ) • dT r J (tildeK r (Rm J h) * W * tildeK r (Rm J h) - W))
      ≤ h * traceNorm (dT r J (tildeK r (Rm J h) * W * tildeK r (Rm J h) - W)) := b1
    _ ≤ h * (2 * ‖Jᴴ * J‖ * ((h / 2 * ‖Jᴴ * J‖) * traceNorm W)) :=
        mul_le_mul_of_nonneg_left (b2.trans b4) hh
    _ = h ^ 2 * ‖Jᴴ * J‖ ^ 2 * traceNorm W := by ring

/-- **Eq. (58)**. -/
theorem part2 (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) :
    dnorm (fun Z => reducedJ h J Z - Z - (h : ℂ) • dissJ J Z) ≤
      ENNReal.ofReal (h ^ 2 * ‖Jᴴ * J‖ ^ 2) :=
  dnorm_le_of _ _ (by positivity) fun r W => part2_bound J h hh r W

end A1

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator Nat

section BA
variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] [CompleteSpace 𝔹]

lemma norm_pow_le_of (h1 : ‖(1 : 𝔹)‖ ≤ 1) (Y : 𝔹) (n : ℕ) : ‖Y ^ n‖ ≤ ‖Y‖ ^ n := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

lemma real_exp_eq_tsum (t : ℝ) : Real.exp t = ∑' n : ℕ, t ^ n / (n ! : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma real_exp_summable (t : ℝ) : Summable fun n : ℕ => t ^ n / (n ! : ℝ) :=
  NormedSpace.expSeries_div_summable t

lemma norm_term_le (h1 : ‖(1 : 𝔹)‖ ≤ 1) (Y : 𝔹) (n : ℕ) :
    ‖((n ! : ℂ)⁻¹) • Y ^ n‖ ≤ ‖Y‖ ^ n / (n ! : ℝ) := by
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le_of h1 Y n) (by positivity)

lemma norm_exp_le' (h1 : ‖(1 : 𝔹)‖ ≤ 1) (Y : 𝔹) : ‖NormedSpace.exp Y‖ ≤ Real.exp ‖Y‖ := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), real_exp_eq_tsum]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) Y)).trans ?_
  exact Summable.tsum_le_tsum (fun n => norm_term_le h1 Y n)
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) Y) (real_exp_summable _)

lemma norm_exp_sub_le' (h1 : ‖(1 : 𝔹)‖ ≤ 1) (Y : 𝔹) :
    ‖NormedSpace.exp Y - 1 - Y‖ ≤ ‖Y‖ ^ 2 * Real.exp ‖Y‖ := by
  have hs := NormedSpace.expSeries_summable' (𝕂 := ℂ) Y
  have hs1 : Summable fun n : ℕ => ((n + 1)! : ℂ)⁻¹ • Y ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr hs
  have e : NormedSpace.exp Y - 1 - Y = ∑' n : ℕ, (((n + 2)! : ℂ)⁻¹) • Y ^ (n + 2) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    simp only
    rw [hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
    simp
  rw [e, real_exp_eq_tsum, ← tsum_mul_left]
  have hn2 : Summable fun n : ℕ => ‖(((n + 2)! : ℂ)⁻¹) • Y ^ (n + 2)‖ :=
    (summable_nat_add_iff 2).mpr (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) Y)
  refine (norm_tsum_le_tsum_norm hn2).trans ?_
  refine Summable.tsum_le_tsum (fun n => ?_) hn2 ((real_exp_summable _).mul_left _)
  refine (norm_term_le h1 Y (n + 2)).trans ?_
  have hf : (n ! : ℝ) ≤ ((n + 2)! : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
  have hpos : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [pow_add, mul_comm (‖Y‖ ^ n), mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) hpos hf

end BA

end A1

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator

section TVsec
variable (σ : Type*) [Fintype σ] [DecidableEq σ] (r : ℕ)

/-- Reference-extended matrices, normed by the trace norm. -/
def TV : Type _ := Matrix (Fin r × σ) (Fin r × σ) ℂ

instance : AddCommGroup (TV σ r) := inferInstanceAs (AddCommGroup (Matrix (Fin r × σ) (Fin r × σ) ℂ))
instance : Module ℂ (TV σ r) := inferInstanceAs (Module ℂ (Matrix (Fin r × σ) (Fin r × σ) ℂ))
noncomputable instance : Norm (TV σ r) :=
  ⟨fun X => traceNorm (show Matrix (Fin r × σ) (Fin r × σ) ℂ from X)⟩

variable {σ r}

lemma traceNorm_smul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) (X : Matrix ι ι ℂ) :
    traceNorm (c • X) = ‖c‖ * traceNorm X := by
  refine le_antisymm (traceNorm_smul_le c X) ?_
  by_cases hc : c = 0
  · subst hc; simp only [norm_zero, zero_mul]; exact traceNorm_nonneg _
  · have h1 := traceNorm_smul_le c⁻¹ (c • X)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h1
    have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have := traceNorm_nonneg (c • X)
    rw [le_inv_mul_iff₀ hcn] at h1
    exact h1

lemma traceNorm_zero' {ι : Type*} [Fintype ι] [DecidableEq ι] :
    traceNorm (0 : Matrix ι ι ℂ) = 0 := by
  have := traceNorm_smul_eq (0 : ℂ) (0 : Matrix ι ι ℂ)
  simpa using this

variable (σ r) in
lemma tv_core : NormedSpace.Core ℂ (TV σ r) where
  norm_nonneg x := traceNorm_nonneg (show Matrix (Fin r × σ) (Fin r × σ) ℂ from x)
  norm_smul c x := traceNorm_smul_eq c (show Matrix (Fin r × σ) (Fin r × σ) ℂ from x)
  norm_triangle x y := traceNorm_add_le (show Matrix (Fin r × σ) (Fin r × σ) ℂ from x)
    (show Matrix (Fin r × σ) (Fin r × σ) ℂ from y)
  norm_eq_zero_iff x := ⟨fun h => traceNorm_eq_zero h, fun h => by
    subst h; exact traceNorm_zero'⟩

noncomputable instance : NormedAddCommGroup (TV σ r) := NormedAddCommGroup.ofCore (tv_core σ r)
noncomputable instance : NormedSpace ℂ (TV σ r) := NormedSpace.ofCore (tv_core σ r)
instance : FiniteDimensional ℂ (TV σ r) :=
  inferInstanceAs (FiniteDimensional ℂ (Matrix (Fin r × σ) (Fin r × σ) ℂ))
instance : CompleteSpace (TV σ r) := FiniteDimensional.complete ℂ _

lemma tv_norm (X : TV σ r) : ‖X‖ = traceNorm (show Matrix (Fin r × σ) (Fin r × σ) ℂ from X) := rfl

lemma idTensor_add' (L : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) (W1 W2 : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    idTensorSuperop (R := Fin r) L (W1 + W2) =
      idTensorSuperop (R := Fin r) L W1 + idTensorSuperop (R := Fin r) L W2 := by
  ext p q
  have : (Matrix.of fun i i' => (W1 + W2) (p.1, i) (q.1, i')) =
      (Matrix.of fun i i' => W1 (p.1, i) (q.1, i')) + Matrix.of fun i i' => W2 (p.1, i) (q.1, i') := by
    ext i i'; rfl
  show L (Matrix.of fun i i' => (W1 + W2) (p.1, i) (q.1, i')) p.2 q.2 =
    L (Matrix.of fun i i' => W1 (p.1, i) (q.1, i')) p.2 q.2 +
      L (Matrix.of fun i i' => W2 (p.1, i) (q.1, i')) p.2 q.2
  rw [this, map_add]; rfl

lemma idTensor_smul' (L : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) (c : ℂ)
    (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    idTensorSuperop (R := Fin r) L (c • W) = c • idTensorSuperop (R := Fin r) L W := by
  ext p q
  have : (Matrix.of fun i i' => (c • W) (p.1, i) (q.1, i')) =
      c • Matrix.of fun i i' => W (p.1, i) (q.1, i') := by
    ext i i'; rfl
  show L (Matrix.of fun i i' => (c • W) (p.1, i) (q.1, i')) p.2 q.2 =
    c • L (Matrix.of fun i i' => W (p.1, i) (q.1, i')) p.2 q.2
  rw [this, map_smul]; rfl

/-- `id_r ⊗ L` as a linear map of `TV`. -/
noncomputable def idTensorLin (L : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) : TV σ r →ₗ[ℂ] TV σ r where
  toFun W := idTensorSuperop (R := Fin r) L W
  map_add' W1 W2 := idTensor_add' L W1 W2
  map_smul' c W := idTensor_smul' L c W

/-- `id_r ⊗ L` as a continuous linear map of `TV`. -/
noncomputable def iT (L : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) : TV σ r →L[ℂ] TV σ r :=
  LinearMap.toContinuousLinearMap (idTensorLin L)

lemma iT_apply (L : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) (W : TV σ r) :
    iT (r := r) L W = idTensorSuperop (R := Fin r) L W := rfl

lemma iT_add (L1 L2 : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) :
    iT (r := r) (L1 + L2) = iT L1 + iT L2 := by
  ext W p q
  rfl

lemma iT_smul (c : ℂ) (L : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) :
    iT (r := r) (c • L) = c • iT L := by
  ext W p q
  rfl

lemma iT_mul (L1 L2 : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) :
    iT (r := r) (L1 * L2) = iT L1 * iT L2 := by
  ext W p q
  rfl

lemma iT_one : iT (r := r) (1 : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) = 1 := by
  ext W p q
  rfl

lemma iT_pow (L : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) (k : ℕ) : iT (r := r) (L ^ k) = iT L ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, iT_one]
  | succ k ih => rw [pow_succ, pow_succ, iT_mul, ih]

end TVsec

end A1

namespace SEX

theorem exp_summable' {n : Type*} [Fintype n] [DecidableEq n] (x : Matrix n n ℂ) :
    Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • x ^ k) := by
  letI : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  exact NormedSpace.expSeries_summable' (𝕂 := ℂ) x

end SEX

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator

section ExpMap
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {r : ℕ}

/-- `id_r ⊗ e^{tℒ} = e^{t (id_r ⊗ ℒ)}`. -/
lemma iT_supExp (t : ℝ) (L : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ) :
    iT (r := r) (supExp t L) = NormedSpace.exp ((t : ℂ) • iT (r := r) L) := by
  set Φ := LinearMap.toMatrixAlgEquiv (Matrix.stdBasis ℂ σ σ) with hΦ
  let ψ : Matrix (σ × σ) (σ × σ) ℂ →ₗ[ℂ] (TV σ r →L[ℂ] TV σ r) :=
    { toFun := fun M => iT (Φ.symm M)
      map_add' := fun M N => by rw [map_add, iT_add]
      map_smul' := fun c M => by rw [map_smul, iT_smul]; rfl }
  have hψc : Continuous ψ := ψ.continuous_of_finiteDimensional
  let ψc : Matrix (σ × σ) (σ × σ) ℂ →L[ℂ] (TV σ r →L[ℂ] TV σ r) := ⟨ψ, hψc⟩
  have h1 : iT (r := r) (supExp t L) = ψc (NormedSpace.exp ((t : ℂ) • Φ L)) := rfl
  rw [h1, NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  simp only
  rw [ψc.map_tsum (SEX.exp_summable' _)]
  congr 1
  funext k
  show ψ (((k.factorial : ℂ)⁻¹) • ((t : ℂ) • Φ L) ^ k) = _
  rw [map_smul]
  congr 1
  show iT (Φ.symm (((t : ℂ) • Φ L) ^ k)) = _
  rw [map_pow, map_smul, AlgEquiv.symm_apply_apply, iT_pow, iT_smul]

end ExpMap

section Chan
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ} {r : ℕ}

/-- The reduced Cayley channel as a linear map, via Eq. (57). -/
noncomputable def Pl (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) : Matrix σ σ ℂ →ₗ[ℂ] Matrix σ σ ℂ :=
  LinearMap.id + (h : ℂ) • (dissJ J ∘ₗ (LinearMap.mulLeft ℂ (Rm J h) ∘ₗ
    LinearMap.mulRight ℂ (Rm J h)))

lemma Pl_apply (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) (Z : Matrix σ σ ℂ) :
    Pl J h Z = reducedJ h J Z := by
  rw [part1 J h hh]
  simp only [Pl, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Matrix.mul_assoc]

lemma Pl_fun (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) :
    (⇑(Pl J h) : Superop σ σ) = reducedJ h J := funext (Pl_apply J h hh)

/-- The Kraus family of the reduced Cayley channel. -/
noncomputable def KK (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) : Fin (d + 1) → Matrix σ σ ℂ :=
  Fin.cons (K0 J h) (Kμ J h)

lemma KK_zero (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) : KK J h 0 = K0 J h := rfl

lemma KK_succ (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (μ : Fin d) : KK J h μ.succ = Kμ J h μ := rfl

/-- Kraus normalization `K₀†K₀ + Σ_µ K_µ†K_µ = I`. -/
lemma kraus_norm (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) :
    ∑ j : Fin (d + 1), (KK J h j)ᴴ * KK J h j = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [KK_zero, KK_succ]
  set R := Rm J h with hRdef
  have hRH : Rᴴ = R := R_herm J (h / 4)
  have hRN : R * (1 + ((h / 4 : ℝ) : ℂ) • (Jᴴ * J)) = 1 := Rm_mul J h hh
  have hcq : star (2 * cq h) * (2 * cq h) = (h : ℂ) := by
    unfold cq
    have hs : ((Real.sqrt h : ℝ) : ℂ) * ((Real.sqrt h : ℝ) : ℂ) = (h : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hh]
    have e1 : star (2 * -(Complex.I * ((Real.sqrt h : ℝ) : ℂ) / 2)) =
        Complex.I * ((Real.sqrt h : ℝ) : ℂ) := by
      simp [Complex.conj_ofReal]
      ring
    rw [e1]
    have e2 : Complex.I * ((Real.sqrt h : ℝ) : ℂ) * (2 * -(Complex.I * ((Real.sqrt h : ℝ) : ℂ) / 2))
        = -(Complex.I * Complex.I) * (((Real.sqrt h : ℝ) : ℂ) * ((Real.sqrt h : ℝ) : ℂ)) := by ring
    rw [e2, hs, Complex.I_mul_I]
    ring
  have hjump : ∑ μ, (Kμ J h μ)ᴴ * Kμ J h μ = (h : ℂ) • (R * (Jᴴ * J) * R) := by
    have e : ∀ μ, (Kμ J h μ)ᴴ * Kμ J h μ =
        (h : ℂ) • (R * ((jblock J μ)ᴴ * jblock J μ) * R) := by
      intro μ
      simp only [Kμ, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      rw [← hRdef, hRH, mul_comm, hcq]
      simp only [Matrix.mul_assoc]
    rw [Finset.sum_congr rfl fun μ _ => e μ, ← Finset.smul_sum, ← sum_jblock, Matrix.mul_sum,
      Matrix.sum_mul]
  rw [hjump]
  have hK0 : (K0 J h)ᴴ * K0 J h = (4 : ℂ) • (R * R) - (4 : ℂ) • R + 1 := by
    simp only [K0, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    rw [← hRdef, hRH]
    have : star (2 : ℂ) = 2 := by simp
    rw [this]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul]
    norm_num
    abel_nf
    module
  rw [hK0]
  have key : R * R + ((h / 4 : ℝ) : ℂ) • (R * (Jᴴ * J) * R) = R := by
    have e := congrArg (fun M => M * R) hRN
    rw [Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul,
      Matrix.smul_mul] at e
    exact e
  have key4 : (4 : ℂ) • (R * R) + (h : ℂ) • (R * (Jᴴ * J) * R) = (4 : ℂ) • R := by
    have e := congrArg (fun M => (4 : ℂ) • M) key
    simp only [smul_add, smul_smul] at e
    rw [← e]
    congr 2
    push_cast
    ring
  calc (4 : ℂ) • (R * R) - (4 : ℂ) • R + 1 + (h : ℂ) • (R * (Jᴴ * J) * R)
      = ((4 : ℂ) • (R * R) + (h : ℂ) • (R * (Jᴴ * J) * R)) - (4 : ℂ) • R + 1 := by abel
    _ = 1 := by rw [key4]; abel

end Chan

end A1

namespace A1

open TN KR QAlgorithms

section Chernoff
variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] [CompleteSpace 𝔹]

lemma tel_pow_norm (h1 : ‖(1 : 𝔹)‖ ≤ 1) (Q : 𝔹) (hQ : ‖Q‖ ≤ 1) (k : ℕ) : ‖Q ^ k‖ ≤ 1 :=
  (norm_pow_le_of h1 Q k).trans (pow_le_one₀ (norm_nonneg _) hQ)

lemma tel_sub_one (h1 : ‖(1 : 𝔹)‖ ≤ 1) (Q : 𝔹) (hQ : ‖Q‖ ≤ 1) (b : ℝ) (hb : ‖Q - 1‖ ≤ b) (k : ℕ) :
    ‖Q ^ k - 1‖ ≤ k * b := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : Q ^ (k + 1) - 1 = Q ^ k * (Q - 1) + (Q ^ k - 1) := by
      rw [pow_succ, mul_sub, mul_one]; abel
    rw [e]
    have h2 := tel_pow_norm h1 Q hQ k
    calc ‖Q ^ k * (Q - 1) + (Q ^ k - 1)‖ ≤ ‖Q ^ k * (Q - 1)‖ + ‖Q ^ k - 1‖ := norm_add_le _ _
      _ ≤ 1 * b + k * b := by
          refine add_le_add ((norm_mul_le _ _).trans ?_) ih
          exact mul_le_mul h2 hb (norm_nonneg _) zero_le_one
      _ = ((k + 1 : ℕ) : ℝ) * b := by push_cast; ring

lemma tel_main (h1 : ‖(1 : 𝔹)‖ ≤ 1) (Q Y : 𝔹) (hQ : ‖Q‖ ≤ 1) (x δ : ℝ) (hx : ‖Y‖ ≤ x)
    (hδ : ‖Q - 1 - Y‖ ≤ δ) (k : ℕ) :
    2 * ‖Q ^ k - 1 - (k : ℂ) • Y‖ ≤ 2 * k * δ + k * ((k : ℝ) - 1) * ((x + δ) * x) := by
  have hb : ‖Q - 1‖ ≤ x + δ := by
    have e : Q - 1 = (Q - 1 - Y) + Y := by abel
    rw [e]; refine (norm_add_le _ _).trans ?_; linarith
  have hx0 : 0 ≤ x := (norm_nonneg _).trans hx
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  induction k with
  | zero => simp
  | succ k ih =>
    have e : Q ^ (k + 1) - 1 - ((k + 1 : ℕ) : ℂ) • Y =
        Q ^ k * (Q - 1 - Y) + (Q ^ k - 1) * Y + (Q ^ k - 1 - (k : ℂ) • Y) := by
      push_cast
      rw [pow_succ, add_smul, one_smul]
      simp only [mul_sub, sub_mul, mul_one, one_mul]
      abel
    rw [e]
    have a1 : ‖Q ^ k * (Q - 1 - Y)‖ ≤ δ := by
      have t1 := tel_pow_norm h1 Q hQ k
      have t2 := norm_nonneg (Q - 1 - Y)
      refine (norm_mul_le _ _).trans ?_
      calc ‖Q ^ k‖ * ‖Q - 1 - Y‖ ≤ 1 * ‖Q - 1 - Y‖ := mul_le_mul_of_nonneg_right t1 t2
        _ ≤ δ := by rw [one_mul]; exact hδ
    have a2 : ‖(Q ^ k - 1) * Y‖ ≤ k * (x + δ) * x := by
      refine (norm_mul_le _ _).trans ?_
      exact mul_le_mul (tel_sub_one h1 Q hQ (x + δ) hb k) hx (norm_nonneg _) (by positivity)
    have a3 := norm_add_le (Q ^ k * (Q - 1 - Y) + (Q ^ k - 1) * Y) (Q ^ k - 1 - (k : ℂ) • Y)
    have a4 := norm_add_le (Q ^ k * (Q - 1 - Y)) ((Q ^ k - 1) * Y)
    push_cast
    nlinarith

lemma tel_exp (h1 : ‖(1 : 𝔹)‖ ≤ 1) (E Q : 𝔹) (hQ : ‖Q‖ ≤ 1) (x : ℝ) (hx : 0 ≤ x)
    (hE : ∀ k : ℕ, ‖E ^ k‖ ≤ Real.exp (k * x)) (k : ℕ) :
    ‖E ^ k - Q ^ k‖ ≤ k * Real.exp (k * x) * ‖E - Q‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : E ^ (k + 1) - Q ^ (k + 1) = E ^ k * (E - Q) + (E ^ k - Q ^ k) * Q := by
      rw [pow_succ, pow_succ]; simp only [mul_sub, sub_mul]; abel
    rw [e]
    have hmono : Real.exp (k * x) ≤ Real.exp ((k + 1 : ℕ) * x) := by
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith
    have b1 : ‖E ^ k * (E - Q)‖ ≤ Real.exp ((k + 1 : ℕ) * x) * ‖E - Q‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((hE k).trans hmono) (norm_nonneg _))
    have b2 : ‖(E ^ k - Q ^ k) * Q‖ ≤ k * Real.exp ((k + 1 : ℕ) * x) * ‖E - Q‖ := by
      refine (norm_mul_le _ _).trans ?_
      have := mul_le_mul ih hQ (norm_nonneg _) (by positivity)
      refine this.trans ?_
      rw [mul_one]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
    calc ‖E ^ k * (E - Q) + (E ^ k - Q ^ k) * Q‖
        ≤ ‖E ^ k * (E - Q)‖ + ‖(E ^ k - Q ^ k) * Q‖ := norm_add_le _ _
      _ ≤ Real.exp ((k + 1 : ℕ) * x) * ‖E - Q‖ + k * Real.exp ((k + 1 : ℕ) * x) * ‖E - Q‖ :=
          add_le_add b1 b2
      _ = ((k + 1 : ℕ) : ℝ) * Real.exp ((k + 1 : ℕ) * x) * ‖E - Q‖ := by push_cast; ring

end Chernoff

end A1

namespace A1

open TN KR QAlgorithms

lemma real_ineq (a h N : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) (hN : 1 ≤ N) :
    N * Real.exp (N * (h / N * (2 * a))) * ((h / N * (2 * a)) ^ 2 * Real.exp (h / N * (2 * a)) +
        (h / N) ^ 2 * a ^ 2) +
      (2 * N * ((h / N) ^ 2 * a ^ 2) + N * (N - 1) * ((h / N * (2 * a) + (h / N) ^ 2 * a ^ 2) *
        (h / N * (2 * a)))) / 2 ≤
    2 * h ^ 2 * a ^ 2 + (Real.exp (2 * (a * h)) * (4 * (a * h) ^ 2 * Real.exp (2 * (a * h)) +
      (a * h) ^ 2) + (a * h) ^ 2 + (a * h) ^ 3) / N := by
  have hN0 : 0 < N := by linarith
  set u := a * h with hu
  have hu0 : 0 ≤ u := mul_nonneg ha hh
  have hx : h / N * (2 * a) = 2 * u / N := by rw [hu]; field_simp
  have hδ : (h / N) ^ 2 * a ^ 2 = u ^ 2 / N ^ 2 := by rw [hu]; field_simp
  have hNx : N * (2 * u / N) = 2 * u := by field_simp
  rw [hx, hδ, hNx]
  have hex : Real.exp (2 * u / N) ≤ Real.exp (2 * u) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ hN0]; nlinarith
  have hE0 := Real.exp_pos (2 * u)
  have hE1 := Real.exp_pos (2 * u / N)
  -- first term
  have t1 : N * Real.exp (2 * u) * ((2 * u / N) ^ 2 * Real.exp (2 * u / N) + u ^ 2 / N ^ 2) =
      Real.exp (2 * u) * (4 * u ^ 2 * Real.exp (2 * u / N) + u ^ 2) / N := by
    field_simp
    ring
  have t1' : Real.exp (2 * u) * (4 * u ^ 2 * Real.exp (2 * u / N) + u ^ 2) / N ≤
      Real.exp (2 * u) * (4 * u ^ 2 * Real.exp (2 * u) + u ^ 2) / N := by
    apply div_le_div_of_nonneg_right _ hN0.le
    apply mul_le_mul_of_nonneg_left _ hE0.le
    nlinarith [sq_nonneg u]
  -- second term
  have t2 : (2 * N * (u ^ 2 / N ^ 2) + N * (N - 1) * ((2 * u / N + u ^ 2 / N ^ 2) * (2 * u / N))) / 2
      = u ^ 2 / N + (N - 1) * (2 * u * N + u ^ 2) * u / N ^ 2 := by
    field_simp
  have t2' : (N - 1) * (2 * u * N + u ^ 2) * u / N ^ 2 ≤ 2 * u ^ 2 + u ^ 3 / N := by
    rw [div_le_iff₀ (by positivity)]
    have : 2 * u ^ 2 + u ^ 3 / N = (2 * u ^ 2 * N + u ^ 3) / N := by field_simp
    rw [this, div_mul_eq_mul_div, le_div_iff₀ hN0]
    nlinarith [mul_nonneg hu0 (sq_nonneg u), mul_nonneg (mul_nonneg hu0 hu0) hN0.le,
      mul_nonneg (pow_nonneg hu0 3) hN0.le, mul_nonneg (mul_nonneg hu0 (sq_nonneg u)) hN0.le,
      mul_nonneg (mul_nonneg (sq_nonneg u) hN0.le) hN0.le]
  have hsq : 2 * h ^ 2 * a ^ 2 = 2 * u ^ 2 := by rw [hu]; ring
  rw [t1, t2, hsq]
  have : (Real.exp (2 * u) * (4 * u ^ 2 * Real.exp (2 * u) + u ^ 2) + u ^ 2 + u ^ 3) / N =
      Real.exp (2 * u) * (4 * u ^ 2 * Real.exp (2 * u) + u ^ 2) / N + u ^ 2 / N + u ^ 3 / N := by
    field_simp
  rw [this]
  linarith

end A1

namespace A1

open TN KR QAlgorithms

/-- The constant of the `O(1/n)` remainder. -/
noncomputable def Cc (a h : ℝ) : ℝ :=
  Real.exp (2 * (a * h)) * (4 * (a * h) ^ 2 * Real.exp (2 * (a * h)) + (a * h) ^ 2) +
    (a * h) ^ 2 + (a * h) ^ 3

lemma Cc_nonneg (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) : 0 ≤ Cc a h := by
  unfold Cc
  have := mul_nonneg ha hh
  positivity

section Ch2
variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] [CompleteSpace 𝔹]

lemma exp_nsmul' (Y : 𝔹) (k : ℕ) : NormedSpace.exp (k • Y) = NormedSpace.exp Y ^ k := by
  have hr : ∀ z : 𝔹, z ∈ Metric.eball (0 : 𝔹) (NormedSpace.expSeries ℂ 𝔹).radius := by
    intro z
    rw [NormedSpace.expSeries_radius_eq_top]
    simp
  induction k with
  | zero => simp [NormedSpace.exp_zero]
  | succ k ih =>
    rw [succ_nsmul, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ)
      ((Commute.refl Y).smul_left k) (hr _) (hr _), ih, pow_succ]

lemma chernoff_n (h1 : ‖(1 : 𝔹)‖ ≤ 1) (X : 𝔹) (P : ℝ → 𝔹) (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hX : ‖X‖ ≤ 2 * a) (hP1 : ∀ ε, 0 ≤ ε → ‖P ε‖ ≤ 1)
    (hP2 : ∀ ε, 0 ≤ ε → ‖P ε - 1 - (ε : ℂ) • X‖ ≤ ε ^ 2 * a ^ 2) (n : ℕ) (hn : 1 ≤ n) :
    ‖NormedSpace.exp ((h : ℂ) • X) - 1 - (h : ℂ) • X‖ ≤ 2 * h ^ 2 * a ^ 2 + Cc a h / n := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < n := by linarith
  set ε : ℝ := h / n with hεdef
  have hε : 0 ≤ ε := div_nonneg hh hN0.le
  set Q := P ε with hQdef
  set Y : 𝔹 := (ε : ℂ) • X with hYdef
  set E := NormedSpace.exp Y with hEdef
  set x : ℝ := h / n * (2 * a) with hxdef
  set δ : ℝ := (h / n) ^ 2 * a ^ 2 with hδdef
  have hx0 : 0 ≤ x := by positivity
  have hY : ‖Y‖ ≤ x := by
    rw [hYdef, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left hX hε
  have hQ1 : ‖Q‖ ≤ 1 := hP1 ε hε
  have hQ2 : ‖Q - 1 - Y‖ ≤ δ := hP2 ε hε
  have hEk : ∀ k : ℕ, ‖E ^ k‖ ≤ Real.exp (k * x) := by
    intro k
    refine (norm_pow_le_of h1 E k).trans ?_
    rw [Real.exp_nat_mul]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_exp_le' h1 Y).trans (Real.exp_le_exp.mpr hY)
  have hEQ : ‖E - Q‖ ≤ x ^ 2 * Real.exp x + δ := by
    have e : E - Q = (E - 1 - Y) - (Q - 1 - Y) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hQ2)
    refine (norm_exp_sub_le' h1 Y).trans ?_
    have hY0 := norm_nonneg Y
    exact mul_le_mul (pow_le_pow_left₀ hY0 hY 2) (Real.exp_le_exp.mpr hY) (Real.exp_pos _).le
      (sq_nonneg x)
  have hnY : (h : ℂ) • X = (n : ℂ) • Y := by
    rw [hYdef, smul_smul]
    congr 1
    rw [hεdef]
    push_cast
    field_simp
  have hexp : NormedSpace.exp ((h : ℂ) • X) = E ^ n := by
    rw [hnY, Nat.cast_smul_eq_nsmul ℂ, exp_nsmul']
  have hsplit : NormedSpace.exp ((h : ℂ) • X) - 1 - (h : ℂ) • X =
      (E ^ n - Q ^ n) + (Q ^ n - 1 - (n : ℂ) • Y) := by
    rw [hexp, hnY]; abel
  rw [hsplit]
  have b1 := tel_exp h1 E Q hQ1 x hx0 hEk n
  have b2 := tel_main h1 Q Y hQ1 x δ hY hQ2 n
  have b3 : ‖E ^ n - Q ^ n‖ ≤ n * Real.exp (n * x) * (x ^ 2 * Real.exp x + δ) :=
    b1.trans (mul_le_mul_of_nonneg_left hEQ (by positivity))
  have hreal := real_ineq a h n ha hh hN
  have hC : Cc a h = Real.exp (2 * (a * h)) * (4 * (a * h) ^ 2 * Real.exp (2 * (a * h)) +
      (a * h) ^ 2) + (a * h) ^ 2 + (a * h) ^ 3 := rfl
  rw [hC]
  calc ‖E ^ n - Q ^ n + (Q ^ n - 1 - (n : ℂ) • Y)‖
      ≤ ‖E ^ n - Q ^ n‖ + ‖Q ^ n - 1 - (n : ℂ) • Y‖ := norm_add_le _ _
    _ ≤ n * Real.exp (n * x) * (x ^ 2 * Real.exp x + δ) +
        (2 * n * δ + n * ((n : ℝ) - 1) * ((x + δ) * x)) / 2 := by linarith
    _ ≤ _ := hreal

lemma chernoff (h1 : ‖(1 : 𝔹)‖ ≤ 1) (X : 𝔹) (P : ℝ → 𝔹) (a h : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hX : ‖X‖ ≤ 2 * a) (hP1 : ∀ ε, 0 ≤ ε → ‖P ε‖ ≤ 1)
    (hP2 : ∀ ε, 0 ≤ ε → ‖P ε - 1 - (ε : ℂ) • X‖ ≤ ε ^ 2 * a ^ 2) :
    ‖NormedSpace.exp ((h : ℂ) • X) - 1 - (h : ℂ) • X‖ ≤ 2 * h ^ 2 * a ^ 2 := by
  by_contra hcon
  push_neg at hcon
  set v := ‖NormedSpace.exp ((h : ℂ) • X) - 1 - (h : ℂ) • X‖ with hv
  have hgap : 0 < v - 2 * h ^ 2 * a ^ 2 := by linarith
  have hC0 := Cc_nonneg a h ha hh
  obtain ⟨n, hn⟩ := exists_nat_gt (Cc a h / (v - 2 * h ^ 2 * a ^ 2))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hC0 hgap.le) hn
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0] at hn0; simp at hn0
    · exact h0
  have hb := chernoff_n h1 X P a h ha hh hX hP1 hP2 n hn1
  have hlt : Cc a h / n < v - 2 * h ^ 2 * a ^ 2 := by
    rw [div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hgap] at hn
    linarith
  linarith

end Ch2

end A1

namespace A1

open TN KR QAlgorithms
open scoped Matrix.Norms.L2Operator

section Part3
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {d : ℕ}

lemma reducedJ_kraus (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) :
    reducedJ h J = krausApply (KK J h) := by
  funext Z
  rw [reducedJ_eq J h hh]
  simp only [krausApply, Fin.sum_univ_succ, KK_zero, KK_succ]

lemma idTensor_combo (r : ℕ) (f g : Superop σ σ) (c : ℂ) (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    idTensorSuperop (R := Fin r) (fun Z => f Z - Z - c • g Z) W =
      idTensorSuperop (R := Fin r) f W - W - c • idTensorSuperop (R := Fin r) g W := by
  ext p q
  rfl

lemma norm_iT_D (r : ℕ) (J : Matrix (Fin d × σ) σ ℂ) :
    ‖iT (r := r) (dissJ J)‖ ≤ 2 * ‖Jᴴ * J‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun W => ?_
  have key : ∀ M : Matrix (Fin r × σ) (Fin r × σ) ℂ,
      traceNorm (idTensorSuperop (R := Fin r) (dissJ J) M) ≤ 2 * ‖Jᴴ * J‖ * traceNorm M := by
    intro M
    rw [idTensor_dissJ]
    exact traceNorm_dT_le r J M
  exact key W

lemma norm_iT_P (r : ℕ) (J : Matrix (Fin d × σ) σ ℂ) (ε : ℝ) (hε : 0 ≤ ε) :
    ‖iT (r := r) (Pl J ε)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun W => ?_
  have key : ∀ M : Matrix (Fin r × σ) (Fin r × σ) ℂ,
      traceNorm (idTensorSuperop (R := Fin r) (⇑(Pl J ε)) M) ≤ 1 * traceNorm M := by
    intro M
    rw [Pl_fun J ε hε, reducedJ_kraus J ε hε, idTensor_kraus, one_mul]
    exact traceNorm_kraus_le (fun j => tildeK r (KK J ε j))
      (tildeK_sq r (KK J ε) (kraus_norm J ε hε)) M
  exact key W

lemma norm_iT_P_sub (r : ℕ) (J : Matrix (Fin d × σ) σ ℂ) (ε : ℝ) (hε : 0 ≤ ε) :
    ‖iT (r := r) (Pl J ε) - 1 - (ε : ℂ) • iT (r := r) (dissJ J)‖ ≤ ε ^ 2 * ‖Jᴴ * J‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun W => ?_
  have key : ∀ M : Matrix (Fin r × σ) (Fin r × σ) ℂ,
      traceNorm (idTensorSuperop (R := Fin r) (⇑(Pl J ε)) M - M -
        (ε : ℂ) • idTensorSuperop (R := Fin r) (dissJ J) M) ≤
        ε ^ 2 * ‖Jᴴ * J‖ ^ 2 * traceNorm M := by
    intro M
    rw [← idTensor_combo, Pl_fun J ε hε]
    exact part2_bound J ε hε r M
  exact key W

/-- The trace-norm bound behind Eq. (59), for a fixed reference dimension. -/
lemma part3_bound (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) (r : ℕ)
    (W : Matrix (Fin r × σ) (Fin r × σ) ℂ) :
    traceNorm (idTensorSuperop (R := Fin r)
      (fun Z => supExp h (dissJ J) Z - Z - (h : ℂ) • dissJ J Z) W) ≤
      2 * h ^ 2 * ‖Jᴴ * J‖ ^ 2 * traceNorm W := by
  have h1 : ‖(1 : TV σ r →L[ℂ] TV σ r)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hc := chernoff h1 (iT (r := r) (dissJ J)) (fun ε => iT (r := r) (Pl J ε)) ‖Jᴴ * J‖ h
    (norm_nonneg _) hh (norm_iT_D r J) (fun ε hε => norm_iT_P r J ε hε)
    (fun ε hε => norm_iT_P_sub r J ε hε)
  rw [← iT_supExp] at hc
  have key : ∀ V : TV σ r,
      ‖(iT (r := r) (supExp h (dissJ J)) - 1 - (h : ℂ) • iT (r := r) (dissJ J)) V‖ ≤
        2 * h ^ 2 * ‖Jᴴ * J‖ ^ 2 * ‖V‖ := fun V =>
    (ContinuousLinearMap.le_opNorm _ V).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  rw [idTensor_combo]
  exact key W

/-- **Eq. (59)**. -/
theorem part3 (J : Matrix (Fin d × σ) σ ℂ) (h : ℝ) (hh : 0 ≤ h) :
    dnorm (fun Z => supExp h (dissJ J) Z - Z - (h : ℂ) • dissJ J Z) ≤
      ENNReal.ofReal (2 * h ^ 2 * ‖Jᴴ * J‖ ^ 2) :=
  dnorm_le_of _ _ (by positivity) fun r W => part3_bound J h hh r W

end Part3

end A1

namespace SE

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem exp_summable (x : Matrix n n ℂ) :
    Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • x ^ k) := by
  letI : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  exact NormedSpace.expSeries_summable' (𝕂 := ℂ) x

theorem map_exp_of_pow (ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) (x : Matrix n n ℂ)
    (hψ : ∀ k : ℕ, ψ (x ^ k) = ψ x ^ k) : ψ (NormedSpace.exp x) = NormedSpace.exp (ψ x) := by
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hc : Continuous ψ := ψ.continuous_of_finiteDimensional
  let ψc : Matrix n n ℂ →L[ℂ] Matrix m m ℂ := ⟨ψ, hc⟩
  show ψc (∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • x ^ k) = _
  rw [ψc.map_tsum (exp_summable x)]
  congr 1
  funext k
  show ψ (((k.factorial : ℂ)⁻¹) • x ^ k) = _
  rw [map_smul, hψ]

end SE

namespace SE2

open LindbladShallow

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem supExp_ham (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) (Z : Matrix n n ℂ) :
    supExp t (hamSup H) Z = NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) * Z *
      (NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H))ᴴ := by
  set Φ := LinearMap.toMatrixAlgEquiv (Matrix.stdBasis ℂ n n) with hΦ
  set c1 : ℂ := -(Complex.I * (t : ℂ))
  set c2 : ℂ := Complex.I * (t : ℂ)
  have hEnd : (t : ℂ) • hamSup H = LinearMap.mulLeft ℂ (c1 • H) + LinearMap.mulRight ℂ (c2 • H) := by
    ext1 Y
    simp only [hamSup, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, smul_sub, smul_smul, c1, c2,
      Matrix.smul_mul, Matrix.mul_smul]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2 <;> ring
  have hL : (t : ℂ) • Φ (hamSup H) = Φ (LinearMap.mulLeft ℂ (c1 • H)) + Φ (LinearMap.mulRight ℂ (c2 • H)) := by
    rw [← map_smul, hEnd, map_add]
  have hcomm : Commute (Φ (LinearMap.mulLeft ℂ (c1 • H))) (Φ (LinearMap.mulRight ℂ (c2 • H))) :=
    (LinearMap.commute_mulLeft_right (c1 • H) (c2 • H)).map Φ
  let ψL : Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ := Φ.toLinearMap ∘ₗ LinearMap.mul ℂ (Matrix n n ℂ)
  let ψR : Matrix n n ℂ →ₗ[ℂ] Matrix (n × n) (n × n) ℂ := Φ.toLinearMap ∘ₗ (LinearMap.mul ℂ (Matrix n n ℂ)).flip
  have hψL : ∀ x : Matrix n n ℂ, ψL x = Φ (LinearMap.mulLeft ℂ x) := fun x => rfl
  have hψR : ∀ x : Matrix n n ℂ, ψR x = Φ (LinearMap.mulRight ℂ x) := fun x => rfl
  have eL : NormedSpace.exp (Φ (LinearMap.mulLeft ℂ (c1 • H))) =
      Φ (LinearMap.mulLeft ℂ (NormedSpace.exp (c1 • H))) := by
    rw [← hψL, ← hψL]
    symm
    apply SE.map_exp_of_pow
    intro k
    rw [hψL, hψL, ← LinearMap.pow_mulLeft, map_pow]
  have eR : NormedSpace.exp (Φ (LinearMap.mulRight ℂ (c2 • H))) =
      Φ (LinearMap.mulRight ℂ (NormedSpace.exp (c2 • H))) := by
    rw [← hψR, ← hψR]
    symm
    apply SE.map_exp_of_pow
    intro k
    rw [hψR, hψR, ← LinearMap.pow_mulRight, map_pow]
  have hstar : (NormedSpace.exp (c1 • H))ᴴ = NormedSpace.exp (c2 • H) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
    congr 2
    simp [c1, c2, Complex.conj_ofReal]
  unfold supExp
  rw [← hΦ, hL, Matrix.exp_add_of_commute _ _ hcomm, eL, eR, ← map_mul, AlgEquiv.symm_apply_apply,
    hstar]
  simp [Matrix.mul_assoc]

end SE2


namespace A3

open TN KR QAlgorithms A1
open scoped Matrix.Norms.L2Operator

section Stack
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Stack a list of jump operators into one stacked jump map. -/
def stackJ (Ls : List (Matrix n n ℂ)) : Matrix (Fin Ls.length × n) n ℂ :=
  Matrix.of fun p j => (Ls.get p.1) p.2 j

lemma jblock_stack (Ls : List (Matrix n n ℂ)) (μ : Fin Ls.length) :
    jblock (stackJ Ls) μ = Ls.get μ := by
  ext i j; rfl

lemma dissJ_stack (Ls : List (Matrix n n ℂ)) : dissJ (stackJ Ls) = (Ls.map jumpSup).sum := by
  unfold dissJ
  simp only [jblock_stack]
  rw [← List.sum_ofFn]
  congr 1
  conv_rhs => rw [← List.ofFn_get Ls]
  rw [List.map_ofFn]
  rfl

lemma gksl_eq (H : Matrix n n ℂ) (Ls : List (Matrix n n ℂ)) :
    gksl H Ls = hamSup H + dissJ (stackJ Ls) := by
  rw [dissJ_stack]; rfl

/-- The exponential of a skew-Hermitian matrix is unitary. -/
lemma exp_star_mul (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) :
    star (NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)) *
      NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) = 1 := by
  rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  have hc : star (-(Complex.I * (t : ℂ))) = -(-(Complex.I * (t : ℂ))) := by
    simp [Complex.conj_ofReal]
  have hcomm : Commute (-((-(Complex.I * (t : ℂ))) • H)) ((-(Complex.I * (t : ℂ))) • H) :=
    (Commute.refl _).neg_left
  rw [hc, neg_smul, ← Matrix.exp_add_of_commute _ _ hcomm, neg_add_cancel, NormedSpace.exp_zero]

lemma norm_iT_ham (r : ℕ) (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) :
    ‖iT (r := r) (supExp t (hamSup H))‖ ≤ 1 := by
  set U := NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) with hU
  have hUU : star U * U = 1 := exp_star_mul H hH t
  have hUn : ‖U‖ ≤ 1 := norm_unitary_le U hUU
  have hUHn : ‖Uᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hUn
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun W => ?_
  have key : ∀ M : Matrix (Fin r × n) (Fin r × n) ℂ,
      traceNorm (idTensorSuperop (R := Fin r) (⇑(supExp t (hamSup H))) M) ≤ 1 * traceNorm M := by
    intro M
    have hf : (⇑(supExp t (hamSup H)) : Superop n n) = fun Z => U * Z * Uᴴ := by
      funext Z
      exact SE2.supExp_ham H hH t Z
    rw [hf, idTensor_sandwich, one_mul]
    have hM := traceNorm_nonneg M
    have a1 := traceNorm_mul_left_le (tildeK r U) (M * tildeK r Uᴴ)
    have a2 := traceNorm_mul_right_le M (tildeK r Uᴴ)
    have b1 : ‖tildeK r U‖ ≤ 1 := (norm_tildeK_le U).trans hUn
    have b2 : ‖tildeK r Uᴴ‖ ≤ 1 := (norm_tildeK_le Uᴴ).trans hUHn
    rw [Matrix.mul_assoc]
    calc traceNorm (tildeK r U * (M * tildeK r Uᴴ)) ≤ ‖tildeK r U‖ * traceNorm (M * tildeK r Uᴴ) := a1
      _ ≤ 1 * (1 * traceNorm M) := by
          apply mul_le_mul b1 (a2.trans (mul_le_mul_of_nonneg_right b2 hM))
            (traceNorm_nonneg _) zero_le_one
      _ = traceNorm M := by ring
  exact key W

end Stack

end A3


namespace A3

open TN KR QAlgorithms A1
open scoped Matrix.Norms.L2Operator

lemma real_ineq2 (t X K N : ℝ) (ht : 0 ≤ t) (hX : 0 ≤ X) (hK : 0 ≤ K) (hN : 1 ≤ N) :
    N * Real.exp (N * (t / N * X)) * ((t / N * X) ^ 2 * Real.exp (t / N * X) + K * (t / N) ^ 2) ≤
      t ^ 2 * Real.exp (t * X) * (X ^ 2 * Real.exp (t * X) + K) / N := by
  have hN0 : 0 < N := by linarith
  have hNx : N * (t / N * X) = t * X := by field_simp
  rw [hNx]
  have hex : Real.exp (t / N * X) ≤ Real.exp (t * X) := by
    apply Real.exp_le_exp.mpr
    have : t / N ≤ t := div_le_self ht hN
    nlinarith
  have e : N * Real.exp (t * X) * ((t / N * X) ^ 2 * Real.exp (t / N * X) + K * (t / N) ^ 2) =
      t ^ 2 * Real.exp (t * X) * (X ^ 2 * Real.exp (t / N * X) + K) / N := by
    field_simp
  rw [e]
  apply div_le_div_of_nonneg_right _ hN0.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [sq_nonneg X]

section Contr
variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] [CompleteSpace 𝔹]

/-- A semigroup approximated to second order by contractions is contractive. -/
lemma contraction_of_approx (h1 : ‖(1 : 𝔹)‖ ≤ 1) (X : 𝔹) (P : ℝ → 𝔹) (K : ℝ) (hK : 0 ≤ K)
    (hP1 : ∀ ε, 0 ≤ ε → ε ≤ 1 → ‖P ε‖ ≤ 1)
    (hP2 : ∀ ε, 0 ≤ ε → ε ≤ 1 → ‖P ε - 1 - (ε : ℂ) • X‖ ≤ K * ε ^ 2) (t : ℝ) (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((t : ℂ) • X)‖ ≤ 1 := by
  set C := t ^ 2 * Real.exp (t * ‖X‖) * (‖X‖ ^ 2 * Real.exp (t * ‖X‖) + K) with hCdef
  have hC : 0 ≤ C := by positivity
  have hbound : ∀ n : ℕ, 1 ≤ n → t ≤ n → ‖NormedSpace.exp ((t : ℂ) • X)‖ ≤ 1 + C / n := by
    intro n hn htn
    have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hN0 : (0 : ℝ) < n := by linarith
    set ε : ℝ := t / n with hεdef
    have hε0 : 0 ≤ ε := div_nonneg ht hN0.le
    have hε1 : ε ≤ 1 := (div_le_one hN0).mpr htn
    set Q := P ε with hQdef
    set Y : 𝔹 := (ε : ℂ) • X with hYdef
    set E := NormedSpace.exp Y with hEdef
    set x : ℝ := t / n * ‖X‖ with hxdef
    have hx0 : 0 ≤ x := by positivity
    have hY : ‖Y‖ ≤ x := by
      rw [hYdef, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε0]
    have hQ1 : ‖Q‖ ≤ 1 := hP1 ε hε0 hε1
    have hEk : ∀ k : ℕ, ‖E ^ k‖ ≤ Real.exp (k * x) := by
      intro k
      refine (norm_pow_le_of h1 E k).trans ?_
      rw [Real.exp_nat_mul]
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_exp_le' h1 Y).trans (Real.exp_le_exp.mpr hY)
    have hEQ : ‖E - Q‖ ≤ x ^ 2 * Real.exp x + K * ε ^ 2 := by
      have e : E - Q = (E - 1 - Y) - (Q - 1 - Y) := by abel
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hP2 ε hε0 hε1))
      refine (norm_exp_sub_le' h1 Y).trans ?_
      have hY0 := norm_nonneg Y
      exact mul_le_mul (pow_le_pow_left₀ hY0 hY 2) (Real.exp_le_exp.mpr hY) (Real.exp_pos _).le
        (sq_nonneg x)
    have hnY : (t : ℂ) • X = (n : ℂ) • Y := by
      rw [hYdef, smul_smul]
      congr 1
      rw [hεdef]
      push_cast
      field_simp
    have hexp : NormedSpace.exp ((t : ℂ) • X) = E ^ n := by
      rw [hnY, Nat.cast_smul_eq_nsmul ℂ, exp_nsmul']
    rw [hexp]
    have b1 := tel_exp h1 E Q hQ1 x hx0 hEk n
    have b2 := tel_pow_norm h1 Q hQ1 n
    have b3 : ‖E ^ n - Q ^ n‖ ≤ n * Real.exp (n * x) * (x ^ 2 * Real.exp x + K * ε ^ 2) :=
      b1.trans (mul_le_mul_of_nonneg_left hEQ (by positivity))
    have b4 := real_ineq2 t ‖X‖ K n ht (norm_nonneg _) hK hN
    have e : E ^ n = Q ^ n + (E ^ n - Q ^ n) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have : n * Real.exp (n * x) * (x ^ 2 * Real.exp x + K * ε ^ 2) ≤ C / n := b4
    linarith
  by_contra hcon
  push_neg at hcon
  set v := ‖NormedSpace.exp ((t : ℂ) • X)‖ with hv
  have hgap : 0 < v - 1 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max 1 t) (C / (v - 1)))
  have hn1 : (1 : ℝ) ≤ n := le_trans (le_max_left _ _) ((le_max_left _ _).trans hn.le)
  have hnt : t ≤ n := le_trans (le_max_right _ _) ((le_max_left _ _).trans hn.le)
  have hnC : C / (v - 1) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hb := hbound n (by exact_mod_cast hn1) hnt
  have hlt : C / n < v - 1 := by
    rw [div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hgap] at hnC
    linarith
  linarith

end Contr

lemma comb_ineq (ε A B a e1 e2 e3 e4 v : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (c1 : e1 ≤ ε ^ 2 * (A ^ 2 * Real.exp A)) (c2 : e2 ≤ (ε * A) * (ε ^ 2 * a ^ 2))
    (c3 : e3 ≤ (ε * A) * (ε * B)) (c4 : e4 ≤ ε ^ 2 * a ^ 2) (hv : v ≤ e1 + e2 + e3 + e4) :
    v ≤ (A ^ 2 * Real.exp A + A * a ^ 2 + A * B + a ^ 2) * ε ^ 2 := by
  have h3 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0 hε1 (by norm_num)
  have h2 : (ε * A) * (ε ^ 2 * a ^ 2) ≤ ε ^ 2 * (A * a ^ 2) := by
    have : (ε * A) * (ε ^ 2 * a ^ 2) = ε ^ 3 * (A * a ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h3 (mul_nonneg hA (sq_nonneg a))
  have e3' : (ε * A) * (ε * B) = ε ^ 2 * (A * B) := by ring
  nlinarith

section GC
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Positive-time contractivity** of a GKSL semigroup (reference-extended trace norm). -/
lemma gksl_contr (r : ℕ) (L : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (hL : IsGKSL L) (t : ℝ)
    (ht : 0 ≤ t) : ‖NormedSpace.exp ((t : ℂ) • iT (r := r) L)‖ ≤ 1 := by
  obtain ⟨H, hH, Ls, rfl⟩ := hL
  rw [gksl_eq]
  set J := stackJ Ls with hJ
  set XH := iT (r := r) (hamSup H) with hXH
  set XD := iT (r := r) (dissJ J) with hXD
  have hX : iT (r := r) (hamSup H + dissJ J) = XH + XD := iT_add _ _
  rw [hX]
  set a := ‖Jᴴ * J‖ with ha
  have h1 : ‖(1 : TV n r →L[ℂ] TV n r)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  refine contraction_of_approx h1 (XH + XD)
    (fun ε => iT (r := r) (supExp ε (hamSup H)) * iT (r := r) (Pl J ε))
    (‖XH‖ ^ 2 * Real.exp ‖XH‖ + ‖XH‖ * a ^ 2 + ‖XH‖ * ‖XD‖ + a ^ 2) (by positivity) ?_ ?_ t ht
  · intro ε hε0 _
    calc ‖iT (r := r) (supExp ε (hamSup H)) * iT (r := r) (Pl J ε)‖
        ≤ ‖iT (r := r) (supExp ε (hamSup H))‖ * ‖iT (r := r) (Pl J ε)‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (norm_iT_ham r H hH ε) (norm_iT_P r J ε hε0) (norm_nonneg _)
          zero_le_one
      _ = 1 := one_mul 1
  · intro ε hε0 hε1
    set EH := iT (r := r) (supExp ε (hamSup H)) with hEHdef
    have hEH : EH = NormedSpace.exp ((ε : ℂ) • XH) := iT_supExp ε (hamSup H)
    set Φ := iT (r := r) (Pl J ε) with hΦdef
    have hΦ1 : ‖Φ‖ ≤ 1 := norm_iT_P r J ε hε0
    have hΦ2 : ‖Φ - 1 - (ε : ℂ) • XD‖ ≤ ε ^ 2 * a ^ 2 := norm_iT_P_sub r J ε hε0
    set Y1 : TV n r →L[ℂ] TV n r := (ε : ℂ) • XH with hY1
    set Y2 : TV n r →L[ℂ] TV n r := (ε : ℂ) • XD with hY2
    have hY1n : ‖Y1‖ = ε * ‖XH‖ := by
      rw [hY1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε0]
    have hY2n : ‖Y2‖ = ε * ‖XD‖ := by
      rw [hY2, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε0]
    have hE2 : ‖EH - 1 - Y1‖ ≤ ‖Y1‖ ^ 2 * Real.exp ‖Y1‖ := by
      rw [hEH]; exact norm_exp_sub_le' h1 _
    have e : EH * Φ - 1 - (ε : ℂ) • (XH + XD) =
        (EH - 1 - Y1) * Φ + Y1 * (Φ - 1 - Y2) + Y1 * Y2 + (Φ - 1 - Y2) := by
      rw [smul_add, ← hY1, ← hY2]
      noncomm_ring
    rw [e]
    have hXH0 := norm_nonneg XH
    have hXD0 := norm_nonneg XD
    have c1 : ‖(EH - 1 - Y1) * Φ‖ ≤ ε ^ 2 * (‖XH‖ ^ 2 * Real.exp ‖XH‖) := by
      refine (norm_mul_le _ _).trans ?_
      have : ‖EH - 1 - Y1‖ ≤ ε ^ 2 * (‖XH‖ ^ 2 * Real.exp ‖XH‖) := by
        refine hE2.trans ?_
        rw [hY1n]
        have hexp : Real.exp (ε * ‖XH‖) ≤ Real.exp ‖XH‖ := by
          apply Real.exp_le_exp.mpr; nlinarith
        calc (ε * ‖XH‖) ^ 2 * Real.exp (ε * ‖XH‖) ≤ (ε * ‖XH‖) ^ 2 * Real.exp ‖XH‖ :=
              mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
          _ = ε ^ 2 * (‖XH‖ ^ 2 * Real.exp ‖XH‖) := by ring
      calc ‖EH - 1 - Y1‖ * ‖Φ‖ ≤ (ε ^ 2 * (‖XH‖ ^ 2 * Real.exp ‖XH‖)) * 1 :=
            mul_le_mul this hΦ1 (norm_nonneg _) (by positivity)
        _ = _ := mul_one _
    have c2 : ‖Y1 * (Φ - 1 - Y2)‖ ≤ (ε * ‖XH‖) * (ε ^ 2 * a ^ 2) := by
      refine (norm_mul_le _ _).trans ?_
      rw [hY1n]
      exact mul_le_mul_of_nonneg_left hΦ2 (mul_nonneg hε0 hXH0)
    have c3 : ‖Y1 * Y2‖ ≤ (ε * ‖XH‖) * (ε * ‖XD‖) := by
      refine (norm_mul_le _ _).trans ?_
      rw [hY1n, hY2n]
    have c4 : ‖Φ - 1 - Y2‖ ≤ ε ^ 2 * a ^ 2 := hΦ2
    have tot : ‖(EH - 1 - Y1) * Φ + Y1 * (Φ - 1 - Y2) + Y1 * Y2 + (Φ - 1 - Y2)‖ ≤
        ‖(EH - 1 - Y1) * Φ‖ + ‖Y1 * (Φ - 1 - Y2)‖ + ‖Y1 * Y2‖ + ‖Φ - 1 - Y2‖ := by
      have t1 := norm_add_le ((EH - 1 - Y1) * Φ + Y1 * (Φ - 1 - Y2) + Y1 * Y2) (Φ - 1 - Y2)
      have t2 := norm_add_le ((EH - 1 - Y1) * Φ + Y1 * (Φ - 1 - Y2)) (Y1 * Y2)
      have t3 := norm_add_le ((EH - 1 - Y1) * Φ) (Y1 * (Φ - 1 - Y2))
      linarith
    exact comb_ineq ε ‖XH‖ ‖XD‖ a _ _ _ _ _ hε0 hε1 hXH0 hXD0 c1 c2 c3 c4 tot
end GC

end A3


namespace A3

open TN KR QAlgorithms A1
open scoped Matrix.Norms.L2Operator

section App
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma hamSup_add (H1 H2 : Matrix n n ℂ) : hamSup (H1 + H2) = hamSup H1 + hamSup H2 := by
  ext Z i j
  simp only [hamSup, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.add_mul, Matrix.mul_add, smul_eq_mul]
  ring

lemma hamSup_zero : hamSup (0 : Matrix n n ℂ) = 0 := by
  ext Z i j
  simp [hamSup]

lemma isGKSL_zero : IsGKSL (0 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :=
  ⟨0, Matrix.isHermitian_zero, [], by simp [gksl, hamSup_zero]⟩

lemma isGKSL_add (L1 L2 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (h1 : IsGKSL L1) (h2 : IsGKSL L2) :
    IsGKSL (L1 + L2) := by
  obtain ⟨H1, hH1, Ls1, rfl⟩ := h1
  obtain ⟨H2, hH2, Ls2, rfl⟩ := h2
  refine ⟨H1 + H2, hH1.add hH2, Ls1 ++ Ls2, ?_⟩
  simp only [gksl, hamSup_add, List.map_append, List.sum_append]
  abel

lemma iT_zero (r : ℕ) : iT (r := r) (0 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) = 0 := by
  ext W p q; rfl

lemma iT_sub (r : ℕ) (L1 L2 : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    iT (r := r) (L1 - L2) = iT L1 - iT L2 := by
  ext W p q; rfl

lemma iT_sum (r : ℕ) {m : ℕ} (L : Fin m → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)) :
    iT (r := r) (∑ e, L e) = ∑ e, iT (r := r) (L e) := by
  let φ : (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) →+ (TV n r →L[ℂ] TV n r) :=
    { toFun := fun L => iT (r := r) L
      map_zero' := iT_zero r
      map_add' := fun a b => iT_add a b }
  exact map_sum φ L Finset.univ

lemma iT_list_prod (r : ℕ) (l : List (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)) :
    iT (r := r) l.prod = (l.map fun L => iT (r := r) L).prod := by
  induction l with
  | nil => simp [iT_one]
  | cons a l ih => rw [List.prod_cons, iT_mul, ih, List.map_cons, List.prod_cons]

lemma ofReal_norm_le_dnorm (r : ℕ) (hr : 1 ≤ r) (C : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :
    ENNReal.ofReal ‖iT (r := r) C‖ ≤ dnorm ⇑C := by
  by_cases htop : dnorm ⇑C = ⊤
  · rw [htop]; exact le_top
  · have key : ∀ M : Matrix (Fin r × n) (Fin r × n) ℂ,
        traceNorm (idTensorSuperop (R := Fin r) ⇑C M) ≤ (dnorm ⇑C).toReal * traceNorm M := by
      intro M
      by_cases hM : M = 0
      · subst hM
        have e : idTensorSuperop (R := Fin r) ⇑C 0 = 0 := by
          have := idTensor_smul' (r := r) C 0 0
          simpa using this
        rw [e, traceNorm_zero']
        simp
      · have hpos : 0 < traceNorm M := by
          rcases (traceNorm_nonneg M).lt_or_eq with h | h
          · exact h
          · exact absurd (traceNorm_eq_zero h.symm) hM
        have hle : ENNReal.ofReal (traceNorm (idTensorSuperop (R := Fin r) ⇑C M) / traceNorm M) ≤
            dnorm ⇑C := by
          unfold dnorm
          exact le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le M (le_iSup_of_le hM le_rfl)))
        have h2 := (ENNReal.ofReal_le_iff_le_toReal htop).mp hle
        rw [div_le_iff₀ hpos] at h2
        exact h2
    have hb : ∀ W : TV n r, ‖iT (r := r) C W‖ ≤ (dnorm ⇑C).toReal * ‖W‖ := fun W => key W
    have := ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg hb
    calc ENNReal.ofReal ‖iT (r := r) C‖ ≤ ENNReal.ofReal (dnorm ⇑C).toReal :=
          ENNReal.ofReal_le_ofReal this
      _ = dnorm ⇑C := ENNReal.ofReal_toReal htop

end App

end A3

namespace A3

open TN KR QAlgorithms A1
open scoped Matrix.Norms.L2Operator

section Main
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma dnorm_le_of' (Φ : Superop n n) (c : ENNReal)
    (hc : ∀ r : ℕ, 1 ≤ r → ∀ Z : Matrix (Fin r × n) (Fin r × n) ℂ, Z ≠ 0 →
      ENNReal.ofReal (traceNorm (idTensorSuperop (R := Fin r) Φ Z) / traceNorm Z) ≤ c) :
    dnorm Φ ≤ c := by
  unfold dnorm
  exact iSup_le (fun r => iSup_le (fun hr => iSup_le (fun Z => iSup_le (fun hZ => hc r hr Z hZ))))

lemma idTensor_sub_fun (r : ℕ) (f g : Superop n n) (Z : Matrix (Fin r × n) (Fin r × n) ℂ) :
    idTensorSuperop (R := Fin r) (f - g) Z =
      idTensorSuperop (R := Fin r) f Z - idTensorSuperop (R := Fin r) g Z := by
  ext p q; rfl

end Main

end A3

namespace TN3

open scoped Matrix.Norms.L2Operator

noncomputable def vn {κ : Type*} [Fintype κ] (v : κ → ℂ) : ℝ := ‖(EuclideanSpace.equiv κ ℂ).symm v‖

theorem vn_nonneg {κ : Type*} [Fintype κ] (v : κ → ℂ) : 0 ≤ vn v := norm_nonneg _

theorem vn_mulVec {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ] (A : Matrix κ μ ℂ) (v : μ → ℂ) :
    vn (A *ᵥ v) ≤ ‖A‖ * vn v :=
  Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv μ ℂ).symm v)

theorem opNorm_le_of_vn {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ] (M : Matrix κ μ ℂ)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ y, vn (M *ᵥ y) ≤ c * vn y) : ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc (fun x => h (WithLp.ofLp x))

theorem vn_sq {κ : Type*} [Fintype κ] (v : κ → ℂ) : vn v ^ 2 = ∑ k, ‖v k‖ ^ 2 := by
  unfold vn
  rw [EuclideanSpace.norm_sq_eq]
  rfl

end TN3

namespace T37

open scoped Matrix.Norms.L2Operator

section Glue
variable {P : Params} (I : Instance P) (X : List (Site P))

/-- Glue a local configuration on `X` into the global configuration `σ0`. -/
noncomputable def glue (c : LocBasis P.d0 X.length) (σ0 : Sys I) : Sys I :=
  open Classical in
  fun p => if h : I.sites.get p.1 ∈ X then
    c (⟨X.idxOf (I.sites.get p.1), List.idxOf_lt_length_of_mem h⟩, p.2) else σ0 p

variable {I X}

lemma agreeOff_refl (σ : Sys I) : AgreeOff I X σ σ := fun _ _ _ => rfl

lemma agreeOff_symm {σ τ : Sys I} (h : AgreeOff I X σ τ) : AgreeOff I X τ σ :=
  fun j k hj => (h j k hj).symm

lemma agreeOff_trans {σ τ υ : Sys I} (h1 : AgreeOff I X σ τ) (h2 : AgreeOff I X τ υ) :
    AgreeOff I X σ υ := fun j k hj => (h1 j k hj).trans (h2 j k hj)

lemma glue_agree (c : LocBasis P.d0 X.length) (σ0 : Sys I) : AgreeOff I X (glue I X c σ0) σ0 := by
  intro j k hj
  unfold glue
  exact dif_neg hj

lemma glue_congr (c : LocBasis P.d0 X.length) {σ0 σ1 : Sys I} (h : AgreeOff I X σ0 σ1) :
    glue I X c σ0 = glue I X c σ1 := by
  funext p
  unfold glue
  split_ifs with hp
  · rfl
  · exact h p.1 p.2 hp

variable (hXs : ∀ x ∈ X, x ∈ I.sites) (hXn : X.Nodup) (hsn : I.sites.Nodup)
include hXs hXn hsn

lemma locCfg_glue (c : LocBasis P.d0 X.length) (σ0 : Sys I) :
    locCfg I X (glue I X c σ0) = c := by
  funext p
  obtain ⟨i, k⟩ := p
  have hmem : X.get i ∈ I.sites := hXs _ (List.get_mem X i)
  obtain ⟨j0, hj0⟩ := List.mem_iff_get.mp hmem
  have hval : ∀ j : Fin I.n, I.sites.get j = X.get i → glue I X c σ0 (j, k) = c (i, k) := by
    intro j hj
    have hjX : I.sites.get j ∈ X := by rw [hj]; exact List.get_mem X i
    simp only [glue, hjX, dif_pos]
    congr 2
    apply Fin.ext
    simp only [hj]
    exact List.get_idxOf hXn i
  unfold locCfg
  by_cases hc : c (i, k) = true
  · rw [hc]
    exact decide_eq_true ⟨j0, hj0, by rw [hval j0 hj0, hc]⟩
  · have hc' : c (i, k) = false := by simpa using hc
    rw [hc']
    apply decide_eq_false
    rintro ⟨j, hj, hj2⟩
    rw [hval j hj, hc'] at hj2
    exact Bool.false_ne_true hj2

lemma glue_locCfg {σ σ0 : Sys I} (h : AgreeOff I X σ σ0) :
    glue I X (locCfg I X σ) σ0 = σ := by
  funext p
  obtain ⟨j, k⟩ := p
  unfold glue
  split_ifs with hj
  · simp only [locCfg]
    have key : ∀ j' : Fin I.n, I.sites.get j' =
        X.get ⟨X.idxOf (I.sites.get j), List.idxOf_lt_length_of_mem hj⟩ → j' = j := by
      intro j' hj'
      rw [List.idxOf_get] at hj'
      exact (hsn.get_inj_iff).mp hj'
    by_cases hs : σ (j, k) = true
    · rw [hs]
      exact decide_eq_true ⟨j, by rw [List.idxOf_get], hs⟩
    · have hs' : σ (j, k) = false := by simpa using hs
      rw [hs']
      apply decide_eq_false
      rintro ⟨j', hj', hj2⟩
      rw [key j' hj'] at hj2
      rw [hs'] at hj2
      exact Bool.false_ne_true hj2
  · exact (h j k hj).symm

open Classical in
/-- Sum over the configurations agreeing with `σ0` off `X`. -/
lemma sum_fiber {M : Type*} [AddCommMonoid M] (σ0 : Sys I) (f : Sys I → M) :
    (∑ σ : Sys I, if AgreeOff I X σ0 σ then f σ else 0) =
      ∑ c : LocBasis P.d0 X.length, f (glue I X c σ0) := by
  classical
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij' (fun c _ => glue I X c σ0) (fun σ _ => locCfg I X σ) ?_ ?_ ?_ ?_ ?_
  · intro c _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact agreeOff_symm (glue_agree c σ0)
  · intro σ _; exact Finset.mem_univ _
  · intro c _; exact locCfg_glue hXs hXn hsn c σ0
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact glue_locCfg hXs hXn hsn (agreeOff_symm hσ)
  · intro c _; rfl

end Glue


section Lift
variable {P : Params} {I : Instance P} {X : List (Site P)}
variable (hXs : ∀ x ∈ X, x ∈ I.sites) (hXn : X.Nodup) (hsn : I.sites.Nodup)
include hXs hXn hsn

lemma liftSysX_mul {α : Type*} [Fintype α] (A B : Matrix (LocBasis P.d0 X.length × α)
    (LocBasis P.d0 X.length × α) ℂ) :
    liftSysX I X (A * B) = liftSysX I X A * liftSysX I X B := by
  classical
  ext p q
  have hR : (liftSysX I X A * liftSysX I X B) p q = ∑ a : α, ∑ r1 : Sys I,
      (if AgreeOff I X p.1 r1 then A (locCfg I X p.1, p.2) (locCfg I X r1, a) else 0) *
        (if AgreeOff I X r1 q.1 then B (locCfg I X r1, a) (locCfg I X q.1, q.2) else 0) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [hR]
  show (if AgreeOff I X p.1 q.1 then (A * B) (locCfg I X p.1, p.2) (locCfg I X q.1, q.2)
    else 0) = _
  by_cases hpq : AgreeOff I X p.1 q.1
  · rw [if_pos hpq, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : ∀ r1 : Sys I, ((if AgreeOff I X p.1 r1 then A (locCfg I X p.1, p.2) (locCfg I X r1, a)
        else 0) * if AgreeOff I X r1 q.1 then B (locCfg I X r1, a) (locCfg I X q.1, q.2) else 0) =
        if AgreeOff I X p.1 r1 then A (locCfg I X p.1, p.2) (locCfg I X r1, a) *
          B (locCfg I X r1, a) (locCfg I X q.1, q.2) else 0 := by
      intro r1
      by_cases h1 : AgreeOff I X p.1 r1
      · have h2 : AgreeOff I X r1 q.1 := agreeOff_trans (agreeOff_symm h1) hpq
        rw [if_pos h1, if_pos h1, if_pos h2]
      · rw [if_neg h1, if_neg h1, zero_mul]
    simp only [e]
    rw [sum_fiber hXs hXn hsn p.1 (fun r1 => A (locCfg I X p.1, p.2) (locCfg I X r1, a) *
      B (locCfg I X r1, a) (locCfg I X q.1, q.2))]
    simp only [locCfg_glue hXs hXn hsn]
  · rw [if_neg hpq]
    symm
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun r1 _ => ?_
    by_cases h1 : AgreeOff I X p.1 r1
    · have h2 : ¬ AgreeOff I X r1 q.1 := fun h2 => hpq (agreeOff_trans h1 h2)
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

omit hXs hXn hsn in
lemma liftSysX_conjTranspose {α : Type*} (A : Matrix (LocBasis P.d0 X.length × α)
    (LocBasis P.d0 X.length × α) ℂ) :
    (liftSysX I X A)ᴴ = liftSysX I X Aᴴ := by
  classical
  ext p q
  simp only [Matrix.conjTranspose_apply, liftSysX, Matrix.of_apply]
  by_cases h : AgreeOff I X p.1 q.1
  · rw [if_pos (agreeOff_symm h), if_pos h]
  · rw [if_neg (fun h' => h (agreeOff_symm h')), if_neg h, star_zero]

lemma liftSysX_one {α : Type*} [Fintype α] [DecidableEq α] :
    liftSysX I X (1 : Matrix (LocBasis P.d0 X.length × α) (LocBasis P.d0 X.length × α) ℂ) = 1 := by
  classical
  ext p q
  simp only [liftSysX, Matrix.of_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos (agreeOff_refl p.1), if_pos rfl, if_pos rfl]
  · rw [if_neg hpq]
    by_cases h : AgreeOff I X p.1 q.1
    · rw [if_pos h, if_neg]
      intro he
      apply hpq
      have h1 : locCfg I X p.1 = locCfg I X q.1 := by
        have := congrArg Prod.fst he; simpa using this
      have h2 : p.2 = q.2 := by
        have := congrArg Prod.snd he; simpa using this
      have e1 := glue_locCfg hXs hXn hsn h
      have e2 := glue_locCfg hXs hXn hsn (agreeOff_refl q.1)
      rw [h1] at e1
      exact Prod.ext (e1.symm.trans e2) h2
    · rw [if_neg h]

lemma liftSysX_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix (LocBasis P.d0 X.length × α) (LocBasis P.d0 X.length × α) ℂ)
    (hA : A ∈ Matrix.unitaryGroup _ ℂ) : liftSysX I X A ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  rw [Matrix.star_eq_conjTranspose, liftSysX_conjTranspose, ← liftSysX_mul hXs hXn hsn,
    ← Matrix.star_eq_conjTranspose, hA, liftSysX_one hXs hXn hsn]


/-- Canonical representative of the class of `σ` (configurations agreeing off `X`). -/
noncomputable def rep (σ : Sys I) : Sys I := glue I X (fun _ => false) σ

omit hXs hXn hsn in
lemma rep_agree (σ : Sys I) : AgreeOff I X (rep (X := X) σ) σ := glue_agree _ σ

omit hXs hXn hsn in
lemma rep_eq_of {σ τ : Sys I} (h : AgreeOff I X σ τ) : rep (X := X) σ = rep (X := X) τ :=
  glue_congr _ h

omit hXs hXn hsn in
lemma rep_rep (σ : Sys I) : rep (X := X) (rep (X := X) σ) = rep (X := X) σ :=
  rep_eq_of (rep_agree σ)

open Classical in
lemma sum_decomp {M : Type*} [AddCommMonoid M] (g : Sys I → M) :
    ∑ σ : Sys I, g σ = ∑ ρ ∈ Finset.univ.image (rep (X := X)),
      ∑ c : LocBasis P.d0 X.length, g (glue I X c ρ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image (rep (X := X)))
    (g := rep (X := X)) (fun σ _ => Finset.mem_image_of_mem _ (Finset.mem_univ σ))]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  obtain ⟨σ1, _, hσ1⟩ := Finset.mem_image.mp hρ
  have hρρ : rep (X := X) ρ = ρ := by rw [← hσ1, rep_rep]
  rw [← sum_fiber hXs hXn hsn ρ g, ← Finset.sum_filter]
  apply Finset.sum_congr
  · ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; rw [← h]; exact rep_agree σ
    · intro h; rw [← rep_eq_of h, hρρ]
  · intro _ _; rfl

/-- Lifting does not increase the operator norm. -/
lemma norm_liftSysX_le {α : Type*} [Fintype α] [DecidableEq α]
    (C : Matrix (LocBasis P.d0 X.length × α) (LocBasis P.d0 X.length × α) ℂ) :
    ‖liftSysX I X C‖ ≤ ‖C‖ := by
  classical
  refine TN3.opNorm_le_of_vn _ _ (norm_nonneg _) fun v => ?_
  set w : Sys I → (LocBasis P.d0 X.length × α → ℂ) := fun σ x => v (glue I X x.1 σ, x.2) with hw
  have hMv : ∀ p : Sys I × α, (liftSysX I X C *ᵥ v) p = (C *ᵥ w p.1) (locCfg I X p.1, p.2) := by
    intro p
    simp only [Matrix.mulVec, dotProduct, liftSysX, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : ∀ q1 : Sys I, (if AgreeOff I X p.1 q1 then C (locCfg I X p.1, p.2) (locCfg I X q1, a)
        else 0) * v (q1, a) = if AgreeOff I X p.1 q1 then
          C (locCfg I X p.1, p.2) (locCfg I X q1, a) * v (q1, a) else 0 := by
      intro q1; split_ifs <;> simp
    simp only [e]
    rw [sum_fiber hXs hXn hsn p.1 (fun q1 => C (locCfg I X p.1, p.2) (locCfg I X q1, a) * v (q1, a))]
    simp only [locCfg_glue hXs hXn hsn, hw]
  have hwg : ∀ (c : LocBasis P.d0 X.length) (ρ : Sys I), w (glue I X c ρ) = w ρ := by
    intro c ρ
    funext x
    simp only [hw]
    rw [glue_congr x.1 (glue_agree c ρ)]
  have key : TN3.vn (liftSysX I X C *ᵥ v) ^ 2 ≤ (‖C‖ * TN3.vn v) ^ 2 := by
    rw [TN3.vn_sq, Fintype.sum_prod_type]
    simp only [hMv]
    rw [sum_decomp hXs hXn hsn]
    simp only [hwg, locCfg_glue hXs hXn hsn]
    have h1 : ∀ ρ, ∑ c : LocBasis P.d0 X.length, ∑ a : α, ‖(C *ᵥ w ρ) (c, a)‖ ^ 2 =
        TN3.vn (C *ᵥ w ρ) ^ 2 := by
      intro ρ; rw [TN3.vn_sq, Fintype.sum_prod_type]
    simp only [h1]
    have h2 : ∀ ρ, TN3.vn (C *ᵥ w ρ) ^ 2 ≤ ‖C‖ ^ 2 * TN3.vn (w ρ) ^ 2 := by
      intro ρ
      have := pow_le_pow_left₀ (TN3.vn_nonneg _) (TN3.vn_mulVec C (w ρ)) 2
      rwa [mul_pow] at this
    refine (Finset.sum_le_sum fun ρ _ => h2 ρ).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, mul_pow, TN3.vn_sq v, Fintype.sum_prod_type, sum_decomp hXs hXn hsn]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [TN3.vn_sq, Fintype.sum_prod_type]
  exact (pow_le_pow_iff_left₀ (TN3.vn_nonneg _) (mul_nonneg (norm_nonneg _) (TN3.vn_nonneg _))
    two_ne_zero).mp key

end Lift

end T37


namespace TN3

open scoped Matrix.Norms.L2Operator

theorem dot_self {κ : Type*} [Fintype κ] (v : κ → ℂ) : star v ⬝ᵥ v = ((vn v ^ 2 : ℝ) : ℂ) := by
  unfold vn
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Complex.conj_mul']

theorem star_dot_conjTranspose_mulVec {κ μ : Type*} [Fintype κ] [Fintype μ] (A : Matrix κ μ ℂ)
    (x : μ → ℂ) (v : κ → ℂ) : star x ⬝ᵥ (Aᴴ *ᵥ v) = star (A *ᵥ x) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec]

lemma vn_eq_zero {κ : Type*} [Fintype κ] (v : κ → ℂ) (h : vn v = 0) : v = 0 := by
  have h2 : ∑ k, ‖v k‖ ^ 2 = 0 := by rw [← vn_sq, h]; ring
  funext k
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖v i‖)).mp h2 k
    (Finset.mem_univ k)
  simpa using h3

section Cay
variable {T : Type*} [Fintype T] [DecidableEq T]

lemma vn_le_cayley_den (A : Matrix T T ℂ) (hA : A.IsHermitian) (v : T → ℂ) :
    vn v ≤ vn ((1 + (Complex.I / 2) • A) *ᵥ v) := by
  set N : Matrix T T ℂ := 1 + (Complex.I / 2) • A with hN
  have hNN : Nᴴ * N = 1 + ((1 / 4 : ℝ) : ℂ) • (Aᴴ * A) := by
    rw [hN, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hA.eq]
    have hc : star (Complex.I / 2) = -(Complex.I / 2) := by
      simp [Complex.ext_iff]; norm_num
    rw [hc, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hI : Complex.I / 2 * -(Complex.I / 2) = ((1 / 4 : ℝ) : ℂ) := by
      push_cast
      rw [show Complex.I / 2 * -(Complex.I / 2) = -(Complex.I * Complex.I) / 4 by ring,
        Complex.I_mul_I]
      ring
    rw [hI, neg_smul]
    abel
  have h1 : star (N *ᵥ v) ⬝ᵥ (N *ᵥ v) = star v ⬝ᵥ v +
      ((1 / 4 : ℝ) : ℂ) * (star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)) := by
    rw [← star_dot_conjTranspose_mulVec, Matrix.mulVec_mulVec, hNN, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      ← Matrix.mulVec_mulVec, star_dot_conjTranspose_mulVec, smul_eq_mul]
  rw [dot_self, dot_self, dot_self] at h1
  have h2 : vn (N *ᵥ v) ^ 2 = vn v ^ 2 + (1 / 4) * vn (A *ᵥ v) ^ 2 := by
    have := h1
    exact_mod_cast this
  have h3 : vn v ^ 2 ≤ vn (N *ᵥ v) ^ 2 := by
    rw [h2]; nlinarith [sq_nonneg (vn (A *ᵥ v))]
  exact (pow_le_pow_iff_left₀ (vn_nonneg v) (vn_nonneg _) two_ne_zero).mp h3

lemma isUnit_cayley_den (A : Matrix T T ℂ) (hA : A.IsHermitian) :
    IsUnit (1 + (Complex.I / 2) • A).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have h0 : (1 + (Complex.I / 2) • A) *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub]
    exact sub_eq_zero.mpr hvw
  have h1 := vn_le_cayley_den A hA (v - w)
  rw [h0] at h1
  have h2 : vn (0 : T → ℂ) = 0 := by unfold vn; simp
  rw [h2] at h1
  have h3 : vn (v - w) = 0 := le_antisymm h1 (vn_nonneg _)
  exact sub_eq_zero.mp (vn_eq_zero _ h3)

lemma isUnit_cayley_den' (A : Matrix T T ℂ) (hA : A.IsHermitian) :
    IsUnit (1 - (Complex.I / 2) • A).det := by
  have h := isUnit_cayley_den (-A) (by simpa using hA.neg)
  simpa [sub_eq_add_neg] using h

/-- The Cayley transform of a Hermitian matrix is unitary. -/
lemma cayley_unitary (A : Matrix T T ℂ) (hA : A.IsHermitian) :
    cayley A ∈ Matrix.unitaryGroup T ℂ := by
  set B : Matrix T T ℂ := (Complex.I / 2) • A with hB
  set Np : Matrix T T ℂ := 1 + B with hNp
  set Nm : Matrix T T ℂ := 1 - B with hNm
  have hu := isUnit_cayley_den A hA
  have hc : Commute Nm Np :=
    (Commute.one_left (1 + B)).sub_left ((Commute.one_right B).add_right (Commute.refl B))
  have hstar : star Np = Nm := by
    rw [hNp, hNm, hB, star_add, star_one, star_smul, Matrix.star_eq_conjTranspose A, hA.eq]
    have : star (Complex.I / 2) = -(Complex.I / 2) := by simp [Complex.ext_iff]; norm_num
    rw [this, neg_smul, ← sub_eq_add_neg]
  have hstar' : star Nm = Np := by rw [← hstar, star_star]
  rw [Matrix.mem_unitaryGroup_iff]
  unfold cayley
  rw [← hNp, ← hNm, star_mul, Matrix.star_eq_conjTranspose Np⁻¹, Matrix.conjTranspose_nonsing_inv,
    ← Matrix.star_eq_conjTranspose, hstar, hstar']
  -- Nm * Np⁻¹ * (Nm⁻¹ * Np) = 1
  have hu' : IsUnit Nm.det := isUnit_cayley_den' A hA
  have hcinv : Commute Np⁻¹ Nm⁻¹ := by
    show Np⁻¹ * Nm⁻¹ = Nm⁻¹ * Np⁻¹
    rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, hc.eq]
  calc Nm * Np⁻¹ * (Nm⁻¹ * Np) = Nm * (Np⁻¹ * Nm⁻¹) * Np := by noncomm_ring
    _ = Nm * (Nm⁻¹ * Np⁻¹) * Np := by rw [hcinv.eq]
    _ = (Nm * Nm⁻¹) * (Np⁻¹ * Np) := by noncomm_ring
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hu', Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

end Cay

end TN3


namespace T37

open scoped Matrix.Norms.L2Operator

lemma unitary_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℂ) (hM : M ∈ Matrix.unitaryGroup κ ℂ) (e : ι ≃ κ) :
    M.submatrix e e ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    ← Matrix.star_eq_conjTranspose, hM, Matrix.submatrix_one_equiv]

section Lift2
variable {P : Params} {I : Instance P} {X : List (Site P)}

lemma liftSysX_add {α : Type*} (A B : Matrix (LocBasis P.d0 X.length × α)
    (LocBasis P.d0 X.length × α) ℂ) :
    liftSysX I X (A + B) = liftSysX I X A + liftSysX I X B := by
  classical
  ext p q
  simp only [liftSysX, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

lemma liftSysX_sub {α : Type*} (A B : Matrix (LocBasis P.d0 X.length × α)
    (LocBasis P.d0 X.length × α) ℂ) :
    liftSysX I X (A - B) = liftSysX I X A - liftSysX I X B := by
  classical
  ext p q
  simp only [liftSysX, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> simp

lemma liftSysX_smul {α : Type*} (c : ℂ) (A : Matrix (LocBasis P.d0 X.length × α)
    (LocBasis P.d0 X.length × α) ℂ) :
    liftSysX I X (c • A) = c • liftSysX I X A := by
  classical
  ext p q
  simp only [liftSysX, Matrix.of_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-- The lifted stacked jump map. -/
noncomputable def liftJ {d : ℕ}
    (J : Matrix (Fin d × LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ) :
    Matrix (Fin d × Sys I) (Sys I) ℂ :=
  open Classical in
  Matrix.of fun p σ => if AgreeOff I X p.2 σ then J (p.1, locCfg I X p.2) (locCfg I X σ) else 0

lemma gJ_liftJ {d : ℕ} (J : Matrix (Fin d × LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ) :
    gJ (liftJ (I := I) J) = liftSysX I X (gJ J) := by
  classical
  ext ⟨σ', a⟩ ⟨σ, b⟩
  simp only [gJ, liftSysX, liftJ, Matrix.of_apply]
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => simp [occ]
    | succ k =>
      simp only [occ, Fin.cases_zero, Fin.cases_succ]
      by_cases h : AgreeOff I X σ' σ
      · rw [if_pos (agreeOff_symm h), if_pos h]
      · rw [if_neg (fun h' => h (agreeOff_symm h')), if_neg h, star_zero]
  | succ k =>
    cases b using Fin.cases with
    | zero => simp only [occ, Fin.cases_zero, Fin.cases_succ]
    | succ k' => simp [occ]

lemma gJ_isHermitian' {σ : Type*} {d : ℕ} (J : Matrix (Fin d × σ) σ ℂ) : (gJ J).IsHermitian := by
  ext ⟨i, μ⟩ ⟨j, ν⟩
  simp only [Matrix.conjTranspose_apply, gJ, Matrix.of_apply]
  cases μ using Fin.cases <;> cases ν using Fin.cases <;> simp [occ]

variable (hXs : ∀ x ∈ X, x ∈ I.sites) (hXn : X.Nodup) (hsn : I.sites.Nodup)
include hXs hXn hsn

lemma liftSysX_inv {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix (LocBasis P.d0 X.length × α) (LocBasis P.d0 X.length × α) ℂ) (hB : IsUnit B.det) :
    liftSysX I X B⁻¹ = (liftSysX I X B)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← liftSysX_mul hXs hXn hsn, Matrix.mul_nonsing_inv _ hB, liftSysX_one hXs hXn hsn]

lemma liftSysX_cayley {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix (LocBasis P.d0 X.length × α) (LocBasis P.d0 X.length × α) ℂ) (hA : A.IsHermitian) :
    liftSysX I X (cayley A) = cayley (liftSysX I X A) := by
  unfold cayley
  rw [liftSysX_mul hXs hXn hsn, liftSysX_inv hXs hXn hsn _ (TN3.isUnit_cayley_den A hA),
    liftSysX_sub, liftSysX_add, liftSysX_one hXs hXn hsn, liftSysX_smul]

lemma cayleyJ_liftJ {d : ℕ} (h : ℝ)
    (J : Matrix (Fin d × LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ) :
    cayleyJ h (liftJ (I := I) J) = liftSysX I X (cayleyJ h J) := by
  unfold cayleyJ
  have hH : (((Real.sqrt h : ℝ) : ℂ) • gJ J).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (gJ_isHermitian' J).eq]
    simp [Complex.conj_ofReal]
  rw [liftSysX_cayley hXs hXn hsn _ hH, liftSysX_smul, gJ_liftJ]

lemma norm_liftJ_le {d : ℕ}
    (J : Matrix (Fin d × LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ) :
    ‖liftJ (I := I) J‖ ≤ ‖J‖ := by
  classical
  refine TN3.opNorm_le_of_vn _ _ (norm_nonneg _) fun v => ?_
  set w : Sys I → (LocBasis P.d0 X.length → ℂ) := fun σ c => v (glue I X c σ) with hw
  have hMv : ∀ p : Fin d × Sys I, (liftJ (I := I) J *ᵥ v) p = (J *ᵥ w p.2) (p.1, locCfg I X p.2) := by
    intro p
    simp only [Matrix.mulVec, dotProduct, liftJ, Matrix.of_apply]
    have e : ∀ q1 : Sys I, (if AgreeOff I X p.2 q1 then J (p.1, locCfg I X p.2) (locCfg I X q1)
        else 0) * v q1 = if AgreeOff I X p.2 q1 then
          J (p.1, locCfg I X p.2) (locCfg I X q1) * v q1 else 0 := by
      intro q1; split_ifs <;> simp
    simp only [e]
    rw [sum_fiber hXs hXn hsn p.2 (fun q1 => J (p.1, locCfg I X p.2) (locCfg I X q1) * v q1)]
    simp only [locCfg_glue hXs hXn hsn, hw]
  have hwg : ∀ (c : LocBasis P.d0 X.length) (ρ : Sys I), w (glue I X c ρ) = w ρ := by
    intro c ρ
    funext x
    simp only [hw]
    rw [glue_congr x (glue_agree c ρ)]
  have key : TN3.vn (liftJ (I := I) J *ᵥ v) ^ 2 ≤ (‖J‖ * TN3.vn v) ^ 2 := by
    rw [TN3.vn_sq, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [hMv]
    rw [sum_decomp hXs hXn hsn]
    simp only [hwg, locCfg_glue hXs hXn hsn]
    have h1 : ∀ ρ, ∑ c : LocBasis P.d0 X.length, ∑ k : Fin d, ‖(J *ᵥ w ρ) (k, c)‖ ^ 2 =
        TN3.vn (J *ᵥ w ρ) ^ 2 := by
      intro ρ; rw [TN3.vn_sq, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [h1]
    have h2 : ∀ ρ, TN3.vn (J *ᵥ w ρ) ^ 2 ≤ ‖J‖ ^ 2 * TN3.vn (w ρ) ^ 2 := by
      intro ρ
      have := pow_le_pow_left₀ (TN3.vn_nonneg _) (TN3.vn_mulVec J (w ρ)) 2
      rwa [mul_pow] at this
    refine (Finset.sum_le_sum fun ρ _ => h2 ρ).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, mul_pow, TN3.vn_sq v, sum_decomp hXs hXn hsn]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [TN3.vn_sq]
  exact (pow_le_pow_iff_left₀ (TN3.vn_nonneg _) (mul_nonneg (norm_nonneg _) (TN3.vn_nonneg _))
    two_ne_zero).mp key

lemma liftSys_unitary (A : Matrix (LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ)
    (hA : A ∈ Matrix.unitaryGroup _ ℂ) : liftSys I X A ∈ Matrix.unitaryGroup (Sys I) ℂ := by
  classical
  set e1 : LocBasis P.d0 X.length × Unit ≃ LocBasis P.d0 X.length := Equiv.prodPUnit _
  set e2 : Sys I ≃ Sys I × Unit := (Equiv.prodPUnit _).symm
  have hA' : A.submatrix e1 e1 ∈ Matrix.unitaryGroup _ ℂ := unitary_submatrix A hA e1
  have hL := liftSysX_unitary hXs hXn hsn _ hA'
  have e : liftSys I X A = (liftSysX I X (A.submatrix e1 e1)).submatrix e2 e2 := by
    ext σ' σ
    simp only [liftSys, liftSysX, Matrix.submatrix_apply, Matrix.of_apply]
    rfl
  rw [e]
  exact unitary_submatrix _ hL e2

end Lift2

end T37


namespace T37

open scoped Matrix.Norms.L2Operator

open scoped Kronecker

section Bath
variable {σ β : Type*} [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β] {d : ℕ}

lemma kron_one_unitary {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (A : Matrix m m ℂ) (hA : A ∈ Matrix.unitaryGroup m ℂ) :
    (A ⊗ₖ (1 : Matrix k k ℂ)) ∈ Matrix.unitaryGroup (m × k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose, hA, Matrix.mul_one,
    Matrix.one_kronecker_one]

lemma sysOnly_eq (U : Matrix σ σ ℂ) : sysOnly (β := β) (d := d) U = U ⊗ₖ (1 : Matrix _ _ ℂ) := by
  ext p q
  simp only [sysOnly, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma sysOnly_unitary (U : Matrix σ σ ℂ) (hU : U ∈ Matrix.unitaryGroup σ ℂ) :
    sysOnly (β := β) (d := d) U ∈ Matrix.unitaryGroup _ ℂ := by
  rw [sysOnly_eq]; exact kron_one_unitary U hU

lemma sysOnly_conjTranspose (U : Matrix σ σ ℂ) :
    (sysOnly (β := β) (d := d) U)ᴴ = sysOnly Uᴴ := by
  ext p q
  simp only [Matrix.conjTranspose_apply, sysOnly, Matrix.of_apply]
  by_cases h : p.2 = q.2
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

lemma sysOnly_one : sysOnly (σ := σ) (β := β) (d := d) 1 = 1 := by
  rw [sysOnly_eq, Matrix.one_kronecker_one]

/-- Split the bath configuration at bath `b`. -/
def eB (b : β) : OccSp σ β d ≃ (σ × Fin (d + 1)) × ({c // c ≠ b} → Fin (d + 1)) :=
  ((Equiv.refl σ).prodCongr (Equiv.funSplitAt b (Fin (d + 1)))).trans (Equiv.prodAssoc _ _ _).symm

lemma eB_apply (b : β) (p : OccSp σ β d) :
    eB b p = ((p.1, p.2 b), fun c => p.2 c.1) := rfl

lemma onBath_eq (b : β) (A : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ) :
    onBath (σ := σ) (β := β) (d := d) b A = (A ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix (eB b) (eB b) := by
  classical
  ext p q
  simp only [onBath, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, eB_apply]
  have hiff : (∀ c, c ≠ b → p.2 c = q.2 c) ↔ (fun c : {c // c ≠ b} => p.2 c.1) = fun c => q.2 c.1 := by
    constructor
    · intro h; funext c; exact h c.1 c.2
    · intro h c hc; exact congrFun h ⟨c, hc⟩
  by_cases h : ∀ c, c ≠ b → p.2 c = q.2 c
  · rw [if_pos h, if_pos (hiff.mp h), mul_one]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), mul_zero]

lemma onBath_unitary (b : β) (A : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ)
    (hA : A ∈ Matrix.unitaryGroup _ ℂ) :
    onBath (σ := σ) (β := β) (d := d) b A ∈ Matrix.unitaryGroup _ ℂ := by
  rw [onBath_eq]
  exact unitary_submatrix _ (kron_one_unitary A hA) (eB b)

lemma onBath_conjTranspose (b : β) (A : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ) :
    (onBath (σ := σ) (β := β) (d := d) b A)ᴴ = onBath b Aᴴ := by
  rw [onBath_eq, onBath_eq, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

/-- A gate that preserves the occupation of bath `b` does not touch it. -/
lemma not_touches_of (M : Matrix (OccSp σ β d) (OccSp σ β d) ℂ) (b : β)
    (hM : ∀ p q, M p q ≠ 0 → p.2 b = q.2 b) : ¬ Touches M b := by
  classical
  simp only [Touches, not_not]
  ext p q
  simp only [projOcc, Matrix.diagonal_mul, Matrix.mul_diagonal, Finset.mem_singleton, forall_eq]
  by_cases h : M p q = 0
  · simp [h]
  · rw [hM p q h, mul_comm]

lemma not_touches_sysOnly (U : Matrix σ σ ℂ) (b : β) :
    ¬ Touches (sysOnly (β := β) (d := d) U) b := by
  refine not_touches_of _ b fun p q hpq => ?_
  simp only [sysOnly, Matrix.of_apply] at hpq
  by_cases h : p.2 = q.2
  · rw [h]
  · simp [h] at hpq

lemma not_touches_onBath (b b' : β) (hb : b' ≠ b)
    (A : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ) :
    ¬ Touches (onBath (σ := σ) (β := β) (d := d) b' A) b := by
  classical
  refine not_touches_of _ b fun p q hpq => ?_
  simp only [onBath, Matrix.of_apply] at hpq
  by_cases h : ∀ c, c ≠ b' → p.2 c = q.2 c
  · exact h b (Ne.symm hb)
  · simp [h] at hpq

/-- Every collision gate touches at most one bath. -/
lemma touches_one (g : CollGate σ β d) (b c : β) (hb : Touches g.mat b) (hc : Touches g.mat c) :
    b = c := by
  cases g with
  | ham U => exact absurd hb (not_touches_sysOnly U b)
  | jump b' J h lam adj =>
    by_cases h1 : b' = b
    · by_cases h2 : b' = c
      · rw [← h1, ← h2]
      · exact absurd hc (not_touches_onBath c b' h2 _)
    · exact absurd hb (not_touches_onBath b b' h1 _)

end Bath

end T37


namespace T37

open scoped Matrix.Norms.L2Operator

section Gates
variable {P : Params} (I : Instance P) (M : ℕ) (h : ℝ)

open Classical in
/-- The collision gate of a word letter. -/
noncomputable def toCG (x : Fin I.nT × Fin M × Bool) : CollGate (Sys I) (BJ I M) (dEm1 P) :=
  if hJ : (I.term x.1).IsJump ∧ (I.term x.1).Retained then
    .jump ⟨(x.1, x.2.1), hJ⟩ (liftJ (I := I) (X := (I.term x.1).supp) (Jloc (I.term x.1))) h
      (lamE I x.1) x.2.2
  else if (I.term x.1).Retained then
    .ham (if x.2.2 then (liftSys I (I.term x.1).supp (cayley ((h : ℂ) • (I.term x.1).hamC)))ᴴ
      else liftSys I (I.term x.1).supp (cayley ((h : ℂ) • (I.term x.1).hamC)))
  else .ham 1

variable {I M h}

lemma toCG_mat (hI : I.Valid) (x : Fin I.nT × Fin M × Bool) :
    (toCG I M h x).mat = if x.2.2 then (occGate I M h x.1 x.2.1)ᴴ else occGate I M h x.1 x.2.1 := by
  classical
  have hXs := hI.supp_sub x.1
  have hXn := hI.supp_nodup x.1
  have hsn := hI.sites_nodup
  unfold toCG occGate
  by_cases hJ : (I.term x.1).IsJump ∧ (I.term x.1).Retained
  · rw [dif_pos hJ, dif_pos hJ]
    simp only [CollGate.mat]
    rw [cayleyJ_liftJ hXs hXn hsn]
    by_cases ha : x.2.2 = true
    · rw [if_pos ha, if_pos ha]
      exact (onBath_conjTranspose _ _).symm
    · rw [if_neg ha, if_neg ha]
  · rw [dif_neg hJ, dif_neg hJ]
    by_cases hR : (I.term x.1).Retained
    · rw [if_pos hR, if_pos hR]
      simp only [CollGate.mat]
      by_cases ha : x.2.2 = true
      · rw [if_pos ha, if_pos ha, sysOnly_conjTranspose]
      · rw [if_neg ha, if_neg ha]
    · rw [if_neg hR, if_neg hR]
      simp only [CollGate.mat, sysOnly_one]
      split_ifs <;> simp

lemma toCG_unitary (hI : I.Valid) (x : Fin I.nT × Fin M × Bool) :
    (toCG I M h x).mat ∈ Matrix.unitaryGroup _ ℂ := by
  classical
  have hXs := hI.supp_sub x.1
  have hXn := hI.supp_nodup x.1
  have hsn := hI.sites_nodup
  unfold toCG
  by_cases hJ : (I.term x.1).IsJump ∧ (I.term x.1).Retained
  · rw [dif_pos hJ]
    simp only [CollGate.mat]
    have hU : cayleyJ h (liftJ (I := I) (X := (I.term x.1).supp) (Jloc (I.term x.1))) ∈
        Matrix.unitaryGroup _ ℂ := by
      unfold cayleyJ
      apply TN3.cayley_unitary
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (gJ_isHermitian' _).eq]
      simp [Complex.conj_ofReal]
    apply onBath_unitary
    split_ifs
    · exact Unitary.star_mem hU
    · exact hU
  · rw [dif_neg hJ]
    by_cases hR : (I.term x.1).Retained
    · rw [if_pos hR]
      simp only [CollGate.mat]
      have hham : ((h : ℂ) • (I.term x.1).hamC).IsHermitian := by
        have hnj : ¬ (I.term x.1).IsJump := fun hj => hJ ⟨hj, hR⟩
        unfold Term.hamC
        revert hnj
        cases hd : (I.term x.1).data with
        | ham H =>
          intro _
          have := hI.herm x.1 H hd
          simp only
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, this.eq]
          simp [Complex.conj_ofReal]
        | jump L =>
          intro hnj
          exact absurd (by unfold Term.IsJump; rw [hd]; trivial) hnj
      have hU := liftSys_unitary hXs hXn hsn _ (TN3.cayley_unitary _ hham)
      apply sysOnly_unitary
      split_ifs
      · exact Unitary.star_mem hU
      · exact hU
    · rw [if_neg hR]
      simp only [CollGate.mat, sysOnly_one]
      exact one_mem _

lemma wordU_eq (hI : I.Valid) (w : Word I M) :
    wordU I M h w = orderedProd ((w.map (toCG I M h)).map CollGate.mat) := by
  unfold wordU
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  exact (toCG_mat hI x).symm

end Gates

end T37


namespace T37

open scoped Matrix.Norms.L2Operator

lemma opNorm_eq' {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) :
    opNorm A = ‖A‖ := rfl

lemma opNorm_sq_le_frob {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq μ] (A : Matrix κ μ ℂ) :
    ‖A‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  set F := ∑ i, ∑ j, ‖A i j‖ ^ 2 with hF
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hb : ‖A‖ ≤ Real.sqrt F := by
    refine TN3.opNorm_le_of_vn _ _ (Real.sqrt_nonneg _) fun v => ?_
    have key : TN3.vn (A *ᵥ v) ^ 2 ≤ (Real.sqrt F * TN3.vn v) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hF0, TN3.vn_sq, TN3.vn_sq, hF, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : ‖(A *ᵥ v) i‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
        simp only [Matrix.mulVec, dotProduct]
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖v j‖)
      calc ‖(A *ᵥ v) i‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖v j‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ _ := h2
    exact (pow_le_pow_iff_left₀ (TN3.vn_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (TN3.vn_nonneg _)) two_ne_zero).mp key
  calc ‖A‖ ^ 2 ≤ Real.sqrt F ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = F := Real.sq_sqrt hF0

lemma sum_fin_dite_le {n m : ℕ} (g : Fin m → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ∑ μ : Fin n, (if h : μ.val < m then g ⟨μ.val, h⟩ else 0) ≤ ∑ i : Fin m, g i := by
  set F : ℕ → ℝ := fun k => if h : k < m then g ⟨k, h⟩ else 0 with hFdef
  have h1 : ∑ μ : Fin n, (if h : μ.val < m then g ⟨μ.val, h⟩ else 0) = ∑ k ∈ Finset.range n, F k :=
    Fin.sum_univ_eq_sum_range F n
  have h2 : ∑ i : Fin m, g i = ∑ k ∈ Finset.range m, F k := by
    rw [← Fin.sum_univ_eq_sum_range F m]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hFdef, i.isLt]
  rw [h1, h2]
  have hF0 : ∀ k, 0 ≤ F k := fun k => by
    simp only [hFdef]; split_ifs; exact hg _; exact le_refl _
  have hFz : ∀ k, m ≤ k → F k = 0 := fun k hk => by
    simp only [hFdef]; rw [dif_neg (by omega)]
  by_cases hnm : n ≤ m
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hnm)
      (fun k _ _ => hF0 k)
  · push_neg at hnm
    rw [← Finset.sum_range_add_sum_Ico _ hnm.le]
    have : ∑ k ∈ Finset.Ico m n, F k = 0 :=
      Finset.sum_eq_zero fun k hk => hFz k (Finset.mem_Ico.mp hk).1
    rw [this, add_zero]

lemma norm_cmat_sq {d0 m : ℕ} (A : QIMat d0 m) (s s' : LocBasis d0 m) :
    ‖cmat A s s'‖ ^ 2 = (((A s s').1 : ℝ) ^ 2 + ((A s s').2 : ℝ) ^ 2) := by
  simp only [cmat, Matrix.map_apply, toC]
  rw [← Complex.normSq_eq_norm_sq]
  have : ((A s s').1 : ℂ) + ((A s s').2 : ℂ) * Complex.I =
      (((A s s').1 : ℝ) : ℂ) + (((A s s').2 : ℝ) : ℂ) * Complex.I := by push_cast; rfl
  rw [this, Complex.normSq_add_mul_I]

lemma frob_cmat {d0 m : ℕ} (A : QIMat d0 m) :
    ∑ s, ∑ s', ‖cmat A s s'‖ ^ 2 = ((frobSqQ A : ℚ) : ℝ) := by
  simp only [norm_cmat_sq, frobSqQ]
  push_cast
  rfl

variable {P : Params}

lemma frob_Jloc (t : Term P) (L : List (QIMat P.d0 t.supp.length)) (hd : t.data = .jump L) :
    ∑ p, ∑ s, ‖Jloc t p s‖ ^ 2 ≤ ((t.frobSq : ℚ) : ℝ) := by
  have hj : t.jumpsC = L.map cmat := by unfold Term.jumpsC; rw [hd]
  have hf : t.frobSq = (L.map frobSqQ).sum := by unfold Term.frobSq; rw [hd]
  have e1 : ∀ p : Fin (dEm1 P) × LocBasis P.d0 t.supp.length, ∀ s,
      ‖Jloc t p s‖ ^ 2 = if h : p.1.val < L.length then ‖cmat (L.get ⟨p.1.val, h⟩) p.2 s‖ ^ 2
        else 0 := by
    intro p s
    simp only [Jloc, Matrix.of_apply]
    have hlen : t.jumpsC.length = L.length := by rw [hj, List.length_map]
    by_cases h : p.1.val < L.length
    · rw [dif_pos (hlen ▸ h), dif_pos h]
      simp only [List.get_eq_getElem]
      rw [List.getElem_of_eq hj, List.getElem_map]
    · rw [dif_neg (by rw [hlen]; exact h), dif_neg h, norm_zero]
      norm_num
  simp only [e1]
  rw [Fintype.sum_prod_type]
  have e2 : ∀ μ : Fin (dEm1 P), ∑ s : LocBasis P.d0 t.supp.length, ∑ s',
      (if h : μ.val < L.length then ‖cmat (L.get ⟨μ.val, h⟩) s s'‖ ^ 2 else 0) =
      if h : μ.val < L.length then ∑ s, ∑ s', ‖cmat (L.get ⟨μ.val, h⟩) s s'‖ ^ 2 else 0 := by
    intro μ
    split_ifs <;> simp
  simp only [e2]
  refine (sum_fin_dite_le (fun i : Fin L.length => ∑ s, ∑ s', ‖cmat (L.get i) s s'‖ ^ 2)
    (fun i => Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun s' _ => sq_nonneg _)).trans
    (le_of_eq ?_)
  simp only [frob_cmat]
  rw [hf, Rat.cast_list_sum, List.map_map, ← Fin.sum_univ_fun_getElem]
  simp [List.get_eq_getElem]

end T37


namespace T37

open scoped Matrix.Norms.L2Operator

lemma dyadic_sq_ge (F : ℝ) : 4 * F ≤ dyadicScale F ^ 2 := by
  unfold dyadicScale
  set k : ℤ := ⌈Real.logb 4 (4 * F)⌉ with hk
  by_cases hF : F ≤ 0
  · nlinarith [sq_nonneg ((2 : ℝ) ^ k)]
  · push_neg at hF
    have h4F : 0 < 4 * F := by linarith
    have e1 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ (k : ℝ) := by
      rw [Real.rpow_intCast, sq, ← mul_zpow]; norm_num
    rw [e1]
    have h2 : Real.logb 4 (4 * F) ≤ (k : ℝ) := Int.le_ceil _
    calc 4 * F = (4 : ℝ) ^ (Real.logb 4 (4 * F)) := (Real.rpow_logb (by norm_num) (by norm_num) h4F).symm
      _ ≤ (4 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2

variable {P : Params}

lemma jump_gate_cond {I : Instance P} (hI : I.Valid) (e : Fin I.nT)
    (hJ : (I.term e).IsJump ∧ (I.term e).Retained) :
    4 * opNorm (liftJ (I := I) (X := (I.term e).supp) (Jloc (I.term e))) ^ 2 ≤ lamE I e := by
  have hXs := hI.supp_sub e
  have hXn := hI.supp_nodup e
  have hsn := hI.sites_nodup
  rw [opNorm_eq']
  have h1 := norm_liftJ_le (I := I) hXs hXn hsn (Jloc (I.term e))
  have h2 := opNorm_sq_le_frob (Jloc (I.term e))
  obtain ⟨hj, hR⟩ := hJ
  unfold Term.IsJump at hj
  unfold lamE
  rw [if_pos hR]
  revert hj
  cases hd : (I.term e).data with
  | ham H => intro hj; exact absurd hj (by simp)
  | jump L =>
    intro _
    have h3 := frob_Jloc (I.term e) L hd
    have h4 := dyadic_sq_ge (((I.term e).frobSq : ℚ) : ℝ)
    have h5 : ‖liftJ (I := I) (X := (I.term e).supp) (Jloc (I.term e))‖ ^ 2 ≤
        ‖Jloc (I.term e)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    simp only
    linarith

end T37

namespace A3

open TN KR QAlgorithms A1

section TwoTerm
variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] [CompleteSpace 𝔹]

lemma hasDerivAt_expR (Y : 𝔹) (u : ℝ) :
    HasDerivAt (fun v : ℝ => NormedSpace.exp ((v : ℂ) • Y)) (NormedSpace.exp ((u : ℂ) • Y) * Y) u := by
  have := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y u
  simpa only [Complex.coe_smul] using this

lemma hasDerivAt_expR' (Y : 𝔹) (u : ℝ) :
    HasDerivAt (fun v : ℝ => NormedSpace.exp ((v : ℂ) • Y)) (Y * NormedSpace.exp ((u : ℂ) • Y)) u := by
  have := hasDerivAt_exp_smul_const' (𝕂 := ℝ) Y u
  simpa only [Complex.coe_smul] using this

lemma hasDerivAt_expR_rev (Y : 𝔹) (s u : ℝ) :
    HasDerivAt (fun v : ℝ => NormedSpace.exp (((s - v : ℝ) : ℂ) • Y))
      (-(Y * NormedSpace.exp (((s - u : ℝ) : ℂ) • Y))) u := by
  have h1 := hasDerivAt_expR' Y (s - u)
  have h2 : HasDerivAt (fun v : ℝ => s - v) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub s
  have h3 := h1.scomp u h2
  have e : (-1 : ℝ) • (Y * NormedSpace.exp (((s - u : ℝ) : ℂ) • Y)) =
      -(Y * NormedSpace.exp (((s - u : ℝ) : ℂ) • Y)) := neg_one_smul ℝ _
  rw [e] at h3
  exact h3

lemma comm_exp_bound (X Y : 𝔹) (hY : ∀ u : ℝ, 0 ≤ u → ‖NormedSpace.exp ((u : ℂ) • Y)‖ ≤ 1)
    (s : ℝ) (hs : 0 ≤ s) :
    ‖X * NormedSpace.exp ((s : ℂ) • Y) - NormedSpace.exp ((s : ℂ) • Y) * X‖ ≤
      s * ‖X * Y - Y * X‖ := by
  set f : ℝ → 𝔹 := fun u => NormedSpace.exp ((u : ℂ) • Y) * X *
    NormedSpace.exp (((s - u : ℝ) : ℂ) • Y) with hf
  set f' : ℝ → 𝔹 := fun u => NormedSpace.exp ((u : ℂ) • Y) * (Y * X - X * Y) *
    NormedSpace.exp (((s - u : ℝ) : ℂ) • Y) with hf'
  have hd : ∀ u, HasDerivAt f (f' u) u := by
    intro u
    have h1 := ((hasDerivAt_expR Y u).mul_const X).mul (hasDerivAt_expR_rev Y s u)
    convert h1 using 1
    · rfl
    · rw [hf']
      beta_reduce
      noncomm_ring
  have hbound : ∀ u ∈ Set.Ico (0 : ℝ) s, ‖f' u‖ ≤ ‖X * Y - Y * X‖ := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hsu : 0 ≤ s - u := by linarith [hu.2]
    have a1 := hY u hu0
    have a2 := hY (s - u) hsu
    simp only [hf']
    refine (norm_mul_le _ _).trans ?_
    have a3 : ‖NormedSpace.exp ((u : ℂ) • Y) * (Y * X - X * Y)‖ ≤ ‖X * Y - Y * X‖ := by
      refine (norm_mul_le _ _).trans ?_
      rw [norm_sub_rev (Y * X)]
      calc ‖NormedSpace.exp ((u : ℂ) • Y)‖ * ‖X * Y - Y * X‖ ≤ 1 * ‖X * Y - Y * X‖ :=
            mul_le_mul_of_nonneg_right a1 (norm_nonneg _)
        _ = _ := one_mul _
    calc ‖NormedSpace.exp ((u : ℂ) • Y) * (Y * X - X * Y)‖ *
          ‖NormedSpace.exp (((s - u : ℝ) : ℂ) • Y)‖ ≤ ‖X * Y - Y * X‖ * 1 :=
          mul_le_mul a3 a2 (norm_nonneg _) (norm_nonneg _)
      _ = _ := mul_one _
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (f' := f')
    (C := ‖X * Y - Y * X‖) (a := 0) (b := s) (fun u _ => (hd u).hasDerivWithinAt) hbound s
    ⟨hs, le_refl s⟩
  have e1 : f s = NormedSpace.exp ((s : ℂ) • Y) * X := by
    show NormedSpace.exp ((s : ℂ) • Y) * X * NormedSpace.exp (((s - s : ℝ) : ℂ) • Y) = _
    rw [sub_self, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, mul_one]
  have e0 : f 0 = X * NormedSpace.exp ((s : ℂ) • Y) := by
    show NormedSpace.exp (((0 : ℝ) : ℂ) • Y) * X * NormedSpace.exp (((s - 0 : ℝ) : ℂ) • Y) = _
    rw [sub_zero, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, one_mul]
  rw [e1, e0, sub_zero] at hb
  rw [norm_sub_rev]
  linarith [hb]

/-- **Two-term product formula** with a commutator bound. -/
lemma two_term (X Y : 𝔹) (hX : ∀ u : ℝ, 0 ≤ u → ‖NormedSpace.exp ((u : ℂ) • X)‖ ≤ 1)
    (hY : ∀ u : ℝ, 0 ≤ u → ‖NormedSpace.exp ((u : ℂ) • Y)‖ ≤ 1)
    (hZ : ∀ u : ℝ, 0 ≤ u → ‖NormedSpace.exp ((u : ℂ) • (X + Y))‖ ≤ 1) (h : ℝ) (hh : 0 ≤ h) :
    ‖NormedSpace.exp ((h : ℂ) • X) * NormedSpace.exp ((h : ℂ) • Y) -
        NormedSpace.exp ((h : ℂ) • (X + Y))‖ ≤ h ^ 2 / 2 * ‖X * Y - Y * X‖ := by
  set C := ‖X * Y - Y * X‖ with hC
  set F : ℝ → 𝔹 := fun s => NormedSpace.exp ((s : ℂ) • X) * NormedSpace.exp ((s : ℂ) • Y) *
    NormedSpace.exp (((h - s : ℝ) : ℂ) • (X + Y)) with hF
  set F' : ℝ → 𝔹 := fun s => NormedSpace.exp ((s : ℂ) • X) *
    (X * NormedSpace.exp ((s : ℂ) • Y) - NormedSpace.exp ((s : ℂ) • Y) * X) *
    NormedSpace.exp (((h - s : ℝ) : ℂ) • (X + Y)) with hF'
  have hd : ∀ s, HasDerivAt F (F' s) s := by
    intro s
    have h1 := ((hasDerivAt_expR X s).mul (hasDerivAt_expR Y s)).mul
      (hasDerivAt_expR_rev (X + Y) h s)
    convert h1 using 1
    · rfl
    · rw [hF']
      simp only [Pi.mul_apply]
      noncomm_ring
  set G : ℝ → 𝔹 := fun s => F s - F 0 with hG
  have hGd : ∀ s, HasDerivAt G (F' s) s := fun s => (hd s).sub_const (F 0)
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) h, ‖F' s‖ ≤ s * C := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hhs : 0 ≤ h - s := by linarith [hs.2]
    have a1 := hX s hs0
    have a2 := hZ (h - s) hhs
    have a3 := comm_exp_bound X Y hY s hs0
    simp only [hF']
    refine (norm_mul_le _ _).trans ?_
    have a4 : ‖NormedSpace.exp ((s : ℂ) • X) *
        (X * NormedSpace.exp ((s : ℂ) • Y) - NormedSpace.exp ((s : ℂ) • Y) * X)‖ ≤ s * C := by
      refine (norm_mul_le _ _).trans ?_
      calc ‖NormedSpace.exp ((s : ℂ) • X)‖ *
            ‖X * NormedSpace.exp ((s : ℂ) • Y) - NormedSpace.exp ((s : ℂ) • Y) * X‖
          ≤ 1 * (s * C) := mul_le_mul a1 a3 (norm_nonneg _) zero_le_one
        _ = s * C := one_mul _
    calc ‖NormedSpace.exp ((s : ℂ) • X) *
          (X * NormedSpace.exp ((s : ℂ) • Y) - NormedSpace.exp ((s : ℂ) • Y) * X)‖ *
          ‖NormedSpace.exp (((h - s : ℝ) : ℂ) • (X + Y))‖ ≤ (s * C) * 1 :=
          mul_le_mul a4 a2 (norm_nonneg _) (by positivity)
      _ = s * C := mul_one _
  have hB : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s ^ 2 / 2 * C) (s * C) s := by
    intro s
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have := (h2.div_const 2).mul_const C
    have e : 2 * s / 2 * C = s * C := by ring
    rw [e] at this
    exact this
  have hfin := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := G) (f' := F') (a := 0)
    (b := h) (fun s _ => (hGd s).continuousAt.continuousWithinAt)
    (fun s _ => (hGd s).hasDerivWithinAt) (B := fun s => s ^ 2 / 2 * C) (B' := fun s => s * C)
    (by simp [hG]) hB hbound ⟨hh, le_refl h⟩
  have eh : F h = NormedSpace.exp ((h : ℂ) • X) * NormedSpace.exp ((h : ℂ) • Y) := by
    show NormedSpace.exp ((h : ℂ) • X) * NormedSpace.exp ((h : ℂ) • Y) *
      NormedSpace.exp (((h - h : ℝ) : ℂ) • (X + Y)) = _
    rw [sub_self, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, mul_one]
  have e0 : F 0 = NormedSpace.exp ((h : ℂ) • (X + Y)) := by
    show NormedSpace.exp (((0 : ℝ) : ℂ) • X) * NormedSpace.exp (((0 : ℝ) : ℂ) • Y) *
      NormedSpace.exp (((h - 0 : ℝ) : ℂ) • (X + Y)) = _
    rw [sub_zero, Complex.ofReal_zero, zero_smul, zero_smul, NormedSpace.exp_zero, one_mul,
      one_mul]
  simp only [hG, eh, e0] at hfin
  exact hfin

end TwoTerm

end A3

namespace A3

open TN KR QAlgorithms A1

section Tele
variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℂ 𝔹] [CompleteSpace 𝔹]

lemma double_sum_succ {m : ℕ} (c : Fin (m + 1) → Fin (m + 1) → ℝ) :
    ∑ e : Fin (m + 1), ∑ f : Fin (m + 1), (if e < f then c e f else 0) =
      (∑ e : Fin m, ∑ f : Fin m, if e < f then c e.castSucc f.castSucc else 0) +
        ∑ e : Fin m, c e.castSucc (Fin.last m) := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, if_true,
    lt_irrefl, if_false, add_zero]
  have h1 : ∀ f : Fin m, ¬ (Fin.last m < f.castSucc) := fun f => by
    simp [Fin.lt_def, Fin.coe_castSucc, Fin.val_last]
  simp only [h1, if_false, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib]

/-- **Ordered product formula** in a Banach algebra, for generators of contraction semigroups
closed under addition. -/
lemma trotter_gen (G : 𝔹 → Prop) (hG0 : G 0) (hGadd : ∀ a b, G a → G b → G (a + b))
    (hGc : ∀ a, G a → ∀ u : ℝ, 0 ≤ u → ‖NormedSpace.exp ((u : ℂ) • a)‖ ≤ 1)
    (h : ℝ) (hh : 0 ≤ h) : ∀ (m : ℕ) (X : Fin m → 𝔹), (∀ e, G (X e)) →
    ‖(List.ofFn fun e => NormedSpace.exp ((h : ℂ) • X e)).reverse.prod -
        NormedSpace.exp ((h : ℂ) • ∑ e, X e)‖ ≤
      h ^ 2 / 2 * ∑ e : Fin m, ∑ f : Fin m, if e < f then ‖X e * X f - X f * X e‖ else 0 := by
  intro m
  induction m with
  | zero => intro X _; simp [NormedSpace.exp_zero]
  | succ m ih =>
    intro X hX
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.prod_cons, Fin.sum_univ_castSucc, double_sum_succ]
    set S := ∑ e : Fin m, X e.castSucc with hSdef
    set Y := X (Fin.last m) with hYdef
    set P := (List.ofFn fun e : Fin m => NormedSpace.exp ((h : ℂ) • X e.castSucc)).reverse.prod
      with hPdef
    have ih' := ih (fun e => X e.castSucc) (fun e => hX _)
    have hS : G S := Finset.sum_induction _ G hGadd hG0 (fun e _ => hX _)
    have hY : G Y := hX _
    have two := two_term Y S (hGc Y hY) (hGc S hS) (hGc (Y + S) (hGadd _ _ hY hS)) h hh
    have hEY : ‖NormedSpace.exp ((h : ℂ) • Y)‖ ≤ 1 := hGc Y hY h hh
    have e : NormedSpace.exp ((h : ℂ) • Y) * P - NormedSpace.exp ((h : ℂ) • (S + Y)) =
        NormedSpace.exp ((h : ℂ) • Y) * (P - NormedSpace.exp ((h : ℂ) • S)) +
          (NormedSpace.exp ((h : ℂ) • Y) * NormedSpace.exp ((h : ℂ) • S) -
            NormedSpace.exp ((h : ℂ) • (Y + S))) := by
      rw [add_comm S Y, mul_sub]; abel
    rw [e]
    have hcomm : ‖Y * S - S * Y‖ ≤ ∑ e : Fin m, ‖X e.castSucc * Y - Y * X e.castSucc‖ := by
      have : Y * S - S * Y = ∑ e : Fin m, (Y * X e.castSucc - X e.castSucc * Y) := by
        rw [hSdef, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      rw [this]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [norm_sub_rev]
    have b1 : ‖NormedSpace.exp ((h : ℂ) • Y) * (P - NormedSpace.exp ((h : ℂ) • S))‖ ≤
        h ^ 2 / 2 * ∑ e : Fin m, ∑ f : Fin m,
          if e < f then ‖X e.castSucc * X f.castSucc - X f.castSucc * X e.castSucc‖ else 0 := by
      refine (norm_mul_le _ _).trans ?_
      calc ‖NormedSpace.exp ((h : ℂ) • Y)‖ * ‖P - NormedSpace.exp ((h : ℂ) • S)‖
          ≤ 1 * ‖P - NormedSpace.exp ((h : ℂ) • S)‖ :=
            mul_le_mul_of_nonneg_right hEY (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact ih'
    have b2 : ‖NormedSpace.exp ((h : ℂ) • Y) * NormedSpace.exp ((h : ℂ) • S) -
        NormedSpace.exp ((h : ℂ) • (Y + S))‖ ≤
        h ^ 2 / 2 * ∑ e : Fin m, ‖X e.castSucc * Y - Y * X e.castSucc‖ :=
      two.trans (mul_le_mul_of_nonneg_left hcomm (by positivity))
    refine (norm_add_le _ _).trans ?_
    rw [mul_add]
    exact add_le_add b1 b2

end Tele

end A3

namespace T37

section Count
variable {P : Params} {I : Instance P} {M : ℕ}

/-- The number of visits of the label `b` in a word. -/
def cnt (b : Fin I.nT × Fin M) (w : Word I M) : ℕ :=
  w.countP (fun x => decide ((x.1, x.2.1) = b))

lemma cnt_append (b : Fin I.nT × Fin M) (w1 w2 : Word I M) :
    cnt b (w1 ++ w2) = cnt b w1 + cnt b w2 := List.countP_append

lemma cnt_adjWord (b : Fin I.nT × Fin M) (w : Word I M) : cnt b (adjWord w) = cnt b w := by
  unfold cnt adjWord
  rw [List.countP_reverse, List.countP_map]
  rfl

lemma cnt_flatMap {α : Type*} (b : Fin I.nT × Fin M) (l : List α) (f : α → Word I M) :
    cnt b (l.flatMap f) = (l.map fun a => cnt b (f a)).sum := by
  unfold cnt
  rw [List.countP_flatMap]
  rfl

lemma length_le_one_of_eq {α : Type*} (l : List α) (c : α) (hn : l.Nodup) (h : ∀ x ∈ l, x = c) :
    l.length ≤ 1 := by
  have hs : l ⊆ [c] := fun x hx => by rw [h x hx]; exact List.mem_singleton_self c
  have := (hn.subperm hs).length_le
  simpa using this

lemma cnt_le_one (b : Fin I.nT × Fin M) (w : Word I M) (hn : w.Nodup)
    (hf : ∀ x ∈ w, x.2.2 = false) : cnt b w ≤ 1 := by
  unfold cnt
  rw [List.countP_eq_length_filter]
  apply length_le_one_of_eq _ (b.1, b.2, false) (hn.filter _)
  intro x hx
  rw [List.mem_filter, decide_eq_true_eq] at hx
  obtain ⟨hxw, hxb⟩ := hx
  have h2 := hf x hxw
  obtain ⟨e, m, a⟩ := x
  obtain ⟨b1, b2⟩ := b
  simp only [Prod.mk.injEq] at hxb h2 ⊢
  exact ⟨hxb.1, hxb.2, h2⟩

lemma mem_fwdWord (act : Fin I.nT → Prop) (Ω : Set (Site P)) (periods : List (Fin M))
    (x : Fin I.nT × Fin M × Bool) (hx : x ∈ fwdWord I M act Ω periods) :
    x.2.1 ∈ periods ∧ x.2.2 = false ∧ (I.term x.1).Retained ∧ ∀ y ∈ (I.term x.1).supp, y ∈ Ω := by
  classical
  unfold fwdWord at hx
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq] at hx
  obtain ⟨m, hm, e, ⟨_, hR, hΩ⟩, rfl⟩ := hx
  exact ⟨hm, rfl, hR, hΩ⟩

lemma fwdWord_nodup (act : Fin I.nT → Prop) (Ω : Set (Site P)) (periods : List (Fin M))
    (hp : periods.Nodup) : (fwdWord I M act Ω periods).Nodup := by
  classical
  unfold fwdWord
  rw [List.nodup_flatMap]
  refine ⟨fun m _ => ?_, ?_⟩
  · apply List.Nodup.map
    · intro e e' hee; simp only [Prod.mk.injEq] at hee; exact hee.1
    · exact (List.nodup_finRange _).filter _
  · refine hp.imp fun {m m'} hmm => ?_
    rw [Function.onFun, List.disjoint_left]
    intro x hx hx'
    simp only [List.mem_map] at hx hx'
    obtain ⟨e, _, rfl⟩ := hx
    obtain ⟨e', _, he'⟩ := hx'
    simp only [Prod.mk.injEq] at he'
    exact hmm he'.2.1.symm

open Classical in
lemma cnt_fwdWord_le (b : Fin I.nT × Fin M) (act : Fin I.nT → Prop) (Ω : Set (Site P))
    (periods : List (Fin M)) (hp : periods.Nodup) :
    cnt b (fwdWord I M act Ω periods) ≤
      (if b.2 ∈ periods ∧ (I.term b.1).Retained ∧ ∀ y ∈ (I.term b.1).supp, y ∈ Ω then 1 else 0) := by
  classical
  split_ifs with hc
  · refine cnt_le_one b _ (fwdWord_nodup act Ω periods hp) fun x hx => ?_
    exact (mem_fwdWord act Ω periods x hx).2.1
  · apply le_of_eq
    unfold cnt
    rw [List.countP_eq_zero]
    intro x hx hxb
    rw [decide_eq_true_eq] at hxb
    apply hc
    obtain ⟨h1, _, h3, h4⟩ := mem_fwdWord act Ω periods x hx
    rw [← hxb]
    exact ⟨h1, h3, h4⟩

lemma cnt_fwdWord_le_one (b : Fin I.nT × Fin M) (act : Fin I.nT → Prop) (Ω : Set (Site P))
    (periods : List (Fin M)) (hp : periods.Nodup) : cnt b (fwdWord I M act Ω periods) ≤ 1 := by
  refine (cnt_fwdWord_le b act Ω periods hp).trans ?_
  split_ifs <;> omega

end Count

end T37

namespace A4

open QAlgorithms

section Circ
variable {σ β : Type*} [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β] {d : ℕ}

/-- `X` vanishes unless every bath outside `F` is in vacuum (on both sides). -/
def VacOff (F : Finset β) (X : Matrix (OccSp σ β d) (OccSp σ β d) ℂ) : Prop :=
  ∀ p q, X p q ≠ 0 → ∀ b, b ∉ F → p.2 b = 0 ∧ q.2 b = 0

lemma vacOff_mono {F G : Finset β} (hFG : F ⊆ G) {X : Matrix (OccSp σ β d) (OccSp σ β d) ℂ}
    (h : VacOff F X) : VacOff G X := fun p q hpq b hb => h p q hpq b (fun hbF => hb (hFG hbF))

lemma vacOff_init (Z : Matrix σ σ ℂ) :
    VacOff (∅ : Finset β) ((vacOcc : Matrix (OccSp σ β d) σ ℂ) * Z * (vacOcc : Matrix (OccSp σ β d) σ ℂ)ᴴ) := by
  intro p q hpq b _
  by_contra hc
  apply hpq
  simp only [Matrix.mul_apply, vacOcc, vacIso, Matrix.conjTranspose_apply, Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [not_and_or] at hc
  rcases hc with hc | hc
  · have : ∀ j, (if p = (j, fun _ => (0 : Fin (d + 1))) then (1 : ℂ) else 0) = 0 := by
      intro j; rw [if_neg]; intro hp; rw [hp] at hc; exact hc rfl
    simp [this]
  · rw [if_neg, star_zero, mul_zero]
    intro hq; rw [hq] at hc; exact hc rfl

lemma ptrace_init (Z : Matrix σ σ ℂ) :
    ptrace ((vacOcc : Matrix (OccSp σ β d) σ ℂ) * Z * (vacOcc : Matrix (OccSp σ β d) σ ℂ)ᴴ) = Z := by
  ext i j
  simp only [ptrace, Matrix.of_apply, Matrix.mul_apply, vacOcc, vacIso, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (fun _ => (0 : Fin (d + 1)))]
  · simp [Finset.sum_ite_eq', Prod.mk.injEq]
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg, star_zero, mul_zero]
    intro h; apply hx; exact (Prod.mk.injEq _ _ _ _ ▸ h).2
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sysOnly_mul_apply (U : Matrix σ σ ℂ) (X : Matrix (OccSp σ β d) (OccSp σ β d) ℂ)
    (i : σ) (x : β → Fin (d + 1)) (r : OccSp σ β d) :
    (sysOnly (β := β) (d := d) U * X) (i, x) r = ∑ s1, U i s1 * X (s1, x) r := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s1 _ => ?_
  rw [Finset.sum_eq_single x]
  · simp [sysOnly]
  · intro y _ hy; simp [sysOnly, Ne.symm hy]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma ptrace_sysOnly (U : Matrix σ σ ℂ) (X : Matrix (OccSp σ β d) (OccSp σ β d) ℂ) :
    ptrace (sysOnly U * X * (sysOnly U)ᴴ) = U * ptrace X * Uᴴ := by
  ext i j
  have h2 : ∀ x : β → Fin (d + 1),
      (sysOnly (β := β) (d := d) U * X * (sysOnly (β := β) (d := d) U)ᴴ) (i, x) (j, x) =
      ∑ r1, (∑ s1, U i s1 * X (s1, x) (r1, x)) * star (U j r1) := by
    intro x
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r1 _ => ?_
    rw [Finset.sum_eq_single x]
    · rw [sysOnly_mul_apply, Matrix.conjTranspose_apply]
      simp [sysOnly]
    · intro y _ hy
      rw [Matrix.conjTranspose_apply]
      simp only [sysOnly, Matrix.of_apply]
      rw [if_neg (fun h => hy h.symm), star_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [ptrace, Matrix.of_apply, h2]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r1 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s1 _ => ?_
  simp only [Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]

lemma vacOff_sysOnly (U : Matrix σ σ ℂ) {F : Finset β} {X : Matrix (OccSp σ β d) (OccSp σ β d) ℂ}
    (h : VacOff F X) : VacOff F (sysOnly U * X * (sysOnly U)ᴴ) := by
  intro p q hpq b hb
  by_contra hc
  apply hpq
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero; intro r _
  rw [Matrix.conjTranspose_apply]
  by_cases h3 : q.2 = r.2
  · apply mul_eq_zero_of_left
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero; intro s _
    by_cases h1 : p.2 = s.2
    · by_cases h2 : X s r = 0
      · simp [h2]
      · exfalso; apply hc
        have := h s r h2 b hb
        rw [h1, h3]; exact this
    · simp [sysOnly, h1]
  · simp [sysOnly, h3]


lemma sum_split_bath {M : Type*} [AddCommMonoid M] (b : β) (f : Fin (d + 1) → M → M)
    (g : (β → Fin (d + 1)) → M) (hf : ∀ k, f k 0 = 0) (hadd : ∀ k m m', f k (m + m') = f k m + f k m')
    (hg : ∀ y, y b ≠ 0 → g y = 0) :
    ∑ x : β → Fin (d + 1), f (x b) (g (Function.update x b 0)) = ∑ k, f k (∑ y, g y) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := fun x => x b)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsum : ∀ (s : Finset (β → Fin (d + 1))) , ∑ x ∈ s, f k (g (Function.update x b 0)) =
      f k (∑ x ∈ s, g (Function.update x b 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hf]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, hadd]
  have e1 : ∑ x ∈ Finset.univ.filter (fun x : β → Fin (d + 1) => x b = k), f (x b) (g (Function.update x b 0))
      = ∑ x ∈ Finset.univ.filter (fun x : β → Fin (d + 1) => x b = k), f k (g (Function.update x b 0)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [e1, hsum]
  congr 1
  rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun y : β → Fin (d + 1) => y b = 0) (f := g)
    (fun y _ hy => by by_contra h; exact hy (hg y h))]
  refine Finset.sum_nbij' (fun x => Function.update x b 0) (fun y => Function.update y b k) ?_ ?_ ?_ ?_ ?_
  · intro x _; simp
  · intro y _; simp
  · intro x hx
    have := (Finset.mem_filter.mp hx).2
    funext c; by_cases hc : c = b
    · subst hc; simp [this]
    · simp [Function.update_of_ne hc]
  · intro y hy
    have := (Finset.mem_filter.mp hy).2
    funext c; by_cases hc : c = b
    · subst hc; simp [this]
    · simp [Function.update_of_ne hc]
  · intro x _; rfl

lemma ptrace_onBath (b : β) (A : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ) {F : Finset β}
    (hb : b ∉ F) {X : Matrix (OccSp σ β d) (OccSp σ β d) ℂ} (h : VacOff F X) :
    ptrace (onBath b A * X * (onBath b A)ᴴ) =
      ptrace ((A * (vacIso (0 : Fin (d + 1)) : Matrix (σ × Fin (d + 1)) σ ℂ)) * ptrace X *
        (A * (vacIso (0 : Fin (d + 1)) : Matrix (σ × Fin (d + 1)) σ ℂ))ᴴ) := by
  classical
  have hX : ∀ s r, X s r ≠ 0 → s.2 b = 0 ∧ r.2 b = 0 := fun s r hsr => h s r hsr b hb
  -- entries of the left side
  have hG : ∀ (i : σ) (x : β → Fin (d + 1)) (s : OccSp σ β d),
      onBath (σ := σ) (β := β) (d := d) b A (i, x) s =
        if ∀ c, c ≠ b → x c = s.2 c then A (i, x b) (s.1, s.2 b) else 0 := fun i x s => rfl
  have hL : ∀ (i j : σ) (x : β → Fin (d + 1)),
      (onBath (σ := σ) (β := β) (d := d) b A * X * (onBath (σ := σ) (β := β) (d := d) b A)ᴴ) (i, x) (j, x) =
        ∑ r1, ∑ s1, A (i, x b) (s1, 0) * X (s1, Function.update x b 0) (r1, Function.update x b 0) *
          star (A (j, x b) (r1, 0)) := by
    intro i j x
    set x0 := Function.update x b 0 with hx0
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r1 _ => ?_
    rw [Finset.sum_eq_single x0]
    · rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s1 _ => ?_
      rw [Finset.sum_eq_single x0]
      · rw [Matrix.conjTranspose_apply, hG, hG]
        have hag : ∀ c, c ≠ b → x c = x0 c := fun c hc => by rw [hx0, Function.update_of_ne hc]
        rw [if_pos hag, if_pos hag]
        simp [hx0]
      · intro y _ hy
        by_cases hXy : X (s1, y) (r1, x0) = 0
        · simp [hXy]
        · have hy0 := (hX _ _ hXy).1
          rw [hG]
          rw [if_neg]
          · simp
          · intro hag
            apply hy
            funext c
            by_cases hc : c = b
            · subst hc; simp only at hy0; rw [hy0, hx0]; simp
            · rw [hx0, Function.update_of_ne hc]; exact (hag c hc).symm
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · intro y _ hy
      rw [Matrix.conjTranspose_apply, hG]
      by_cases hag : ∀ c, c ≠ b → x c = (r1, y).2 c
      · rw [if_pos hag]
        rw [Matrix.mul_apply]
        have : ∑ s, onBath (σ := σ) (β := β) (d := d) b A (i, x) s * X s (r1, y) = 0 := by
          apply Finset.sum_eq_zero; intro s _
          by_cases hXs : X s (r1, y) = 0
          · simp [hXs]
          · exfalso
            have hy0 := (hX _ _ hXs).2
            apply hy
            funext c
            by_cases hc : c = b
            · subst hc; simp only at hy0; rw [hy0, hx0]; simp
            · rw [hx0, Function.update_of_ne hc]; exact (hag c hc).symm
        rw [this, zero_mul]
      · rw [if_neg hag, star_zero, mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  -- right side entries
  have hAV : ∀ (k : Fin (d + 1)) (s1 : σ) (i : σ),
      (A * (vacIso (0 : Fin (d + 1)) : Matrix (σ × Fin (d + 1)) σ ℂ)) (i, k) s1 = A (i, k) (s1, 0) := by
    intro k s1 i
    rw [Matrix.mul_apply, Finset.sum_eq_single (s1, 0)]
    · simp [vacIso]
    · intro p _ hp; simp [vacIso, hp]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  ext i j
  have hR : ∀ k : Fin (d + 1), ((A * (vacIso (0 : Fin (d + 1)) : Matrix (σ × Fin (d + 1)) σ ℂ)) *
      ptrace X * (A * (vacIso (0 : Fin (d + 1)) : Matrix (σ × Fin (d + 1)) σ ℂ))ᴴ) (i, k) (j, k) =
      ∑ r1, ∑ s1, A (i, k) (s1, 0) * ptrace X s1 r1 * star (A (j, k) (r1, 0)) := by
    intro k
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r1 _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply, hAV]
    refine Finset.sum_congr rfl fun s1 _ => ?_
    rw [hAV]
  have LHS_eq : ptrace (onBath (σ := σ) (β := β) (d := d) b A * X *
      (onBath (σ := σ) (β := β) (d := d) b A)ᴴ) i j = ∑ x : β → Fin (d + 1), ∑ r1, ∑ s1,
        A (i, x b) (s1, 0) * X (s1, Function.update x b 0) (r1, Function.update x b 0) *
          star (A (j, x b) (r1, 0)) := by
    simp only [ptrace, Matrix.of_apply]
    exact Finset.sum_congr rfl (fun x _ => hL i j x)
  have RHS_eq : ptrace ((A * (vacIso (0 : Fin (d + 1)) : Matrix (σ × Fin (d + 1)) σ ℂ)) * ptrace X *
      (A * (vacIso (0 : Fin (d + 1)) : Matrix (σ × Fin (d + 1)) σ ℂ))ᴴ) i j =
      ∑ k : Fin (d + 1), ∑ r1, ∑ s1, A (i, k) (s1, 0) * ptrace X s1 r1 * star (A (j, k) (r1, 0)) := by
    simp only [ptrace, Matrix.of_apply] at hR ⊢
    exact Finset.sum_congr rfl (fun k _ => hR k)
  rw [LHS_eq, RHS_eq, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r1 _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s1 _ => ?_
  have key := sum_split_bath (M := ℂ) b
    (fun k (m : ℂ) => A (i, k) (s1, 0) * m * star (A (j, k) (r1, 0)))
    (fun y => X (s1, y) (r1, y)) (fun k => by simp) (fun k m m' => by ring)
    (fun y hy => by
      by_contra hne
      exact hy (hX _ _ hne).1)
  rw [key]
  rfl

lemma vacOff_onBath (b : β) (A : Matrix (σ × Fin (d + 1)) (σ × Fin (d + 1)) ℂ) {F : Finset β}
    {X : Matrix (OccSp σ β d) (OccSp σ β d) ℂ} (h : VacOff F X) :
    VacOff (insert b F) (onBath b A * X * (onBath b A)ᴴ) := by
  classical
  intro p q hpq c hc
  rw [Finset.mem_insert, not_or] at hc
  obtain ⟨hcb, hcF⟩ := hc
  by_contra hcon
  apply hpq
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero; intro r _
  rw [Matrix.conjTranspose_apply]
  by_cases hq : ∀ c', c' ≠ b → q.2 c' = r.2 c'
  · apply mul_eq_zero_of_left
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero; intro s _
    by_cases hp : ∀ c', c' ≠ b → p.2 c' = s.2 c'
    · by_cases hX : X s r = 0
      · simp [hX]
      · exfalso; apply hcon
        have := h s r hX c hcF
        rw [hp c hcb, hq c hcb]; exact this
    · simp [onBath, hp]
  · simp [onBath, hq]

end Circ

end A4

namespace A4

open QAlgorithms

section Word
variable {P : Params} {I : Instance P} {M : ℕ} {h : ℝ}

/-- The composed occurrence channel of a word (head first). -/
noncomputable def chanW (I : Instance P) (h : ℝ) (w : Word I M) : Superop (Sys I) (Sys I) :=
  w.foldl (fun Φ x => occChannel I h x.1 ∘ Φ) id

open Classical in
/-- The bath labels used by a word. -/
noncomputable def usedF (w : Word I M) : Finset (BJ I M) :=
  Finset.univ.filter fun b => b.1 ∈ w.map fun x => (x.1, x.2.1)

lemma wordU_singleton (x : Fin I.nT × Fin M × Bool) :
    wordU I M h [x] = if x.2.2 then (occGate I M h x.1 x.2.1)ᴴ else occGate I M h x.1 x.2.1 := by
  simp [wordU, LindbladShallow.orderedProd]

lemma wordU_append' (w1 w2 : Word I M) :
    wordU I M h (w1 ++ w2) = wordU I M h w2 * wordU I M h w1 := by
  unfold wordU
  rw [List.map_append]
  unfold LindbladShallow.orderedProd
  rw [List.foldl_append]
  generalize List.foldl (fun acc A => A * acc) 1 (List.map (fun x =>
    if x.2.2 = true then (occGate I M h x.1 x.2.1)ᴴ else occGate I M h x.1 x.2.1) w1) = Y
  generalize (List.map (fun x =>
    if x.2.2 = true then (occGate I M h x.1 x.2.1)ᴴ else occGate I M h x.1 x.2.1) w2) = l
  induction l generalizing Y with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih (a * Y), ih (a * 1), Matrix.mul_one, Matrix.mul_assoc]

lemma circ_step (hI : I.Valid) (Z : Matrix (Sys I) (Sys I) ℂ) :
    ∀ w : Word I M, (∀ x ∈ w, x.2.2 = false) → (w.map fun x => (x.1, x.2.1)).Nodup →
      VacOff (usedF w) (wordU I M h w * E0 I M * Z * (wordU I M h w * E0 I M)ᴴ) ∧
      ptrace (wordU I M h w * E0 I M * Z * (wordU I M h w * E0 I M)ᴴ) = chanW I h w Z := by
  classical
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro _ _
    have e : wordU I M h ([] : Word I M) = 1 := by simp [wordU, LindbladShallow.orderedProd]
    rw [e, Matrix.one_mul]
    refine ⟨vacOff_mono (Finset.empty_subset _) (vacOff_init Z), ?_⟩
    simp only [chanW, List.foldl_nil, id]
    exact ptrace_init Z
  | append_singleton w x ih =>
    intro hadj hnd
    have hadj' : ∀ y ∈ w, y.2.2 = false := fun y hy => hadj y (List.mem_append_left _ hy)
    rw [List.map_append, List.nodup_append] at hnd
    obtain ⟨hnd1, _, hdisj⟩ := hnd
    obtain ⟨ihV, ihP⟩ := ih hadj' hnd1
    have hx2 : x.2.2 = false := hadj x (List.mem_append_right _ (List.mem_singleton_self x))
    set X := wordU I M h w * E0 I M * Z * (wordU I M h w * E0 I M)ᴴ with hXdef
    have hG : wordU I M h (w ++ [x]) = occGate I M h x.1 x.2.1 * wordU I M h w := by
      rw [wordU_append', wordU_singleton, hx2]; rfl
    have hXnew : wordU I M h (w ++ [x]) * E0 I M * Z * (wordU I M h (w ++ [x]) * E0 I M)ᴴ =
        occGate I M h x.1 x.2.1 * X * (occGate I M h x.1 x.2.1)ᴴ := by
      rw [hG, hXdef]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hXnew]
    have hchan : chanW I h (w ++ [x]) Z = occChannel I h x.1 (chanW I h w Z) := by
      simp [chanW, List.foldl_append]
    rw [hchan, ← ihP]
    have hsub : usedF w ⊆ usedF (w ++ [x]) := by
      intro b hb
      simp only [usedF, Finset.mem_filter, Finset.mem_univ, true_and, List.map_append,
        List.mem_append] at hb ⊢
      exact Or.inl hb
    unfold occGate occChannel
    by_cases hJ : (I.term x.1).IsJump ∧ (I.term x.1).Retained
    · rw [dif_pos hJ, if_pos hJ]
      have hb : (⟨(x.1, x.2.1), hJ⟩ : BJ I M) ∉ usedF w := by
        intro hmem
        have h1 : (x.1, x.2.1) ∈ w.map (fun y => (y.1, y.2.1)) := (Finset.mem_filter.mp hmem).2
        exact hdisj _ h1 _ (by simp) rfl
      refine ⟨?_, ?_⟩
      · refine vacOff_mono ?_ (vacOff_onBath _ _ ihV)
        intro b hbm
        rcases Finset.mem_insert.mp hbm with hbe | hbm
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [hbe]
          simp
        · exact hsub hbm
      · exact ptrace_onBath _ _ hb ihV
    · rw [dif_neg hJ, if_neg hJ]
      by_cases hR : (I.term x.1).Retained
      · rw [if_pos hR, if_pos hR]
        refine ⟨vacOff_mono hsub (vacOff_sysOnly _ ihV), ?_⟩
        rw [ptrace_sysOnly]
        rfl
      · rw [if_neg hR, if_neg hR]
        simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, id]
        exact ⟨vacOff_mono hsub ihV, trivial⟩

end Word

end A4

namespace A4

open QAlgorithms

section Full
variable {P : Params} {I : Instance P} {M : ℕ} {h : ℝ}

/-- The occurrence-channel composition with a general initial map. -/
noncomputable def chanWi (I : Instance P) (h : ℝ) (init : Superop (Sys I) (Sys I))
    (w : List (Fin I.nT × Fin M × Bool)) : Superop (Sys I) (Sys I) :=
  w.foldl (fun Φ x => occChannel I h x.1 ∘ Φ) init

lemma chanWi_eq (init : Superop (Sys I) (Sys I)) (w : List (Fin I.nT × Fin M × Bool)) :
    chanWi I h init w = chanWi I h id w ∘ init := by
  induction w generalizing init with
  | nil => rfl
  | cons x w ih =>
    simp only [chanWi, List.foldl_cons] at ih ⊢
    rw [ih (occChannel I h x.1 ∘ init), ih (occChannel I h x.1 ∘ id)]
    rfl

lemma occChannel_not_ret (e : Fin I.nT) (he : ¬ (I.term e).Retained) : occChannel I h e = id := by
  unfold occChannel
  rw [if_neg (fun hJ => he hJ.2), if_neg he]

lemma foldl_filter_occ (l : List (Fin I.nT)) (p : Fin I.nT → Bool)
    (hp : ∀ e, p e = false → occChannel I h e = id) (init : Superop (Sys I) (Sys I)) :
    (l.filter p).foldl (fun Φ e => occChannel I h e ∘ Φ) init =
      l.foldl (fun Φ e => occChannel I h e ∘ Φ) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons]
    by_cases ha : p a = true
    · rw [if_pos ha, List.foldl_cons, List.foldl_cons, ih]
    · have ha' : p a = false := by simpa using ha
      rw [if_neg ha, List.foldl_cons, ih, hp a ha']
      rfl

open Classical in
lemma chanW_fwdWord (ps : List (Fin M)) :
    chanW I h (fwdWord I M (fun _ => True) Set.univ ps) = (periodChannel I h)^[ps.length] := by
  induction ps with
  | nil => rfl
  | cons m ps ih =>
    have e1 : fwdWord I M (fun _ => True) Set.univ (m :: ps) =
        fwdWord I M (fun _ => True) Set.univ [m] ++ fwdWord I M (fun _ => True) Set.univ ps := by
      unfold fwdWord; rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hc : chanW I h (fwdWord I M (fun _ => True) Set.univ (m :: ps)) =
        chanWi I h id (fwdWord I M (fun _ => True) Set.univ ps) ∘
          chanWi I h id (fwdWord I M (fun _ => True) Set.univ [m]) := by
      rw [e1]
      show chanWi I h id _ = _
      rw [chanWi, List.foldl_append, ← chanWi, chanWi_eq]
      rfl
    have hper : chanWi I h id (fwdWord I M (fun _ => True) Set.univ [m]) = periodChannel I h := by
      unfold chanWi fwdWord periodChannel
      rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldl_map]
      apply foldl_filter_occ
      intro e he
      apply occChannel_not_ret
      intro hR
      simp only [decide_eq_false_iff_not] at he
      exact he ⟨trivial, hR, fun _ _ => Set.mem_univ _⟩
    rw [hc, hper]
    have : chanWi I h id (fwdWord I M (fun _ => True) Set.univ ps) = (periodChannel I h)^[ps.length] := ih
    rw [this, List.length_cons, Function.iterate_succ]

lemma circuit_identity (hI : I.Valid) (mtot : ℕ) :
    isoChannel (collU I mtot h (fun _ => True) Set.univ * E0 I mtot) = (periodChannel I h)^[mtot] := by
  funext Z
  set w := fwdWord I mtot (fun _ => True) Set.univ (List.finRange mtot) with hw
  have hadj : ∀ x ∈ w, x.2.2 = false := fun x hx => (T37.mem_fwdWord _ _ _ x hx).2.1
  have hnd : (w.map fun x => (x.1, x.2.1)).Nodup := by
    apply List.Nodup.map_on _ (T37.fwdWord_nodup _ _ _ (List.nodup_finRange mtot))
    intro x hx y hy hxy
    obtain ⟨x1, x2, x3⟩ := x
    obtain ⟨y1, y2, y3⟩ := y
    have h1 := hadj _ hx
    have h2 := hadj _ hy
    simp only [Prod.mk.injEq] at hxy h1 h2 ⊢
    exact ⟨hxy.1, hxy.2, h1.trans h2.symm⟩
  have key := (circ_step (h := h) hI Z w hadj hnd).2
  have hc : collU I mtot h (fun _ => True) Set.univ = wordU I mtot h w := rfl
  show ptrace (collU I mtot h (fun _ => True) Set.univ * E0 I mtot * Z *
    (collU I mtot h (fun _ => True) Set.univ * E0 I mtot)ᴴ) = _
  rw [hc, key, hw, chanW_fwdWord, List.length_finRange]

end Full

end A4

namespace T37

open scoped Matrix.Norms.L2Operator

section LiftS
variable {P : Params} {I : Instance P} {X : List (Site P)}

lemma liftSys_add (A B : Matrix (LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ) :
    liftSys I X (A + B) = liftSys I X A + liftSys I X B := by
  classical
  ext p q; simp only [liftSys, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

lemma liftSys_sub (A B : Matrix (LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ) :
    liftSys I X (A - B) = liftSys I X A - liftSys I X B := by
  classical
  ext p q; simp only [liftSys, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

lemma liftSys_smul (c : ℂ) (A : Matrix (LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ) :
    liftSys I X (c • A) = c • liftSys I X A := by
  classical
  ext p q; simp only [liftSys, Matrix.of_apply, Matrix.smul_apply]; split_ifs <;> simp

lemma liftSys_zero : liftSys I X (0 : Matrix (LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ) = 0 := by
  classical
  ext p q; simp only [liftSys, Matrix.of_apply, Matrix.zero_apply]; split_ifs <;> simp

lemma liftSys_conjTranspose (A : Matrix (LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ) :
    (liftSys I X A)ᴴ = liftSys I X Aᴴ := by
  classical
  ext p q
  simp only [Matrix.conjTranspose_apply, liftSys, Matrix.of_apply]
  by_cases h : AgreeOff I X p q
  · rw [if_pos (agreeOff_symm h), if_pos h]
  · rw [if_neg (fun h' => h (agreeOff_symm h')), if_neg h, star_zero]

variable (hXs : ∀ x ∈ X, x ∈ I.sites) (hXn : X.Nodup) (hsn : I.sites.Nodup)
include hXs hXn hsn

lemma liftSys_mul (A B : Matrix (LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ) :
    liftSys I X (A * B) = liftSys I X A * liftSys I X B := by
  classical
  ext p q
  rw [Matrix.mul_apply]
  show (if AgreeOff I X p q then (A * B) (locCfg I X p) (locCfg I X q) else 0) = _
  by_cases hpq : AgreeOff I X p q
  · rw [if_pos hpq, Matrix.mul_apply]
    have e : ∀ r : Sys I, liftSys I X A p r * liftSys I X B r q =
        if AgreeOff I X p r then A (locCfg I X p) (locCfg I X r) * B (locCfg I X r) (locCfg I X q)
        else 0 := by
      intro r
      simp only [liftSys, Matrix.of_apply]
      by_cases h1 : AgreeOff I X p r
      · have h2 : AgreeOff I X r q := agreeOff_trans (agreeOff_symm h1) hpq
        rw [if_pos h1, if_pos h2, if_pos h1]
      · rw [if_neg h1, if_neg h1, zero_mul]
    simp only [e]
    rw [sum_fiber hXs hXn hsn p (fun r => A (locCfg I X p) (locCfg I X r) * B (locCfg I X r) (locCfg I X q))]
    simp only [locCfg_glue hXs hXn hsn]
  · rw [if_neg hpq]
    symm
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [liftSys, Matrix.of_apply]
    by_cases h1 : AgreeOff I X p r
    · have h2 : ¬ AgreeOff I X r q := fun h2 => hpq (agreeOff_trans h1 h2)
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

lemma liftSys_one :
    liftSys I X (1 : Matrix (LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ) = 1 := by
  classical
  ext p q
  simp only [liftSys, Matrix.of_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq; rw [if_pos (agreeOff_refl p), if_pos rfl, if_pos rfl]
  · rw [if_neg hpq]
    by_cases h : AgreeOff I X p q
    · rw [if_pos h, if_neg]
      intro he
      apply hpq
      have e1 := glue_locCfg hXs hXn hsn h
      have e2 := glue_locCfg hXs hXn hsn (agreeOff_refl q)
      rw [he] at e1
      exact e1.symm.trans e2
    · rw [if_neg h]

lemma liftSys_inv (B : Matrix (LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ)
    (hB : IsUnit B.det) : liftSys I X B⁻¹ = (liftSys I X B)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← liftSys_mul hXs hXn hsn, Matrix.mul_nonsing_inv _ hB, liftSys_one hXs hXn hsn]

lemma liftSys_cayley (A : Matrix (LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ)
    (hA : A.IsHermitian) : liftSys I X (cayley A) = cayley (liftSys I X A) := by
  unfold cayley
  rw [liftSys_mul hXs hXn hsn, liftSys_inv hXs hXn hsn _ (TN3.isUnit_cayley_den A hA),
    liftSys_sub, liftSys_add, liftSys_one hXs hXn hsn, liftSys_smul]

lemma norm_liftSys_le (C : Matrix (LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ) :
    ‖liftSys I X C‖ ≤ ‖C‖ := by
  classical
  refine TN3.opNorm_le_of_vn _ _ (norm_nonneg _) fun v => ?_
  set w : Sys I → (LocBasis P.d0 X.length → ℂ) := fun σ c => v (glue I X c σ) with hw
  have hMv : ∀ p : Sys I, (liftSys I X C *ᵥ v) p = (C *ᵥ w p) (locCfg I X p) := by
    intro p
    simp only [Matrix.mulVec, dotProduct, liftSys, Matrix.of_apply]
    have e : ∀ q1 : Sys I, (if AgreeOff I X p q1 then C (locCfg I X p) (locCfg I X q1)
        else 0) * v q1 = if AgreeOff I X p q1 then
          C (locCfg I X p) (locCfg I X q1) * v q1 else 0 := by
      intro q1; split_ifs <;> simp
    simp only [e]
    rw [sum_fiber hXs hXn hsn p (fun q1 => C (locCfg I X p) (locCfg I X q1) * v q1)]
    simp only [locCfg_glue hXs hXn hsn, hw]
  have hwg : ∀ (c : LocBasis P.d0 X.length) (ρ : Sys I), w (glue I X c ρ) = w ρ := by
    intro c ρ
    funext x
    simp only [hw]
    rw [glue_congr x (glue_agree c ρ)]
  have key : TN3.vn (liftSys I X C *ᵥ v) ^ 2 ≤ (‖C‖ * TN3.vn v) ^ 2 := by
    rw [TN3.vn_sq]
    simp only [hMv]
    rw [sum_decomp hXs hXn hsn]
    simp only [hwg, locCfg_glue hXs hXn hsn]
    have h1 : ∀ ρ, ∑ c : LocBasis P.d0 X.length, ‖(C *ᵥ w ρ) c‖ ^ 2 = TN3.vn (C *ᵥ w ρ) ^ 2 := by
      intro ρ; rw [TN3.vn_sq]
    simp only [h1]
    have h2 : ∀ ρ, TN3.vn (C *ᵥ w ρ) ^ 2 ≤ ‖C‖ ^ 2 * TN3.vn (w ρ) ^ 2 := by
      intro ρ
      have := pow_le_pow_left₀ (TN3.vn_nonneg _) (TN3.vn_mulVec C (w ρ)) 2
      rwa [mul_pow] at this
    refine (Finset.sum_le_sum fun ρ _ => h2 ρ).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, mul_pow, TN3.vn_sq v, sum_decomp hXs hXn hsn]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [TN3.vn_sq]
  exact (pow_le_pow_iff_left₀ (TN3.vn_nonneg _) (mul_nonneg (norm_nonneg _) (TN3.vn_nonneg _))
    two_ne_zero).mp key

end LiftS

end T37

namespace A4

open QAlgorithms T37

section Terms
variable {P : Params} {I : Instance P}

/-- The generator of one term. -/
noncomputable def Le (I : Instance P) (e : Fin I.nT) : Matrix (Sys I) (Sys I) ℂ →ₗ[ℂ] Matrix (Sys I) (Sys I) ℂ :=
  gksl (liftSys I (I.term e).supp (I.term e).hamC) ((I.term e).jumpsC.map (liftSys I (I.term e).supp))

lemma hamSup_sum {ι : Type*} (s : Finset ι) (H : ι → Matrix (Sys I) (Sys I) ℂ) :
    hamSup (∑ i ∈ s, H i) = ∑ i ∈ s, hamSup (H i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [A3.hamSup_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, A3.hamSup_add, ih]

lemma list_sum_flatMap {α γ : Type*} [AddCommMonoid γ] (l : List α) (g : α → List γ) :
    (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

lemma gen_eq : gen I = ∑ e, Le I e := by
  unfold gen gksl Le gksl
  rw [Finset.sum_add_distrib]
  congr 1
  · unfold hamTotal
    rw [hamSup_sum]
  · unfold jumpsTotal
    rw [List.map_flatMap, list_sum_flatMap, ← Fin.sum_univ_def]

lemma hamC_herm (hI : I.Valid) (e : Fin I.nT) : (I.term e).hamC.IsHermitian := by
  unfold Term.hamC
  cases hd : (I.term e).data with
  | ham H => exact hI.herm e H hd
  | jump L => exact Matrix.isHermitian_zero

lemma liftSys_herm (X : List (Site P)) (A : Matrix (LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ)
    (hA : A.IsHermitian) : (liftSys I X A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [liftSys_conjTranspose, hA.eq]

lemma Le_gksl (hI : I.Valid) (e : Fin I.nT) : IsGKSL (Le I e) :=
  ⟨liftSys I (I.term e).supp (I.term e).hamC, liftSys_herm _ _ (hamC_herm hI e),
    (I.term e).jumpsC.map (liftSys I (I.term e).supp), rfl⟩

lemma gen_gksl (hI : I.Valid) : IsGKSL (gen I) := by
  rw [gen_eq]
  apply Finset.sum_induction _ IsGKSL (fun a b ha hb => A3.isGKSL_add a b ha hb) A3.isGKSL_zero
  intro e _
  exact Le_gksl hI e

end Terms

end A4

namespace A4

open QAlgorithms T37

section Terms2
variable {P : Params} {I : Instance P}

lemma sum_fin_dite_eq {n m : ℕ} {γ : Type*} [AddCommMonoid γ] (g : Fin m → γ) (hmn : m ≤ n) :
    ∑ μ : Fin n, (if h : μ.val < m then g ⟨μ.val, h⟩ else 0) = ∑ i : Fin m, g i := by
  set F : ℕ → γ := fun k => if h : k < m then g ⟨k, h⟩ else 0 with hFdef
  have h1 : ∑ μ : Fin n, (if h : μ.val < m then g ⟨μ.val, h⟩ else 0) = ∑ k ∈ Finset.range n, F k :=
    Fin.sum_univ_eq_sum_range F n
  have h2 : ∑ i : Fin m, g i = ∑ k ∈ Finset.range m, F k := by
    rw [← Fin.sum_univ_eq_sum_range F m]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hFdef, i.isLt]
  rw [h1, h2, ← Finset.sum_range_add_sum_Ico _ hmn]
  have : ∑ k ∈ Finset.Ico m n, F k = 0 :=
    Finset.sum_eq_zero fun k hk => by
      simp only [hFdef]; rw [dif_neg (by have := (Finset.mem_Ico.mp hk).1; omega)]
  rw [this, add_zero]

lemma jumpSup_zero' : jumpSup (0 : Matrix (Sys I) (Sys I) ℂ) = 0 := by
  ext Z i j; simp [jumpSup]

lemma hamSup_scalar (c : ℂ) : hamSup (c • (1 : Matrix (Sys I) (Sys I) ℂ)) = 0 := by
  ext Z i j
  simp [hamSup, Matrix.smul_mul, Matrix.mul_smul]

lemma jumpSup_scalar (c : ℂ) : jumpSup (c • (1 : Matrix (Sys I) (Sys I) ℂ)) = 0 := by
  ext Z i j
  simp only [jumpSup, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, LinearMap.smul_apply, LinearMap.add_apply, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, LinearMap.zero_apply]
  have : star c * c = c * star c := mul_comm _ _
  rw [this]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.zero_apply]
  ring

lemma liftSys_nil (X : List (Site P)) (hX : X = [])
    (A : Matrix (LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ) :
    ∃ c : ℂ, liftSys I X A = c • (1 : Matrix (Sys I) (Sys I) ℂ) := by
  classical
  subst hX
  refine ⟨A (fun p => p.1.elim0) (fun p => p.1.elim0), ?_⟩
  ext σ' σ
  simp only [liftSys, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hAg : AgreeOff I [] σ' σ ↔ σ' = σ := by
    constructor
    · intro h; funext p; exact h p.1 p.2 (List.not_mem_nil)
    · intro h; rw [h]; exact agreeOff_refl σ
  have hl : ∀ τ : Sys I, locCfg I [] τ = fun p => p.1.elim0 := fun τ => funext fun p => p.1.elim0
  by_cases h : σ' = σ
  · rw [if_pos (hAg.mpr h), if_pos h, hl, hl, mul_one]
  · rw [if_neg (fun h' => h (hAg.mp h')), if_neg h, mul_zero]

lemma Le_removed (e : Fin I.nT) (he : ¬ (I.term e).Retained) : Le I e = 0 := by
  unfold Le gksl
  unfold Term.Retained at he
  rw [not_and_or, not_not] at he
  by_cases hs : (I.term e).supp = []
  · obtain ⟨c, hc⟩ := liftSys_nil (I := I) (I.term e).supp hs (I.term e).hamC
    rw [hc, hamSup_scalar, zero_add]
    apply List.sum_eq_zero
    intro f hf
    simp only [List.mem_map] at hf
    obtain ⟨M', ⟨L, _, rfl⟩, rfl⟩ := hf
    obtain ⟨c', hc'⟩ := liftSys_nil (I := I) (I.term e).supp hs L
    rw [hc', jumpSup_scalar]
  · have hz : (I.term e).IsZero := by
      rcases he with he | he
      · exact absurd he hs
      · exact not_not.mp he
    unfold Term.IsZero at hz
    unfold Term.hamC Term.jumpsC
    revert hz
    cases hd : (I.term e).data with
    | ham H =>
      intro hz
      simp only [List.map_nil, List.sum_nil, add_zero]
      rw [hz]
      have : cmat (0 : QIMat P.d0 (I.term e).supp.length) = 0 := by
        ext i j; simp [cmat, toC]
      rw [this, liftSys_zero, A3.hamSup_zero]
    | jump L =>
      intro hz
      simp only
      rw [liftSys_zero, A3.hamSup_zero, zero_add]
      apply List.sum_eq_zero
      intro f hf
      simp only [List.mem_map] at hf
      obtain ⟨M', ⟨L', ⟨A, hA, rfl⟩, rfl⟩, rfl⟩ := hf
      rw [hz A hA]
      have : cmat (0 : QIMat P.d0 (I.term e).supp.length) = 0 := by
        ext i j; simp [cmat, toC]
      rw [this, liftSys_zero, jumpSup_zero']

end Terms2

end A4

namespace A4

open QAlgorithms T37 TN KR A1
open scoped Matrix.Norms.L2Operator

section JumpTerm
variable {P : Params} {I : Instance P}

/-- The lifted stacked jump map of a term. -/
noncomputable def Jf (I : Instance P) (e : Fin I.nT) : Matrix (Fin (dEm1 P) × Sys I) (Sys I) ℂ :=
  liftJ (I := I) (X := (I.term e).supp) (Jloc (I.term e))

lemma len_le_dEm1 (hI : I.Valid) (e : Fin I.nT) (L : List (QIMat P.d0 (I.term e).supp.length))
    (hd : (I.term e).data = .jump L) : L.length ≤ dEm1 P := by
  have h1 := (hI.jump_count e L hd).2
  have h2 := Nat.le_pow_clog (by norm_num : 1 < 2) (1 + P.μstar)
  unfold dEm1
  omega

lemma jblock_Jf (e : Fin I.nT) (μ : Fin (dEm1 P)) :
    jblock (Jf I e) μ = liftSys I (I.term e).supp (jblock (Jloc (I.term e)) μ) := by
  ext σ' σ
  rfl

lemma Le_jump (hI : I.Valid) (e : Fin I.nT) (hJ : (I.term e).IsJump ∧ (I.term e).Retained) :
    Le I e = dissJ (Jf I e) := by
  obtain ⟨hj, _⟩ := hJ
  unfold Term.IsJump at hj
  unfold Le gksl dissJ
  simp only [jblock_Jf]
  revert hj
  cases hd : (I.term e).data with
  | ham H => intro hj; exact absurd hj (by simp)
  | jump L =>
    intro _
    have hlen := len_le_dEm1 hI e L hd
    have hj : (I.term e).jumpsC = L.map cmat := by unfold Term.jumpsC; rw [hd]
    have hh0 : (I.term e).hamC = 0 := by unfold Term.hamC; rw [hd]
    rw [hh0, liftSys_zero, A3.hamSup_zero, zero_add]
    have hblock : ∀ μ : Fin (dEm1 P), jumpSup (liftSys I (I.term e).supp (jblock (Jloc (I.term e)) μ)) =
        if h : μ.val < (I.term e).jumpsC.length then
          jumpSup (liftSys I (I.term e).supp ((I.term e).jumpsC.get ⟨μ.val, h⟩)) else 0 := by
      intro μ
      by_cases h : μ.val < (I.term e).jumpsC.length
      · rw [dif_pos h]
        congr 2
        ext s s'
        simp only [jblock, Jloc, Matrix.of_apply, dif_pos h]
      · rw [dif_neg h]
        have : jblock (Jloc (I.term e)) μ = 0 := by
          ext s s'
          simp only [jblock, Jloc, Matrix.of_apply, dif_neg h, Matrix.zero_apply]
        rw [this, liftSys_zero, jumpSup_zero']
    simp only [hblock]
    have hlen' : (I.term e).jumpsC.length ≤ dEm1 P := by rw [hj, List.length_map]; exact hlen
    rw [sum_fin_dite_eq (fun i : Fin (I.term e).jumpsC.length =>
      jumpSup (liftSys I (I.term e).supp ((I.term e).jumpsC.get i))) hlen']
    rw [List.map_map, ← Fin.sum_univ_fun_getElem]
    simp [List.get_eq_getElem]

lemma occChannel_jump (e : Fin I.nT) (h : ℝ) (hJ : (I.term e).IsJump ∧ (I.term e).Retained)
    (hI : I.Valid) : occChannel I h e = reducedJ h (Jf I e) := by
  unfold occChannel reducedJ
  rw [if_pos hJ]
  unfold Jf
  rw [cayleyJ_liftJ (hI.supp_sub e) (hI.supp_nodup e) hI.sites_nodup]

/-- The jump term's one-step error at reference level `r`. -/
lemma jump_term_bound (hI : I.Valid) (e : Fin I.nT) (hJ : (I.term e).IsJump ∧ (I.term e).Retained)
    (h : ℝ) (hh : 0 ≤ h) (r : ℕ) :
    ‖iT (r := r) (Pl (Jf I e) h) - NormedSpace.exp ((h : ℂ) • iT (r := r) (Le I e))‖ ≤
      3 / 16 * h ^ 2 * lamE I e ^ 2 := by
  rw [Le_jump hI e hJ, ← iT_supExp]
  set J := Jf I e with hJdef
  have ha : ‖Jᴴ * J‖ ≤ lamE I e / 4 := by
    have h1 : 4 * ‖J‖ ^ 2 ≤ lamE I e := by
      have := jump_gate_cond hI e hJ
      rw [opNorm_eq'] at this
      exact this
    rw [Matrix.l2_opNorm_conjTranspose_mul_self]
    have : ‖J‖ * ‖J‖ = ‖J‖ ^ 2 := by ring
    rw [this]
    linarith
  have hA0 := norm_nonneg (Jᴴ * J)
  have hb : 3 * h ^ 2 * ‖Jᴴ * J‖ ^ 2 ≤ 3 / 16 * h ^ 2 * lamE I e ^ 2 := by
    have := pow_le_pow_left₀ hA0 ha 2
    have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
    nlinarith
  refine le_trans ?_ hb
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun W => ?_
  have key : ∀ M : Matrix (Fin r × Sys I) (Fin r × Sys I) ℂ,
      traceNorm (idTensorSuperop (R := Fin r) (⇑(Pl J h)) M -
        idTensorSuperop (R := Fin r) (⇑(supExp h (dissJ J))) M) ≤
        3 * h ^ 2 * ‖Jᴴ * J‖ ^ 2 * traceNorm M := by
    intro M
    rw [Pl_fun J h hh]
    have e1 : idTensorSuperop (R := Fin r) (reducedJ h J) M -
        idTensorSuperop (R := Fin r) (⇑(supExp h (dissJ J))) M =
        idTensorSuperop (R := Fin r) (fun Z => reducedJ h J Z - Z - (h : ℂ) • dissJ J Z) M -
          idTensorSuperop (R := Fin r) (fun Z => supExp h (dissJ J) Z - Z - (h : ℂ) • dissJ J Z) M := by
      ext p q
      simp only [idTensorSuperop, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply]
      ring
    rw [e1]
    refine (traceNorm_sub_le _ _).trans ?_
    have b1 := part2_bound J h hh r M
    have b2 := part3_bound J h hh r M
    linarith
  exact key W

end JumpTerm

end A4

namespace A4

open QAlgorithms T37 TN KR A1
open scoped Matrix.Norms.L2Operator

section HamTerm
variable {P : Params} {I : Instance P}

lemma lamE_nonneg' (e : Fin I.nT) : 0 ≤ lamE I e := by
  unfold lamE dyadicScale
  split_ifs
  · split
    · positivity
    · positivity
  · exact le_refl _

lemma le_foldr_max' (l : List ℝ) (a : ℝ) (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp ha with h | h
    · rw [h]; exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

lemma lam_nonneg' : 0 ≤ lam I := by
  unfold lam
  generalize (List.map (siteLoad I) (List.finRange I.n)) = l
  induction l with
  | nil => simp
  | cons a l ih => rw [List.foldr_cons]; exact ih.trans (le_max_right _ _)

lemma lamE_le_lam (hI : I.Valid) (e : Fin I.nT) : lamE I e ≤ lam I := by
  classical
  by_cases hR : (I.term e).Retained
  · have hne := hR.1
    obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
    have ha : a ∈ (I.term e).supp := by rw [hal]; exact List.mem_cons_self
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hI.supp_sub e a ha)
    have h1 : lamE I e ≤ siteLoad I j := by
      unfold siteLoad
      have : lamE I e = if I.sites.get j ∈ (I.term e).supp then lamE I e else 0 := by
        rw [if_pos (by rw [hj]; exact ha)]
      rw [this]
      exact Finset.single_le_sum (f := fun e' => if I.sites.get j ∈ (I.term e').supp then lamE I e' else 0)
        (fun e' _ => by split_ifs; exact lamE_nonneg' e'; exact le_refl _) (Finset.mem_univ e)
    refine h1.trans ?_
    unfold lam
    exact le_foldr_max' _ _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  · unfold lamE; rw [if_neg hR]; exact lam_nonneg'

/-- The conjugation map as a linear map. -/
noncomputable def conjL {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun Z := U * Z * Uᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

lemma coe_conjL {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) :
    ⇑(conjL U) = conjSuperop U := rfl

lemma norm_iT_conjL (r : ℕ) (U : Matrix (Sys I) (Sys I) ℂ) (hU : U ∈ Matrix.unitaryGroup _ ℂ) :
    ‖iT (r := r) (conjL U)‖ ≤ 1 := by
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUn : ‖U‖ ≤ 1 := norm_unitary_le U hUU
  have hUHn : ‖Uᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hUn
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun W => ?_
  have key : ∀ M : Matrix (Fin r × Sys I) (Fin r × Sys I) ℂ,
      traceNorm (idTensorSuperop (R := Fin r) (⇑(conjL U)) M) ≤ 1 * traceNorm M := by
    intro M
    have hf : (⇑(conjL U) : Superop (Sys I) (Sys I)) = fun Z => U * Z * Uᴴ := rfl
    rw [hf, idTensor_sandwich, one_mul]
    have hM := traceNorm_nonneg M
    have a1 := traceNorm_mul_left_le (tildeK r U) (M * tildeK r Uᴴ)
    have a2 := traceNorm_mul_right_le M (tildeK r Uᴴ)
    have b1 : ‖tildeK r U‖ ≤ 1 := (norm_tildeK_le U).trans hUn
    have b2 : ‖tildeK r Uᴴ‖ ≤ 1 := (norm_tildeK_le Uᴴ).trans hUHn
    rw [Matrix.mul_assoc]
    calc traceNorm (tildeK r U * (M * tildeK r Uᴴ)) ≤ ‖tildeK r U‖ * traceNorm (M * tildeK r Uᴴ) := a1
      _ ≤ 1 * (1 * traceNorm M) := by
          apply mul_le_mul b1 (a2.trans (mul_le_mul_of_nonneg_right b2 hM))
            (traceNorm_nonneg _) zero_le_one
      _ = traceNorm M := by ring
  exact key W

/-- The lifted Hamiltonian of a term. -/
noncomputable def Hf (I : Instance P) (e : Fin I.nT) : Matrix (Sys I) (Sys I) ℂ :=
  liftSys I (I.term e).supp (I.term e).hamC

lemma Hf_herm (hI : I.Valid) (e : Fin I.nT) : (Hf I e).IsHermitian :=
  liftSys_herm _ _ (hamC_herm hI e)

lemma Le_ham (e : Fin I.nT) (hnJ : ¬ (I.term e).IsJump) : Le I e = hamSup (Hf I e) := by
  unfold Le gksl Hf
  unfold Term.IsJump at hnJ
  revert hnJ
  unfold Term.jumpsC
  cases hd : (I.term e).data with
  | ham H => intro _; simp
  | jump L => intro hnJ; exact absurd trivial hnJ

lemma occChannel_ham (hI : I.Valid) (e : Fin I.nT) (h : ℝ) (hnJ : ¬ (I.term e).IsJump)
    (hR : (I.term e).Retained) :
    occChannel I h e = conjSuperop (cayley ((h : ℂ) • Hf I e)) := by
  unfold occChannel
  rw [if_neg (fun hJ => hnJ hJ.1), if_pos hR]
  have hH : ((h : ℂ) • (I.term e).hamC).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (hamC_herm hI e).eq]
    simp [Complex.conj_ofReal]
  rw [liftSys_cayley (hI.supp_sub e) (hI.supp_nodup e) hI.sites_nodup _ hH, liftSys_smul]
  rfl

lemma norm_Hf_le (hI : I.Valid) (e : Fin I.nT) (hnJ : ¬ (I.term e).IsJump)
    (hR : (I.term e).Retained) : 2 * ‖Hf I e‖ ≤ lamE I e := by
  have h1 := norm_liftSys_le (I := I) (hI.supp_sub e) (hI.supp_nodup e) hI.sites_nodup
    (I.term e).hamC
  have h0 := lamE_nonneg' (I := I) e
  unfold Term.IsJump at hnJ
  unfold lamE Term.hamC at *
  rw [if_pos hR] at *
  revert hnJ h1 h0
  cases hd : (I.term e).data with
  | ham H =>
    intro _ h1 h0
    simp only at h1 h0 ⊢
    have h2 := opNorm_sq_le_frob (cmat H)
    rw [frob_cmat] at h2
    have h3 := dyadic_sq_ge (((I.term e).frobSq : ℚ) : ℝ)
    have hF : (I.term e).frobSq = frobSqQ H := by unfold Term.frobSq; rw [hd]
    rw [hF] at h3 h0 ⊢
    have h4 : ‖Hf I e‖ ^ 2 ≤ ‖cmat H‖ ^ 2 := by
      have : ‖Hf I e‖ ≤ ‖cmat H‖ := by
        unfold Hf Term.hamC; rw [hd]; exact h1
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    nlinarith [norm_nonneg (Hf I e)]
  | jump L => intro hnJ; exact absurd trivial hnJ

end HamTerm

end A4

namespace A4

open QAlgorithms T37 TN KR A1
open scoped Matrix.Norms.L2Operator

section OccL
variable {P : Params} {I : Instance P}

open Classical in
/-- The occurrence channel as a linear map. -/
noncomputable def occL (I : Instance P) (h : ℝ) (e : Fin I.nT) :
    Matrix (Sys I) (Sys I) ℂ →ₗ[ℂ] Matrix (Sys I) (Sys I) ℂ :=
  if (I.term e).IsJump ∧ (I.term e).Retained then Pl (Jf I e) h
  else if (I.term e).Retained then conjL (cayley ((h : ℂ) • Hf I e)) else LinearMap.id

lemma coe_occL (hI : I.Valid) (h : ℝ) (hh : 0 ≤ h) (e : Fin I.nT) :
    ⇑(occL I h e) = occChannel I h e := by
  classical
  unfold occL
  by_cases hJ : (I.term e).IsJump ∧ (I.term e).Retained
  · rw [if_pos hJ, Pl_fun _ h hh, occChannel_jump e h hJ hI]
  · rw [if_neg hJ]
    by_cases hR : (I.term e).Retained
    · rw [if_pos hR, coe_conjL, occChannel_ham hI e h (fun hj => hJ ⟨hj, hR⟩) hR]
    · rw [if_neg hR, occChannel_not_ret e hR]; rfl

lemma norm_iT_occL (hI : I.Valid) (h : ℝ) (hh : 0 ≤ h) (e : Fin I.nT) (r : ℕ) :
    ‖iT (r := r) (occL I h e)‖ ≤ 1 := by
  classical
  unfold occL
  by_cases hJ : (I.term e).IsJump ∧ (I.term e).Retained
  · rw [if_pos hJ]; exact norm_iT_P r _ h hh
  · rw [if_neg hJ]
    by_cases hR : (I.term e).Retained
    · rw [if_pos hR]
      apply norm_iT_conjL
      apply TN3.cayley_unitary
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (Hf_herm hI e).eq]
      simp [Complex.conj_ofReal]
    · rw [if_neg hR]
      have : iT (r := r) (LinearMap.id : Matrix (Sys I) (Sys I) ℂ →ₗ[ℂ] Matrix (Sys I) (Sys I) ℂ) = 1 :=
        iT_one
      rw [this]
      exact ContinuousLinearMap.norm_id_le

lemma norm_iT_hamSup (r : ℕ) (H : Matrix (Sys I) (Sys I) ℂ) :
    ‖iT (r := r) (hamSup H)‖ ≤ 2 * ‖H‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun W => ?_
  have key : ∀ M : Matrix (Fin r × Sys I) (Fin r × Sys I) ℂ,
      traceNorm (idTensorSuperop (R := Fin r) (⇑(hamSup H)) M) ≤ 2 * ‖H‖ * traceNorm M := by
    intro M
    have e1 : idTensorSuperop (R := Fin r) (⇑(hamSup H)) M = (-Complex.I) •
        (idTensorSuperop (R := Fin r) (fun Z => H * Z * 1) M -
          idTensorSuperop (R := Fin r) (fun Z => 1 * Z * H) M) := by
      ext p q
      simp [idTensorSuperop, hamSup, Matrix.sub_apply, Matrix.smul_apply, mul_sub]
    rw [e1, idTensor_sandwich, idTensor_sandwich, tildeK_one, Matrix.mul_one, Matrix.one_mul]
    refine (traceNorm_smul_le _ _).trans ?_
    have hI1 : ‖(-Complex.I)‖ = 1 := by simp
    rw [hI1, one_mul]
    refine (traceNorm_sub_le _ _).trans ?_
    have a1 := traceNorm_mul_left_le (tildeK r H) M
    have a2 := traceNorm_mul_right_le M (tildeK r H)
    have b := norm_tildeK_le (r := r) H
    have hM := traceNorm_nonneg M
    nlinarith
  exact key W

lemma norm_iT_Le (hI : I.Valid) (e : Fin I.nT) (r : ℕ) : ‖iT (r := r) (Le I e)‖ ≤ lamE I e := by
  by_cases hJ : (I.term e).IsJump ∧ (I.term e).Retained
  · rw [Le_jump hI e hJ]
    refine (norm_iT_D r _).trans ?_
    have h1 : 4 * ‖Jf I e‖ ^ 2 ≤ lamE I e := by
      have := jump_gate_cond hI e hJ
      rw [opNorm_eq'] at this
      exact this
    rw [Matrix.l2_opNorm_conjTranspose_mul_self]
    nlinarith [norm_nonneg (Jf I e)]
  · by_cases hR : (I.term e).Retained
    · have hnJ : ¬ (I.term e).IsJump := fun hj => hJ ⟨hj, hR⟩
      rw [Le_ham e hnJ]
      exact (norm_iT_hamSup r _).trans (norm_Hf_le hI e hnJ hR)
    · rw [Le_removed e hR, A3.iT_zero, norm_zero]
      exact lamE_nonneg' e

lemma occ_term_bound (hI : I.Valid) (h : ℝ) (hh : 0 ≤ h) (hlam : h * lam I ≤ 1) (e : Fin I.nT)
    (r : ℕ) (hr : 1 ≤ r) :
    ‖iT (r := r) (occL I h e) - NormedSpace.exp ((h : ℂ) • iT (r := r) (Le I e))‖ ≤
      3 / 16 * h ^ 2 * lamE I e ^ 2 := by
  classical
  have hle := lamE_le_lam hI e
  have hle0 := lamE_nonneg' (I := I) e
  have hhl : h * lamE I e ≤ 1 := (mul_le_mul_of_nonneg_left hle hh).trans hlam
  by_cases hJ : (I.term e).IsJump ∧ (I.term e).Retained
  · unfold occL; rw [if_pos hJ]
    exact jump_term_bound hI e hJ h hh r
  · by_cases hR : (I.term e).Retained
    · have hnJ : ¬ (I.term e).IsJump := fun hj => hJ ⟨hj, hR⟩
      unfold occL; rw [if_neg hJ, if_pos hR, Le_ham e hnJ]
      set H := Hf I e with hH
      have hHn := norm_Hf_le hI e hnJ hR
      have hhH : h * opNorm H ≤ 1 := by
        rw [opNorm_eq']
        have : h * ‖H‖ ≤ h * (lamE I e / 2) := mul_le_mul_of_nonneg_left (by linarith) hh
        nlinarith
      have hA2 := (lemma_A_2 H (Hf_herm hI e) h hh hhH).2
      set C := conjL (cayley ((h : ℂ) • H)) - supExp h (hamSup H) with hC
      have hcoe : ⇑C = conjSuperop (cayley ((h : ℂ) • H)) - ⇑(supExp h (hamSup H)) := by
        rw [hC]; funext Z; rfl
      have h1 := A3.ofReal_norm_le_dnorm r hr C
      rw [hcoe] at h1
      have h2 := h1.trans hA2
      have hc0 : 0 ≤ h ^ 3 * opNorm H ^ 3 / 6 := by rw [opNorm_eq']; positivity
      have h3 := (ENNReal.ofReal_le_ofReal_iff hc0).mp h2
      have hiT : iT (r := r) C = iT (r := r) (conjL (cayley ((h : ℂ) • H))) -
          NormedSpace.exp ((h : ℂ) • iT (r := r) (hamSup H)) := by
        rw [hC, A3.iT_sub, iT_supExp]
      rw [← hiT]
      refine h3.trans ?_
      rw [opNorm_eq']
      have hx0 := norm_nonneg H
      have hx : ‖H‖ ≤ lamE I e / 2 := by linarith
      have hpow : ‖H‖ ^ 3 ≤ (lamE I e / 2) ^ 3 := pow_le_pow_left₀ hx0 hx 3
      have hh3 : h ^ 3 * ‖H‖ ^ 3 ≤ h ^ 3 * (lamE I e / 2) ^ 3 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      have hfin : h ^ 3 * (lamE I e / 2) ^ 3 / 6 ≤ 3 / 16 * h ^ 2 * lamE I e ^ 2 := by
        have : h ^ 3 * (lamE I e / 2) ^ 3 / 6 = (h * lamE I e) * (h ^ 2 * lamE I e ^ 2) / 48 := by ring
        rw [this]
        have hsq : 0 ≤ h ^ 2 * lamE I e ^ 2 := by positivity
        have : (h * lamE I e) * (h ^ 2 * lamE I e ^ 2) ≤ 1 * (h ^ 2 * lamE I e ^ 2) :=
          mul_le_mul_of_nonneg_right hhl hsq
        nlinarith
      linarith
    · unfold occL; rw [if_neg hJ, if_neg hR, Le_removed e hR, A3.iT_zero, smul_zero,
        NormedSpace.exp_zero]
      have : iT (r := r) (LinearMap.id : Matrix (Sys I) (Sys I) ℂ →ₗ[ℂ] Matrix (Sys I) (Sys I) ℂ) = 1 :=
        iT_one
      rw [this, sub_self, norm_zero]
      positivity

end OccL

end A4

namespace T37

section Comm
variable {P : Params} {I : Instance P}

lemma locCfg_congr (Y : List (Site P)) (τ τ' : Sys I)
    (h : ∀ j k, I.sites.get j ∈ Y → τ (j, k) = τ' (j, k)) : locCfg I Y τ = locCfg I Y τ' := by
  funext p
  unfold locCfg
  rw [decide_eq_decide]
  constructor
  · rintro ⟨j, hj, hjt⟩
    refine ⟨j, hj, ?_⟩
    rw [← h j p.2 (by rw [hj]; exact List.get_mem Y p.1)]; exact hjt
  · rintro ⟨j, hj, hjt⟩
    refine ⟨j, hj, ?_⟩
    rw [h j p.2 (by rw [hj]; exact List.get_mem Y p.1)]; exact hjt

lemma glue_loc_on (X : List (Site P)) (hXs : ∀ x ∈ X, x ∈ I.sites) (hXn : X.Nodup)
    (hsn : I.sites.Nodup) (σ τ : Sys I) (j : Fin I.n) (k : Fin P.d0) (hj : I.sites.get j ∈ X) :
    glue I X (locCfg I X σ) τ (j, k) = σ (j, k) := by
  have hag : AgreeOff I X (glue I X (locCfg I X σ) σ) σ := glue_agree _ σ
  have e1 := glue_locCfg hXs hXn hsn (agreeOff_refl σ)
  have e2 : glue I X (locCfg I X σ) τ (j, k) = glue I X (locCfg I X σ) σ (j, k) := by
    unfold glue
    rw [dif_pos hj, dif_pos hj]
  rw [e2, e1]

lemma liftSys_mul_disj_apply (X Y : List (Site P)) (hXs : ∀ x ∈ X, x ∈ I.sites) (hXn : X.Nodup)
    (hYs : ∀ x ∈ Y, x ∈ I.sites) (hYn : Y.Nodup) (hsn : I.sites.Nodup) (hdisj : ∀ x ∈ X, x ∉ Y)
    (A : Matrix (LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ)
    (B : Matrix (LocBasis P.d0 Y.length) (LocBasis P.d0 Y.length) ℂ) (σ' σ : Sys I) :
    (liftSys I X A * liftSys I Y B) σ' σ =
      if (∀ j k, I.sites.get j ∉ X → I.sites.get j ∉ Y → σ' (j, k) = σ (j, k)) then
        A (locCfg I X σ') (locCfg I X σ) * B (locCfg I Y σ') (locCfg I Y σ) else 0 := by
  classical
  rw [Matrix.mul_apply]
  have e1 : ∀ τ : Sys I, liftSys I X A σ' τ * liftSys I Y B τ σ =
      if AgreeOff I X σ' τ then A (locCfg I X σ') (locCfg I X τ) * liftSys I Y B τ σ else 0 := by
    intro τ; simp only [liftSys, Matrix.of_apply]; split_ifs <;> simp
  simp only [e1]
  rw [sum_fiber hXs hXn hsn σ' (fun τ => A (locCfg I X σ') (locCfg I X τ) * liftSys I Y B τ σ)]
  simp only [locCfg_glue hXs hXn hsn]
  have hYloc : ∀ c, locCfg I Y (glue I X c σ') = locCfg I Y σ' := by
    intro c
    apply locCfg_congr
    intro j k hj
    have hjX : I.sites.get j ∉ X := fun hx => hdisj _ hx hj
    exact glue_agree c σ' j k hjX
  have hiff : ∀ c, AgreeOff I Y (glue I X c σ') σ ↔ (c = locCfg I X σ ∧
      ∀ j k, I.sites.get j ∉ X → I.sites.get j ∉ Y → σ' (j, k) = σ (j, k)) := by
    intro c
    constructor
    · intro hag
      constructor
      · have h1 : locCfg I X (glue I X c σ') = locCfg I X σ := by
          apply locCfg_congr
          intro j k hj
          have hjY : I.sites.get j ∉ Y := hdisj _ hj
          exact hag j k hjY
        rw [locCfg_glue hXs hXn hsn] at h1
        exact h1
      · intro j k hjX hjY
        have := hag j k hjY
        rw [← this]
        exact (glue_agree c σ' j k hjX).symm
    · rintro ⟨rfl, hag⟩
      intro j k hjY
      by_cases hjX : I.sites.get j ∈ X
      · exact glue_loc_on X hXs hXn hsn σ σ' j k hjX
      · rw [glue_agree _ σ' j k hjX]
        exact hag j k hjX hjY
  have e2 : ∀ c, A (locCfg I X σ') c * liftSys I Y B (glue I X c σ') σ =
      if c = locCfg I X σ then
        (if (∀ j k, I.sites.get j ∉ X → I.sites.get j ∉ Y → σ' (j, k) = σ (j, k)) then
          A (locCfg I X σ') (locCfg I X σ) * B (locCfg I Y σ') (locCfg I Y σ) else 0) else 0 := by
    intro c
    simp only [liftSys, Matrix.of_apply, hYloc]
    by_cases hc : c = locCfg I X σ
    · subst hc
      rw [if_pos rfl]
      by_cases hag : ∀ j k, I.sites.get j ∉ X → I.sites.get j ∉ Y → σ' (j, k) = σ (j, k)
      · rw [if_pos ((hiff _).mpr ⟨rfl, hag⟩), if_pos hag]
      · rw [if_neg (fun h => hag ((hiff _).mp h).2), if_neg hag, mul_zero]
    · rw [if_neg hc, if_neg (fun h => hc ((hiff c).mp h).1), mul_zero]
  simp only [e2]
  rw [Finset.sum_ite_eq']
  simp

lemma liftSys_comm (X Y : List (Site P)) (hXs : ∀ x ∈ X, x ∈ I.sites) (hXn : X.Nodup)
    (hYs : ∀ x ∈ Y, x ∈ I.sites) (hYn : Y.Nodup) (hsn : I.sites.Nodup) (hdisj : ∀ x ∈ X, x ∉ Y)
    (A : Matrix (LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ)
    (B : Matrix (LocBasis P.d0 Y.length) (LocBasis P.d0 Y.length) ℂ) :
    liftSys I X A * liftSys I Y B = liftSys I Y B * liftSys I X A := by
  have hdisj' : ∀ y ∈ Y, y ∉ X := fun y hy hx => hdisj y hx hy
  ext σ' σ
  rw [liftSys_mul_disj_apply X Y hXs hXn hYs hYn hsn hdisj,
    liftSys_mul_disj_apply Y X hYs hYn hXs hXn hsn hdisj']
  have hiff : (∀ j k, I.sites.get j ∉ X → I.sites.get j ∉ Y → σ' (j, k) = σ (j, k)) ↔
      (∀ j k, I.sites.get j ∉ Y → I.sites.get j ∉ X → σ' (j, k) = σ (j, k)) :=
    ⟨fun h j k h1 h2 => h j k h2 h1, fun h j k h1 h2 => h j k h2 h1⟩
  by_cases hc : ∀ j k, I.sites.get j ∉ X → I.sites.get j ∉ Y → σ' (j, k) = σ (j, k)
  · rw [if_pos hc, if_pos (hiff.mp hc), mul_comm]
  · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]

end Comm

end T37

namespace A4

open QAlgorithms T37 A1

section SpanComm
variable {P : Params} {I : Instance P}

/-- Elementary superoperators supported on `X`. -/
def gens (I : Instance P) (X : List (Site P)) :
    Set (Matrix (Sys I) (Sys I) ℂ →ₗ[ℂ] Matrix (Sys I) (Sys I) ℂ) :=
  {T | ∃ a b, T = LinearMap.mulLeft ℂ (liftSys I X a) ∘ₗ LinearMap.mulRight ℂ (liftSys I X b)}

lemma span_comm {V : Type*} [AddCommGroup V] [Module ℂ V] (G1 G2 : Set (Module.End ℂ V))
    (h : ∀ x ∈ G1, ∀ y ∈ G2, x * y = y * x) :
    ∀ x ∈ Submodule.span ℂ G1, ∀ y ∈ Submodule.span ℂ G2, x * y = y * x := by
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add y z _ _ h1 h2 => rw [mul_add, add_mul, h1, h2]
    | smul c y _ h1 => rw [mul_smul_comm, smul_mul_assoc, h1]
  | zero => simp
  | add x z _ _ h1 h2 => rw [mul_add, add_mul, h1, h2]
  | smul c x _ h1 => rw [mul_smul_comm, smul_mul_assoc, h1]

lemma gens_comm (X Y : List (Site P)) (hXs : ∀ x ∈ X, x ∈ I.sites) (hXn : X.Nodup)
    (hYs : ∀ x ∈ Y, x ∈ I.sites) (hYn : Y.Nodup) (hsn : I.sites.Nodup) (hdisj : ∀ x ∈ X, x ∉ Y) :
    ∀ T ∈ gens I X, ∀ T' ∈ gens I Y, T * T' = T' * T := by
  rintro T ⟨a, b, rfl⟩ T' ⟨a', b', rfl⟩
  have h1 := liftSys_comm X Y hXs hXn hYs hYn hsn hdisj a a'
  have h2 := liftSys_comm X Y hXs hXn hYs hYn hsn hdisj b b'
  ext Z : 1
  simp only [Module.End.mul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  simp only [← Matrix.mul_assoc]
  rw [h1]
  simp only [Matrix.mul_assoc]
  rw [h2]

lemma mem_span_gens_mulLeft (X : List (Site P)) (hXs : ∀ x ∈ X, x ∈ I.sites) (hXn : X.Nodup)
    (hsn : I.sites.Nodup) (a : Matrix (LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ) :
    LinearMap.mulLeft ℂ (liftSys I X a) ∈ Submodule.span ℂ (gens I X) := by
  apply Submodule.subset_span
  refine ⟨a, 1, ?_⟩
  rw [liftSys_one hXs hXn hsn]
  ext Z : 1
  simp

lemma mem_span_gens_mulRight (X : List (Site P)) (hXs : ∀ x ∈ X, x ∈ I.sites) (hXn : X.Nodup)
    (hsn : I.sites.Nodup) (b : Matrix (LocBasis P.d0 X.length) (LocBasis P.d0 X.length) ℂ) :
    LinearMap.mulRight ℂ (liftSys I X b) ∈ Submodule.span ℂ (gens I X) := by
  apply Submodule.subset_span
  refine ⟨1, b, ?_⟩
  rw [liftSys_one hXs hXn hsn]
  ext Z : 1
  simp

lemma Le_mem_span (hI : I.Valid) (e : Fin I.nT) :
    Le I e ∈ Submodule.span ℂ (gens I (I.term e).supp) := by
  have hXs := hI.supp_sub e
  have hXn := hI.supp_nodup e
  have hsn := hI.sites_nodup
  unfold Le gksl
  refine Submodule.add_mem _ ?_ ?_
  · unfold hamSup
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
    · exact mem_span_gens_mulLeft _ hXs hXn hsn _
    · exact mem_span_gens_mulRight _ hXs hXn hsn _
  · rw [List.map_map]
    generalize (I.term e).jumpsC = l
    induction l with
    | nil => simp
    | cons L l ih =>
      rw [List.map_cons, List.sum_cons]
      refine Submodule.add_mem _ ?_ ih
      simp only [Function.comp, jumpSup]
      refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ ?_))
      · apply Submodule.subset_span
        refine ⟨L, Lᴴ, ?_⟩
        rw [liftSys_conjTranspose]
      · rw [liftSys_conjTranspose, ← liftSys_mul hXs hXn hsn]
        exact mem_span_gens_mulLeft _ hXs hXn hsn _
      · rw [liftSys_conjTranspose, ← liftSys_mul hXs hXn hsn]
        exact mem_span_gens_mulRight _ hXs hXn hsn _

lemma Le_comm (hI : I.Valid) (e f : Fin I.nT)
    (hdisj : ∀ x ∈ (I.term e).supp, x ∉ (I.term f).supp) : Le I e * Le I f = Le I f * Le I e :=
  span_comm _ _ (gens_comm _ _ (hI.supp_sub e) (hI.supp_nodup e) (hI.supp_sub f) (hI.supp_nodup f)
    hI.sites_nodup hdisj) _ (Le_mem_span hI e) _ (Le_mem_span hI f)

open Classical in
lemma comm_bound (hI : I.Valid) (e f : Fin I.nT) (r : ℕ) :
    ‖iT (r := r) (Le I e) * iT (r := r) (Le I f) - iT (r := r) (Le I f) * iT (r := r) (Le I e)‖ ≤
      if (∃ x ∈ (I.term e).supp, x ∈ (I.term f).supp) then 2 * (lamE I e * lamE I f) else 0 := by
  split_ifs with hov
  · have h1 := norm_iT_Le hI e r
    have h2 := norm_iT_Le hI f r
    have n1 := norm_nonneg (iT (r := r) (Le I e))
    have n2 := norm_nonneg (iT (r := r) (Le I f))
    refine (norm_sub_le _ _).trans ?_
    have a1 := norm_mul_le (iT (r := r) (Le I e)) (iT (r := r) (Le I f))
    have a2 := norm_mul_le (iT (r := r) (Le I f)) (iT (r := r) (Le I e))
    have b1 : ‖iT (r := r) (Le I e)‖ * ‖iT (r := r) (Le I f)‖ ≤ lamE I e * lamE I f :=
      mul_le_mul h1 h2 n2 (lamE_nonneg' e)
    have b2 : ‖iT (r := r) (Le I f)‖ * ‖iT (r := r) (Le I e)‖ ≤ lamE I e * lamE I f := by
      rw [mul_comm (lamE I e)]; exact mul_le_mul h2 h1 n1 (lamE_nonneg' f)
    linarith
  · push_neg at hov
    rw [← iT_mul, ← iT_mul, Le_comm hI e f hov, sub_self, norm_zero]

end SpanComm

end A4

namespace A4

open QAlgorithms T37

section Comb
variable {P : Params} {I : Instance P}

lemma siteLoad_le_lam' (j : Fin I.n) : siteLoad I j ≤ lam I := by
  unfold lam
  exact le_foldr_max' _ _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

open Classical in
lemma comb_bound (hI : I.Valid) :
    3 / 16 * ∑ e, lamE I e ^ 2 + ∑ e : Fin I.nT, ∑ f : Fin I.nT,
      (if e < f then (if (∃ x ∈ (I.term e).supp, x ∈ (I.term f).supp) then lamE I e * lamE I f
        else 0) else 0) ≤ 1 / 2 * I.n * lam I ^ 2 := by
  set S : Fin I.n → ℝ := fun j => siteLoad I j with hS
  set D : Fin I.nT → Fin I.nT → ℝ := fun e f => ∑ j : Fin I.n,
    (if I.sites.get j ∈ (I.term e).supp ∧ I.sites.get j ∈ (I.term f).supp then 1 else 0) with hD
  set T : Fin I.nT → Fin I.nT → ℝ := fun e f => lamE I e * lamE I f * D e f with hT
  have hD0 : ∀ e f, 0 ≤ D e f := fun e f => Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have hDsymm : ∀ e f, D e f = D f e := by
    intro e f; simp only [hD]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [and_comm]
  have hT0 : ∀ e f, 0 ≤ T e f := fun e f =>
    mul_nonneg (mul_nonneg (lamE_nonneg' e) (lamE_nonneg' f)) (hD0 e f)
  have hTsymm : ∀ e f, T e f = T f e := by
    intro e f; simp only [hT]; rw [hDsymm]; ring
  -- Σ_j S_j² = Σ_e Σ_f T e f
  have hQ : ∑ j, S j ^ 2 = ∑ e, ∑ f, T e f := by
    have : ∀ j, S j ^ 2 = ∑ e, ∑ f, (if I.sites.get j ∈ (I.term e).supp then lamE I e else 0) *
        (if I.sites.get j ∈ (I.term f).supp then lamE I f else 0) := by
      intro j
      simp only [hS, siteLoad, sq]
      rw [Finset.sum_mul_sum]
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [hT, hD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : I.sites.get j ∈ (I.term e).supp <;> by_cases h2 : I.sites.get j ∈ (I.term f).supp <;>
      simp only [h1, h2, and_false, false_and, and_self, if_true, if_false, mul_zero, zero_mul,
        mul_one]
  -- upper bound n λ²
  have hup : ∑ j, S j ^ 2 ≤ I.n * lam I ^ 2 := by
    have : ∀ j, S j ^ 2 ≤ lam I ^ 2 := by
      intro j
      have h0 : 0 ≤ S j := Finset.sum_nonneg fun e _ => by
        split_ifs; exact lamE_nonneg' e; exact le_refl _
      exact pow_le_pow_left₀ h0 (siteLoad_le_lam' j) 2
    calc ∑ j, S j ^ 2 ≤ ∑ _j : Fin I.n, lam I ^ 2 := Finset.sum_le_sum fun j _ => this j
      _ = I.n * lam I ^ 2 := by simp
  -- diagonal lower bound
  have hdiag : ∀ e, lamE I e ^ 2 ≤ T e e := by
    intro e
    by_cases hR : (I.term e).Retained
    · obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hR.1
      have ha : a ∈ (I.term e).supp := by rw [hal]; exact List.mem_cons_self
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hI.supp_sub e a ha)
      have hD1 : 1 ≤ D e e := by
        have : (if I.sites.get j ∈ (I.term e).supp ∧ I.sites.get j ∈ (I.term e).supp then (1 : ℝ)
            else 0) = 1 := by rw [if_pos ⟨hj ▸ ha, hj ▸ ha⟩]
        rw [← this]
        exact Finset.single_le_sum (f := fun j => if I.sites.get j ∈ (I.term e).supp ∧
          I.sites.get j ∈ (I.term e).supp then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
      simp only [hT]
      have := sq_nonneg (lamE I e)
      nlinarith
    · have : lamE I e = 0 := by unfold lamE; rw [if_neg hR]
      simp only [hT, this]; norm_num
  have hoff : ∀ e f, (if (∃ x ∈ (I.term e).supp, x ∈ (I.term f).supp) then lamE I e * lamE I f
      else 0) ≤ T e f := by
    intro e f
    split_ifs with hov
    · obtain ⟨x, hxe, hxf⟩ := hov
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hI.supp_sub e x hxe)
      have hD1 : 1 ≤ D e f := by
        have : (if I.sites.get j ∈ (I.term e).supp ∧ I.sites.get j ∈ (I.term f).supp then (1 : ℝ)
            else 0) = 1 := by rw [if_pos ⟨hj ▸ hxe, hj ▸ hxf⟩]
        rw [← this]
        exact Finset.single_le_sum (f := fun j => if I.sites.get j ∈ (I.term e).supp ∧
          I.sites.get j ∈ (I.term f).supp then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
      simp only [hT]
      have := mul_nonneg (lamE_nonneg' e) (lamE_nonneg' f)
      nlinarith
    · exact hT0 e f
  -- split the double sum
  have hsplit : ∀ e, ∑ f, T e f = T e e + ∑ f, (if e < f then T e f else 0) +
      ∑ f, (if f < e then T e f else 0) := by
    intro e
    have hpt : ∀ f, T e f = (if f = e then T e e else 0) +
        ((if e < f then T e f else 0) + (if f < e then T e f else 0)) := by
      intro f
      rcases lt_trichotomy f e with h | h | h
      · rw [if_neg (ne_of_lt h), if_neg (not_lt.mpr h.le), if_pos h]; ring
      · subst h; simp
      · rw [if_neg (ne_of_gt h), if_pos h, if_neg (not_lt.mpr h.le)]; ring
    rw [Finset.sum_congr rfl fun f _ => hpt f, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    ring
  have hswap : ∑ e, ∑ f, (if f < e then T e f else 0) = ∑ e, ∑ f, (if e < f then T e f else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    rw [hTsymm]
  have hQlow : ∑ e, lamE I e ^ 2 + 2 * ∑ e, ∑ f, (if e < f then (if (∃ x ∈ (I.term e).supp,
      x ∈ (I.term f).supp) then lamE I e * lamE I f else 0) else 0) ≤ ∑ e, ∑ f, T e f := by
    simp only [hsplit, Finset.sum_add_distrib, hswap]
    have h1 : ∑ e, lamE I e ^ 2 ≤ ∑ e, T e e := Finset.sum_le_sum fun e _ => hdiag e
    have h2 : ∑ e : Fin I.nT, ∑ f : Fin I.nT, (if e < f then (if (∃ x ∈ (I.term e).supp,
        x ∈ (I.term f).supp) then lamE I e * lamE I f else 0) else 0) ≤
        ∑ e, ∑ f, (if e < f then T e f else 0) :=
      Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => by
        by_cases hef : e < f
        · rw [if_pos hef, if_pos hef]; exact hoff e f
        · rw [if_neg hef, if_neg hef]
    linarith
  have hsq0 : 0 ≤ ∑ e, lamE I e ^ 2 := Finset.sum_nonneg fun e _ => sq_nonneg _
  rw [← hQ] at hQlow
  linarith

end Comb

end A4

namespace A4

open QAlgorithms T37 A1

section Assemble
variable {P : Params} {I : Instance P}

lemma ofFn_prod_tel {𝔹 : Type*} [NormedRing 𝔹] (n : ℕ) (A B : Fin n → 𝔹)
    (hA : ∀ e, ‖A e‖ ≤ 1) (hB : ∀ e, ‖B e‖ ≤ 1) (h1 : ‖(1 : 𝔹)‖ ≤ 1) :
    ‖(List.ofFn A).reverse.prod - (List.ofFn B).reverse.prod‖ ≤ ∑ e, ‖A e - B e‖ ∧
      ‖(List.ofFn A).reverse.prod‖ ≤ 1 ∧ ‖(List.ofFn B).reverse.prod‖ ≤ 1 := by
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih (fun e => A e.castSucc) (fun e => B e.castSucc)
      (fun e => hA _) (fun e => hB _)
    rw [List.ofFn_succ', List.ofFn_succ', List.concat_eq_append, List.concat_eq_append,
      List.reverse_append, List.reverse_append, List.reverse_singleton, List.reverse_singleton,
      List.singleton_append, List.singleton_append, List.prod_cons, List.prod_cons,
      Fin.sum_univ_castSucc]
    set PA := (List.ofFn fun i : Fin n => A i.castSucc).reverse.prod
    set PB := (List.ofFn fun i : Fin n => B i.castSucc).reverse.prod
    refine ⟨?_, ?_, ?_⟩
    · have e : A (Fin.last n) * PA - B (Fin.last n) * PB =
          A (Fin.last n) * (PA - PB) + (A (Fin.last n) - B (Fin.last n)) * PB := by
        rw [mul_sub, sub_mul]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have a1 : ‖A (Fin.last n) * (PA - PB)‖ ≤ ‖PA - PB‖ := by
        refine (norm_mul_le _ _).trans ?_
        calc ‖A (Fin.last n)‖ * ‖PA - PB‖ ≤ 1 * ‖PA - PB‖ :=
              mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)
          _ = _ := one_mul _
      have a2 : ‖(A (Fin.last n) - B (Fin.last n)) * PB‖ ≤ ‖A (Fin.last n) - B (Fin.last n)‖ := by
        refine (norm_mul_le _ _).trans ?_
        calc ‖A (Fin.last n) - B (Fin.last n)‖ * ‖PB‖ ≤ ‖A (Fin.last n) - B (Fin.last n)‖ * 1 :=
              mul_le_mul_of_nonneg_left ih3 (norm_nonneg _)
          _ = _ := mul_one _
      linarith
    · refine (norm_mul_le _ _).trans ?_
      calc ‖A (Fin.last n)‖ * ‖PA‖ ≤ 1 * 1 := mul_le_mul (hA _) ih2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · refine (norm_mul_le _ _).trans ?_
      calc ‖B (Fin.last n)‖ * ‖PB‖ ≤ 1 * 1 := mul_le_mul (hB _) ih3 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

lemma foldl_mul_eq {M : Type*} [Monoid M] {n : ℕ} (f : Fin n → M) (l : List (Fin n)) (init : M) :
    l.foldl (fun Φ e => f e * Φ) init = (l.map f).reverse.prod * init := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      mul_assoc]

/-- The period channel as a linear map. -/
noncomputable def perL (I : Instance P) (h : ℝ) :
    Matrix (Sys I) (Sys I) ℂ →ₗ[ℂ] Matrix (Sys I) (Sys I) ℂ :=
  (List.ofFn fun e => occL I h e).reverse.prod

lemma coe_perL (hI : I.Valid) (h : ℝ) (hh : 0 ≤ h) : ⇑(perL I h) = periodChannel I h := by
  unfold perL periodChannel
  have e1 : (List.ofFn fun e => occL I h e).reverse.prod =
      (List.finRange I.nT).foldl (fun Φ e => occL I h e * Φ) 1 := by
    rw [foldl_mul_eq, mul_one, List.ofFn_eq_map]
  rw [e1]
  have key : ∀ (l : List (Fin I.nT)) (init : Matrix (Sys I) (Sys I) ℂ →ₗ[ℂ] Matrix (Sys I) (Sys I) ℂ),
      ⇑(l.foldl (fun Φ e => occL I h e * Φ) init) =
        l.foldl (fun Ψ e => occChannel I h e ∘ Ψ) ⇑init := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons x l ih =>
      intro init
      rw [List.foldl_cons, List.foldl_cons, ih, Module.End.coe_mul, coe_occL hI h hh]
  rw [key]
  rfl

lemma iT_perL (h : ℝ) (r : ℕ) :
    iT (r := r) (perL I h) = (List.ofFn fun e => iT (r := r) (occL I h e)).reverse.prod := by
  unfold perL
  rw [A3.iT_list_prod, List.map_reverse, List.map_ofFn]
  rfl

end Assemble

end A4

namespace A4

open QAlgorithms T37 A1

section Final
variable {P : Params} {I : Instance P}

open Classical in
lemma period_bound (hI : I.Valid) (h : ℝ) (hh : 0 ≤ h) (hlam : h * lam I ≤ 1) (r : ℕ) (hr : 1 ≤ r) :
    ‖iT (r := r) (perL I h) - NormedSpace.exp ((h : ℂ) • iT (r := r) (gen I))‖ ≤
      1 / 2 * I.n * lam I ^ 2 * h ^ 2 := by
  set X : Fin I.nT → (TV (Sys I) r →L[ℂ] TV (Sys I) r) := fun e => iT (r := r) (Le I e) with hX
  have hgen : iT (r := r) (gen I) = ∑ e, X e := by rw [gen_eq, A3.iT_sum]
  rw [iT_perL, hgen]
  have h1 : ‖(1 : TV (Sys I) r →L[ℂ] TV (Sys I) r)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hB : ∀ e, ‖NormedSpace.exp ((h : ℂ) • X e)‖ ≤ 1 :=
    fun e => A3.gksl_contr r _ (Le_gksl hI e) h hh
  obtain ⟨t1, _, _⟩ := ofFn_prod_tel I.nT (fun e => iT (r := r) (occL I h e))
    (fun e => NormedSpace.exp ((h : ℂ) • X e)) (fun e => norm_iT_occL hI h hh e r) hB h1
  have t2 := A3.trotter_gen (fun a => ∃ L', IsGKSL L' ∧ a = iT (r := r) L')
    ⟨0, A3.isGKSL_zero, (A3.iT_zero r).symm⟩
    (fun a b ha hb => by
      obtain ⟨La, hLa, rfl⟩ := ha
      obtain ⟨Lb, hLb, rfl⟩ := hb
      exact ⟨La + Lb, A3.isGKSL_add La Lb hLa hLb, (iT_add La Lb).symm⟩)
    (fun a ha u hu => by
      obtain ⟨La, hLa, rfl⟩ := ha
      exact A3.gksl_contr r La hLa u hu)
    h hh I.nT X (fun e => ⟨Le I e, Le_gksl hI e, rfl⟩)
  have e : (List.ofFn fun e => iT (r := r) (occL I h e)).reverse.prod -
      NormedSpace.exp ((h : ℂ) • ∑ e, X e) =
      ((List.ofFn fun e => iT (r := r) (occL I h e)).reverse.prod -
        (List.ofFn fun e => NormedSpace.exp ((h : ℂ) • X e)).reverse.prod) +
      ((List.ofFn fun e => NormedSpace.exp ((h : ℂ) • X e)).reverse.prod -
        NormedSpace.exp ((h : ℂ) • ∑ e, X e)) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have s1 : ∑ e, ‖iT (r := r) (occL I h e) - NormedSpace.exp ((h : ℂ) • X e)‖ ≤
      ∑ e, 3 / 16 * h ^ 2 * lamE I e ^ 2 :=
    Finset.sum_le_sum fun e _ => occ_term_bound hI h hh hlam e r hr
  have s2 : ∑ e : Fin I.nT, ∑ f : Fin I.nT, (if e < f then ‖X e * X f - X f * X e‖ else 0) ≤
      ∑ e : Fin I.nT, ∑ f : Fin I.nT, (if e < f then
        (if (∃ x ∈ (I.term e).supp, x ∈ (I.term f).supp) then 2 * (lamE I e * lamE I f) else 0)
        else 0) :=
    Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => by
      by_cases hef : e < f
      · rw [if_pos hef, if_pos hef]; exact comm_bound hI e f r
      · rw [if_neg hef, if_neg hef]
  have s3 : ∑ e : Fin I.nT, ∑ f : Fin I.nT, (if e < f then
        (if (∃ x ∈ (I.term e).supp, x ∈ (I.term f).supp) then 2 * (lamE I e * lamE I f) else 0)
        else 0) =
      2 * ∑ e : Fin I.nT, ∑ f : Fin I.nT, (if e < f then
        (if (∃ x ∈ (I.term e).supp, x ∈ (I.term f).supp) then lamE I e * lamE I f else 0)
        else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> ring
  have hc := comb_bound hI
  have hsum3 : ∑ e, 3 / 16 * h ^ 2 * lamE I e ^ 2 = h ^ 2 * (3 / 16 * ∑ e, lamE I e ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have t2' : ‖(List.ofFn fun e => NormedSpace.exp ((h : ℂ) • X e)).reverse.prod -
      NormedSpace.exp ((h : ℂ) • ∑ e, X e)‖ ≤ h ^ 2 / 2 * (2 * ∑ e : Fin I.nT, ∑ f : Fin I.nT,
        (if e < f then (if (∃ x ∈ (I.term e).supp, x ∈ (I.term f).supp) then lamE I e * lamE I f
          else 0) else 0)) := by
    refine t2.trans ?_
    rw [← s3]
    exact mul_le_mul_of_nonneg_left s2 (by positivity)
  have hfin := mul_le_mul_of_nonneg_left hc hh2
  nlinarith

lemma orderedProd_unitary {n : Type*} [Fintype n] [DecidableEq n] (l : List (Matrix n n ℂ))
    (hl : ∀ U ∈ l, U ∈ Matrix.unitaryGroup n ℂ) :
    LindbladShallow.orderedProd l ∈ Matrix.unitaryGroup n ℂ := by
  unfold LindbladShallow.orderedProd
  have key : ∀ (l : List (Matrix n n ℂ)) (acc : Matrix n n ℂ), (∀ U ∈ l, U ∈ Matrix.unitaryGroup n ℂ) →
      acc ∈ Matrix.unitaryGroup n ℂ → l.foldl (fun acc A => A * acc) acc ∈ Matrix.unitaryGroup n ℂ := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons a l ih =>
      intro acc hl hacc
      rw [List.foldl_cons]
      exact ih _ (fun U hU => hl U (List.mem_cons_of_mem a hU))
        (Submonoid.mul_mem _ (hl a List.mem_cons_self) hacc)
  exact key l 1 hl (one_mem _)

lemma collU_unitary (hI : I.Valid) (mtot : ℕ) (h : ℝ) :
    collU I mtot h (fun _ => True) Set.univ ∈ Matrix.unitaryGroup _ ℂ := by
  unfold collU
  rw [wordU_eq hI]
  apply orderedProd_unitary
  intro U hU
  simp only [List.mem_map] at hU
  obtain ⟨g, ⟨x, _, rfl⟩, rfl⟩ := hU
  exact toCG_unitary hI x

lemma isChannel_of_kraus {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] (Φ : Superop S S)
    (K : A → Matrix S S ℂ) (hK : ∀ Z, Φ Z = ∑ a, K a * Z * (K a)ᴴ)
    (hKK : ∑ a, (K a)ᴴ * K a = 1) : IsChannel Φ := by
  classical
  refine ⟨Fintype.card A, fun i => K ((Fintype.equivFin A).symm i), ?_, ?_⟩
  · unfold IsKrausFamily
    rw [← hKK]
    exact Equiv.sum_comp (Fintype.equivFin A).symm (fun a => (K a)ᴴ * K a)
  · intro ρ
    rw [hK]
    unfold krausApply
    exact (Equiv.sum_comp (Fintype.equivFin A).symm (fun a => K a * ρ * (K a)ᴴ)).symm

lemma isChannel_circ (hI : I.Valid) (mtot : ℕ) (h : ℝ) :
    IsChannel (isoChannel (collU I mtot h (fun _ => True) Set.univ * E0 I mtot)) := by
  classical
  have hU := collU_unitary hI mtot h
  have H := lemma_2_2 (S := Sys I) (A := BJ I mtot → Fin (dEm1 P + 1))
    (fun _ => (0 : Fin (dEm1 P + 1))) (collU I mtot h (fun _ => True) Set.univ)
    (collU I mtot h (fun _ => True) Set.univ) hU hU
  obtain ⟨hK, hKK, _, _⟩ := H
  exact isChannel_of_kraus _ _ hK hKK

end Final

end A4

namespace A4

open QAlgorithms T37 A1

section Total
variable {P : Params} {I : Instance P}

lemma norm_iT_perL (hI : I.Valid) (h : ℝ) (hh : 0 ≤ h) (r : ℕ) : ‖iT (r := r) (perL I h)‖ ≤ 1 := by
  rw [iT_perL]
  have h1 : ‖(1 : TV (Sys I) r →L[ℂ] TV (Sys I) r)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact (ofFn_prod_tel I.nT (fun e => iT (r := r) (occL I h e)) (fun e => iT (r := r) (occL I h e))
    (fun e => norm_iT_occL hI h hh e r) (fun e => norm_iT_occL hI h hh e r) h1).2.1

lemma total_bound (hI : I.Valid) (h : ℝ) (hh : 0 ≤ h) (hlam : h * lam I ≤ 1) (mtot : ℕ) (r : ℕ)
    (hr : 1 ≤ r) :
    ‖iT (r := r) (perL I h ^ mtot - supExp ((mtot : ℝ) * h) (gen I))‖ ≤
      mtot * (1 / 2 * I.n * lam I ^ 2 * h ^ 2) := by
  have h1 : ‖(1 : TV (Sys I) r →L[ℂ] TV (Sys I) r)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  set X := iT (r := r) (gen I) with hX
  set E := NormedSpace.exp ((h : ℂ) • X) with hE
  set Q := iT (r := r) (perL I h) with hQ
  have hEn : ‖E‖ ≤ 1 := A3.gksl_contr r _ (gen_gksl hI) h hh
  have hQn : ‖Q‖ ≤ 1 := norm_iT_perL hI h hh r
  have hEk : ∀ k : ℕ, ‖E ^ k‖ ≤ Real.exp (k * 0) := by
    intro k
    rw [mul_zero, Real.exp_zero]
    exact (norm_pow_le_of h1 E k).trans (pow_le_one₀ (norm_nonneg _) hEn)
  have htel := tel_exp h1 E Q hQn 0 le_rfl hEk mtot
  rw [mul_zero, Real.exp_zero, mul_one] at htel
  have hiT : iT (r := r) (perL I h ^ mtot - supExp ((mtot : ℝ) * h) (gen I)) = Q ^ mtot - E ^ mtot := by
    rw [A3.iT_sub, iT_pow, iT_supExp, hE, ← exp_nsmul']
    congr 2
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    push_cast
    ring_nf
    try rfl
  rw [hiT, norm_sub_rev]
  refine htel.trans ?_
  rw [norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (period_bound hI h hh hlam r hr) (Nat.cast_nonneg _)

end Total

end A4

open A4 A1 in
theorem solution {P : Params} (I : Instance P) (hI : I.Valid) (mtot : ℕ) (h : ℝ) (hh : 0 ≤ h)
    (hlam : h * lam I ≤ 1) :
    let Φ : QAlgorithms.Superop (Sys I) (Sys I) :=
      isoChannel (collU I mtot h (fun _ => True) Set.univ * E0 I mtot)
    Φ = (periodChannel I h)^[mtot] ∧
      QAlgorithms.IsChannel Φ ∧
      dnorm (Φ - ⇑(supExp ((mtot : ℝ) * h) (gen I))) ≤
        ENNReal.ofReal ((1 / 2) * I.n * lam I ^ 2 * ((mtot : ℝ) * h) * h) ∧
      (1 / 2) * (I.n : ℝ) * lam I ^ 2 * ((mtot : ℝ) * h) * h ≤
        (8 * ((P.κ : ℝ) + 1)) * I.n * lam I ^ 2 * ((mtot : ℝ) * h) * h := by
  intro Φ
  have hcirc : Φ = (periodChannel I h)^[mtot] := circuit_identity hI mtot
  refine ⟨hcirc, isChannel_circ hI mtot h, ?_, ?_⟩
  · have hΦ : Φ - ⇑(supExp ((mtot : ℝ) * h) (gen I)) =
        ⇑(perL I h ^ mtot - supExp ((mtot : ℝ) * h) (gen I)) := by
      rw [hcirc, ← coe_perL hI h hh, ← Module.End.coe_pow]
      rfl
    rw [hΦ]
    have hc0 : 0 ≤ (mtot : ℝ) * (1 / 2 * I.n * lam I ^ 2 * h ^ 2) := by positivity
    have heq : (1 / 2) * (I.n : ℝ) * lam I ^ 2 * ((mtot : ℝ) * h) * h =
        (mtot : ℝ) * (1 / 2 * I.n * lam I ^ 2 * h ^ 2) := by ring
    rw [heq]
    refine A3.dnorm_le_of' _ _ fun r hr Z hZ => ?_
    have hpos : 0 < QAlgorithms.traceNorm Z := by
      rcases (TN.traceNorm_nonneg Z).lt_or_eq with h' | h'
      · exact h'
      · exact absurd (TN.traceNorm_eq_zero h'.symm) hZ
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hpos]
    set C := perL I h ^ mtot - supExp ((mtot : ℝ) * h) (gen I) with hC
    have hb := total_bound hI h hh hlam mtot r hr
    have key : ∀ V : TV (Sys I) r, ‖iT (r := r) C V‖ ≤
        (mtot : ℝ) * (1 / 2 * I.n * lam I ^ 2 * h ^ 2) * ‖V‖ := fun V =>
      (ContinuousLinearMap.le_opNorm _ V).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    exact key Z
  · have hX : 0 ≤ (I.n : ℝ) * lam I ^ 2 * ((mtot : ℝ) * h) * h := by positivity
    have hk : (0 : ℝ) ≤ P.κ := Nat.cast_nonneg _
    nlinarith
