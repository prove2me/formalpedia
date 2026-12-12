-- Prove2me | solution 1 for QDriftCompiler.eq_B10
-- status  : ACCEPTED   (prove)
-- author  : @entmoot
-- created : 2026-12-12T03:55:38.808624+00:00
-- url     : https://prove2.me/submissions/090e5f88-d0d6-45ca-9f34-f8c9a58185ea

import Mathlib
import Theorems.hex_e3.hex_95.Thm_WildeQIT_Purification_polar_decomposition
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal Matrix.Norms.L2Operator
open scoped MatrixOrder
open Matrix
open QAlgorithms QDriftCompiler

noncomputable section

namespace Trnorm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Quadratic-form bound: `|Σ_i conj(x i) * (Z x) i| ≤ ‖Z‖ * ‖x‖²`. -/
lemma quad_bound (Z : Matrix ι ι ℂ) (x : ι → ℂ) :
    ‖∑ i, star (x i) * (Z *ᵥ x) i‖ ≤ ‖Z‖ * ∑ i, ‖x i‖ ^ 2 := by
  set xe : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm x with hxe
  have hsum : ∑ i, star (x i) * (Z *ᵥ x) i = inner ℂ xe ((EuclideanSpace.equiv ι ℂ).symm (Z *ᵥ x)) := by
    simp [hxe, PiLp.inner_apply, mul_comm]
  have hZ := Matrix.l2_opNorm_mulVec Z xe
  have hxn : ‖xe‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
    rw [hxe, EuclideanSpace.norm_sq_eq]
    simp
  rw [hsum]
  calc ‖inner ℂ xe ((EuclideanSpace.equiv ι ℂ).symm (Z *ᵥ x))‖
      ≤ ‖xe‖ * ‖(EuclideanSpace.equiv ι ℂ).symm (Z *ᵥ x)‖ := norm_inner_le_norm _ _
    _ ≤ ‖xe‖ * (‖Z‖ * ‖xe‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        simpa [hxe] using hZ
    _ = ‖Z‖ * ‖xe‖ ^ 2 := by ring
    _ = ‖Z‖ * ∑ i, ‖x i‖ ^ 2 := by rw [hxn]

lemma herm_entry (S : Matrix ι ι ℂ) (hS : Sᴴ = S) (i k : ι) : S k i = star (S i k) := by
  have h := congrFun (congrFun hS i) k
  rw [Matrix.conjTranspose_apply] at h
  rw [← h, star_star]

/-- Trace bound for a Hermitian factor: `|Tr(Z (S S))| ≤ ‖Z‖ Σ_{k,i} |S_{ik}|²`. -/
lemma trace_bound_herm (Z S : Matrix ι ι ℂ) (hS : Sᴴ = S) :
    ‖(Z * (S * S)).trace‖ ≤ ‖Z‖ * ∑ k, ∑ i, ‖S i k‖ ^ 2 := by
  have htr : (Z * (S * S)).trace = ∑ k, ∑ i, star (S i k) * (Z *ᵥ fun r => S r k) i := by
    rw [← mul_assoc, Matrix.trace_mul_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    show (S * (Z * S)) k k = _
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [herm_entry S hS i k]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [htr]
  calc ‖∑ k, ∑ i, star (S i k) * (Z *ᵥ fun r => S r k) i‖
      ≤ ∑ k, ‖∑ i, star (S i k) * (Z *ᵥ fun r => S r k) i‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖Z‖ * ∑ i, ‖S i k‖ ^ 2 := Finset.sum_le_sum fun k _ => quad_bound Z (fun r => S r k)
    _ = ‖Z‖ * ∑ k, ∑ i, ‖S i k‖ ^ 2 := by rw [Finset.mul_sum]

/-- `Re Tr(Mᴴ M) = Σ_{k,i} |M_{ik}|²`. -/
lemma trace_conjTranspose_mul_re (M : Matrix ι ι ℂ) :
    ((Mᴴ * M).trace).re = ∑ k, ∑ i, ‖M i k‖ ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma norm_unitary_le_one (W : Matrix ι ι ℂ) (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    ‖W‖ ≤ 1 := by
  rw [Matrix.mem_unitaryGroup_iff'] at hW
  rw [Matrix.star_eq_conjTranspose] at hW
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Subsingleton.elim W 0, norm_zero]; norm_num
  have h1 : ‖W‖ * ‖W‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hW]
    exact norm_one
  nlinarith [norm_nonneg W]

/-- Dual bound: `|Tr(V X)| ≤ ‖V‖ · Tr √(Xᴴ X)`, the platform trace norm. -/
lemma dual_bound (V X : Matrix ι ι ℂ) :
    ‖(V * X).trace‖ ≤ ‖V‖ * (cfc Real.sqrt (Xᴴ * X)).trace.re := by
  have hpos : (0 : Matrix ι ι ℂ) ≤ Xᴴ * X := (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  have hcfc : cfc Real.sqrt (Xᴴ * X) = CFC.sqrt (Xᴴ * X) := by
    rw [CFC.sqrt_eq_real_sqrt _ hpos, cfcₙ_eq_cfc (hf0 := by simp)]
  rw [hcfc]
  obtain ⟨⟨W, hW, hX⟩, _⟩ := WildeQIT.Purification.polar_decomposition X
  obtain ⟨R, hRdef⟩ : ∃ R, R = CFC.sqrt (Xᴴ * X) := ⟨_, rfl⟩
  rw [← hRdef] at hX ⊢
  have hR : 0 ≤ R := hRdef ▸ CFC.sqrt_nonneg _
  obtain ⟨S, hSdef⟩ : ∃ S, S = CFC.sqrt R := ⟨_, rfl⟩
  have hSS : S * S = R := by rw [hSdef]; exact CFC.sqrt_mul_sqrt_self _ hR
  have hSnn : 0 ≤ S := hSdef ▸ CFC.sqrt_nonneg _
  have hS : Sᴴ = S := by
    have h := (IsSelfAdjoint.of_nonneg hSnn).star_eq
    rwa [Matrix.star_eq_conjTranspose] at h
  have hVX : V * X = (V * W) * (S * S) := by
    rw [hSS, hX, mul_assoc]
  have h1 := trace_bound_herm (V * W) S hS
  have h2 : ‖V * W‖ ≤ ‖V‖ :=
    (Matrix.l2_opNorm_mul V W).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_unitary_le_one W hW))
  have h3 : ∑ k, ∑ i, ‖S i k‖ ^ 2 = R.trace.re := by
    rw [← trace_conjTranspose_mul_re S, hS, hSS]
  calc ‖(V * X).trace‖ = ‖((V * W) * (S * S)).trace‖ := by rw [hVX]
    _ ≤ ‖V * W‖ * ∑ k, ∑ i, ‖S i k‖ ^ 2 := h1
    _ ≤ ‖V‖ * ∑ k, ∑ i, ‖S i k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => by positivity)
    _ = ‖V‖ * R.trace.re := by rw [h3]


lemma vec_bound {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℂ) :
    ∑ i, ‖(H *ᵥ u) i‖ ^ 2 ≤ ‖H‖ ^ 2 * ∑ j, ‖u j‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec H ((EuclideanSpace.equiv (Fin d) ℂ).symm u)
  have hn1 : ‖(EuclideanSpace.equiv (Fin d) ℂ).symm (H *ᵥ ((EuclideanSpace.equiv (Fin d) ℂ).symm u))‖ ^ 2
      = ∑ i, ‖(H *ᵥ u) i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have hn2 : ‖(EuclideanSpace.equiv (Fin d) ℂ).symm u‖ ^ 2 = ∑ j, ‖u j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  rw [← hn1, ← hn2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- The matrix `H ⊗ 1` on `ℂ^d ⊗ ℂ^d`, with index `(system, ancilla)`. -/
def kronH {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => H p.1 q.1 * (if p.2 = q.2 then 1 else 0)

lemma kronH_mulVec {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (v : Fin d × Fin d → ℂ) (i k : Fin d) :
    (kronH H *ᵥ v) (i, k) = (H *ᵥ fun j => v (j, k)) i := by
  simp [kronH, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, mul_assoc,
    Finset.sum_ite_eq', Finset.mem_univ]

lemma kronH_norm_le {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) : ‖kronH H‖ ≤ ‖H‖ := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have hsq : ‖(EuclideanSpace.equiv (Fin d × Fin d) ℂ).symm (kronH H *ᵥ x)‖ ^ 2
      = ∑ p, ‖(kronH H *ᵥ x) p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  have hx : ‖x‖ ^ 2 = ∑ p, ‖x p‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  have key : ∑ p, ‖(kronH H *ᵥ x) p‖ ^ 2 ≤ ‖H‖ ^ 2 * ∑ p, ‖x p‖ ^ 2 := by
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
    simp only [kronH_mulVec]
    exact Finset.sum_le_sum fun k _ => vec_bound H (fun j => x (j, k))
  have hle : ‖(EuclideanSpace.equiv (Fin d × Fin d) ℂ).symm (kronH H *ᵥ x)‖ ^ 2
      ≤ (‖H‖ * ‖x‖) ^ 2 := by
    rw [hsq, mul_pow, hx]; exact key
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) two_ne_zero).mp hle


lemma tensorId_liouvillian {d : ℕ} (H : Op d) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    tensorId (liouvillian H) X = Complex.I • (kronH H * X - X * kronH H) := by
  ext p q
  simp [tensorId, liouvillian, kronH, Matrix.mul_apply, Fintype.sum_prod_type, mul_assoc,
    ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mul_sum, Finset.sum_mul,
    mul_comm, mul_left_comm, sub_eq_add_neg]
  simp only [Finset.mul_sum, mul_add, mul_neg]


lemma polar_trace (Y : Matrix ι ι ℂ) :
    ∃ W ∈ Matrix.unitaryGroup ι ℂ, (cfc Real.sqrt (Yᴴ * Y)).trace.re = ((Wᴴ * Y).trace).re := by
  have hpos : (0 : Matrix ι ι ℂ) ≤ Yᴴ * Y := (Matrix.posSemidef_conjTranspose_mul_self Y).nonneg
  have hcfc : cfc Real.sqrt (Yᴴ * Y) = CFC.sqrt (Yᴴ * Y) := by
    rw [CFC.sqrt_eq_real_sqrt _ hpos, cfcₙ_eq_cfc (hf0 := by simp)]
  obtain ⟨⟨W, hW, hY⟩, _⟩ := WildeQIT.Purification.polar_decomposition Y
  refine ⟨W, hW, ?_⟩
  have hWW : Wᴴ * W = 1 := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hW
    exact hW
  have hWY : Wᴴ * Y = CFC.sqrt (Yᴴ * Y) := by
    conv_lhs => rw [hY]
    rw [← mul_assoc, hWW, one_mul]
  rw [hcfc, hWY]

lemma opNorm_eq' {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) : opNorm H = ‖H‖ := rfl

lemma trace_nonneg_real (X : Matrix ι ι ℂ) : 0 ≤ (cfc Real.sqrt (Xᴴ * X)).trace.re := by
  have hpos : (0 : Matrix ι ι ℂ) ≤ Xᴴ * X := (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  have hcfc : cfc Real.sqrt (Xᴴ * X) = CFC.sqrt (Xᴴ * X) := by
    rw [CFC.sqrt_eq_real_sqrt _ hpos, cfcₙ_eq_cfc (hf0 := by simp)]
  rw [hcfc]
  obtain ⟨R, hRdef⟩ : ∃ R, R = CFC.sqrt (Xᴴ * X) := ⟨_, rfl⟩
  rw [← hRdef]
  have hR : 0 ≤ R := hRdef ▸ CFC.sqrt_nonneg _
  obtain ⟨S, hSdef⟩ : ∃ S, S = CFC.sqrt R := ⟨_, rfl⟩
  have hSS : S * S = R := by rw [hSdef]; exact CFC.sqrt_mul_sqrt_self _ hR
  have hSnn : 0 ≤ S := hSdef ▸ CFC.sqrt_nonneg _
  have hS : Sᴴ = S := by
    have h := (IsSelfAdjoint.of_nonneg hSnn).star_eq
    rwa [Matrix.star_eq_conjTranspose] at h
  have key : R.trace.re = ∑ k, ∑ i, ‖S i k‖ ^ 2 := by
    rw [← hSS, show S * S = Sᴴ * S by rw [hS], trace_conjTranspose_mul_re]
  rw [key]
  positivity

lemma tn_tensor_le {d : ℕ} (H : Op d) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (cfc Real.sqrt ((tensorId (liouvillian H) X)ᴴ * tensorId (liouvillian H) X)).trace.re
      ≤ 2 * ‖H‖ * (cfc Real.sqrt (Xᴴ * X)).trace.re := by
  rw [tensorId_liouvillian]
  obtain ⟨W, hW, hEq⟩ := polar_trace (Complex.I • (kronH H * X - X * kronH H))
  rw [hEq]
  have hWc : ‖Wᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact norm_unitary_le_one W hW
  have hA : ‖kronH H‖ ≤ ‖H‖ := kronH_norm_le H
  have hV : ‖Wᴴ * kronH H - kronH H * Wᴴ‖ ≤ 2 * ‖H‖ := by
    have h1 : ‖Wᴴ‖ * ‖kronH H‖ ≤ 1 * ‖H‖ := mul_le_mul hWc hA (norm_nonneg _) zero_le_one
    have h2 : ‖kronH H‖ * ‖Wᴴ‖ ≤ ‖H‖ * 1 := mul_le_mul hA hWc (norm_nonneg _) (norm_nonneg _)
    calc ‖Wᴴ * kronH H - kronH H * Wᴴ‖ ≤ ‖Wᴴ * kronH H‖ + ‖kronH H * Wᴴ‖ := norm_sub_le _ _
      _ ≤ ‖Wᴴ‖ * ‖kronH H‖ + ‖kronH H‖ * ‖Wᴴ‖ :=
          add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ ≤ 1 * ‖H‖ + ‖H‖ * 1 := add_le_add h1 h2
      _ = 2 * ‖H‖ := by ring
  have hcyc : (kronH H * (Wᴴ * X)).trace = (Wᴴ * (X * kronH H)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hT : (Wᴴ * (Complex.I • (kronH H * X - X * kronH H))).trace
      = Complex.I * ((Wᴴ * kronH H - kronH H * Wᴴ) * X).trace := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
    rw [hcyc]
  have hdual := dual_bound (Wᴴ * kronH H - kronH H * Wᴴ) X
  have hnn := trace_nonneg_real X
  calc ((Wᴴ * (Complex.I • (kronH H * X - X * kronH H))).trace).re
      ≤ ‖(Wᴴ * (Complex.I • (kronH H * X - X * kronH H))).trace‖ := Complex.re_le_norm _
    _ = ‖((Wᴴ * kronH H - kronH H * Wᴴ) * X).trace‖ := by
        rw [hT, norm_mul, Complex.norm_I, one_mul]
    _ ≤ ‖Wᴴ * kronH H - kronH H * Wᴴ‖ * (cfc Real.sqrt (Xᴴ * X)).trace.re := hdual
    _ ≤ 2 * ‖H‖ * (cfc Real.sqrt (Xᴴ * X)).trace.re :=
        mul_le_mul_of_nonneg_right hV hnn

end Trnorm

theorem eqB1_lemma {d : ℕ} (H : Op d) (hH : H.IsHermitian) (t : ℝ) (ρ : Op d) :
    HasSum (fun n : ℕ => (((t ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) • ((liouvillian H ^ n) ρ))
      (expConj H t ρ) := by
  letI : NormedRing (Op d) := Matrix.instL2OpNormedRing
  letI : NormedAlgebra ℂ (Op d) := Matrix.instL2OpNormedAlgebra
  obtain ⟨Lm, hLm⟩ : ∃ f : Op d → (Op d →L[ℂ] Op d),
      ∀ Y, f Y = (LinearMap.mulLeft ℂ Y).toContinuousLinearMap := ⟨_, fun Y => rfl⟩
  obtain ⟨Rm, hRm⟩ : ∃ f : Op d → (Op d →L[ℂ] Op d),
      ∀ Y, f Y = (LinearMap.mulRight ℂ Y).toContinuousLinearMap := ⟨_, fun Y => rfl⟩
  have hLmA : ∀ Y M, Lm Y M = Y * M := fun Y M => by rw [hLm]; rfl
  have hRmA : ∀ Y M, Rm Y M = M * Y := fun Y M => by rw [hRm]; rfl
  obtain ⟨X, hX⟩ : ∃ X : Op d, X = Complex.I • H := ⟨_, rfl⟩
  have hLmPow : ∀ (Y : Op d) (n : ℕ) (M : Op d), (Lm Y ^ n) M = Y ^ n * M := by
    intro Y n
    induction n with
    | zero => intro M; simp
    | succ n ih =>
      intro M
      rw [pow_succ' (Lm Y), ContinuousLinearMap.mul_apply, hLmA, ih, ← mul_assoc, ← pow_succ']
  have hRmPow : ∀ (Y : Op d) (n : ℕ) (M : Op d), (Rm Y ^ n) M = M * Y ^ n := by
    intro Y n
    induction n with
    | zero => intro M; simp
    | succ n ih =>
      intro M
      rw [pow_succ' (Rm Y), ContinuousLinearMap.mul_apply, hRmA, ih, mul_assoc, pow_succ Y n]
  -- exponential of a left multiplication
  have hLeft : ∀ (s : ℂ) (M : Op d),
      (NormedSpace.exp (Lm (s • X))) M = NormedSpace.exp (s • X) * M := by
    intro s M
    have h1 : HasSum (fun n : ℕ => (ContinuousLinearMap.apply ℂ (Op d) M)
        (((n.factorial)⁻¹ : ℂ) • (Lm (s • X)) ^ n)) ((ContinuousLinearMap.apply ℂ (Op d) M)
        (NormedSpace.exp (Lm (s • X)))) :=
      (ContinuousLinearMap.apply ℂ (Op d) M).hasSum
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Lm (s • X)))
    have h2 : HasSum (fun n : ℕ => (LinearMap.mulRight ℂ M).toContinuousLinearMap
        (((n.factorial)⁻¹ : ℂ) • (s • X) ^ n)) ((LinearMap.mulRight ℂ M).toContinuousLinearMap
        (NormedSpace.exp (s • X))) :=
      (LinearMap.mulRight ℂ M).toContinuousLinearMap.hasSum
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (s • X))
    have hfun : (fun n : ℕ => (LinearMap.mulRight ℂ M).toContinuousLinearMap
        (((n.factorial)⁻¹ : ℂ) • (s • X) ^ n))
        = (fun n : ℕ => (ContinuousLinearMap.apply ℂ (Op d) M)
        (((n.factorial)⁻¹ : ℂ) • (Lm (s • X)) ^ n)) := by
      funext n
      simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, _root_.smul_apply,
        hLmPow, LinearMap.coe_toContinuousLinearMap', LinearMap.mulRight_apply, smul_mul_assoc]
    rw [hfun] at h2
    have h := h2.unique h1
    simpa using h.symm
  -- exponential of a right multiplication
  have hRight : ∀ (s : ℂ) (M : Op d),
      (NormedSpace.exp (Rm (s • X))) M = M * NormedSpace.exp (s • X) := by
    intro s M
    have h1 : HasSum (fun n : ℕ => (ContinuousLinearMap.apply ℂ (Op d) M)
        (((n.factorial)⁻¹ : ℂ) • (Rm (s • X)) ^ n)) ((ContinuousLinearMap.apply ℂ (Op d) M)
        (NormedSpace.exp (Rm (s • X)))) :=
      (ContinuousLinearMap.apply ℂ (Op d) M).hasSum
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Rm (s • X)))
    have h2 : HasSum (fun n : ℕ => (LinearMap.mulLeft ℂ M).toContinuousLinearMap
        (((n.factorial)⁻¹ : ℂ) • (s • X) ^ n)) ((LinearMap.mulLeft ℂ M).toContinuousLinearMap
        (NormedSpace.exp (s • X))) :=
      (LinearMap.mulLeft ℂ M).toContinuousLinearMap.hasSum
        (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (s • X))
    have hfun : (fun n : ℕ => (LinearMap.mulLeft ℂ M).toContinuousLinearMap
        (((n.factorial)⁻¹ : ℂ) • (s • X) ^ n))
        = (fun n : ℕ => (ContinuousLinearMap.apply ℂ (Op d) M)
        (((n.factorial)⁻¹ : ℂ) • (Rm (s • X)) ^ n)) := by
      funext n
      simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, _root_.smul_apply,
        hRmPow, LinearMap.coe_toContinuousLinearMap', LinearMap.mulLeft_apply, mul_smul_comm]
    rw [hfun] at h2
    have h := h2.unique h1
    simpa using h.symm
  obtain ⟨T, hT⟩ : ∃ T : Op d →L[ℂ] Op d, T = Lm X - Rm X := ⟨_, rfl⟩
  have hTx : ∀ x, T x = liouvillian H x := by
    intro x
    rw [hT, ContinuousLinearMap.sub_apply, hLmA, hRmA, hX]
    simp only [liouvillian, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, smul_mul_assoc, mul_smul_comm, smul_sub]
  have hTpow : ∀ n : ℕ, (T ^ n) ρ = (liouvillian H ^ n) ρ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' T, ContinuousLinearMap.mul_apply, ih, hTx, pow_succ' (liouvillian H),
        Module.End.mul_apply]
  have hcT : ∀ (c : ℂ) (n : ℕ) (M : Op d), ((c • T) ^ n) M = c ^ n • (T ^ n) M := by
    intro c n
    induction n with
    | zero => intro M; simp
    | succ n ih =>
      intro M
      rw [pow_succ' (c • T), ContinuousLinearMap.mul_apply, ih, ContinuousLinearMap.smul_apply,
        map_smul, smul_smul, pow_succ' T, ContinuousLinearMap.mul_apply, pow_succ' c]
  have hsplit : (t : ℂ) • T = Lm ((t : ℂ) • X) + Rm ((-(t : ℂ)) • X) := by
    rw [hT]
    refine ContinuousLinearMap.ext fun M => ?_
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply, hLmA, hRmA, smul_mul_assoc, mul_smul_comm, smul_sub,
      neg_smul, mul_neg, sub_eq_add_neg, smul_eq_mul, ContinuousLinearMap.neg_apply, smul_add,
      smul_neg]
  have hcomm : Commute (Lm ((t : ℂ) • X)) (Rm ((-(t : ℂ)) • X)) := by
    show Lm _ * Rm _ = Rm _ * Lm _
    ext M
    simp only [ContinuousLinearMap.mul_apply, hLmA, hRmA, mul_assoc]
  have hadd := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (𝔸 := Op d →L[ℂ] Op d) hcomm
    (by rw [NormedSpace.expSeries_radius_eq_top, Metric.eball_top_eq_univ]; exact Set.mem_univ _)
    (by rw [NormedSpace.expSeries_radius_eq_top, Metric.eball_top_eq_univ]; exact Set.mem_univ _)
  have hexp : NormedSpace.exp ((t : ℂ) • T) ρ = expConj H t ρ := by
    rw [hsplit, hadd, ContinuousLinearMap.mul_apply, hRight, hLeft]
    simp only [expConj, conjMap, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply]
    rw [hX, smul_smul, smul_smul, neg_mul]
  have hterm : ∀ n : ℕ, (((n.factorial)⁻¹ : ℂ) • ((t : ℂ) • T) ^ n) ρ
      = (((t ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) • (liouvillian H ^ n) ρ := by
    intro n
    rw [ContinuousLinearMap.smul_apply, hcT, smul_smul, ← hTpow]
    congr 1
    push_cast
    ring
  have hev := (ContinuousLinearMap.apply ℂ (Op d) ρ).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • T))
  have hfun2 : (fun n : ℕ => (((t ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) • (liouvillian H ^ n) ρ)
      = fun n : ℕ => ((((n.factorial)⁻¹ : ℂ) • ((t : ℂ) • T) ^ n) ρ) :=
    funext fun n => (hterm n).symm
  rw [hfun2, ← hexp]
  exact hev


theorem eqB4_lemma {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) :
    liouvillian (hamiltonian h Hs) = ∑ j, (h j : ℂ) • liouvillian (Hs j) := by
  unfold liouvillian hamiltonian
  refine LinearMap.ext fun ρ => ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Finset.sum_mul, Finset.mul_sum,
    Finset.smul_sum, smul_sub, Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm,
    smul_smul]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> rw [mul_comm]



lemma tail_hasSum {d : ℕ} (H : Op d) (hH : H.IsHermitian) (τ : ℝ) (ρ : Op d) :
    HasSum (fun n : ℕ => (((τ ^ (n + 2) / ((n + 2).factorial : ℝ)) : ℝ) : ℂ) • ((liouvillian H ^ (n + 2)) ρ))
      (expConj H τ ρ - (ρ + ((τ : ℂ) • liouvillian H ρ))) := by
  have hfull := eqB1_lemma H hH τ ρ
  have := (hasSum_nat_add_iff' 2).mpr hfull
  have hsr : ∑ i ∈ Finset.range 2, (((τ ^ i / (i.factorial : ℝ)) : ℝ) : ℂ) • ((liouvillian H ^ i) ρ)
      = ρ + ((τ : ℂ) • liouvillian H ρ) := by
    simp [Finset.sum_range_succ]
  rw [← hsr]
  exact this

lemma exp_split {d : ℕ} (H : Op d) (hH : H.IsHermitian) (τ : ℝ) (ρ : Op d) :
    expConj H τ ρ = ρ + ((τ : ℂ) • liouvillian H ρ) +
      ∑' n : ℕ, (((τ ^ (n + 2) / ((n + 2).factorial : ℝ)) : ℝ) : ℂ) • ((liouvillian H ^ (n + 2)) ρ) := by
  rw [(tail_hasSum H hH τ ρ).tsum_eq]
  abel

lemma qdrift_split {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hlam : 0 < lam h)
    (hHerm : ∀ j, (Hs j).IsHermitian) (τ : ℝ) (ρ : Op d) :
    qdriftChannel h Hs τ ρ = ρ + ∑ j, (((h j * τ / lam h : ℝ)) : ℂ) • liouvillian (Hs j) ρ +
      ∑ j, (((h j / lam h : ℝ)) : ℂ) • ∑' n : ℕ,
        (((τ ^ (n + 2) / ((n + 2).factorial : ℝ)) : ℝ) : ℂ) • ((liouvillian (Hs j) ^ (n + 2)) ρ) := by
  have hq : qdriftChannel h Hs τ ρ = ∑ j, (((h j / lam h : ℝ)) : ℂ) • expConj (Hs j) τ ρ := by
    simp [qdriftChannel, LinearMap.sum_apply]
  have hc : ∑ j, (((h j / lam h : ℝ)) : ℂ) • ρ = ρ := by
    rw [← Finset.sum_smul]
    have h1 : ∑ j, (((h j / lam h : ℝ)) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, ← Finset.sum_div]
      have hl : ∑ j, h j = lam h := rfl
      rw [hl, div_self hlam.ne', Complex.ofReal_one]
    rw [h1, one_smul]
  have hstep : ∑ j, (((h j / lam h : ℝ)) : ℂ) • (((τ : ℝ) : ℂ) • liouvillian (Hs j) ρ)
      = ∑ j, (((h j * τ / lam h : ℝ)) : ℂ) • liouvillian (Hs j) ρ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
    congr 1
    push_cast
    ring
  rw [hq]
  simp only [exp_split (Hs _) (hHerm _), smul_add, Finset.sum_add_distrib, hc, hstep]

lemma first_order {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hlam : 0 < lam h)
    (t N : ℝ) (ρ : Op d) :
    ∑ j, (((h j * (lam h * t / N) / lam h : ℝ)) : ℂ) • liouvillian (Hs j) ρ
      = (((t / N : ℝ)) : ℂ) • liouvillian (hamiltonian h Hs) ρ := by
  rw [eqB4_lemma]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  push_cast
  field_simp

open Trnorm

lemma unit_conj_le {ι : Type} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℂ)
    (hW : W ∈ Matrix.unitaryGroup ι ℂ) : ‖Wᴴ‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_conjTranspose]; exact norm_unitary_le_one W hW

lemma tn_add_le' {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    (cfc Real.sqrt ((A + B)ᴴ * (A + B))).trace.re
      ≤ (cfc Real.sqrt (Aᴴ * A)).trace.re + (cfc Real.sqrt (Bᴴ * B)).trace.re := by
  obtain ⟨W, hW, hEq⟩ := polar_trace (A + B)
  rw [hEq, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have h1 := dual_bound Wᴴ A
  have h2 := dual_bound Wᴴ B
  have hWc := unit_conj_le W hW
  have hA := trace_nonneg_real A
  have hB := trace_nonneg_real B
  have r1 := Complex.re_le_norm ((Wᴴ * A).trace)
  have r2 := Complex.re_le_norm ((Wᴴ * B).trace)
  have k1 : ‖Wᴴ‖ * (cfc Real.sqrt (Aᴴ * A)).trace.re ≤ (cfc Real.sqrt (Aᴴ * A)).trace.re :=
    mul_le_of_le_one_left hA hWc
  have k2 : ‖Wᴴ‖ * (cfc Real.sqrt (Bᴴ * B)).trace.re ≤ (cfc Real.sqrt (Bᴴ * B)).trace.re :=
    mul_le_of_le_one_left hB hWc
  linarith

lemma tn_sub_le' {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    (cfc Real.sqrt ((A - B)ᴴ * (A - B))).trace.re
      ≤ (cfc Real.sqrt (Aᴴ * A)).trace.re + (cfc Real.sqrt (Bᴴ * B)).trace.re := by
  obtain ⟨W, hW, hEq⟩ := polar_trace (A - B)
  rw [hEq, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have h1 := dual_bound Wᴴ A
  have h2 := dual_bound Wᴴ B
  have hWc := unit_conj_le W hW
  have hA := trace_nonneg_real A
  have hB := trace_nonneg_real B
  have r1 := Complex.re_le_norm ((Wᴴ * A).trace)
  have r2 : -((Wᴴ * B).trace).re ≤ ‖(Wᴴ * B).trace‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have k1 : ‖Wᴴ‖ * (cfc Real.sqrt (Aᴴ * A)).trace.re ≤ (cfc Real.sqrt (Aᴴ * A)).trace.re :=
    mul_le_of_le_one_left hA hWc
  have k2 : ‖Wᴴ‖ * (cfc Real.sqrt (Bᴴ * B)).trace.re ≤ (cfc Real.sqrt (Bᴴ * B)).trace.re :=
    mul_le_of_le_one_left hB hWc
  linarith

lemma tn_zero' {ι : Type} [Fintype ι] [DecidableEq ι] :
    (cfc Real.sqrt ((0 : Matrix ι ι ℂ)ᴴ * 0)).trace.re = 0 := by
  simp [cfc_zero]

lemma tn_sum_le' {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} (s : Finset κ)
    (Z : κ → Matrix ι ι ℂ) :
    (cfc Real.sqrt ((∑ j ∈ s, Z j)ᴴ * (∑ j ∈ s, Z j))).trace.re
      ≤ ∑ j ∈ s, (cfc Real.sqrt ((Z j)ᴴ * Z j)).trace.re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tn_zero']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := tn_add_le' (Z a) (∑ x ∈ s, Z x)
    linarith

lemma tn_smul_le' {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℂ) (A : Matrix ι ι ℂ) :
    (cfc Real.sqrt ((c • A)ᴴ * (c • A))).trace.re ≤ ‖c‖ * (cfc Real.sqrt (Aᴴ * A)).trace.re := by
  obtain ⟨W, hW, hEq⟩ := polar_trace (c • A)
  rw [hEq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have h1 := dual_bound Wᴴ A
  have hWc := unit_conj_le W hW
  have hA := trace_nonneg_real A
  have r1 := Complex.re_le_norm (c * (Wᴴ * A).trace)
  rw [norm_mul] at r1
  have k1 : ‖(Wᴴ * A).trace‖ ≤ (cfc Real.sqrt (Aᴴ * A)).trace.re :=
    h1.trans (mul_le_of_le_one_left hA hWc)
  exact r1.trans (mul_le_mul_of_nonneg_left k1 (norm_nonneg c))

lemma ofReal_tn_le_diamond {d : ℕ} (P : SuperOp d) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hX : (cfc Real.sqrt (Xᴴ * X)).trace.re = 1) :
    ENNReal.ofReal ((cfc Real.sqrt ((tensorId P X)ᴴ * tensorId P X)).trace.re) ≤ diamondNorm P := by
  unfold diamondNorm
  exact le_iSup₂_of_le (f := fun X (_ : traceNorm X = 1) =>
    ENNReal.ofReal (traceNorm (tensorId P X))) X hX le_rfl

lemma tn_hasSum_le {ι : Type} [Fintype ι] [DecidableEq ι] (Z : ℕ → Matrix ι ι ℂ)
    (Z' : Matrix ι ι ℂ) (hZ : HasSum Z Z') :
    ENNReal.ofReal ((cfc Real.sqrt (Z'ᴴ * Z')).trace.re)
      ≤ ∑' n, ENNReal.ofReal ((cfc Real.sqrt ((Z n)ᴴ * Z n)).trace.re) := by
  by_cases hfin : ∑' n, ENNReal.ofReal ((cfc Real.sqrt ((Z n)ᴴ * Z n)).trace.re) = ⊤
  · rw [hfin]; exact le_top
  have hs : Summable (fun n => (cfc Real.sqrt ((Z n)ᴴ * Z n)).trace.re) := by
    have := ENNReal.summable_toReal hfin
    refine this.congr fun n => ?_
    rw [ENNReal.toReal_ofReal (trace_nonneg_real _)]
  obtain ⟨W, hW, hEq⟩ := polar_trace Z'
  have hf : HasSum (fun n => (Wᴴ * Z n).trace) ((Wᴴ * Z').trace) := by
    have hent : ∀ i k, HasSum (fun n => Z n i k) (Z' i k) := fun i k => Pi.hasSum.mp hZ i |> fun h => Pi.hasSum.mp h k
    unfold Matrix.trace
    refine hasSum_sum fun i _ => ?_
    simp only [Matrix.mul_apply, Matrix.diag_apply]
    refine hasSum_sum fun k _ => ?_
    exact (hent k i).mul_left _
  have hre := Complex.hasSum_re hf
  have hsr : Summable (fun n => ((Wᴴ * Z n).trace).re) := by
    refine Summable.of_norm_bounded hs fun n => ?_
    have := dual_bound Wᴴ (Z n)
    have hWc := unit_conj_le W hW
    have hA := trace_nonneg_real (Z n)
    have k := mul_le_of_le_one_left hA hWc
    have := Complex.abs_re_le_norm ((Wᴴ * Z n).trace)
    rw [Real.norm_eq_abs]
    exact this.trans (dual_bound Wᴴ (Z n) |>.trans k)
  have key : (cfc Real.sqrt (Z'ᴴ * Z')).trace.re ≤ ∑' n, (cfc Real.sqrt ((Z n)ᴴ * Z n)).trace.re := by
    rw [hEq, ← hre.tsum_eq]
    refine Summable.tsum_le_tsum (fun n => ?_) hsr hs
    have := dual_bound Wᴴ (Z n)
    have hWc := unit_conj_le W hW
    have hA := trace_nonneg_real (Z n)
    have k := mul_le_of_le_one_left hA hWc
    exact (Complex.re_le_norm _).trans (this.trans k)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => trace_nonneg_real (Z n)) hs]
  exact ENNReal.ofReal_le_ofReal key


lemma ham_herm {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hHerm : ∀ j, (Hs j).IsHermitian) :
    (hamiltonian h Hs).IsHermitian := by
  unfold Matrix.IsHermitian hamiltonian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  rw [(hHerm j : (Hs j)ᴴ = Hs j)]

lemma ennreal_tsum_finset_sum {J : Type} (s : Finset J) (f : J → ℕ → ENNReal) :
    ∑' n, ∑ j ∈ s, f j n = ∑ j ∈ s, ∑' n, f j n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [ENNReal.tsum_add, ih]

lemma coefH_eq (t N : ℝ) (n : ℕ) :
    (t / N) ^ (n + 2) / ((n + 2).factorial : ℝ) = t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2)) := by
  rw [div_pow]; ring

lemma coefJ_eq (l t N : ℝ) (n : ℕ) :
    (l * t / N) ^ (n + 2) / ((n + 2).factorial : ℝ) = l ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2)) := by
  rw [div_pow, mul_pow]; ring

lemma summable_H {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hHerm : ∀ j, (Hs j).IsHermitian)
    (t N : ℝ) (ρ : Op d) :
    Summable (fun n : ℕ => (((t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2))) : ℝ) : ℂ) •
      ((liouvillian (hamiltonian h Hs) ^ (n + 2)) ρ)) := by
  have := (tail_hasSum (hamiltonian h Hs) (ham_herm h Hs hHerm) (t / N) ρ).summable
  simpa only [coefH_eq] using this

lemma summable_J {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hHerm : ∀ j, (Hs j).IsHermitian)
    (j : Fin L) (t N : ℝ) (ρ : Op d) :
    Summable (fun n : ℕ => (((lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2))) : ℝ) : ℂ) •
      ((liouvillian (Hs j) ^ (n + 2)) ρ)) := by
  have := (tail_hasSum (Hs j) (hHerm j) (lam h * t / N) ρ).summable
  simpa only [coefJ_eq] using this

lemma phi_id {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hlam : 0 < lam h)
    (hHerm : ∀ j, (Hs j).IsHermitian) (t N : ℝ) (ρ : Op d) :
    (expConj (hamiltonian h Hs) (t / N) - qdriftChannel h Hs (lam h * t / N)) ρ =
      (∑' n : ℕ, (((t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2))) : ℝ) : ℂ) •
        ((liouvillian (hamiltonian h Hs) ^ (n + 2)) ρ)) -
      ∑ j, (((h j / lam h : ℝ)) : ℂ) • ∑' n : ℕ,
        (((lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2))) : ℝ) : ℂ) •
          ((liouvillian (Hs j) ^ (n + 2)) ρ) := by
  rw [LinearMap.sub_apply]
  rw [exp_split (hamiltonian h Hs) (ham_herm h Hs hHerm) (t / N) ρ]
  rw [qdrift_split h Hs hlam hHerm (lam h * t / N) ρ]
  rw [first_order h Hs hlam t N ρ]
  have eH : (∑' n : ℕ, (((t / N) ^ (n + 2) / ((n + 2).factorial : ℝ) : ℝ) : ℂ) •
      ((liouvillian (hamiltonian h Hs) ^ (n + 2)) ρ))
      = ∑' n : ℕ, (((t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2))) : ℝ) : ℂ) •
        ((liouvillian (hamiltonian h Hs) ^ (n + 2)) ρ) := by
    refine tsum_congr fun n => ?_
    rw [coefH_eq]
  have eJ : ∀ j, (∑' n : ℕ, (((lam h * t / N) ^ (n + 2) / ((n + 2).factorial : ℝ) : ℝ) : ℂ) •
      ((liouvillian (Hs j) ^ (n + 2)) ρ))
      = ∑' n : ℕ, (((lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2))) : ℝ) : ℂ) •
        ((liouvillian (Hs j) ^ (n + 2)) ρ) := by
    intro j
    refine tsum_congr fun n => ?_
    rw [coefJ_eq]
  simp only [eJ]
  rw [eH]
  abel

lemma hasSum_congr_fun {β : Type} [AddCommGroup β] [TopologicalSpace β] [IsTopologicalAddGroup β]
    {f g : ℕ → β} {a b : β} (hf : HasSum f a) (hfg : ∀ n, f n = g n) (hab : a = b) : HasSum g b := by
  have hfun : f = g := funext hfg
  subst hfun
  subst hab
  exact hf

lemma ofReal_tn_smul_le {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) (hc : 0 ≤ c) (A : Matrix ι ι ℂ) :
    ENNReal.ofReal ((cfc Real.sqrt (((c : ℂ) • A)ᴴ * ((c : ℂ) • A))).trace.re)
      ≤ ENNReal.ofReal c * ENNReal.ofReal ((cfc Real.sqrt (Aᴴ * A)).trace.re) := by
  have h1 := tn_smul_le' (c : ℂ) A
  rw [Complex.norm_real, Real.norm_of_nonneg hc] at h1
  rw [← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal h1

lemma ofReal_tn_sub_le {ι : Type} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    ENNReal.ofReal ((cfc Real.sqrt ((A - B)ᴴ * (A - B))).trace.re)
      ≤ ENNReal.ofReal ((cfc Real.sqrt (Aᴴ * A)).trace.re)
        + ENNReal.ofReal ((cfc Real.sqrt (Bᴴ * B)).trace.re) :=
  (ENNReal.ofReal_le_ofReal (tn_sub_le' A B)).trans ENNReal.ofReal_add_le

lemma ofReal_tn_sum_le {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} (s : Finset J)
    (c : J → ℝ) (hc : ∀ j, 0 ≤ c j) (A : J → Matrix ι ι ℂ) :
    ENNReal.ofReal ((cfc Real.sqrt ((∑ j ∈ s, ((c j : ℝ) : ℂ) • A j)ᴴ * (∑ j ∈ s, ((c j : ℝ) : ℂ) • A j))).trace.re)
      ≤ ∑ j ∈ s, ENNReal.ofReal (c j) * ENNReal.ofReal ((cfc Real.sqrt ((A j)ᴴ * A j)).trace.re) := by
  have h1 := tn_sum_le' s (fun j => ((c j : ℝ) : ℂ) • A j)
  calc ENNReal.ofReal ((cfc Real.sqrt ((∑ j ∈ s, ((c j : ℝ) : ℂ) • A j)ᴴ * (∑ j ∈ s, ((c j : ℝ) : ℂ) • A j))).trace.re)
      ≤ ENNReal.ofReal (∑ j ∈ s, (cfc Real.sqrt ((((c j : ℝ) : ℂ) • A j)ᴴ * (((c j : ℝ) : ℂ) • A j))).trace.re) :=
        ENNReal.ofReal_le_ofReal h1
    _ = ∑ j ∈ s, ENNReal.ofReal ((cfc Real.sqrt ((((c j : ℝ) : ℂ) • A j)ᴴ * (((c j : ℝ) : ℂ) • A j))).trace.re) :=
        ENNReal.ofReal_sum_of_nonneg fun j _ => trace_nonneg_real _
    _ ≤ ∑ j ∈ s, ENNReal.ofReal (c j) * ENNReal.ofReal ((cfc Real.sqrt ((A j)ᴴ * A j)).trace.re) :=
        Finset.sum_le_sum fun j _ => ofReal_tn_smul_le (c j) (hc j) (A j)

lemma diamond_X {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hlam : 0 < lam h)
    (hh : ∀ j, 0 < h j) (hHerm : ∀ j, (Hs j).IsHermitian) (t N : ℝ) (ht : 0 ≤ t) (hN : 1 ≤ N)
    (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (hX : (cfc Real.sqrt (Xᴴ * X)).trace.re = 1) :
    ENNReal.ofReal ((cfc Real.sqrt ((tensorId (expConj (hamiltonian h Hs) (t / N)
        - qdriftChannel h Hs (lam h * t / N)) X)ᴴ * tensorId (expConj (hamiltonian h Hs) (t / N)
        - qdriftChannel h Hs (lam h * t / N)) X)).trace.re)
      ≤ (∑' n : ℕ, ENNReal.ofReal (t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2))) *
            diamondNorm (liouvillian (hamiltonian h Hs) ^ (n + 2)))
        + ∑ j, ENNReal.ofReal (h j / lam h) * ∑' n : ℕ,
            ENNReal.ofReal (lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2))) *
              diamondNorm (liouvillian (Hs j) ^ (n + 2)) := by
  classical
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : SuperOp d,
      Φ = expConj (hamiltonian h Hs) (t / N) - qdriftChannel h Hs (lam h * t / N) := ⟨_, rfl⟩
  rw [← hΦ]
  have hN0 : 0 ≤ N := by linarith
  have hlam0 : 0 ≤ lam h := hlam.le
  have hanon : ∀ n : ℕ, 0 ≤ t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2)) := fun n =>
    div_nonneg (pow_nonneg ht _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hN0 _))
  have hbnon : ∀ n : ℕ, 0 ≤ lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2)) :=
    fun n => div_nonneg (mul_nonneg (pow_nonneg hlam0 _) (pow_nonneg ht _))
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hN0 _))
  have hcnon : ∀ j : Fin L, 0 ≤ h j / lam h := fun j => div_nonneg (hh j).le hlam0
  have hdnon : ∀ j : Fin L, ∀ n : ℕ, 0 ≤ h j / lam h * (lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2))) :=
    fun j n => mul_nonneg (hcnon j) (hbnon n)
  obtain ⟨Zf, hZf⟩ : ∃ Zf : ℕ → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      Zf = fun n => (((t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2))) : ℝ) : ℂ) •
          tensorId (liouvillian (hamiltonian h Hs) ^ (n + 2)) X
        - ∑ j, ((h j / lam h * (lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2))) : ℝ) : ℂ) •
          tensorId (liouvillian (Hs j) ^ (n + 2)) X := ⟨_, rfl⟩
  -- Step A: the entrywise series converges to tensorId Φ X
  have hA : HasSum Zf (tensorId Φ X) := by
    refine Pi.hasSum.mpr fun p => Pi.hasSum.mpr fun q => ?_
    obtain ⟨Y, hY⟩ : ∃ Y : Op d, Y = Matrix.of fun i j => X (i, p.2) (j, q.2) := ⟨_, rfl⟩
    have hp := phi_id h Hs hlam hHerm t N Y
    have hval : tensorId Φ X p q = (Φ Y) p.1 q.1 := by rw [hY]; rfl
    have hH1 := (summable_H h Hs hHerm t N Y).hasSum
    have hH2 : HasSum (fun n : ℕ => (((t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2))) : ℝ) : ℂ) *
          ((liouvillian (hamiltonian h Hs) ^ (n + 2)) Y) p.1 q.1)
        ((∑' n : ℕ, (((t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2))) : ℝ) : ℂ) •
          ((liouvillian (hamiltonian h Hs) ^ (n + 2)) Y)) p.1 q.1) := by
      have h' := Pi.hasSum.mp (Pi.hasSum.mp hH1 p.1) q.1
      simpa only [Matrix.smul_apply, smul_eq_mul] using h'
    have hJs : ∀ j, HasSum (fun n : ℕ => (((lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2))) : ℝ) : ℂ) *
          ((liouvillian (Hs j) ^ (n + 2)) Y) p.1 q.1)
        ((∑' n : ℕ, (((lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2))) : ℝ) : ℂ) •
          ((liouvillian (Hs j) ^ (n + 2)) Y)) p.1 q.1) := by
      intro j
      have h' := Pi.hasSum.mp (Pi.hasSum.mp (summable_J h Hs hHerm j t N Y).hasSum p.1) q.1
      simpa only [Matrix.smul_apply, smul_eq_mul] using h'
    have hsumJ : HasSum (fun n : ℕ => ∑ j, ((h j / lam h : ℝ) : ℂ) *
          ((((lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2))) : ℝ) : ℂ) *
            ((liouvillian (Hs j) ^ (n + 2)) Y) p.1 q.1))
        (∑ j, ((h j / lam h : ℝ) : ℂ) *
          ((∑' n : ℕ, (((lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2))) : ℝ) : ℂ) •
            ((liouvillian (Hs j) ^ (n + 2)) Y)) p.1 q.1)) :=
      hasSum_sum fun j _ => (hJs j).mul_left _
    have hfin := hH2.sub hsumJ
    refine hasSum_congr_fun hfin ?_ ?_
    · intro n
      subst hY
      simp only [hZf, tensorId, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    · rw [hval, hΦ, hp]
      simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  -- Step B: pointwise bound
  have hB : ∀ n : ℕ, ENNReal.ofReal ((cfc Real.sqrt ((Zf n)ᴴ * Zf n)).trace.re)
      ≤ ENNReal.ofReal (t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2))) *
          diamondNorm (liouvillian (hamiltonian h Hs) ^ (n + 2))
        + ∑ j, ENNReal.ofReal (h j / lam h * (lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * N ^ (n + 2)))) *
          diamondNorm (liouvillian (Hs j) ^ (n + 2)) := by
    intro n
    simp only [hZf]
    refine (ofReal_tn_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (ofReal_tn_smul_le _ (hanon n) _).trans ?_
      gcongr
      exact ofReal_tn_le_diamond _ X hX
    · refine (ofReal_tn_sum_le _ _ (fun j => hdnon j n) _).trans (Finset.sum_le_sum fun j _ => ?_)
      gcongr
      exact ofReal_tn_le_diamond _ X hX
  -- Step C: sum over n
  refine (tn_hasSum_le Zf _ hA).trans ((ENNReal.tsum_le_tsum hB).trans (le_of_eq ?_))
  rw [ENNReal.tsum_add]
  congr 1
  rw [ennreal_tsum_finset_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [ENNReal.ofReal_mul (hcnon j), mul_assoc]


theorem eqB9_lemma {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hL : 0 < L) (hh : ∀ j, 0 < h j)
    (hHerm : ∀ j, (Hs j).IsHermitian) (hnorm : ∀ j, opNorm (Hs j) ≤ 1) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (hN : 1 ≤ N) :
    (∀ ρ : Op d,
      Summable (fun n : ℕ => (((t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2))) : ℝ) : ℂ) •
        ((liouvillian (hamiltonian h Hs) ^ (n + 2)) ρ)) ∧
      (∀ j, Summable (fun n : ℕ =>
        (((lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2))) : ℝ) : ℂ) •
          ((liouvillian (Hs j) ^ (n + 2)) ρ))) ∧
      (expConj (hamiltonian h Hs) (t / N) - qdriftChannel h Hs (lam h * t / N)) ρ =
        (∑' n : ℕ, (((t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2))) : ℝ) : ℂ) •
          ((liouvillian (hamiltonian h Hs) ^ (n + 2)) ρ)) -
        ∑ j, (((h j / lam h : ℝ)) : ℂ) • ∑' n : ℕ,
          (((lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2))) : ℝ) : ℂ) •
            ((liouvillian (Hs j) ^ (n + 2)) ρ)) ∧
    diamondNorm (expConj (hamiltonian h Hs) (t / N) - qdriftChannel h Hs (lam h * t / N)) ≤
      (∑' n : ℕ, ENNReal.ofReal (t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2))) *
          diamondNorm (liouvillian (hamiltonian h Hs) ^ (n + 2))) +
        ∑ j, ENNReal.ofReal (h j / lam h) * ∑' n : ℕ,
          ENNReal.ofReal (lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2))) *
            diamondNorm (liouvillian (Hs j) ^ (n + 2)) := by
  have hlam : 0 < lam h := by
    haveI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    unfold lam
    exact Finset.sum_pos (fun j _ => hh j) Finset.univ_nonempty
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine ⟨fun ρ => ⟨summable_H h Hs hHerm t (N : ℝ) ρ, fun j => summable_J h Hs hHerm j t (N : ℝ) ρ,
    phi_id h Hs hlam hHerm t (N : ℝ) ρ⟩, ?_⟩
  unfold diamondNorm
  exact iSup₂_le fun X hX => diamond_X h Hs hlam hh hHerm t (N : ℝ) ht hN' X hX

open Trnorm

lemma tn_eq_zero_of {ι : Type} [Fintype ι] [DecidableEq ι] (Y : Matrix ι ι ℂ)
    (h0 : (cfc Real.sqrt (Yᴴ * Y)).trace.re = 0) : Y = 0 := by
  have hS : (cfc Real.sqrt (Yᴴ * Y)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ => Real.sqrt_nonneg x)
  have hnn := hS.trace_nonneg
  have him : (cfc Real.sqrt (Yᴴ * Y)).trace.im = 0 := by
    have := (Complex.le_def.mp hnn).2
    simpa using this.symm
  have htr : (cfc Real.sqrt (Yᴴ * Y)).trace = 0 := Complex.ext (by simpa using h0) (by simpa using him)
  have hS0 : cfc Real.sqrt (Yᴴ * Y) = 0 := (hS.trace_eq_zero_iff).mp htr
  have hM : Yᴴ * Y = cfc Real.sqrt (Yᴴ * Y) * cfc Real.sqrt (Yᴴ * Y) := by
    have hM' := CFC.sqrt_mul_sqrt_self (Yᴴ * Y) (Matrix.posSemidef_conjTranspose_mul_self Y).nonneg
    rw [CFC.sqrt_eq_real_sqrt _ (Matrix.posSemidef_conjTranspose_mul_self Y).nonneg,
      cfcₙ_eq_cfc (hf0 := by simp)] at hM'
    exact hM'.symm
  rw [hS0, zero_mul] at hM
  exact Matrix.conjTranspose_mul_self_eq_zero.mp hM

lemma tn_smul_eq' {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℂ) (hc : c ≠ 0) (A : Matrix ι ι ℂ) :
    (cfc Real.sqrt ((c • A)ᴴ * (c • A))).trace.re = ‖c‖ * (cfc Real.sqrt (Aᴴ * A)).trace.re := by
  apply le_antisymm (tn_smul_le' c A)
  have h1 := tn_smul_le' c⁻¹ (c • A)
  rw [inv_smul_smul₀ hc, norm_inv] at h1
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
  calc ‖c‖ * (cfc Real.sqrt (Aᴴ * A)).trace.re
      ≤ ‖c‖ * (‖c‖⁻¹ * (cfc Real.sqrt ((c • A)ᴴ * (c • A))).trace.re) :=
        mul_le_mul_of_nonneg_left h1 hc0.le
    _ = (cfc Real.sqrt ((c • A)ᴴ * (c • A))).trace.re := by
        rw [← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]

lemma tensorId_smul' {d : ℕ} (P : SuperOp d) (c : ℂ) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    tensorId P (c • X) = c • tensorId P X := by
  ext p q
  have hM : (Matrix.of fun i j => (c • X) (i, p.2) (j, q.2)) = c • (Matrix.of fun i j => X (i, p.2) (j, q.2)) := by
    ext i j; simp
  show P (Matrix.of fun i j => (c • X) (i, p.2) (j, q.2)) p.1 q.1 = c * P (Matrix.of fun i j => X (i, p.2) (j, q.2)) p.1 q.1
  rw [hM, map_smul]
  simp

lemma tensorId_zero' {d : ℕ} (P : SuperOp d) : tensorId P 0 = 0 := by
  simpa using tensorId_smul' P 0 0

lemma tensorId_comp' {d : ℕ} (P Q : SuperOp d) (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    tensorId (P.comp Q) X = tensorId P (tensorId Q X) := by
  ext p q
  have hM : (Matrix.of fun i j => tensorId Q X (i, p.2) (j, q.2)) = Q (Matrix.of fun i j => X (i, p.2) (j, q.2)) := by
    ext i j; simp [tensorId]
  show (P.comp Q) (Matrix.of fun i j => X (i, p.2) (j, q.2)) p.1 q.1
    = P (Matrix.of fun i j => tensorId Q X (i, p.2) (j, q.2)) p.1 q.1
  rw [hM]
  rfl

lemma tn_tensorId_le' {d : ℕ} (P : SuperOp d) (Y : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ENNReal.ofReal ((cfc Real.sqrt ((tensorId P Y)ᴴ * tensorId P Y)).trace.re)
      ≤ diamondNorm P * ENNReal.ofReal ((cfc Real.sqrt (Yᴴ * Y)).trace.re) := by
  by_cases hY : (cfc Real.sqrt (Yᴴ * Y)).trace.re = 0
  · have hY0 : Y = 0 := tn_eq_zero_of Y hY
    rw [hY0, tensorId_zero']
    simp [tn_zero']
  · have hpos : 0 < (cfc Real.sqrt (Yᴴ * Y)).trace.re :=
      lt_of_le_of_ne (trace_nonneg_real Y) (Ne.symm hY)
    obtain ⟨s, hs⟩ : ∃ s : ℝ, (cfc Real.sqrt (Yᴴ * Y)).trace.re = s := ⟨_, rfl⟩
    rw [hs] at hpos ⊢
    have hc : (s : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hX : (cfc Real.sqrt (((s : ℂ)⁻¹ • Y)ᴴ * ((s : ℂ)⁻¹ • Y))).trace.re = 1 := by
      rw [tn_smul_eq' _ (inv_ne_zero hc), norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        hs, inv_mul_cancel₀ hpos.ne']
    have hbound : ENNReal.ofReal ((cfc Real.sqrt ((tensorId P ((s : ℂ)⁻¹ • Y))ᴴ * tensorId P ((s : ℂ)⁻¹ • Y))).trace.re)
        ≤ diamondNorm P := ofReal_tn_le_diamond P _ hX
    have hY' : Y = (s : ℂ) • ((s : ℂ)⁻¹ • Y) := by
      rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    have htn : (cfc Real.sqrt ((tensorId P Y)ᴴ * tensorId P Y)).trace.re
        = s * (cfc Real.sqrt ((tensorId P ((s : ℂ)⁻¹ • Y))ᴴ * tensorId P ((s : ℂ)⁻¹ • Y))).trace.re := by
      conv_lhs => rw [hY']
      rw [tensorId_smul', tn_smul_eq' _ hc, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    rw [htn, ENNReal.ofReal_mul hpos.le, mul_comm (diamondNorm P)]
    gcongr

lemma diamond_comp_le' {d : ℕ} (P Q : SuperOp d) :
    diamondNorm (P.comp Q) ≤ diamondNorm P * diamondNorm Q := by
  rw [diamondNorm]
  refine iSup₂_le fun X hX => ?_
  rw [tensorId_comp']
  refine (tn_tensorId_le' P _).trans ?_
  gcongr
  exact ofReal_tn_le_diamond Q X hX

lemma diamond_pow_le' {d : ℕ} (P : SuperOp d) (c : ENNReal) (hP : diamondNorm P ≤ c) (m : ℕ) :
    diamondNorm (P ^ (m + 1)) ≤ c ^ (m + 1) := by
  induction m with
  | zero => simpa using hP
  | succ k ih =>
    rw [pow_succ P (k + 1), Module.End.mul_eq_comp]
    refine (diamond_comp_le' _ _).trans ?_
    rw [pow_succ c (k + 1)]
    gcongr

lemma diamond_H_le' {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hL : 0 < L) (hh : ∀ j, 0 < h j)
    (hnorm : ∀ j, opNorm (Hs j) ≤ 1) :
    diamondNorm (liouvillian (hamiltonian h Hs)) ≤ ENNReal.ofReal (2 * lam h) := by
  have key : opNorm (hamiltonian h Hs) ≤ lam h := by
    letI : NormedAddCommGroup (Matrix (Fin d) (Fin d) ℂ) := Matrix.instL2OpNormedAddCommGroup
    letI : NormedSpace ℂ (Matrix (Fin d) (Fin d) ℂ) := Matrix.instL2OpNormedSpace
    unfold opNorm hamiltonian lam at *
    calc ‖∑ j, (h j : ℂ) • Hs j‖
        ≤ ∑ j, ‖(h j : ℂ) • Hs j‖ := norm_sum_le _ _
      _ = ∑ j, h j * ‖Hs j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hh j).le]
      _ ≤ ∑ j, h j * 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (hnorm j) (hh j).le
      _ = ∑ j, h j := by simp
  have hdn : diamondNorm (liouvillian (hamiltonian h Hs)) ≤ ENNReal.ofReal (2 * opNorm (hamiltonian h Hs)) := by
    unfold diamondNorm
    apply iSup₂_le
    intro X hX
    apply ENNReal.ofReal_le_ofReal
    have key' := tn_tensor_le (hamiltonian h Hs) X
    unfold traceNorm at hX ⊢
    rw [hX, mul_one, opNorm_eq'] at *
    exact key'
  exact hdn.trans (ENNReal.ofReal_le_ofReal (by linarith))

lemma diamond_j_le' {d L : ℕ} (Hs : Fin L → Op d) (hnorm : ∀ j, opNorm (Hs j) ≤ 1) (j : Fin L) :
    diamondNorm (liouvillian (Hs j)) ≤ ENNReal.ofReal 2 := by
  have hdn : diamondNorm (liouvillian (Hs j)) ≤ ENNReal.ofReal (2 * opNorm (Hs j)) := by
    unfold diamondNorm
    apply iSup₂_le
    intro X hX
    apply ENNReal.ofReal_le_ofReal
    have key := tn_tensor_le (Hs j) X
    unfold traceNorm at hX ⊢
    rw [hX, mul_one, opNorm_eq'] at *
    exact key
  exact hdn.trans (ENNReal.ofReal_le_ofReal (by linarith [hnorm j]))

set_option maxHeartbeats 1000000 in
theorem solution {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hL : 0 < L) (hh : ∀ j, 0 < h j)
    (hHerm : ∀ j, (Hs j).IsHermitian) (hnorm : ∀ j, opNorm (Hs j) ≤ 1) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (hN : 1 ≤ N) :
    diamondNorm (expConj (hamiltonian h Hs) (t / N) - qdriftChannel h Hs (lam h * t / N)) ≤
        (∑' n : ℕ, ENNReal.ofReal ((2 * lam h * t / N) ^ (n + 2) / (n + 2).factorial)) +
          ∑ j, ENNReal.ofReal (h j / lam h) *
            ∑' n : ℕ, ENNReal.ofReal ((2 * lam h * t / N) ^ (n + 2) / (n + 2).factorial) ∧
    (∑' n : ℕ, ENNReal.ofReal ((2 * lam h * t / N) ^ (n + 2) / (n + 2).factorial)) +
          ∑ j, ENNReal.ofReal (h j / lam h) *
            ∑' n : ℕ, ENNReal.ofReal ((2 * lam h * t / N) ^ (n + 2) / (n + 2).factorial) =
        2 * ∑' n : ℕ, ENNReal.ofReal ((2 * lam h * t / N) ^ (n + 2) / (n + 2).factorial) ∧
    diamondDist (expConj (hamiltonian h Hs) (t / N)) (qdriftChannel h Hs (lam h * t / N)) ≤
        ∑' n : ℕ, ENNReal.ofReal ((2 * lam h * t / N) ^ (n + 2) / (n + 2).factorial) := by
  have hlam : 0 < lam h := by
    haveI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    unfold lam
    exact Finset.sum_pos (fun j _ => hh j) Finset.univ_nonempty
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNn : (0 : ℝ) ≤ N := hN0.le
  set A := ∑' n : ℕ, ENNReal.ofReal ((2 * lam h * t / N) ^ (n + 2) / (n + 2).factorial) with hAdef
  -- Hamiltonian term bound
  have hH : ∀ n : ℕ, ENNReal.ofReal (t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2))) *
      diamondNorm (liouvillian (hamiltonian h Hs) ^ (n + 2))
      ≤ ENNReal.ofReal ((2 * lam h * t / N) ^ (n + 2) / (n + 2).factorial) := by
    intro n
    have hD : diamondNorm (liouvillian (hamiltonian h Hs) ^ (n + 2))
        ≤ ENNReal.ofReal (2 * lam h) ^ (n + 2) :=
      diamond_pow_le' _ _ (diamond_H_le' h Hs hL hh hnorm) (n + 1)
    rw [← ENNReal.ofReal_pow (by positivity)] at hD
    have hcoef : 0 ≤ t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2)) :=
      div_nonneg (pow_nonneg ht _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hNn _))
    calc ENNReal.ofReal (t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2))) *
          diamondNorm (liouvillian (hamiltonian h Hs) ^ (n + 2))
        ≤ ENNReal.ofReal (t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2))) *
            ENNReal.ofReal ((2 * lam h) ^ (n + 2)) := by gcongr
      _ = ENNReal.ofReal ((t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2))) * (2 * lam h) ^ (n + 2)) :=
          (ENNReal.ofReal_mul hcoef).symm
      _ = ENNReal.ofReal ((2 * lam h * t / N) ^ (n + 2) / (n + 2).factorial) := by
          congr 1
          ring
  -- Qdrift term bound
  have hJ : ∀ j : Fin L, ∀ n : ℕ,
      ENNReal.ofReal (lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2))) *
        diamondNorm (liouvillian (Hs j) ^ (n + 2))
      ≤ ENNReal.ofReal ((2 * lam h * t / N) ^ (n + 2) / (n + 2).factorial) := by
    intro j n
    have hD : diamondNorm (liouvillian (Hs j) ^ (n + 2)) ≤ ENNReal.ofReal 2 ^ (n + 2) :=
      diamond_pow_le' _ _ (diamond_j_le' Hs hnorm j) (n + 1)
    rw [← ENNReal.ofReal_pow (by norm_num)] at hD
    have hcoef : 0 ≤ lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2)) :=
      div_nonneg (mul_nonneg (pow_nonneg hlam.le _) (pow_nonneg ht _))
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hNn _))
    calc ENNReal.ofReal (lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2))) *
          diamondNorm (liouvillian (Hs j) ^ (n + 2))
        ≤ ENNReal.ofReal (lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2))) *
            ENNReal.ofReal (2 ^ (n + 2)) := by gcongr
      _ = ENNReal.ofReal ((lam h ^ (n + 2) * t ^ (n + 2) / ((n + 2).factorial * (N : ℝ) ^ (n + 2))) * 2 ^ (n + 2)) :=
          (ENNReal.ofReal_mul hcoef).symm
      _ = ENNReal.ofReal ((2 * lam h * t / N) ^ (n + 2) / (n + 2).factorial) := by
          congr 1
          ring
  -- Part 1
  have hpart1 : diamondNorm (expConj (hamiltonian h Hs) (t / N) - qdriftChannel h Hs (lam h * t / N))
      ≤ A + ∑ j, ENNReal.ofReal (h j / lam h) * A := by
    refine (eqB9_lemma h Hs hL hh hHerm hnorm t ht N hN).2.trans (add_le_add ?_ ?_)
    · exact ENNReal.tsum_le_tsum hH
    · refine Finset.sum_le_sum fun j _ => ?_
      gcongr
      exact ENNReal.tsum_le_tsum fun n => hJ j n
  -- The coefficients sum to one
  have hcsum : ∑ j, ENNReal.ofReal (h j / lam h) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => div_nonneg (hh j).le hlam.le, ← Finset.sum_div]
    have hl : ∑ j, h j = lam h := rfl
    rw [hl, div_self hlam.ne', ENNReal.ofReal_one]
  have hpart2 : A + ∑ j, ENNReal.ofReal (h j / lam h) * A = 2 * A := by
    rw [← Finset.sum_mul, hcsum, one_mul, two_mul]
  refine ⟨hpart1, hpart2, ?_⟩
  unfold diamondDist
  refine ENNReal.div_le_of_le_mul ?_
  exact (hpart1.trans (le_of_eq hpart2)).trans (le_of_eq (mul_comm 2 _))
