-- Prove2me | solution 1 for BosonicResources.pure_covariance_realization
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T19:07:16.927999+00:00
-- url     : https://prove2.me/submissions/9655dccf-697b-45bb-beba-5c18af520948

import Mathlib
import Theorems.hex_c1.hex_a8.Thm_BosonicLearn_isDensity_of_posSemidef
import Theorems.hex_8e.hex_48.Thm_LogLogJam_Supplement_squeezed_fock_realization
import Theorems.hex_b7.hex_25.Thm_LogLogJam_lemma_4_8
import Definitions.hex_71.hex_38.Def_WildeQIT_Schumacher_tensorPow
import Theorems.hex_66.hex_8b.Thm_BosonicLearn_gaussianAt_of_characteristic
import Theorems.hex_9b.hex_a7.Thm_BosonicLearn_isDensity_prod
import Theorems.hex_dc.hex_78.Thm_BosonicLearn_isDensity_reindex
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Theorems.hex_2f.hex_97.Thm_BosonicLearn_displacementMatrix_prod_mul
import Theorems.hex_c6.hex_fc.Thm_BosonicLearn_displacementMatrix_unitary
import Theorems.hex_64.hex_98.Thm_BosonicResources_pure_iff_det
import Theorems.hex_56.hex_cb.Thm_BosonicLearn_gammaFock_weyl
import Theorems.hex_03.hex_cb.Thm_BosonicLearn_gammaFock_basic
import Theorems.hex_0c.hex_be.Thm_BosonicLearn_gammaFock_mul
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap

section
open BosonicLearn MeasureTheory
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne IsDensity)
open QAlgorithms.RealRegisters (Hilbert)
open scoped ENNReal
namespace PurePacking
noncomputable section
lemma sum_sq {I : Type} (v : Hilbert I) : HasSum (fun i => ‖v i‖^2) (‖v‖^2) := by
  have h := (memℓp_gen_iff (p := 2) (by norm_num)).mp v.property
  have eq := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
  have hh := h.hasSum
  rw [← eq] at hh
  simpa using hh

lemma rank_density {I : Type} [Countable I] (v : Hilbert I) (hv : ‖v‖=1) : IsDensity (rankOne v) := by
  have hd (u : I) : (rankOne v u u).re = ‖v u‖^2 := by
    rw [rankOne, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have hs : HasSum (fun u => (rankOne v u u).re) 1 := by simpa only [hd,hv,one_pow] using (sum_sq v)
  refine isDensity_of_posSemidef _ ?_ hs.summable hs.tsum_eq
  intro F z
  let x := ∑ i ∈ F, star (z i) * v i
  have eq : ∑ i ∈ F, ∑ j ∈ F, star (z i) * rankOne v i j * z j = x * star x := by
    simp only [x, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [rankOne, star_mul', star_star]; ring
  rw [eq, Complex.star_def, Complex.mul_conj]; exact ⟨rfl, Complex.normSq_nonneg _⟩

end
end PurePacking
end

section
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
open LogLogJam LogLogJam.Supplement BosonicLearn
open scoped Matrix ENNReal
namespace GaussianLearningKL

noncomputable def baseCov (n : ℕ) (a b : ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (a • 1) 0 0 (b • 1)

private theorem tanh_half_log (L : ℝ) (hL : 0 < L) :
    Real.tanh (Real.log L/2) = (L-1)/(L+1) := by
  let r := Real.log L/2
  have e2 : Real.exp r * Real.exp r = L := by
    rw [← Real.exp_add, show r+r=Real.log L by dsimp [r]; ring, Real.exp_log hL]
  change Real.tanh r = _
  rw [Real.tanh_eq, Real.exp_neg]
  have hx := Real.exp_pos r
  have hden : 0 < Real.exp r + (Real.exp r)⁻¹ := by positivity
  field_simp
  nlinarith [e2]

private theorem covariance_zero_phase (n : ℕ) (L : ℝ) :
    (1/2 : ℝ) • qpMat (VsqK L 0 n) = baseCov n (L/2) (L⁻¹/2) := by
  have hr : rot 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rot, Matrix.one_apply]
  have hs : Vsq L 0 = !![L, 0; 0, L⁻¹] := by simp [Vsq, hr]
  ext i j
  cases i <;> cases j <;>
    simp [baseCov, qpMat, qpIdx, VsqK, Matrix.kroneckerMap_apply, hs,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;>
    split_ifs <;> ring

/-- A centered one-mode squeezed vacuum with diagonal physical covariance (L/2,1/(2L)). -/
theorem single_mode_squeezed (L : ℝ) (hL : 1 ≤ L) :
    ∃ ρ : State (Occupation (Fin 1)), IsGaussianState ρ 0 (baseCov 1 (L/2) (L⁻¹/2)) := by
  let r := Real.log L/2
  have hr : 0 ≤ r := by dsimp [r]; exact div_nonneg (Real.log_nonneg hL) (by norm_num)
  obtain ⟨ρ, hρ, _⟩ := squeezed_fock_realization r 0 hr
  refine ⟨ρ, ?_⟩
  have h := hρ.2
  unfold IsGaussQP at h
  have hm : (Matrix.of fun _ _ : Fin 1 => (Real.tanh r : ℂ) * Complex.exp ((2*0 : ℝ)*Complex.I)) =
      ((((L - 1) / (L + 1) : ℝ) * Complex.exp (2 * (0:ℝ) * Complex.I)) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [r, tanh_half_log L (by linarith : 0 < L)]
  rw [hm, (lemma_4_8 L 0 hL 1).2, covariance_zero_phase] at h
  simpa only [show (qpVec (0 : Q 1 → ℝ)) = 0 by funext i; cases i <;> rfl] using h

end GaussianLearningKL
end

section
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
open BosonicLearn
open scoped ENNReal Matrix ComplexOrder
namespace GaussianLearningKL
noncomputable section
def quadrature {n : ℕ} (x : Fin n × Fin 2) : Fin n ⊕ Fin n :=
  if x.2=0 then Sum.inl x.1 else Sum.inr x.1

def gamma (n : ℕ) (a b : ℝ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  fun i j => 2 * baseCov n a b (quadrature i) (quadrature j)

theorem gamma_symm (n : ℕ) (a b : ℝ) : (gamma n a b).transpose = gamma n a b := by
  have h : (baseCov n a b).transpose = baseCov n a b := by
    simp [baseCov, Matrix.fromBlocks_transpose]
  ext i j
  exact congrArg (2 * ·) (congrFun (congrFun h (quadrature i)) (quadrature j))

theorem variance_base {n : ℕ} (a b : ℝ) (ξ : Fin n × Fin 2 → ℝ) :
    varianceForm (gamma n a b) ξ =
      ∑ i, (2*a*ξ (i,0)^2 + 2*b*ξ (i,1)^2) := by
  simp [varianceForm, Fintype.sum_prod_type, Fin.sum_univ_two, gamma, quadrature,
    baseCov, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, ite_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end GaussianLearningKL
end

section
open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize IsDensity IsTraceClass
  NuclearExpansion)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Support50.P14
open QAlgorithms.RealRegisters (Hilbert)
open MeasureTheory
open scoped ENNReal Matrix

open BosonicLearn

namespace GaussianLearningKL.Fock
noncomputable section

/-! ### `ℓ²` basics -/

open Classical in
/-- The basis vector `e_i` of `ℓ²(I)`. -/
def bv {I : Type} (i : I) : Hilbert I := lp.single 2 i (1 : ℂ)

lemma bv_apply_self {I : Type} (i : I) : (bv i : Hilbert I) i = 1 := by
  classical
  unfold bv
  rw [lp.single_apply]
  simp

lemma bv_apply_ne {I : Type} {i j : I} (h : j ≠ i) : (bv i : Hilbert I) j = 0 := by
  classical
  unfold bv
  rw [lp.single_apply]
  simp [h]

lemma inner_bv_left {I : Type} (i : I) (x : Hilbert I) : inner ℂ (bv i) x = x i := by
  classical
  unfold bv
  rw [lp.inner_single_left]
  simp

lemma inner_bv_right {I : Type} (i : I) (x : Hilbert I) :
    inner ℂ x (bv i) = star (x i) := by
  classical
  unfold bv
  rw [lp.inner_single_right]
  simp

lemma norm_bv {I : Type} (i : I) : ‖(bv i : Hilbert I)‖ = 1 := by
  classical
  unfold bv
  rw [lp.norm_single (by norm_num)]
  simp

lemma hasSum_bv {I : Type} (x : Hilbert I) : HasSum (fun i => x i • (bv i : Hilbert I)) x := by
  classical
  have h := lp.hasSum_single (p := 2) (E := fun _ : I => ℂ) (by norm_num) x
  refine h.congr_fun fun i => ?_
  unfold bv
  rw [← lp.single_smul, smul_eq_mul, mul_one]

/-- Coordinates of the image of a vector under a bounded operator. -/
lemma clm_apply_hasSum {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) (y : Hilbert I) (u : I) :
    HasSum (fun w => y w * (A (bv w)) u) ((A y) u) := by
  have h := ((innerSL ℂ (bv u)).comp A).hasSum (hasSum_bv y)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_bv_left, map_smul,
    smul_eq_mul] at h
  exact h

/-- A bounded operator on `ℓ²` is determined by its matrix. -/
lemma clm_ext {I : Type} {A B : Hilbert I →L[ℂ] Hilbert I}
    (h : ∀ v u, (A (bv v)) u = (B (bv v)) u) : A = B := by
  ext y u
  refine (clm_apply_hasSum A y u).unique ?_
  refine (clm_apply_hasSum B y u).congr_fun fun w => ?_
  rw [h]

lemma lp_sum_sq_le {I : Type} (l : Hilbert I) (G : Finset I) :
    ∑ u ∈ G, ‖l u‖ ^ 2 ≤ ‖l‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) l G
  simpa using h

/-- Cauchy–Schwarz in `ℓ²`, in absolute form. -/
lemma lp_cs {I : Type} (l r : Hilbert I) :
    Summable (fun u => ‖l u‖ * ‖r u‖) ∧ ∑' u, ‖l u‖ * ‖r u‖ ≤ ‖l‖ * ‖r‖ := by
  have hb : ∀ s : Finset I, ∑ u ∈ s, ‖l u‖ * ‖r u‖ ≤ ‖l‖ * ‖r‖ := by
    intro s
    calc ∑ u ∈ s, ‖l u‖ * ‖r u‖
        ≤ √(∑ u ∈ s, ‖l u‖ ^ 2) * √(∑ u ∈ s, ‖r u‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt s _ _
      _ ≤ √(‖l‖ ^ 2) * √(‖r‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt (lp_sum_sq_le l s)) (Real.sqrt_le_sqrt (lp_sum_sq_le r s))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ‖l‖ * ‖r‖ := by rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hs := summable_of_sum_le (fun _ => by positivity) hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

/-! ### Nuclear operators on `ℓ²` -/

/-- The matrix of a bounded operator. -/
def matOf {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) : Matrix I I ℂ :=
  fun u v => (A (bv v)) u

/-- `A = ∑ₖ |lₖ⟩⟨rₖ|` strongly, with `∑ₖ ‖lₖ‖‖rₖ‖ < ∞`. -/
def IsNuc {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) (l r : ℕ → Hilbert I) : Prop :=
  Summable (fun k => ‖l k‖ * ‖r k‖) ∧ ∀ x, HasSum (fun k => inner ℂ (r k) x • l k) (A x)

/-- The operator `∑ₖ |lₖ⟩⟨rₖ|`. -/
def nucOp {I : Type} (l r : ℕ → Hilbert I) : Hilbert I →L[ℂ] Hilbert I :=
  ∑' k, (innerSL ℂ (r k)).smulRight (l k)

lemma nucOp_isNuc {I : Type} (l r : ℕ → Hilbert I)
    (h : Summable (fun k => ‖l k‖ * ‖r k‖)) : IsNuc (nucOp l r) l r := by
  refine ⟨h, fun x => ?_⟩
  have hs : Summable (fun k => (innerSL ℂ (r k)).smulRight (l k)) := by
    refine Summable.of_norm ?_
    refine h.congr fun k => ?_
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
  have h2 := (ContinuousLinearMap.apply ℂ (Hilbert I) x).hasSum hs.hasSum
  simpa [nucOp] using h2

lemma isNuc_entry {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) (u v : I) : HasSum (fun k => l k u * star (r k v)) (matOf A u v) := by
  have h2 := (innerSL ℂ (bv u)).hasSum (h.2 (bv v))
  simp only [innerSL_apply_apply, inner_bv_left, inner_bv_right, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul] at h2
  refine h2.congr_fun fun k => ?_
  ring

/-- The nuclear expansion of the matrix of a nuclear operator. -/
def expOf {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) : NuclearExpansion (matOf A) :=
  ⟨l, r, h.1, fun i j => (isNuc_entry h i j).tsum_eq.symm⟩

/-- A nuclear expansion of the matrix of an operator is a nuclear decomposition of the operator. -/
lemma isNuc_of_exp {I : Type} (A : Hilbert I →L[ℂ] Hilbert I)
    (e : NuclearExpansion (matOf A)) : IsNuc A e.left e.right := by
  have h := nucOp_isNuc e.left e.right e.summable
  have hA : nucOp e.left e.right = A := by
    refine clm_ext fun v u => ?_
    have h1 := (isNuc_entry h u v).tsum_eq
    rw [← e.coefficients u v] at h1
    exact h1.symm
  rwa [hA] at h

/-- Every trace-class array is the matrix of a nuclear operator. -/
lemma exists_op {I : Type} (X : Matrix I I ℂ) (hX : IsTraceClass X) :
    ∃ (T : Hilbert I →L[ℂ] Hilbert I) (l r : ℕ → Hilbert I), IsNuc T l r ∧ matOf T = X := by
  obtain ⟨e⟩ := hX
  have h := nucOp_isNuc e.left e.right e.summable
  refine ⟨nucOp e.left e.right, e.left, e.right, h, ?_⟩
  funext u v
  rw [e.coefficients u v]
  exact (isNuc_entry h u v).tsum_eq.symm

lemma isNuc_conj {I : Type} (V : Hilbert I ≃ₗᵢ[ℂ] Hilbert I)
    {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I} (h : IsNuc A l r) :
    IsNuc ((V : Hilbert I →L[ℂ] Hilbert I) ∘L A ∘L (V.symm : Hilbert I →L[ℂ] Hilbert I))
      (fun k => V (l k)) (fun k => V (r k)) := by
  refine ⟨by simpa using h.1, fun x => ?_⟩
  have h2 := (V : Hilbert I →L[ℂ] Hilbert I).hasSum (h.2 (V.symm x))
  refine h2.congr_fun fun k => ?_
  simp [LinearIsometryEquiv.inner_map_eq_flip]

lemma isNuc_comp {I : Type} (V : Hilbert I ≃ₗᵢ[ℂ] Hilbert I)
    {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I} (h : IsNuc A l r) :
    IsNuc (A ∘L (V : Hilbert I →L[ℂ] Hilbert I)) l (fun k => V.symm (r k)) := by
  refine ⟨by simpa using h.1, fun x => ?_⟩
  have h2 := h.2 (V x)
  refine h2.congr_fun fun k => ?_
  simp [LinearIsometryEquiv.inner_map_eq_flip]

/-- The trace of a nuclear operator. -/
lemma isNuc_trace {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) : HasSum (fun u => matOf A u u) (∑' k, inner ℂ (r k) (l k)) := by
  set f : ℕ × I → ℂ := fun p => l p.1 p.2 * star (r p.1 p.2) with hf
  have hfs : Summable f := by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun k => ?_, ?_⟩
    · refine (lp_cs (l k) (r k)).1.congr fun u => ?_
      simp [hf]
    · refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun _ => norm_nonneg _) (fun k => ?_) h.1
      refine le_trans (le_of_eq ?_) (lp_cs (l k) (r k)).2
      refine tsum_congr fun u => ?_
      simp [hf]
  have h1 : ∀ k, HasSum (fun u => f (k, u)) (inner ℂ (r k) (l k)) := by
    intro k
    have h3 := lp.hasSum_inner (𝕜 := ℂ) (r k) (l k)
    refine h3.congr_fun fun u => ?_
    simp [hf]
  have h2 : ∀ u, HasSum (fun k => f (k, u)) (matOf A u u) := fun u => isNuc_entry h u u
  have h4 : HasSum (fun k => inner ℂ (r k) (l k)) (∑' p, f p) := hfs.hasSum.prod_fiberwise h1
  rw [h4.tsum_eq]
  have h5 : HasSum (fun p : I × ℕ => f p.swap) (∑' p, f p) :=
    (Equiv.prodComm I ℕ).hasSum_iff.mpr hfs.hasSum
  exact h5.prod_fiberwise h2

def Kd {n : ℕ} (z : Fin n → ℂ) (u w : Fin n → ℕ) : ℂ :=
  ∏ j, displacementMatrix (z j) (u j) (w j)

/-- The Weyl phase. -/
def ph {n : ℕ} (a b : Fin n → ℂ) : ℂ :=
  ∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2)

lemma ph_neg_self {n : ℕ} (z : Fin n → ℂ) : ph (-z) z = 1 := by
  unfold ph
  refine Finset.prod_eq_one fun j _ => ?_
  have h : ((-z) j * star (z j) - star ((-z) j) * z j) / 2 = 0 := by
    simp only [Pi.neg_apply, star_neg]
    ring
  rw [h, Complex.exp_zero]

lemma Kd_neg {n : ℕ} (z : Fin n → ℂ) (u w : Fin n → ℕ) :
    Kd (-z) w u = star (Kd z u w) := by
  unfold Kd
  rw [star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (displacementMatrix_unitary (z j) (w j) (u j)).1

lemma Kd_zero {n : ℕ} (u w : Fin n → ℕ) :
    Kd (0 : Fin n → ℂ) u w = if u = w then 1 else 0 := by
  unfold Kd
  have h : ∀ j, displacementMatrix ((0 : Fin n → ℂ) j) (u j) (w j) =
      if u j = w j then 1 else 0 := fun j => (displacementMatrix_unitary 0 (u j) (w j)).2.1
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_ite_zero]
  simp [funext_iff]

lemma Kd_mul {n : ℕ} (a b : Fin n → ℂ) (u v : Fin n → ℕ) :
    Summable (fun w : Fin n → ℕ => ‖Kd a u w‖ * ‖Kd b w v‖) ∧
    HasSum (fun w : Fin n → ℕ => Kd a u w * Kd b w v) (ph a b * Kd (a + b) u v) := by
  obtain ⟨h1, h2⟩ := displacementMatrix_prod_mul a b u v
  refine ⟨h1, ?_⟩
  unfold ph Kd
  rw [← Finset.prod_mul_distrib]
  exact h2

lemma Kd_col_memℓp {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℕ) :
    Memℓp (fun u : Fin n → ℕ => Kd z u w) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine (Kd_mul (-z) z w w).1.congr fun u => ?_
  rw [Kd_neg, norm_star]
  simp [sq]

/-- The `w`-th column of `D(z)`, as a vector of `ℓ²`. -/
def colV {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℕ) : Hilbert (Fin n → ℕ) :=
  ⟨fun u => Kd z u w, Kd_col_memℓp z w⟩

lemma colV_apply {n : ℕ} (z : Fin n → ℂ) (w u : Fin n → ℕ) : colV z w u = Kd z u w := rfl

lemma colV_inner {n : ℕ} (z : Fin n → ℂ) (w w' : Fin n → ℕ) :
    inner ℂ (colV z w) (colV z w') = if w = w' then 1 else 0 := by
  rw [lp.inner_eq_tsum]
  have h := (Kd_mul (-z) z w w').2
  rw [neg_add_cancel, Kd_zero, ph_neg_self, one_mul] at h
  rw [← h.tsum_eq]
  refine tsum_congr fun u => ?_
  rw [Kd_neg, colV_apply, colV_apply]
  simp [mul_comm]

lemma colV_orthonormal {n : ℕ} (z : Fin n → ℂ) : Orthonormal ℂ (colV z) := by
  classical
  rw [orthonormal_iff_ite]
  intro w w'
  convert colV_inner z w w'

/-- The displacement `D(z)` as an isometry of `ℓ²`. -/
def Dop {n : ℕ} (z : Fin n → ℂ) : Hilbert (Fin n → ℕ) →ₗᵢ[ℂ] Hilbert (Fin n → ℕ) :=
  (colV_orthonormal z).orthogonalFamily.linearIsometry

lemma Dop_bv {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℕ) : Dop z (bv w) = colV z w := by
  classical
  unfold Dop bv
  rw [OrthogonalFamily.linearIsometry_apply_single]
  simp

lemma Dop_apply {n : ℕ} (z : Fin n → ℂ) (y : Hilbert (Fin n → ℕ)) (u : Fin n → ℕ) :
    HasSum (fun w => y w * Kd z u w) ((Dop z y) u) := by
  have h := clm_apply_hasSum (Dop z).toContinuousLinearMap y u
  simpa [Dop_bv, colV_apply] using h

/-- The Weyl relation for the displacement operators. -/
lemma Dop_mul {n : ℕ} (a b : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    Dop a (Dop b x) = ph a b • Dop (a + b) x := by
  have h : (Dop a).toContinuousLinearMap ∘L (Dop b).toContinuousLinearMap =
      ph a b • (Dop (a + b)).toContinuousLinearMap := by
    refine clm_ext fun v u => ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, Dop_bv,
      smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    refine (Dop_apply a (colV b v) u).unique ?_
    refine (Kd_mul a b u v).2.congr_fun fun w => ?_
    exact mul_comm _ _
  exact DFunLike.congr_fun h x

lemma colV_zero {n : ℕ} (w : Fin n → ℕ) : colV (0 : Fin n → ℂ) w = bv w := by
  ext u
  rw [colV_apply, Kd_zero]
  by_cases h : u = w
  · subst h
    simp [bv_apply_self]
  · simp [h, bv_apply_ne h]

lemma Dop_zero {n : ℕ} (x : Hilbert (Fin n → ℕ)) : Dop (0 : Fin n → ℂ) x = x := by
  have h : (Dop (0 : Fin n → ℂ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (Hilbert (Fin n → ℕ)) :=
    clm_ext fun v u => by simp [Dop_bv, colV_zero]
  exact DFunLike.congr_fun h x

lemma Dop_neg_cancel {n : ℕ} (z : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    Dop (-z) (Dop z x) = x := by
  rw [Dop_mul, ph_neg_self, one_smul, neg_add_cancel, Dop_zero]

/-- The displacement `D(z)` as a unitary of `ℓ²`, with inverse `D(-z)`. -/
def Deq {n : ℕ} (z : Fin n → ℂ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ) :=
  { toLinearEquiv :=
      { toFun := Dop z
        map_add' := (Dop z).map_add
        map_smul' := (Dop z).map_smul
        invFun := Dop (-z)
        left_inv := Dop_neg_cancel z
        right_inv := fun x => by
          have h := Dop_neg_cancel (-z) x
          rwa [neg_neg] at h }
    norm_map' := (Dop z).norm_map }

lemma Deq_apply {n : ℕ} (z : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    Deq z x = Dop z x := rfl

lemma Deq_symm_apply {n : ℕ} (z : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    (Deq z).symm x = Dop (-z) x := rfl

/-! ### The characteristic function -/

/-- The displacement amplitude of the Weyl operator `W(ξ)`. -/
def zetaOf {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) : Fin n → ℂ :=
  fun j => (-(ξ (j, 1) : ℂ) + Complex.I * (ξ (j, 0) : ℂ)) / (Real.sqrt 2 : ℂ)

/-- The displacement amplitude shifting the mean by `δ`. -/
def zOf {n : ℕ} (δ : Fin n × Fin 2 → ℝ) : Fin n → ℂ :=
  fun j => ((δ (j, 0) : ℂ) + Complex.I * (δ (j, 1) : ℂ)) / (Real.sqrt 2 : ℂ)

/-- The characteristic function of a nuclear operator is `∑ₖ ⟨rₖ, W(ξ) lₖ⟩`. -/
lemma char_eq {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic (matOf A) ξ = ∑' k, inner ℂ (r k) (Dop (zetaOf ξ) (l k)) := by
  have h1 : ∀ u : Fin n → ℕ, HasSum (fun v => matOf A u v * oscillatorWeylKernel ξ v u)
      (matOf (A ∘L ((Deq (zetaOf ξ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
        Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))) u u) := by
    intro u
    have h := clm_apply_hasSum A (Dop (zetaOf ξ) (bv u)) u
    have h' : matOf (A ∘L ((Deq (zetaOf ξ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
        Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))) u u = (A (Dop (zetaOf ξ) (bv u))) u := rfl
    rw [h']
    refine h.congr_fun fun v => ?_
    rw [Dop_bv, colV_apply, mul_comm]
    rfl
  unfold oscillatorCharacteristic
  rw [tsum_congr fun u => (h1 u).tsum_eq, (isNuc_trace (isNuc_comp (Deq (zetaOf ξ)) hA)).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, Deq_apply]

end
end GaussianLearningKL.Fock
end

section
open GaussianLearningKL.Fock
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open QAlgorithms.Papers.Independent.Support50.P14
open MeasureTheory BosonicLearn BosonicResources
open scoped Matrix ENNReal
namespace GaussianLearningKL

noncomputable section

def ketOp {I : Type} (ψ : Hilbert I) := (innerSL ℂ ψ).smulRight ψ

def ketSeq {I : Type} (ψ : Hilbert I) (k : ℕ) : Hilbert I := if k=0 then ψ else 0

theorem ket_nuc {I : Type} (ψ : Hilbert I) : IsNuc (ketOp ψ) (ketSeq ψ) (ketSeq ψ) := by
  have hk (k : ℕ) : ‖ketSeq ψ k‖ * ‖ketSeq ψ k‖ = if k=0 then ‖ψ‖*‖ψ‖ else 0 := by
    by_cases h : k=0 <;> simp [ketSeq,h]
  refine ⟨by simp_rw [hk]; exact (hasSum_ite_eq 0 _).summable, fun x => ?_⟩
  have hx (k : ℕ) : inner ℂ (ketSeq ψ k) x • ketSeq ψ k =
      if k=0 then inner ℂ ψ x • ψ else 0 := by
    by_cases h : k=0 <;> simp [ketSeq,h]
  simp_rw [hx]
  exact hasSum_ite_eq 0 _

theorem ket_matrix {I : Type} (ψ : Hilbert I) : matOf (ketOp ψ) = rankOne ψ := by
  funext u v
  simp [matOf, ketOp, rankOne, inner_bv_right, mul_comm]

theorem ket_char {n : ℕ} (ψ : Hilbert (Occupation (Fin n))) (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic (rankOne ψ) ξ = inner ℂ ψ (Dop (zetaOf ξ) ψ) := by
  rw [← ket_matrix, char_eq (ket_nuc ψ)]
  have h (k : ℕ) : inner ℂ (ketSeq ψ k) (Dop (zetaOf ξ) (ketSeq ψ k)) =
      if k=0 then inner ℂ ψ (Dop (zetaOf ξ) ψ) else 0 := by
    by_cases hn : k=0 <;> simp [ketSeq,hn]
  simp_rw [h]
  simp

end
end GaussianLearningKL
end

section
open PurePacking GaussianLearningKL GaussianLearningKL.Fock BosonicLearn
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (rankOne)
open scoped Matrix ENNReal
namespace PurePacking
noncomputable section
def sector (n m : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ => Finset.range (m+1)).filter (fun u => ∑i,u i = m)
lemma sector_mem {n m : ℕ} (u : Fin n → ℕ) : u∈sector n m ↔ ∑i,u i=m := by
  unfold sector
  rw [Finset.mem_filter,Fintype.mem_piFinset]
  constructor
  · exact And.right
  · intro h; refine ⟨fun i => ?_,h⟩
    rw [Finset.mem_range, ← h]; exact Nat.lt_succ_of_le (Finset.single_le_sum (f:=u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

abbrev Ket (n : ℕ) := Hilbert (Fin n → ℕ)
def fcol {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (k : Fin n → ℕ) : Ket n :=
  ∑ j ∈ sector n (∑ i, k i), gammaFock U j k • bv j
lemma fcol_apply {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (k j : Fin n → ℕ) : fcol U k j = gammaFock U j k := by
  classical
  unfold fcol
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases he : ∑ i,j i = ∑ i,k i
  · rw [Finset.sum_eq_single j]
    · rw [bv_apply_self,mul_one]
    · intro b _ hne; rw [bv_apply_ne (Ne.symm hne),mul_zero]
    · exact fun hj => (hj ((sector_mem _).mpr he)).elim
  · rw [(gammaFock_basic U j k).1 he]
    apply Finset.sum_eq_zero
    intro b hb
    have hbj : j ≠ b := fun e => he (e ▸ (sector_mem _).mp hb)
    rw [bv_apply_ne hbj,mul_zero]

lemma fcol_inner {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ*U=1) (j k : Fin n → ℕ) :
    inner ℂ (fcol U j) (fcol U k) = if j=k then 1 else 0 := by
  classical
  have h := gammaFock_mul Uᴴ U j k
  rw [hU, (gammaFock_basic U j k).2.2] at h
  rw [show fcol U j = ∑ i ∈ sector n (∑ a,j a), gammaFock U i j • bv i from rfl,sum_inner,h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left,inner_bv_left,fcol_apply,(gammaFock_basic U _ _).2.1]
  rfl

def rotKet {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ*U=1) : Ket n →ₗᵢ[ℂ] Ket n :=
  (show Orthonormal ℂ (fcol U) by
    classical rw [orthonormal_iff_ite]; exact fun i j => fcol_inner U hU i j).orthogonalFamily.linearIsometry
lemma rot_basis {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ*U=1) (k : Fin n→ℕ) :
    rotKet U hU (bv k) = fcol U k := by
  classical
  unfold rotKet bv
  rw [OrthogonalFamily.linearIsometry_apply_single]
  simp

lemma rot_weyl_basis {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ*U=1)
    (z : Fin n → ℂ) (u v : Fin n → ℕ) :
    inner ℂ (fcol U u) (Dop z (fcol U v)) = Kd (Uᴴ*ᵥz) u v := by
  classical
  unfold fcol
  rw [map_sum,sum_inner]
  have km := gammaFock_weyl U hU z u v
  refine Eq.trans ?_ km
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left,inner_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,inner_smul_right,Dop_bv,inner_bv_left,colV_apply,(gammaFock_basic U _ _).2.1]
  unfold Kd
  rw [Complex.star_def]; ring

/-- Physical passive covariance of the Weyl representation on the full Fock space. -/
theorem rot_weyl {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ*U=1)
    (ψ : Ket n) (z : Fin n → ℂ) :
    inner ℂ (rotKet U hU ψ) (Dop z (rotKet U hU ψ)) = inner ℂ ψ (Dop (Uᴴ*ᵥz) ψ) := by
  let V := (rotKet U hU).toContinuousLinearMap
  have eq : V.adjoint ∘L (Dop z).toContinuousLinearMap ∘L V = (Dop (Uᴴ*ᵥz)).toContinuousLinearMap := by
    apply clm_ext
    intro v u
    rw [← inner_bv_left u]
    change inner ℂ (bv u) (V.adjoint (Dop z (V (bv v)))) = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (rotKet U hU (bv u)) (Dop z (rotKet U hU (bv v))) = (Dop (Uᴴ*ᵥz) (bv v)) u
    rw [rot_basis,rot_basis,rot_weyl_basis U hU,Dop_bv,colV_apply]
  have h := DFunLike.congr_fun eq ψ
  change V.adjoint (Dop z (V ψ)) = Dop (Uᴴ*ᵥz) ψ at h
  rw [← h,ContinuousLinearMap.adjoint_inner_right]; rfl

end
end PurePacking
end

section
open PurePacking GaussianLearningKL GaussianLearningKL.Fock BosonicLearn BosonicResources
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open QAlgorithms.Papers.Independent.Support50.P14
open MeasureTheory
open scoped Matrix
namespace PurePacking
noncomputable section
abbrev G (n : ℕ) := Fin n ⊕ Fin n
def phaseEquiv (n : ℕ) : (Fin n × Fin 2) ≃ G n where
  toFun := quadrature
  invFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  left_inv := by rintro ⟨i,j⟩; fin_cases j <;> simp [quadrature]
  right_inv := by intro i; cases i <;> simp [quadrature]

def realify {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : Matrix (G n) (G n) ℝ :=
  Matrix.fromBlocks (U.map Complex.re) (-(U.map Complex.im)) (U.map Complex.im) (U.map Complex.re)

def flat {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) (i : G n) : ℝ := ξ ((phaseEquiv n).symm i)

lemma var_eq {n : ℕ} (S : Matrix (G n) (G n) ℝ) (ξ : Fin n × Fin 2 → ℝ) :
    varianceForm (fun a b => 2*S (quadrature a) (quadrature b)) ξ =
      2 * (flat ξ ⬝ᵥ (S *ᵥ flat ξ)) := by
  unfold varianceForm dotProduct Matrix.mulVec
  simp only [dotProduct, Finset.mul_sum]
  rw [← (phaseEquiv n).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (phaseEquiv n).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [flat, Equiv.symm_apply_apply]
  change ξ i * (2 * S (quadrature i) (quadrature j)) * ξ j = 2 * (ξ i * (S (quadrature i) (quadrature j) * ξ j))
  ring

def transform {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (ξ : Fin n × Fin 2 → ℝ) (j : Fin n × Fin 2) : ℝ :=
  ((realify U)ᵀ *ᵥ flat ξ) (quadrature j)

lemma transform_flat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (ξ : Fin n × Fin 2 → ℝ) :
    flat (transform U ξ) = (realify U)ᵀ *ᵥ flat ξ := by
  funext i; change (_ : G n → ℝ) ((phaseEquiv n) ((phaseEquiv n).symm i)) = _; rw [Equiv.apply_symm_apply]

lemma transform_z {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (ξ : Fin n × Fin 2 → ℝ) :
    zetaOf (transform U ξ) = Uᴴ *ᵥ zetaOf ξ := by
  funext j
  have h0 : transform U ξ (j,0) = ∑ k, ((U k j).re*ξ (k,0)+(U k j).im*ξ (k,1)) := by
    simp [transform,Matrix.mulVec,dotProduct,realify,quadrature,flat,phaseEquiv,Finset.sum_add_distrib]
  have h1 : transform U ξ (j,1) = ∑ k, (-(U k j).im*ξ (k,0)+(U k j).re*ξ (k,1)) := by
    simp [transform,Matrix.mulVec,dotProduct,realify,quadrature,flat,phaseEquiv,Finset.sum_add_distrib]
  simp only [zetaOf, h0, h1, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_neg,
    Complex.ofReal_mul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_div_assoc]; congr 1
  have h := Complex.re_add_im (U i j)
  conv_rhs => rw [← h]
  simp only [star_add, star_mul', Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I]
  ring_nf
  simp [Complex.I_sq]

lemma rotate_gaussian {n : ℕ} (ρ : State (Occupation (Fin n))) (ψ : Ket n) (hu : ‖ψ‖=1)
    (hp : ρ.coefficients=rankOne ψ) (S : Matrix (G n) (G n) ℝ)
    (hG : IsGaussianState ρ 0 S) (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ*U=1) :
    let v := rotKet U hU ψ
    IsGaussianState (⟨rankOne v, rank_density v (by dsimp only [v]; rw [LinearIsometry.norm_map]; exact hu)⟩ :
      State (Occupation (Fin n))) 0 (realify U * S * (realify U)ᵀ) := by
  let v := rotKet U hU ψ
  let ρ' : State (Occupation (Fin n)) := ⟨rankOne v, rank_density v (by simpa [v] using hu)⟩
  let H := realify U
  let S' := H*S*Hᵀ
  change GaussianAt ρ'.coefficients 0 (fun i j => 2 * S' (quadrature i) (quadrature j))
  have hsym : Sᵀ = S := (gaussian_overlap ρ ρ 0 0 S S hG hG).1.1
  have hs' : S'ᵀ=S' := by simp only [S',Matrix.transpose_mul,Matrix.transpose_transpose,hsym,Matrix.mul_assoc]
  refine gaussianAt_of_characteristic ρ' _ _ ?_ (fun ξ => ?_)
  · ext i j; exact congrArg (2*·) (congrFun (congrFun hs' (quadrature i)) (quadrature j))
  · change oscillatorCharacteristic (rankOne v) ξ = _
    rw [ket_char,show v = rotKet U hU ψ from rfl,rot_weyl,← transform_z,← ket_char,← hp]
    rw [hG.2]
    have hv : varianceForm (fun i j => 2 * S (quadrature i) (quadrature j)) (transform U ξ) =
        varianceForm (fun i j => 2 * S' (quadrature i) (quadrature j)) ξ := by
      rw [var_eq,var_eq,transform_flat]
      unfold S' H
      simp only [← Matrix.mulVec_mulVec]
      rw [dotProduct_comm ((realify U)ᵀ *ᵥ flat ξ), Matrix.dotProduct_transpose_mulVec]
    change Complex.exp (((-varianceForm (fun i j => 2*S (quadrature i) (quadrature j)) (transform U ξ)/4:ℝ):ℂ)+
      Complex.I * (meanForm 0 (transform U ξ):ℂ)) = _
    simp only [hv,meanForm,Pi.zero_apply,Finset.sum_const_zero,Complex.ofReal_zero,mul_zero,add_zero]
end
end PurePacking
end

section
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14
open BosonicLearn
open scoped ENNReal Matrix ComplexOrder
open GaussianLearningKL
namespace BalancedSeed
noncomputable section
private def PP (α : Type) [Fintype α] : Prop :=
  ∀ (f : α → ℕ → ℂ) (s : α → ℂ),
      (∀ i, Summable fun k => ‖f i k‖) → (∀ i, HasSum (f i) (s i)) →
      Summable (fun w : α → ℕ => ‖∏ i, f i (w i)‖) ∧
      HasSum (fun w : α → ℕ => ∏ i, f i (w i)) (∏ i, s i)

private lemma PP_equiv (α β : Type) [Fintype α] [Fintype β] (e : α ≃ β) (ih : PP α) : PP β := by
  intro f s hn hs
  obtain ⟨h1, h2⟩ := ih (fun i => f (e i)) (fun i => s (e i)) (fun i => hn (e i))
    (fun i => hs (e i))
  let E : (β → ℕ) ≃ (α → ℕ) := Equiv.arrowCongr e.symm (Equiv.refl ℕ)
  have hE : ∀ w : β → ℕ, ∏ i, f (e i) (E w i) = ∏ j, f j (w j) := by
    intro w
    exact Equiv.prod_comp e (fun j => f j (w j))
  have hsE : ∏ i, s (e i) = ∏ j, s j := Equiv.prod_comp e s
  refine ⟨?_, ?_⟩
  · have := (Equiv.summable_iff E).mpr h1
    have hfun : ((fun w : α → ℕ => ‖∏ i, f (e i) (w i)‖) ∘ E) =
        fun w : β → ℕ => ‖∏ j, f j (w j)‖ := by
      funext w
      show ‖∏ i, f (e i) (E w i)‖ = _
      rw [hE]
    rw [hfun] at this
    exact this
  · have := (Equiv.hasSum_iff E).mpr h2
    have hfun : ((fun w : α → ℕ => ∏ i, f (e i) (w i)) ∘ E) =
        fun w : β → ℕ => ∏ j, f j (w j) := by
      funext w
      show ∏ i, f (e i) (E w i) = _
      rw [hE]
    rw [hfun, hsE] at this
    exact this

private lemma PP_empty : PP PEmpty := by
  intro f s _ _
  have h := hasSum_unique (fun w : PEmpty → ℕ => ∏ i, f i (w i))
  have hn := hasSum_unique (fun w : PEmpty → ℕ => ‖∏ i, f i (w i)‖)
  refine ⟨hn.summable, ?_⟩
  convert h using 1
  simp

private lemma PP_option (α : Type) [Fintype α] (ih : PP α) : PP (Option α) := by
  intro f s hn hs
  obtain ⟨h1, h2⟩ := ih (fun i => f (some i)) (fun i => s (some i)) (fun i => hn (some i))
    (fun i => hs (some i))
  let E : (Option α → ℕ) ≃ ℕ × (α → ℕ) := Equiv.piOptionEquivProd (β := fun _ => ℕ)
  have hmulN : Summable fun x : ℕ × (α → ℕ) => ‖f none x.1 * ∏ i, f (some i) (x.2 i)‖ :=
    Summable.mul_norm (f := f none) (g := fun w : α → ℕ => ∏ i, f (some i) (w i)) (hn none) h1
  have hmulS : Summable fun x : ℕ × (α → ℕ) => f none x.1 * ∏ i, f (some i) (x.2 i) :=
    hmulN.of_norm
  have hmul : HasSum (fun x : ℕ × (α → ℕ) => f none x.1 * ∏ i, f (some i) (x.2 i))
      (s none * ∏ i, s (some i)) :=
    HasSum.mul (f := f none) (g := fun w : α → ℕ => ∏ i, f (some i) (w i)) (hs none) h2 hmulS
  have hEw : ∀ w : Option α → ℕ, E w = (w none, fun i => w (some i)) := fun w => rfl
  refine ⟨?_, ?_⟩
  · have h3 := (Equiv.summable_iff E).mpr hmulN
    have hfun : ((fun x : ℕ × (α → ℕ) => ‖f none x.1 * ∏ i, f (some i) (x.2 i)‖) ∘ E) =
        fun w : Option α → ℕ => ‖∏ j, f j (w j)‖ := by
      funext w
      rw [Function.comp_apply, hEw, Fintype.prod_option (fun j => f j (w j))]
    rw [hfun] at h3
    exact h3
  · have h3 := (Equiv.hasSum_iff E).mpr hmul
    have hfun : ((fun x : ℕ × (α → ℕ) => f none x.1 * ∏ i, f (some i) (x.2 i)) ∘ E) =
        fun w : Option α → ℕ => ∏ j, f j (w j) := by
      funext w
      rw [Function.comp_apply, hEw, Fintype.prod_option (fun j => f j (w j))]
    rw [hfun, ← Fintype.prod_option s] at h3
    exact h3

private lemma hasSum_pi_prod (I : Type) [Fintype I] : PP I := by
  refine Fintype.induction_empty_option (P := fun (α : Type) [Fintype α] => PP α) ?_ ?_ ?_ I
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact PP_equiv α β e ih
  · exact PP_empty
  · intro α _ ih
    exact PP_option α ih

private lemma tensorPow_apply {a : Type} (N : ℕ) (M : Matrix a a ℂ) (x y : Fin N → a) :
    WildeQIT.Schumacher.tensorPow N M x y = ∏ i, M (x i) (y i) := rfl

private lemma isDensity_tensorPow_zero {a : Type} (M : Matrix a a ℂ) :
    IsDensity (WildeQIT.Schumacher.tensorPow 0 M) := by
  have hX : ∀ x y : Fin 0 → a, WildeQIT.Schumacher.tensorPow 0 M x y = 1 := by
    intro x y
    rw [tensorPow_apply]
    simp
  refine isDensity_of_posSemidef _ ?_ ?_ ?_
  · intro s z
    have h : ∑ i ∈ s, ∑ j ∈ s, star (z i) * WildeQIT.Schumacher.tensorPow 0 M i j * z j =
        star (∑ i ∈ s, z i) * ∑ i ∈ s, z i := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hX, mul_one]
    rw [h]
    have h2 : star (∑ i ∈ s, z i) * ∑ i ∈ s, z i = ((Complex.normSq (∑ i ∈ s, z i) : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [h2]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact Complex.normSq_nonneg _⟩
  · exact (hasSum_fintype _).summable
  · rw [tsum_fintype]
    simp [hX]

private def productMatrix {n : ℕ} (ρ : Fin n → State (Occupation (Fin 1))) :
    Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ :=
  fun x y => ∏ i, (ρ i).coefficients (fun _ => x i) (fun _ => y i)

private lemma productDensity {n : ℕ} (ρ : Fin n → State (Occupation (Fin 1))) : IsDensity (productMatrix ρ) := by
  induction n with
  | zero => exact isDensity_tensorPow_zero (fun (_ _ : ℕ) => (0:ℂ))
  | succ n ih =>
    let M : Matrix ℕ ℕ ℂ := fun x y => (ρ 0).coefficients (fun _ => x) (fun _ => y)
    have hm : IsDensity M := isDensity_reindex (Equiv.funUnique (Fin 1) ℕ) (ρ 0).density
    have hh := isDensity_reindex (Fin.consEquiv fun _ : Fin (n+1) => ℕ)
      (isDensity_prod hm (ih (fun j => ρ j.succ)))
    have eq : productMatrix ρ = (fun x y : Occupation (Fin (n+1)) =>
       (ρ 0).coefficients (fun _ => x 0) (fun _ => y 0) *
         ∏ i : Fin n, (ρ i.succ).coefficients (fun _ => x i.succ) (fun _ => y i.succ)) := by
      ext x y
      exact Fin.prod_univ_succ _
    rw [eq]
    simpa [productMatrix,Fin.consEquiv,Fin.tail,M] using hh

private def tensorState {n : ℕ} (ρ : Fin n → State (Occupation (Fin 1))) : State (Occupation (Fin n)) :=
  ⟨productMatrix ρ,productDensity ρ⟩

private def axis {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) (i : Fin n) : Fin 1 × Fin 2 → ℝ :=
  fun a => ξ (i, a.2)

private theorem tensor_characteristic {n : ℕ} (ρ : Fin n → State (Occupation (Fin 1)))
    (hconv : ∀ i, OscillatorCharacteristicSummable (ρ i).coefficients) (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic (tensorState ρ).coefficients ξ =
      ∏ i, oscillatorCharacteristic (ρ i).coefficients (axis ξ i) := by
  let e := (Equiv.funUnique (Fin 1) ℕ).symm
  let G (i : Fin n) (u v : Occupation (Fin 1)) :=
    (ρ i).coefficients u v * oscillatorWeylKernel (axis ξ i) v u
  let f (i : Fin n) (u v : ℕ) := G i (e u) (e v)
  have hrow (i : Fin n) (k : ℕ) : Summable (f i k) :=
    e.summable_iff.mpr ((hconv i (axis ξ i)).1 (e k))
  have hcol (i : Fin n) : Summable (fun k : ℕ => ∑' l : ℕ, f i k l) := by
    have h := e.summable_iff.mpr ((hconv i (axis ξ i)).2)
    have he (k : ℕ) : ∑' l, f i k l = ∑' v, G i (e k) v := e.tsum_eq (G i (e k))
    simpa only [he, G, Function.comp_def] using h
  have hchar (i : Fin n) :
      ∑' k : ℕ, ∑' l : ℕ, f i k l = oscillatorCharacteristic (ρ i).coefficients (axis ξ i) := by
    have he (k : ℕ) : ∑' l, f i k l = ∑' v, G i (e k) v := e.tsum_eq (G i (e k))
    simp_rw [he]
    exact e.tsum_eq (fun u => ∑' v, G i u v)
  have hterm (u v : Occupation (Fin n)) :
      (tensorState ρ).coefficients u v * oscillatorWeylKernel ξ v u = ∏ i, f i (u i) (v i) := by
    change (∏ i, (ρ i).coefficients (fun _ => u i) (fun _ => v i)) * (∏ j, _) = _
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [f, G, e, axis, oscillatorWeylKernel]
    left
    congr 1
  have hrowPi (u : Occupation (Fin n)) :
      ∑' v : Occupation (Fin n), ∏ i, f i (u i) (v i) = ∏ i, ∑' l : ℕ, f i (u i) l :=
    (hasSum_pi_prod (Fin n) _ _ (fun i => (hrow i (u i)).norm) (fun i => (hrow i (u i)).hasSum)).2.tsum_eq
  unfold oscillatorCharacteristic
  simp_rw [hterm, hrowPi]
  have h := (hasSum_pi_prod (Fin n) (fun i k => ∑' l, f i k l) _ (fun i => (hcol i).norm)
     (fun i => (hcol i).hasSum)).2.tsum_eq
  exact h.trans (Finset.prod_congr rfl (fun i _ => hchar i))

def diagCov {n : ℕ} (a b : Fin n → ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.diagonal (Sum.elim a b)

private def Γ {n : ℕ} (a b : Fin n → ℝ) (i j : Fin n × Fin 2) : ℝ :=
  2 * diagCov a b (quadrature i) (quadrature j)

private lemma Γ_symmetric {n : ℕ} (a b : Fin n → ℝ) : Matrix.transpose (Γ a b) = Γ a b := by
  have hh : (diagCov a b)ᵀ = diagCov a b := Matrix.diagonal_transpose _
  ext i j
  exact congrArg (2*·) (congrFun (congrFun hh (quadrature i)) (quadrature j))

private lemma variance_Γ {n : ℕ} (a b : Fin n → ℝ) (ξ : Fin n × Fin 2 → ℝ) :
    varianceForm (Γ a b) ξ = ∑ i, (2*a i*ξ (i,0)^2 + 2*b i*ξ (i,1)^2) := by
  simp [varianceForm,Γ,diagCov, Fintype.sum_prod_type, Fin.sum_univ_two, quadrature,
    Matrix.diagonal_apply, mul_ite,ite_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem gaussian_product {n : ℕ} (L : Fin n → ℝ) (hL : ∀ i, 1 ≤ L i) :
    ∃ ρ : State (Occupation (Fin n)), IsGaussianState ρ 0
      (diagCov (fun i => L i/2) (fun i => (L i)⁻¹/2)) := by
  let a (i : Fin n) := L i/2
  let b (i : Fin n) := (L i)⁻¹/2
  choose ρ hρ using (fun i => single_mode_squeezed (L i) (hL i))
  refine ⟨tensorState ρ, gaussianAt_of_characteristic _ _ _ (Γ_symmetric a b) ?_⟩
  intro ξ
  change oscillatorCharacteristic _ ξ =
    Complex.exp (((-varianceForm (Γ a b) ξ / 4 : ℝ) : ℂ) + Complex.I * (meanForm 0 ξ : ℂ))
  rw [tensor_characteristic ρ (fun i => (hρ i).1.2.2.1)]
  have he (i : Fin n) : oscillatorCharacteristic (ρ i).coefficients (axis ξ i) =
      Complex.exp (((-(2*a i*ξ (i,0)^2 + 2*b i*ξ (i,1)^2)/4 : ℝ) : ℂ)) := by
    have hh := (hρ i).2 (axis ξ i)
    change _ = Complex.exp (((-varianceForm (gamma 1 (a i) (b i)) (axis ξ i)/4 : ℝ) : ℂ) +
      Complex.I * (meanForm 0 (axis ξ i) : ℂ)) at hh
    simpa [variance_base,axis,meanForm] using hh
  simp_rw [he]
  rw [← Complex.exp_sum]
  congr 1
  simp [variance_Γ, meanForm]
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end BalancedSeed
end

section
open Matrix
open scoped Matrix InnerProductSpace
namespace BlochMessiah
noncomputable section
abbrev Idx (n : ℕ) := Fin n ⊕ Fin n
abbrev V (n : ℕ) := Idx n → ℝ
abbrev C (n : ℕ) := EuclideanSpace ℂ (Fin n)
def jr {n : ℕ} (x : V n) : V n := Sum.elim (fun j => -x (.inr j)) (fun j => x (.inl j))
def rc {n : ℕ} (x : C n) : V n := Sum.elim (fun i => (x i).re) (fun i => (x i).im)
def cr {n : ℕ} (x : V n) : C n := WithLp.toLp 2 fun i => (x (.inl i):ℂ) + Complex.I*(x (.inr i):ℂ)
def J (n : ℕ) : Matrix (Idx n) (Idx n) ℝ := Matrix.fromBlocks 0 (-1) 1 0
lemma J_apply {n : ℕ} (x : V n) : J n *ᵥ x = jr x := by
  funext i; cases i <;> simp [J,jr,Matrix.fromBlocks_mulVec,Matrix.neg_mulVec]
lemma rc_cr {n : ℕ} (x : V n) : rc (cr x) = x := by funext i; cases i <;> simp [rc,cr]
lemma jr_jr {n : ℕ} (x : V n) : jr (jr x) = -x := by funext i; cases i <;> simp [jr]
lemma dot_jr {n : ℕ} (x y : V n) : jr x ⬝ᵥ jr y = x ⬝ᵥ y := by
  simp [dotProduct,Fintype.sum_sum_type,jr,add_comm]
lemma cross_re {n : ℕ} (x y : C n) :
    (inner ℂ x y).re = rc x ⬝ᵥ rc y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.re_sum,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,rc,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  simp [Finset.sum_add_distrib,mul_comm]
lemma cross_im {n : ℕ} (x y : C n) :
    (inner ℂ x y).im = jr (rc x) ⬝ᵥ rc y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.im_sum,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,rc,jr,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  simp [Finset.sum_add_distrib, Finset.sum_neg_distrib,add_comm,mul_comm]
lemma rd_inner {n : ℕ} (x y : EuclideanSpace ℝ (Idx n)) : inner ℝ x y = (x : V n) ⬝ᵥ (y : V n) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
lemma eigen_orth {n : ℕ} (A : Matrix (Idx n) (Idx n) ℝ) (hs : Aᵀ=A) {x y : V n} {a b : ℝ}
    (hx : A *ᵥ x = a • x) (hy : A *ᵥ y = b • y) (hab : a ≠ b) : x ⬝ᵥ y = 0 := by
  have h : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by rw [dotProduct_comm, ← hs, Matrix.dotProduct_transpose_mulVec,hs,dotProduct_comm]
  rw [hx,hy,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h
  exact (mul_eq_zero.mp (show (a-b)*(x ⬝ᵥ y)=0 by linear_combination h)).resolve_left (sub_ne_zero.mpr hab)

lemma jr_eigen {n : ℕ} (A : Matrix (Idx n) (Idx n) ℝ) (hA : A*J n*A=J n) (v : V n) {a : ℝ}
    (ha : 0<a) (he : A *ᵥ v=a • v) : A *ᵥ jr v = a⁻¹ • jr v := by
  have h := congrArg (fun B : Matrix (Idx n) (Idx n) ℝ => B *ᵥ v) hA
  change (A*J n*A) *ᵥ v = J n *ᵥ v at h
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,he,Matrix.mulVec_smul,Matrix.mulVec_smul,J_apply] at h
  exact (inv_smul_smul₀ ha.ne' (A *ᵥ jr v)) ▸ (congrArg (fun z : V n => a⁻¹ • z) h)

end
end BlochMessiah
end

section
open Matrix
open scoped Matrix InnerProductSpace
namespace BlochMessiah
noncomputable section
variable {n : ℕ}
abbrev eig {A : Matrix (Idx n) (Idx n) ℝ} (h : A.PosDef) := h.1.eigenvalues
abbrev ev {A : Matrix (Idx n) (Idx n) ℝ} (h : A.PosDef) (i : Idx n) : V n := h.1.eigenvectorBasis i

lemma sym_of_pd {A : Matrix (Idx n) (Idx n) ℝ} (h : A.PosDef) : Aᵀ=A := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
lemma spec_sum {A : Matrix (Idx n) (Idx n) ℝ} (h : A.PosDef) (x y : V n) :
    ∑ i, (x ⬝ᵥ ev h i)*(ev h i ⬝ᵥ y) = x ⬝ᵥ y := by
  simpa only [rd_inner] using h.1.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
lemma orth_high {A : Matrix (Idx n) (Idx n) ℝ} (h : A.PosDef) {x y : V n} {a : ℝ}
    (ha : 1<a) (hx : A *ᵥ x=a • x)
    (hy : ∀ i, 1<eig h i → ev h i ⬝ᵥ y=0) : x ⬝ᵥ y=0 := by
  rw [← spec_sum h]
  apply Finset.sum_eq_zero; intro i _
  by_cases he : 1<eig h i
  · rw [hy i he,mul_zero]
  · rw [eigen_orth A (sym_of_pd h) hx (h.1.mulVec_eigenvectorBasis i) (by linarith),zero_mul]

lemma middle_eigen {A : Matrix (Idx n) (Idx n) ℝ} (h : A.PosDef) (hp : A*J n*A=J n) (y : V n)
    (hy : ∀ i, 1<eig h i → ev h i ⬝ᵥ y=0)
    (hj : ∀ i, 1<eig h i → ev h i ⬝ᵥ jr y=0) : A *ᵥ y = y := by
  have eq (i : Idx n) : ev h i ⬝ᵥ (A *ᵥ y) = ev h i ⬝ᵥ y := by
    have e := h.1.mulVec_eigenvectorBasis i
    change A *ᵥ ev h i = eig h i • ev h i at e
    have commute (u : V n) : u ⬝ᵥ (A *ᵥ y) = (A *ᵥ u) ⬝ᵥ y := by
      calc u ⬝ᵥ (A *ᵥ y) = u ⬝ᵥ (Aᵀ *ᵥ y) := by rw [sym_of_pd h]
           _ = y ⬝ᵥ (A *ᵥ u) := Matrix.dotProduct_transpose_mulVec ..
           _ = _ := dotProduct_comm ..
    rw [commute, e,smul_dotProduct,smul_eq_mul]
    rcases lt_trichotomy (eig h i) 1 with hh|hh|hh
    · have hx := jr_eigen A hp (ev h i) (h.eigenvalues_pos i) e
      have ho := orth_high h ((one_lt_inv₀ (h.eigenvalues_pos i)).mpr hh) hx hj
      rw [dot_jr] at ho
      rw [ho,mul_zero]
    · rw [hh,one_mul]
    · rw [hy i hh,mul_zero]
  funext k
  have he := congrArg (fun z : ℝ => z) (spec_sum h (Pi.single k 1) (A *ᵥ y))
  simp_rw [eq] at he
  rw [spec_sum] at he
  simpa using he.symm

lemma upper_orthonormal {A : Matrix (Idx n) (Idx n) ℝ} (h : A.PosDef) (hp : A*J n*A=J n) :
    Orthonormal ℂ (fun i : {i // 1<eig h i} => cr (ev h i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  apply Complex.ext
  · rw [cross_re,rc_cr,rc_cr]
    have hh := orthonormal_iff_ite.mp h.1.eigenvectorBasis.orthonormal i.val j.val
    rw [rd_inner] at hh
    change ev h i ⬝ᵥ ev h j = _ at hh
    rw [hh]
    split_ifs <;> simp_all [Subtype.ext_iff]
  · rw [cross_im,rc_cr,rc_cr]
    have hlow := jr_eigen A hp (ev h i) (h.eigenvalues_pos i) (h.1.mulVec_eigenvectorBasis i)
    have lt := (inv_lt_one₀ (h.eigenvalues_pos i)).mpr i.property
    rw [eigen_orth A (sym_of_pd h) hlow (h.1.mulVec_eigenvectorBasis j) (ne_of_lt (lt.trans j.property))]
    split_ifs <;> simp
end
end BlochMessiah
end

section
open Matrix
open scoped Matrix InnerProductSpace
namespace BlochMessiah
noncomputable section
variable {n : ℕ}

private lemma extend_high {A : Matrix (Idx n) (Idx n) ℝ} (h : A.PosDef) (hp : A*J n*A=J n) :
    ∃ b : OrthonormalBasis (Fin n) ℂ (C n), ∀ i, 1<eig h i → ∃ k, b k=cr (ev h i) := by
  classical
  let f (i : {i // 1<eig h i}) := cr (ev h i)
  have hf : Orthonormal ℂ f := upper_orthonormal h hp
  obtain ⟨Y,b,hY,hb⟩ := hf.toSubtypeRange.exists_orthonormalBasis_extension
  have hcard : Fintype.card (Fin n) = Fintype.card (↥Y) :=
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin n)).symm.trans (Module.finrank_eq_card_basis b.toBasis)
  let e : (↥Y) ≃ Fin n := Fintype.equivOfCardEq hcard.symm
  refine ⟨b.reindex e,fun i hi => ?_⟩
  let y : ↥Y := ⟨f ⟨i,hi⟩,hY ⟨⟨i,hi⟩,rfl⟩⟩
  exact ⟨e y, by simp [OrthonormalBasis.reindex_apply,hb,y,f]⟩

theorem upper_basis {A : Matrix (Idx n) (Idx n) ℝ} (h : A.PosDef) (hp : A*J n*A=J n) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ (C n)) (L : Fin n → ℝ),
      (∀ i, 1≤L i) ∧ ∀ i, A *ᵥ rc (b i) = L i • rc (b i) := by
  classical
  obtain ⟨b,hb⟩ := extend_high h hp
  suffices chooseL : ∀ k, ∃ t : ℝ, 1≤t ∧ A *ᵥ rc (b k) = t • rc (b k) by
    choose L hL he using chooseL
    exact ⟨b,L,hL,he⟩
  intro k
  by_cases hhit : ∃ i, 1<eig h i ∧ b k=cr (ev h i)
  · obtain ⟨i,hi,he⟩ := hhit
    exact ⟨eig h i,hi.le,by rw [he,rc_cr]; exact h.1.mulVec_eigenvectorBasis i⟩
  · refine ⟨1,le_rfl,?_⟩
    rw [one_smul]
    have hall (i : Idx n) (hi : 1<eig h i) : inner ℂ (cr (ev h i)) (b k) = 0 := by
      obtain ⟨l,hl⟩ := hb i hi
      have hne : l≠k := by intro hk; exact hhit ⟨i,hi,hk ▸ hl⟩
      rw [← hl,orthonormal_iff_ite.mp b.orthonormal,if_neg hne]
    apply middle_eigen h hp
    · intro i hi
      simpa only [cross_re,rc_cr,Complex.zero_re] using congrArg Complex.re (hall i hi)
    · intro i hi
      have hdot : jr (ev h i) ⬝ᵥ rc (b k) = 0 := by
        simpa only [cross_im,rc_cr,Complex.zero_im] using congrArg Complex.im (hall i hi)
      have ht := dot_jr (jr (ev h i)) (rc (b k))
      simpa only [jr_jr,neg_dotProduct,hdot,neg_eq_zero] using ht
end
end BlochMessiah
end

section
open Matrix
open scoped Matrix InnerProductSpace
namespace BlochMessiah
noncomputable section
variable {n : ℕ}
def unitary (b : OrthonormalBasis (Fin n) ℂ (C n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun i j => b j i)
lemma unitary_ok (b : OrthonormalBasis (Fin n) ℂ (C n)) : (unitary b)ᴴ*unitary b=1 := by
  ext i j
  have h := orthonormal_iff_ite.mp b.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at h
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,unitary,Matrix.of_apply,dotProduct,
    Pi.star_apply,Matrix.one_apply] using h

def cols (b : OrthonormalBasis (Fin n) ℂ (C n)) (j : Idx n) : V n :=
  Sum.elim (fun i => rc (b i)) (fun i => jr (rc (b i))) j
lemma cols_orth (b : OrthonormalBasis (Fin n) ℂ (C n)) (i j : Idx n) :
    cols b i ⬝ᵥ cols b j = if i=j then 1 else 0 := by
  have h (k l : Fin n) : inner ℂ (b k) (b l) = if k=l then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal k l
  have hRe (k l : Fin n) : rc (b k) ⬝ᵥ rc (b l) = if k=l then 1 else 0 := by
    rw [← cross_re,h]; split_ifs <;> rfl
  have hIm (k l : Fin n) : jr (rc (b k)) ⬝ᵥ rc (b l) = 0 := by
    rw [← cross_im,h]; split_ifs <;> rfl
  cases i with
  | inl i =>
    cases j with
    | inl j => simpa [cols] using hRe i j
    | inr j => simpa [cols,dotProduct_comm (rc (b i))] using hIm j i
  | inr i =>
    cases j with
    | inl j => simpa [cols] using hIm i j
    | inr j => simpa [cols,dot_jr] using hRe i j
lemma real_entry (b : OrthonormalBasis (Fin n) ℂ (C n)) (i j : Idx n) :
    PurePacking.realify (unitary b) i j = cols b j i := by cases i <;> cases j <;> rfl
lemma real_orth (b : OrthonormalBasis (Fin n) ℂ (C n)) :
    PurePacking.realify (unitary b) * (PurePacking.realify (unitary b))ᵀ = 1 := by
  rw [Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)]
  ext i j
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,real_entry,Matrix.one_apply,dotProduct] using cols_orth b i j

lemma eigen_factor (A : Matrix (Idx n) (Idx n) ℝ) (hp : A*J n*A=J n)
    (b : OrthonormalBasis (Fin n) ℂ (C n)) (L : Fin n → ℝ) (hL : ∀ i, 1≤L i)
    (he : ∀ i, A *ᵥ rc (b i)=L i • rc (b i)) :
    PurePacking.realify (unitary b) * Matrix.diagonal (Sum.elim L (fun i => (L i)⁻¹)) *
      (PurePacking.realify (unitary b))ᵀ = A := by
  let R := PurePacking.realify (unitary b)
  let d := Sum.elim L (fun i => (L i)⁻¹)
  have eig (j : Idx n) : A *ᵥ cols b j = d j • cols b j := by
    cases j with
    | inl j => exact he j
    | inr j => exact jr_eigen A hp _ (lt_of_lt_of_le zero_lt_one (hL j)) (he j)
  have eq : A*R=R*Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    simpa only [R,Matrix.mul_apply,real_entry,Matrix.mulVec,dotProduct,
      Pi.smul_apply,smul_eq_mul,mul_comm (d j)] using congrFun (eig j) i
  change R*(Matrix.diagonal d)*Rᵀ = A
  rw [← eq,Matrix.mul_assoc,show R*Rᵀ=1 from real_orth b,Matrix.mul_one]
end
end BlochMessiah
end

section
open BosonicLearn BosonicResources BlochMessiah GaussianLearningKL
open QAlgorithms.Papers.Independent.Dependency50.P33 (State rankOne)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped Matrix
noncomputable section
theorem solution {n : ℕ} (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hW : W.PosDef)
    (hpure : let Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0
      W*Ω*W = (1/4:ℝ) • Ω) :
    ∃ ρ : State (Occupation (Fin n)), IsGaussianState ρ 0 W ∧ IsPure ρ := by
  let Ω := Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1 : Matrix (Fin n) (Fin n) ℝ) 0
  let A := (2:ℝ) • W
  have hA : A.PosDef := hW.smul (by norm_num)
  have hJ : J n = -Ω := by ext i j; cases i <;> cases j <;> simp [J,Ω]
  have h := hpure
  change W*Ω*W = (1/4:ℝ) • Ω at h
  have hsym : A * J n * A = J n := by norm_num [A,hJ,smul_smul,h]
  obtain ⟨b,L,hL,he⟩ := upper_basis hA hsym
  let D := BalancedSeed.diagCov (fun i => L i/2) (fun i => (L i)⁻¹/2)
  have heq : PurePacking.realify (unitary b) * D * (PurePacking.realify (unitary b))ᵀ = W := by
    have hh := eigen_factor A hsym b L hL he
    have hd : D = (1/2:ℝ) • Matrix.diagonal (Sum.elim L (fun i => (L i)⁻¹)) := by
      ext i j
      by_cases e : i=j
      · subst j; cases i <;> simp [D,BalancedSeed.diagCov, Matrix.smul_apply,div_eq_inv_mul]
      · simp [D,BalancedSeed.diagCov,e]
    rw [hd,Matrix.mul_smul,Matrix.smul_mul,hh]
    simp [A,smul_smul]
  obtain ⟨τ,hg⟩ := BalancedSeed.gaussian_product L hL
  have hdet : D.det=(1/4:ℝ)^n := by
    rw [show D=Matrix.diagonal (Sum.elim (fun i => L i/2) (fun i => (L i)⁻¹/2)) from rfl,
      Matrix.det_diagonal, Fintype.prod_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,← Finset.prod_mul_distrib]
    have hprod (i : Fin n) : L i/2 * ((L i)⁻¹/2) = 1/4 := by
      have h0 := lt_of_lt_of_le zero_lt_one (hL i)
      field_simp; ring
    simp [hprod]
  obtain ⟨ψ,hψ,hτ⟩ := (pure_iff_det τ 0 D hg).mpr hdet
  have hrot := PurePacking.rotate_gaussian τ ψ hψ hτ D hg (unitary b) (unitary_ok b)
  dsimp only at hrot
  rw [heq] at hrot
  exact ⟨_,hrot,⟨_,(by rw [LinearIsometry.norm_map]; exact hψ),rfl⟩⟩
end
end
