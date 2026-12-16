-- Prove2me | Definitions.hex_47.hex_b5.Def_Chemotaxis_HigherDim_Existence_ReflectedGaussian
-- name    : Chemotaxis_HigherDim_Existence_ReflectedGaussian
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:09:55.837884+00:00
-- url     : https://prove2.me/theorems/47b5f079-e3bd-59c1-a93e-23a82a2b5aed
-- title:
--   Frozen Gaussian Kernels in Full Space and a Half-Space
-- statement:
--   For $n>0$ and a coordinate $k$, let $R_kx=x-2x_ke_k$ be reflection in the plane $x_k=0$, and let $H_k=\{x\in\mathbb R^n\mid x_k\geq0\}$. The model domain is $\mathbb R^n$ in the interior and $H_k$ at the boundary. Writing $G_A$ for the Gaussian with frozen coefficient matrix $A$, the model kernel is
--   $$
--   K_A(t,\xi,\eta)=\begin{cases}G_A(t,\xi-\eta)&\text{in the interior},\\G_A(t,\xi-\eta)+G_A(t,\xi-R_k\eta)&\text{at the boundary}.\end{cases}
--   $$
--   The normal block condition is $A_{kk}=1$ and $A_{ki}=A_{ik}=0$ for every $i\ne k$. The bundle also defines $D_\xi^p\partial_t^qK_A$ for nonnegative integers $p$ and $q$, with reflection acting only on the source $\eta$.
--
--   Auxiliary facts establish that reflection is a volume-preserving linear isometry and an involution, that the coordinate plane is null, and that the reflected measurable half-space agrees almost everywhere with the complement of $H_k$. If $\det A>0$, the Gaussian is spatially smooth and time differentiable at positive times. With the normal block condition, the inverse has vanishing off-diagonal normal entries, and both its quadratic form and the Gaussian are invariant under reflection. Spatial second derivatives commute with translation. For elliptic $A$ with bounds $0<\lambda\leq\Lambda$ and $t>0$, the time slices of orders $q=0,1$ are spatially smooth, and their spatial derivatives are the corresponding translated Gaussian derivatives or sums of two such derivatives. For $\xi,\eta\in H_k$, one has $\|\xi-\eta\|\leq\|\xi-R_k\eta\|$.
--
--   These kernels provide the frozen models for the heat equation in interior and boundary charts. For elliptic $A$ with bounds $0<\lambda\leq\Lambda$ and the normal block condition in the boundary case, the model kernel is integrable in the source over the model domain and has unit mass for every $t>0$ and every $\xi\in\mathbb R^n$. In the boundary case, $\partial_{\xi_k}K_A(t,\xi,\eta)=0$ whenever $\xi_k=0$, for every $\eta\in\mathbb R^n$. The accompanying mass identities concern spatial differentiation, cancellation of integrated kernel derivatives, and second-order cancellation for the mass obtained by freezing coefficients at the source.
-- source:
--   Chemotaxis/HigherDim/Existence/ReflectedGaussian.lean, lines 21-1344, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_29.hex_ce.Def_Chemotaxis_HigherDim_Existence_MatrixGaussian
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff Matrix.Norms.Elementwise
namespace Chemotaxis.HigherDim.Existence
noncomputable section
/-- Reflection in the coordinate hyperplane perpendicular to `k`. -/
def coordinateReflection {n : ℕ} (k : Fin n) (x : E n) : E n :=
  x - (2 * x k) • EuclideanSpace.single k (1 : ℝ)
/-- The closed model half-space in the inward normal coordinate. -/
def coordinateHalfSpace {n : ℕ} (k : Fin n) : Set (E n) :=
  {x | 0 ≤ x k}
/-- The normal block condition produced by boundary normal coordinates. -/
def NormalMatrixBlock {n : ℕ} (k : Fin n) (A : KernelMatrix n) : Prop :=
  A k k = 1 ∧ ∀ i : Fin n, i ≠ k → A k i = 0 ∧ A i k = 0
/-- The reflected Neumann Gaussian for a frozen normal-block matrix. -/
def reflectedGaussian {n : ℕ} (k : Fin n) (A : KernelMatrix n)
    (t : ℝ) (ξ η : E n) : ℝ :=
  matrixGaussian A t (ξ - η) +
    matrixGaussian A t (ξ - coordinateReflection k η)
/-- The integration region of either an interior or a boundary chart. -/
def modelDomain {n : ℕ} (k : Fin n) (boundary : Bool) : Set (E n) :=
  if boundary = true then coordinateHalfSpace k else univ
/-- The full-space or reflected kernel, according to the chart kind. -/
def modelGaussian {n : ℕ} (k : Fin n) (boundary : Bool)
    (A : KernelMatrix n) (t : ℝ) (ξ η : E n) : ℝ :=
  if boundary = true then reflectedGaussian k A t ξ η
  else matrixGaussian A t (ξ - η)
/-- Mixed time and evaluation-variable derivatives of a model kernel. -/
def modelMixedJet {n : ℕ} (k : Fin n) (boundary : Bool)
    (p q : ℕ) (A : KernelMatrix n) (t : ℝ) (ξ η : E n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => E n) ℝ :=
  iteratedFDeriv ℝ p
    (fun z : E n =>
      iteratedDeriv q (fun s : ℝ => modelGaussian k boundary A s z η) t) ξ
/-- Reflection negates exactly the distinguished coordinate. -/
 theorem rg_reflect_apply {n : ℕ} (k i : Fin n) (x : E n) :
    coordinateReflection k x i = if i = k then -x i else x i := by
  by_cases hi : i = k
  · subst i
    (simp [coordinateReflection, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  · simp [coordinateReflection, PiLp.sub_apply, PiLp.smul_apply, hi, smul_eq_mul]
/-- Reflection applied twice is the identity. -/
 theorem rg_reflect_twice {n : ℕ} (k : Fin n) (x : E n) :
    coordinateReflection k (coordinateReflection k x) = x := by
  apply PiLp.ext
  intro i
  by_cases hi : i = k <;> simp [rg_reflect_apply, hi]
/-- The reflection is a real linear isometry, so it preserves Euclidean volume. -/
 def rgReflection {n : ℕ} (k : Fin n) : E n ≃ₗᵢ[ℝ] E n where
  toFun := coordinateReflection k
  invFun := coordinateReflection k
  left_inv := rg_reflect_twice k
  right_inv := rg_reflect_twice k
  map_add' x y := by
    apply PiLp.ext
    intro i
    (by_cases hi : i = k <;> simp [rg_reflect_apply, hi]; ring)
  map_smul' r x := by
    apply PiLp.ext
    intro i
    by_cases hi : i = k <;> simp [rg_reflect_apply, hi, smul_eq_mul]
  norm_map' x := by
    have he : ‖coordinateReflection k x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hk : i = k <;> simp [rg_reflect_apply, hk]
    exact le_antisymm
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.le)
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.ge)
/-- The coordinate boundary is a strict linear subspace and has volume zero. -/
 theorem rg_plane_null {n : ℕ} (k : Fin n) :
    volume {x : E n | x k = 0} = 0 := by
  let P : E n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  change volume (P.toLinearMap.ker : Set (E n)) = 0
  apply Measure.addHaar_submodule
  intro h
  have he : EuclideanSpace.single k (1 : ℝ) ∈ P.toLinearMap.ker := by
    rw [h]
    exact Submodule.mem_top
  change (EuclideanSpace.single k (1 : ℝ)) k = 0 at he
  simp at he
/-- The nonnegative coordinate half-space is measurable. -/
 theorem rg_half_measurable {n : ℕ} (k : Fin n) :
    MeasurableSet (coordinateHalfSpace k) := by
  let P : E n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  exact (isClosed_le continuous_const P.continuous).measurableSet
/-- Reflection sends the closed positive half-space to the closed negative
half-space, which agrees almost everywhere with the open complement. -/
 theorem rg_image_half_ae {n : ℕ} (k : Fin n) :
    (rgReflection k '' coordinateHalfSpace k : Set (E n)) =ᵐ[volume]
      (coordinateHalfSpace k)ᶜ := by
  have himage : rgReflection k '' coordinateHalfSpace k =
      {x : E n | x k ≤ 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change 0 ≤ y k at hy
      change coordinateReflection k y k ≤ 0
      rw [rg_reflect_apply, if_pos rfl]
      linarith
    · intro hx
      change x k ≤ 0 at hx
      refine ⟨coordinateReflection k x, ?_, rg_reflect_twice k x⟩
      change 0 ≤ coordinateReflection k x k
      rw [rg_reflect_apply, if_pos rfl]
      linarith
  have hn : ∀ᵐ x : E n ∂volume, x k ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using rg_plane_null k
  rw [himage]
  filter_upwards [hn] with x hx
  change (x k ≤ 0) = (¬ 0 ≤ x k)
  apply propext
  constructor
  · intro h
    exact not_le.mpr (lt_of_le_of_ne h hx)
  · intro h
    exact (lt_of_not_ge h).le
/-- At positive time, the Gaussian is smooth in its spatial argument. -/
 theorem rg_space_smooth {n : ℕ} {A : KernelMatrix n}
    (hdet : 0 < Matrix.det A) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (matrixGaussian A t) := by
  have hmap : ContDiff ℝ ∞ (fun z : E n => (A, (t, z))) := by fun_prop
  exact matrixGaussian_joint_contDiff.comp_contDiff hmap (fun _ => ⟨hdet, ht⟩)
/-- At positive time, the Gaussian is differentiable in its time argument. -/
 theorem rg_time_diff {n : ℕ} {A : KernelMatrix n}
    (hdet : 0 < Matrix.det A) {t : ℝ} (ht : 0 < t) (z : E n) :
    DifferentiableAt ℝ (fun s : ℝ => matrixGaussian A s z) t := by
  have hmap : ContDiff ℝ ∞ (fun s : ℝ => (A, (s, z))) := by fun_prop
  have h : ContDiffOn ℝ ∞ (fun s : ℝ => matrixGaussian A s z) (Ioi 0) :=
    matrixGaussian_joint_contDiff.comp hmap.contDiffOn (by
      intro s hs
      exact ⟨hdet, hs⟩)
  exact (h.contDiffAt (Ioi_mem_nhds ht)).differentiableAt (by simp)
/-- The normal row and column of the inverse have the same zero off-diagonal entries. -/
 theorem rg_inverse_normal {n : ℕ} (k : Fin n) {A : KernelMatrix n}
    (hdet : 0 < Matrix.det A) (hblock : NormalMatrixBlock k A) :
    ∀ i : Fin n, i ≠ k → A⁻¹ k i = 0 ∧ A⁻¹ i k = 0 := by
  have hunit : IsUnit (Matrix.det A) := isUnit_iff_ne_zero.mpr hdet.ne'
  have hleft := Matrix.mul_nonsing_inv A hunit
  have hright := Matrix.nonsing_inv_mul A hunit
  intro i hi
  have hr : (A * A⁻¹) k i = A⁻¹ k i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · rw [hblock.1, one_mul]
    · intro j hj hjk
      rw [(hblock.2 j hjk).1, zero_mul]
    · simp
  have hc : (A⁻¹ * A) i k = A⁻¹ i k := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · rw [hblock.1, mul_one]
    · intro j hj hjk
      rw [(hblock.2 j hjk).2, mul_zero]
    · simp
  rw [hleft] at hr
  rw [hright] at hc
  exact ⟨by simpa [Matrix.one_apply, hi.symm] using hr.symm,
    by simpa [Matrix.one_apply, hi] using hc.symm⟩
/-- The inverse quadratic form of a normal-block matrix is invariant under reflection. -/
 theorem rg_quad_reflect {n : ℕ} (k : Fin n) {A : KernelMatrix n}
    (hdet : 0 < Matrix.det A) (hblock : NormalMatrixBlock k A) (z : E n) :
    matrixQuadratic A⁻¹ (coordinateReflection k z) = matrixQuadratic A⁻¹ z := by
  unfold matrixQuadratic
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hik : i = k
  · subst i
    by_cases hjk : j = k
    · subst j
      simp [rg_reflect_apply]
    · simp [rg_reflect_apply, hjk, (rg_inverse_normal k hdet hblock j hjk).1]
  · by_cases hjk : j = k
    · subst j
      simp [rg_reflect_apply, hik, (rg_inverse_normal k hdet hblock i hik).2]
    · simp [rg_reflect_apply, hik, hjk]
/-- The frozen Gaussian is invariant under reflection of its displacement. -/
 theorem rg_gaussian_reflect {n : ℕ} (k : Fin n) {A : KernelMatrix n}
    (hdet : 0 < Matrix.det A) (hblock : NormalMatrixBlock k A) (t : ℝ) (z : E n) :
    matrixGaussian A t (coordinateReflection k z) = matrixGaussian A t z := by
  unfold matrixGaussian
  rw [rg_quad_reflect k hdet hblock]
/-- Translation commutes with two successive spatial Fréchet derivatives. -/
 theorem rg_hess_translate {n : ℕ} (g : E n → ℝ) (a x : E n) :
    fderiv ℝ (fderiv ℝ (fun z => g (z - a))) x =
      fderiv ℝ (fderiv ℝ g) (x - a) := by
  have he : fderiv ℝ (fun z => g (z - a)) =
      fun z => fderiv ℝ g (z - a) :=
    funext fun _ => fderiv_comp_sub a
  rw [he, fderiv_comp_sub]
/-- A time slice of order zero or one is spatially smooth. For order one,
use the frozen heat equation to express it as a finite sum of second jets. -/
 theorem rg_mixed_slice_smooth {n : ℕ} (hn : 0 < n)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    {A : KernelMatrix n} (hA : MatrixElliptic lam Λ A)
    {t : ℝ} (ht : 0 < t) (q : ℕ) (hq : q ≤ 1) :
    ContDiff ℝ ∞ (fun y : E n => iteratedDeriv q (fun s => matrixGaussian A s y) t) := by
  have hspace := rg_space_smooth (matrixElliptic_det_pos hlam hlamΛ hA) ht
  have hq' : q = 0 ∨ q = 1 := by omega
  rcases hq' with rfl | rfl
  · simpa only [iteratedDeriv_zero] using hspace
  · simp only [iteratedDeriv_one]
    have hD : ContDiff ℝ ∞ (fderiv ℝ (matrixGaussian A t)) :=
      hspace.fderiv_right (by simp)
    have hDD : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (matrixGaussian A t))) :=
      hD.fderiv_right (by simp)
    have he : (fun y : E n => deriv (fun s : ℝ => matrixGaussian A s y) t) =
        fun y => ∑ i, ∑ l, A i l *
          fderiv ℝ (fderiv ℝ (matrixGaussian A t)) y
            (EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single l (1 : ℝ)) :=
      funext (matrixGaussian_heat_equation hn hlam hlamΛ hA ht)
    rw [he]
    apply ContDiff.sum
    intro i hi
    apply ContDiff.sum
    intro l hl
    exact contDiff_const.mul ((hDD.clm_apply contDiff_const).clm_apply contDiff_const)
/-- A model mixed jet is one translated full-space jet or a sum of two
translated full-space jets. The reflection acts on the source only. -/
 theorem rg_model_jet {n : ℕ} (hn : 0 < n)
    (k : Fin n) (boundary : Bool) {lam Λ : ℝ}
    (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    {A : KernelMatrix n} (hA : MatrixElliptic lam Λ A)
    {t : ℝ} (ht : 0 < t) (p q : ℕ) (hq : q ≤ 1) (ξ η : E n) :
    modelMixedJet k boundary p q A t ξ η =
      if boundary = true then
        gaussianMixedJet p q A t (ξ - η) +
          gaussianMixedJet p q A t (ξ - coordinateReflection k η)
      else gaussianMixedJet p q A t (ξ - η) := by
  let f : E n → ℝ := fun y => iteratedDeriv q (fun s => matrixGaussian A s y) t
  have hf : ContDiff ℝ ∞ f := rg_mixed_slice_smooth hn hlam hlamΛ hA ht q hq
  have hdet := matrixElliptic_det_pos hlam hlamΛ hA
  cases boundary
  · change iteratedFDeriv ℝ p (fun z => f (z - η)) ξ =
      iteratedFDeriv ℝ p f (ξ - η)
    exact iteratedFDeriv_comp_sub p η ξ
  · let a := coordinateReflection k η
    have he : (fun z : E n =>
        iteratedDeriv q (fun s => modelGaussian k true A s z η) t) =
        (fun z => f (z - η)) + (fun z => f (z - a)) := by
      funext z
      have hq' : q = 0 ∨ q = 1 := by omega
      rcases hq' with h | h
      · subst q
        simp [f, a, modelGaussian, reflectedGaussian, iteratedDeriv_zero]
      · subst q
        simp only [f, iteratedDeriv_one]
        change deriv (fun s : ℝ => matrixGaussian A s (z - η) +
          matrixGaussian A s (z - a)) t =
          deriv (fun s : ℝ => matrixGaussian A s (z - η)) t +
            deriv (fun s : ℝ => matrixGaussian A s (z - a)) t
        exact deriv_fun_add (rg_time_diff hdet ht _) (rg_time_diff hdet ht _)
    have hfp : ContDiff ℝ p f := contDiff_infty.mp hf p
    have hs1 : ContDiff ℝ p (fun z : E n => f (z - η)) :=
      hfp.comp (contDiff_id.sub contDiff_const)
    have hs2 : ContDiff ℝ p (fun z : E n => f (z - a)) :=
      hfp.comp (contDiff_id.sub contDiff_const)
    unfold modelMixedJet
    (rw [he, iteratedFDeriv_add_apply hs1.contDiffAt hs2.contDiffAt,
      iteratedFDeriv_comp_sub p η ξ, iteratedFDeriv_comp_sub p a ξ]; rfl)
/-- P02: reflection increases the source distance when both points lie in the
closed model half-space. -/
theorem distance_le_reflected_distance {n : ℕ} (k : Fin n)
    {ξ η : E n} (hξ : ξ ∈ coordinateHalfSpace k)
    (hη : η ∈ coordinateHalfSpace k) :
    ‖ξ - η‖ ≤ ‖ξ - coordinateReflection k η‖ := by
  change 0 ≤ ξ k at hξ
  change 0 ≤ η k at hη
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hik : i = k
  · subst i
    (simp [PiLp.sub_apply, rg_reflect_apply];
      nlinarith only [mul_nonneg hξ hη])
  · simp [rg_reflect_apply, hik]
/-- P02: a frozen model kernel has unit mass. -/
theorem modelGaussian_mass {n : ℕ} (hn : 0 < n)
    (k : Fin n) (boundary : Bool)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    {A : KernelMatrix n} (hA : MatrixElliptic lam Λ A)
    (hblock : boundary = true → NormalMatrixBlock k A)
    {t : ℝ} (ht : 0 < t) (ξ : E n) :
    IntegrableOn (fun η => modelGaussian k boundary A t ξ η)
      (modelDomain k boundary) ∧
    (∫ η in modelDomain k boundary, modelGaussian k boundary A t ξ η) = 1 := by
  obtain ⟨hi, hm⟩ := matrixGaussian_mass hn hlam hlamΛ hA ht
  let f : E n → ℝ := fun η => matrixGaussian A t (ξ - η)
  have hf : Integrable f := hi.comp_sub_left ξ
  have hfm : (∫ η, f η) = 1 := by
    change (∫ η, matrixGaussian A t (ξ - η)) = 1
    rw [integral_sub_left_eq_self _ volume ξ]
    exact hm
  cases boundary
  · change IntegrableOn f univ ∧ (∫ η in univ, f η) = 1
    simpa only [integrableOn_univ, setIntegral_univ] using And.intro hf hfm
  · let S := coordinateHalfSpace k
    let R := rgReflection k
    have hR : Integrable (f ∘ R) :=
      (MeasureTheory.integrable_comp R f).mpr hf
    have hpart : (∫ η in S, f (R η)) = ∫ η in Sᶜ, f η := by
      calc
        _ = ∫ η in R '' S, f η :=
          (R.measurePreserving.setIntegral_image_emb
            R.toMeasurableEquiv.measurableEmbedding f S).symm
        _ = _ := setIntegral_congr_set (rg_image_half_ae k)
    change IntegrableOn (fun η => f η + f (R η)) S ∧
      (∫ η in S, f η + f (R η)) = 1
    have hR' : Integrable (fun η : E n => f (R η)) := hR
    refine ⟨hf.integrableOn.add hR'.integrableOn, ?_⟩
    calc
      _ = (∫ η in S, f η) + ∫ η in S, f (R η) :=
        integral_add hf.integrableOn hR'.integrableOn
      _ = 1 := by
        rw [hpart, integral_add_compl (rg_half_measurable k) hf, hfm]
/-- P02: the reflected kernel satisfies the homogeneous coordinate Neumann
condition at every boundary evaluation point. -/
theorem reflectedGaussian_neumann {n : ℕ} (_hn : 0 < n)
    (k : Fin n) {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    {A : KernelMatrix n} (hA : MatrixElliptic lam Λ A)
    (hblock : NormalMatrixBlock k A)
    {t : ℝ} (ht : 0 < t) {ξ : E n} (hξ : ξ k = 0) (η : E n) :
    fderiv ℝ (fun z => reflectedGaussian k A t z η) ξ
      (EuclideanSpace.single k (1 : ℝ)) = 0 := by
  let f : E n → ℝ := fun z => reflectedGaussian k A t z η
  let R := rgReflection k
  let e := EuclideanSpace.single k (1 : ℝ)
  let L : E n →L[ℝ] E n := R.toContinuousLinearEquiv.toContinuousLinearMap
  have hdet := matrixElliptic_det_pos hlam hlamΛ hA
  have hg := rg_space_smooth hdet ht
  have hf : ContDiff ℝ ∞ f := by
    unfold f reflectedGaussian
    exact (hg.comp (contDiff_id.sub contDiff_const)).add
      (hg.comp (contDiff_id.sub contDiff_const))
  have hfix : R ξ = ξ := by
    apply PiLp.ext
    intro i
    change coordinateReflection k ξ i = ξ i
    by_cases hi : i = k
    · subst i
      simp [rg_reflect_apply, hξ]
    · simp [rg_reflect_apply, hi]
  have he : R e = -e := by
    apply PiLp.ext
    intro i
    change coordinateReflection k e i = (-e) i
    by_cases hi : i = k <;>
      simp [rg_reflect_apply, hi, e]
  have hsym : f ∘ L = f := by
    funext z
    change matrixGaussian A t (R z - η) +
      matrixGaussian A t (R z - R η) =
        matrixGaussian A t (z - η) + matrixGaussian A t (z - R η)
    have h1 : R z - η = R (z - R η) := by
      rw [map_sub]
      change R z - η = R z - coordinateReflection k (coordinateReflection k η)
      rw [rg_reflect_twice]
    have h2 : R z - R η = R (z - η) := (map_sub R z η).symm
    rw [h1, h2]
    change matrixGaussian A t (coordinateReflection k (z - R η)) +
      matrixGaussian A t (coordinateReflection k (z - η)) = _
    rw [rg_gaussian_reflect k hdet hblock, rg_gaussian_reflect k hdet hblock, add_comm]
  have hfd : DifferentiableAt ℝ f (L ξ) := hf.differentiable (by simp) _
  have hcomp := (hfd.hasFDerivAt.comp ξ L.hasFDerivAt).fderiv
  rw [hsym] at hcomp
  have hap := congrArg (fun D : E n →L[ℝ] ℝ => D e) hcomp
  change fderiv ℝ f ξ e = fderiv ℝ f (R ξ) (R e) at hap
  rw [hfix, he, map_neg] at hap
  change fderiv ℝ f ξ e = 0
  linarith only [hap]
/-- P02: the model kernel satisfies the frozen heat equation. -/
theorem modelGaussian_heat_equation {n : ℕ} (hn : 0 < n)
    (k : Fin n) (boundary : Bool)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    {A : KernelMatrix n} (hA : MatrixElliptic lam Λ A)
    (hblock : boundary = true → NormalMatrixBlock k A)
    {t : ℝ} (ht : 0 < t) (ξ η : E n) :
    deriv (fun s : ℝ => modelGaussian k boundary A s ξ η) t =
      ∑ i, ∑ j, A i j *
        fderiv ℝ (fderiv ℝ (fun z => modelGaussian k boundary A t z η)) ξ
          (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) := by
  have hdet := matrixElliptic_det_pos hlam hlamΛ hA
  have hg := rg_space_smooth hdet ht
  cases boundary
  · change deriv (fun s : ℝ => matrixGaussian A s (ξ - η)) t =
      ∑ i, ∑ j, A i j *
        fderiv ℝ (fderiv ℝ (fun z => matrixGaussian A t (z - η))) ξ
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    simp only [rg_hess_translate]
    exact matrixGaussian_heat_equation hn hlam hlamΛ hA ht (ξ - η)
  · let a := coordinateReflection k η
    let f : E n → ℝ := fun z => matrixGaussian A t (z - η)
    let g : E n → ℝ := fun z => matrixGaussian A t (z - a)
    have hf : ContDiff ℝ ∞ f := hg.comp (contDiff_id.sub contDiff_const)
    have hg' : ContDiff ℝ ∞ g := hg.comp (contDiff_id.sub contDiff_const)
    have hDf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    have hDg : ContDiff ℝ ∞ (fderiv ℝ g) := hg'.fderiv_right (by simp)
    have hD : fderiv ℝ (fun z => f z + g z) =
        fderiv ℝ f + fderiv ℝ g := by
      funext z
      exact fderiv_fun_add (hf.differentiable (by simp) z)
        (hg'.differentiable (by simp) z)
    change deriv (fun s : ℝ => matrixGaussian A s (ξ - η) +
      matrixGaussian A s (ξ - a)) t =
      ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ (fun z => f z + g z)) ξ
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    rw [deriv_fun_add (rg_time_diff hdet ht _) (rg_time_diff hdet ht _),
      matrixGaussian_heat_equation hn hlam hlamΛ hA ht (ξ - η),
      matrixGaussian_heat_equation hn hlam hlamΛ hA ht (ξ - a), hD,
      fderiv_add (hDf.differentiable (by simp) ξ) (hDg.differentiable (by simp) ξ)]
    simp only [_root_.add_apply, f, g, rg_hess_translate,
      mul_add, Finset.sum_add_distrib]
/-- The mass of a kernel whose matrix is frozen at the source point. It is not
defined to be one and in general is not one. -/
def sourceFrozenMass {n : ℕ} (k : Fin n) (boundary : Bool)
    (A : E n → KernelMatrix n) (t : ℝ) (ξ : E n) : ℝ :=
  ∫ η in modelDomain k boundary, modelGaussian k boundary (A η) t ξ η
/-- An isotropic Gaussian is integrable for Euclidean volume, by the
one-dimensional Gaussian integral and the product-volume identity. -/
 theorem rg_mass_radial_integrable {n : ℕ} {d : ℝ} (hd : 0 < d) :
    Integrable (fun y : E n => Real.exp (-d * ‖y‖ ^ 2)) := by
  let F : (Fin n → ℝ) → ℝ := fun y => ∏ i, Real.exp (-d * (y i) ^ 2)
  have heq (y : E n) : Real.exp (-d * ‖y‖ ^ 2) = F (WithLp.ofLp y) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change Real.exp (-d * ∑ i, (y i) ^ 2) = ∏ i, Real.exp (-d * (y i) ^ 2)
    rw [Finset.mul_sum, Real.exp_sum]
  have hi : (∫ y : E n, Real.exp (-d * ‖y‖ ^ 2)) =
      ∏ i : Fin n, Real.sqrt (Real.pi / d) := by
    calc
      _ = ∫ y : E n, F (WithLp.ofLp y) := integral_congr_ae (ae_of_all _ heq)
      _ = ∫ y : Fin n → ℝ, F y :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp' F
      _ = _ := by
        unfold F
        rw [integral_fintype_prod_volume_eq_prod
          (ι := Fin n) (E := fun _ => ℝ) (fun _ x => Real.exp (-d * x ^ 2))]
        apply Finset.prod_congr rfl
        intro i hi
        exact integral_gaussian d
  apply Integrable.of_integral_ne_zero
  rw [hi]
  exact ne_of_gt (Finset.prod_pos fun _ _ => Real.sqrt_pos.2 (div_pos Real.pi_pos hd))
/-- The scalar time jet of a model kernel is smooth in the evaluation point. -/
 theorem rg_model_slice_smooth {n : ℕ} (hn : 0 < n)
    (k : Fin n) (boundary : Bool) {lam Λ : ℝ}
    (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    {A : KernelMatrix n} (hA : MatrixElliptic lam Λ A)
    {t : ℝ} (ht : 0 < t) (q : ℕ) (hq : q ≤ 1) (η : E n) :
    ContDiff ℝ ∞
      (fun z : E n => iteratedDeriv q (fun s => modelGaussian k boundary A s z η) t) := by
  let f : E n → ℝ := fun y => iteratedDeriv q (fun s => matrixGaussian A s y) t
  have hf : ContDiff ℝ ∞ f := rg_mixed_slice_smooth hn hlam hlamΛ hA ht q hq
  cases boundary
  · change ContDiff ℝ ∞ (fun z : E n => f (z - η))
    exact hf.comp (contDiff_id.sub contDiff_const)
  · let a := coordinateReflection k η
    have he : (fun z : E n =>
        iteratedDeriv q (fun s => modelGaussian k true A s z η) t) =
        (fun z => f (z - η)) + (fun z => f (z - a)) := by
      funext z
      have hq' : q = 0 ∨ q = 1 := by omega
      rcases hq' with rfl | rfl
      · simp [f, a, modelGaussian, reflectedGaussian, iteratedDeriv_zero]
      · simp only [f, iteratedDeriv_one]
        change deriv (fun s : ℝ => matrixGaussian A s (z - η) +
          matrixGaussian A s (z - a)) t =
          deriv (fun s : ℝ => matrixGaussian A s (z - η)) t +
            deriv (fun s : ℝ => matrixGaussian A s (z - a)) t
        have hd := matrixElliptic_det_pos hlam hlamΛ hA
        exact deriv_fun_add (rg_time_diff hd ht _) (rg_time_diff hd ht _)
    rw [he]
    exact (hf.comp (contDiff_id.sub contDiff_const)).add
      (hf.comp (contDiff_id.sub contDiff_const))
/-- At positive times the model kernel has its ordinary time derivative. -/
 theorem rg_model_time_hasDerivAt {n : ℕ} (k : Fin n) (boundary : Bool)
    {A : KernelMatrix n} (hdet : 0 < Matrix.det A)
    {t : ℝ} (ht : 0 < t) (x η : E n) :
    HasDerivAt (fun s => modelGaussian k boundary A s x η)
      (deriv (fun s => modelGaussian k boundary A s x η) t) t := by
  apply DifferentiableAt.hasDerivAt
  cases boundary
  · change DifferentiableAt ℝ (fun s => matrixGaussian A s (x - η)) t
    exact rg_time_diff hdet ht _
  · change DifferentiableAt ℝ (fun s =>
      matrixGaussian A s (x - η) + matrixGaussian A s (x - coordinateReflection k η)) t
    exact (rg_time_diff hdet ht _).add (rg_time_diff hdet ht _)
/-- Continuity of a translated Gaussian jet with a Lipschitz source matrix. -/
 theorem rg_source_term_cont {n : ℕ} (hn : 0 < n)
    {lam Λ L : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) (_hL : 0 ≤ L)
    (A : E n → KernelMatrix n) (hA : ∀ z, MatrixElliptic lam Λ (A z))
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (p q : ℕ) (hpq : p + 2 * q ≤ 3) {t : ℝ} (ht : 0 < t)
    (x : E n) (R : E n → E n) (hR : Continuous R) :
    Continuous (fun η => gaussianMixedJet p q (A η) t (x - R η)) := by
  obtain ⟨C, c, hC, hc, hdiff⟩ := gaussian_matrix_difference_majorant hn hlam hlamΛ
  let K := C * L * t ^ (-(n : ℝ) / 2 - (p : ℝ) / 2 - (q : ℝ))
  let J := fun η : E n => gaussianMixedJet p q (A η) t (x - R η)
  have hq : q ≤ 1 := by omega
  rw [continuous_iff_continuousAt]
  intro y
  let g := fun η : E n => gaussianMixedJet p q (A y) t (x - R η)
  have hg0 : Continuous (gaussianMixedJet p q (A y) t) := by
    unfold gaussianMixedJet
    exact (contDiff_infty.mp
      (rg_mixed_slice_smooth hn hlam hlamΛ (hA y) ht q hq) p).continuous_iteratedFDeriv'
  have hg : Continuous g := hg0.comp (continuous_const.sub hR)
  have hlim : Tendsto (fun η => ‖g η - g y‖) (𝓝 y) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hg.tendsto y)
  have hsmall : Tendsto (fun η : E n => K * ‖η - y‖) (𝓝 y) (𝓝 0) := by
    have hcc : Continuous (fun η : E n => K * ‖η - y‖) :=
      continuous_const.mul (continuous_id.sub continuous_const).norm
    simpa only [sub_self, norm_zero, mul_zero] using hcc.tendsto y
  change Tendsto J (𝓝 y) (𝓝 (J y))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [zero_add] using hsmall.add hlim)
  apply Eventually.of_forall
  intro η
  have hb : ‖J η - g η‖ ≤ K * ‖η - y‖ := by
    have hp : 0 ≤ t ^ (-(n : ℝ) / 2 - (p : ℝ) / 2 - (q : ℝ)) :=
      Real.rpow_nonneg ht.le _
    have he : Real.exp (-c * ‖x - R η‖ ^ 2 / t) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _)) ht.le
    change ‖gaussianMixedJet p q (A η) t (x - R η) -
      gaussianMixedJet p q (A y) t (x - R η)‖ ≤ _
    calc
      _ ≤ C * ‖A η - A y‖ *
          t ^ (-(n : ℝ) / 2 - (p : ℝ) / 2 - (q : ℝ)) *
          Real.exp (-c * ‖x - R η‖ ^ 2 / t) :=
        hdiff (A η) (A y) (hA η) (hA y) p q hpq t ht (x - R η)
      _ ≤ C * ‖A η - A y‖ *
          t ^ (-(n : ℝ) / 2 - (p : ℝ) / 2 - (q : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left he (mul_nonneg (mul_nonneg hC.le (norm_nonneg _)) hp)
      _ ≤ C * (L * ‖η - y‖) *
          t ^ (-(n : ℝ) / 2 - (p : ℝ) / 2 - (q : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLip η y) hC.le) hp)
          zero_le_one
      _ = _ := by dsimp only [K]; ring
  calc
    ‖J η - J y‖ = ‖(J η - g η) + (g η - g y)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ ‖J η - g η‖ + ‖g η - g y‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hb le_rfl
/-- Model jets are measurable in the source even though the matrix varies there. -/
 theorem rg_source_jet_cont {n : ℕ} (hn : 0 < n)
    (k : Fin n) (boundary : Bool) {lam Λ L : ℝ}
    (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) (hL : 0 ≤ L)
    (A : E n → KernelMatrix n) (hA : ∀ z, MatrixElliptic lam Λ (A z))
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    (p q : ℕ) (hpq : p + 2 * q ≤ 3) {t : ℝ} (ht : 0 < t) (x : E n) :
    Continuous (fun η => modelMixedJet k boundary p q (A η) t x η) := by
  have hq : q ≤ 1 := by omega
  have h1 := rg_source_term_cont hn hlam hlamΛ hL A hA hLip p q hpq ht x id continuous_id
  cases boundary
  · have he : (fun η => modelMixedJet k false p q (A η) t x η) =
        fun η => gaussianMixedJet p q (A η) t (x - η) :=
      funext fun η => by
        (rw [rg_model_jet hn k false hlam hlamΛ (hA η) ht p q hq x η]; rfl)
    rw [he]
    exact h1
  · have h2 := rg_source_term_cont hn hlam hlamΛ hL A hA hLip p q hpq ht x
      (rgReflection k) (rgReflection k).continuous
    have he : (fun η => modelMixedJet k true p q (A η) t x η) =
        fun η => gaussianMixedJet p q (A η) t (x - η) +
          gaussianMixedJet p q (A η) t (x - rgReflection k η) :=
      funext fun η => by
        (rw [rg_model_jet hn k true hlam hlamΛ (hA η) ht p q hq x η]; rfl)
    rw [he]
    exact h1.add h2
/-- A Gaussian centered at a nearby evaluation point is dominated by a fixed Gaussian. -/
 theorem rg_nearby_decay {n : ℕ} {c t s : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hs : s ∈ Ioo (t / 2) (2 * t)) {x z : E n}
    (hz : z ∈ Metric.ball x 1) (v : E n) :
    Real.exp (-c * ‖z - v‖ ^ 2 / s) ≤
      Real.exp (2 * (c / (4 * t))) * Real.exp (-(c / (4 * t)) * ‖x - v‖ ^ 2) := by
  let d := c / (4 * t)
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hs0 : 0 < s := (half_pos ht).trans hs.1
  have hz' : ‖x - z‖ ≤ 1 := by
    have hh := Metric.mem_ball.mp hz
    rw [dist_eq_norm, norm_sub_rev] at hh
    exact hh.le
  have hdist : ‖x - v‖ ≤ ‖x - z‖ + ‖z - v‖ := by
    simpa only [dist_eq_norm] using dist_triangle x z v
  have htri : ‖x - v‖ ≤ 1 + ‖z - v‖ :=
    hdist.trans (add_le_add hz' le_rfl)
  have hsq : ‖x - v‖ ^ 2 ≤ 2 + 2 * ‖z - v‖ ^ 2 := by
    have hh := (sq_le_sq₀ (norm_nonneg (x - v)) (by positivity : 0 ≤ 1 + ‖z - v‖)).mpr htri
    nlinarith only [hh, sq_nonneg (‖z - v‖ - 1)]
  have hdiv : ‖z - v‖ ^ 2 / (2 * t) ≤ ‖z - v‖ ^ 2 / s :=
    div_le_div_of_nonneg_left (sq_nonneg _) hs0 hs.2.le
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change -c * ‖z - v‖ ^ 2 / s ≤ 2 * d + -d * ‖x - v‖ ^ 2
  calc
    _ = -c * (‖z - v‖ ^ 2 / s) := by ring
    _ ≤ -c * (‖z - v‖ ^ 2 / (2 * t)) :=
      mul_le_mul_of_nonpos_left hdiv (neg_nonpos.mpr hc.le)
    _ = 2 * d - d * (2 + 2 * ‖z - v‖ ^ 2) := by dsimp only [d]; ring
    _ ≤ 2 * d - d * ‖x - v‖ ^ 2 :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hsq hd) _
    _ = _ := by ring
/-- A locally uniform, integrable majorant on both time and evaluation neighborhoods.
No restriction on the evaluation point relative to the reflecting plane is needed. -/
 theorem rg_source_local_bound {n : ℕ} (hn : 0 < n)
    (k : Fin n) (boundary : Bool) {lam Λ : ℝ}
    (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    (A : E n → KernelMatrix n) (hA : ∀ z, MatrixElliptic lam Λ (A z))
    (p q : ℕ) (hpq : p + 2 * q ≤ 3) {t : ℝ} (ht : 0 < t) (x : E n) :
    ∃ b : E n → ℝ, Integrable b ∧ ∀ s ∈ Ioo (t / 2) (2 * t),
      ∀ z ∈ Metric.ball x 1, ∀ η,
        ‖modelMixedJet k boundary p q (A η) s z η‖ ≤ b η := by
  obtain ⟨C, c, hC, hc, hmajor⟩ := gaussian_mixed_majorants hn hlam hlamΛ
  let d := c / (4 * t)
  let e : ℝ := -(n : ℝ) / 2 - (p : ℝ) / 2 - (q : ℝ)
  let K := C * (t / 2) ^ e * Real.exp (2 * d)
  let R := rgReflection k
  let g : E n → ℝ := fun η => Real.exp (-d * ‖x - η‖ ^ 2)
  have hd : 0 < d := by dsimp only [d]; positivity
  have he : e ≤ 0 := by
    dsimp only [e]
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hp0 : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
    have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
    linarith only [hn0, hp0, hq0]
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hg : Integrable g := (rg_mass_radial_integrable (n := n) hd).comp_sub_left x
  have hgR : Integrable (fun η => g (R η)) :=
    (MeasureTheory.integrable_comp R g).mpr hg
  refine ⟨fun η => K * (g η + g (R η)), (hg.add hgR).const_mul K, ?_⟩
  intro s hs z hz η
  have hs0 : 0 < s := (half_pos ht).trans hs.1
  have hq : q ≤ 1 := by omega
  have hpow : s ^ e ≤ (t / 2) ^ e :=
    Real.rpow_le_rpow_of_nonpos (half_pos ht) hs.1.le he
  have hterm (v : E n) : ‖gaussianMixedJet p q (A η) s (z - v)‖ ≤ K * g v := by
    have hm := (hmajor (A η) (hA η) p q hpq s hs0 (z - v)).2
    let D := fderiv ℝ (fun B : KernelMatrix n => gaussianMixedJet p q B s (z - v)) (A η)
    have hD : 0 ≤ ‖D‖ := by
      change 0 ≤ ContinuousLinearMap.opNorm D
      exact ContinuousLinearMap.opNorm_nonneg D
    calc
      _ ≤ C * s ^ e * Real.exp (-c * ‖z - v‖ ^ 2 / s) :=
        (le_add_of_nonneg_right hD).trans hm
      _ ≤ C * (t / 2) ^ e * (Real.exp (2 * d) * g v) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow hC.le)
          (rg_nearby_decay hc ht hs hz v) (Real.exp_pos _).le
          (mul_nonneg hC.le (Real.rpow_nonneg (half_pos ht).le _))
      _ = _ := by dsimp only [K]; ring
  rw [rg_model_jet hn k boundary hlam hlamΛ (hA η) hs0 p q hq z η]
  cases boundary
  · simp only [Bool.false_eq_true, if_false]
    exact (hterm η).trans (by
      rw [mul_add]
      exact le_add_of_nonneg_right (mul_nonneg hK (Real.exp_pos _).le))
  · simp only
    change ‖gaussianMixedJet p q (A η) s (z - η) +
      gaussianMixedJet p q (A η) s (z - R η)‖ ≤ _
    rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add (hterm η) (hterm (R η)))
/-- Iteration of dominated Fréchet differentiation in the multilinear jet spaces.
The currying isometry commutes with the Bochner integral at each induction step. -/
 theorem rg_integral_spatial {n : ℕ} (μ : Measure (E n))
    (F : E n → E n → ℝ) (hsmooth : ∀ η, ContDiff ℝ ∞ (fun x => F x η))
    (m : ℕ)
    (hint : ∀ j ≤ m, ∀ x,
      Integrable (fun η => iteratedFDeriv ℝ j (fun y => F y η) x) μ)
    (hdom : ∀ j ≤ m, ∀ x, ∃ b : E n → ℝ, Integrable b μ ∧
      ∀ᵐ η ∂μ, ∀ y ∈ Metric.ball x 1,
        ‖iteratedFDeriv ℝ j (fun z => F z η) y‖ ≤ b η) :
    ∀ x, iteratedFDeriv ℝ m (fun y => ∫ η, F y η ∂μ) x =
      ∫ η, iteratedFDeriv ℝ m (fun y => F y η) x ∂μ := by
  induction m with
  | zero =>
    intro x
    let L := (continuousMultilinearCurryFin0 ℝ (E n) ℝ).symm.toLinearIsometry
    change L (∫ η, F x η ∂μ) = ∫ η, L (F x η) ∂μ
    exact (L.integral_comp_comm (fun η => F x η)).symm
  | succ j ih =>
    have hj : j ≤ j + 1 := Nat.le_succ j
    have hprev := ih (fun i hi => hint i (hi.trans hj))
      (fun i hi => hdom i (hi.trans hj))
    have he : iteratedFDeriv ℝ j (fun y => ∫ η, F y η ∂μ) =
        fun y => ∫ η, iteratedFDeriv ℝ j (fun z => F z η) y ∂μ :=
      funext hprev
    intro x
    let Q := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E n) ℝ
    let D : E n → E n → (E n →L[ℝ] (E n [×j]→L[ℝ] ℝ)) :=
      fun y η => Q (iteratedFDeriv ℝ (j + 1) (fun z => F z η) y)
    obtain ⟨b, hb, hbound⟩ := hdom (j + 1) le_rfl x
    have hDer : HasFDerivAt (fun y => ∫ η, iteratedFDeriv ℝ j (fun z => F z η) y ∂μ)
        (∫ η, D x η ∂μ) x := by
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F' := D) (s := Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one)
      · exact Eventually.of_forall fun y => (hint j hj y).aestronglyMeasurable
      · exact hint j hj x
      · exact Q.continuous.comp_aestronglyMeasurable
          (hint (j + 1) le_rfl x).aestronglyMeasurable
      · filter_upwards [hbound] with η hη y hy
        change ‖Q (iteratedFDeriv ℝ (j + 1) (fun z => F z η) y)‖ ≤ b η
        rw [Q.norm_map]
        exact hη y hy
      · exact hb
      · apply Eventually.of_forall
        intro η y _
        have hjd : Differentiable ℝ (iteratedFDeriv ℝ j (fun z => F z η)) :=
          (contDiff_nat_iff_continuous_differentiable.mp
            (contDiff_infty.mp (hsmooth η) (j + 1))).2 j (Nat.lt_succ_self j)
        have hd := (hjd y).hasFDerivAt
        rw [fderiv_iteratedFDeriv] at hd
        exact hd
    have hDint : (∫ η, D x η ∂μ) =
        Q (∫ η, iteratedFDeriv ℝ (j + 1) (fun z => F z η) x ∂μ) :=
      Q.toLinearIsometry.integral_comp_comm _
    apply Q.injective
    calc
      _ = fderiv ℝ (iteratedFDeriv ℝ j (fun y => ∫ η, F y η ∂μ)) x := by
        (rw [fderiv_iteratedFDeriv]; rfl)
      _ = _ := by rw [he, hDer.fderiv, hDint]
/-- P07: differentiating the source-frozen mass is justified by Gaussian
majorants; the source matrix is not differentiated. -/
theorem sourceFrozenMass_derivative_formula {n : ℕ} (hn : 0 < n)
    (k : Fin n) (boundary : Bool)
    {lam Λ L : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) (hL : 0 ≤ L)
    (A : E n → KernelMatrix n)
    (hA : ∀ z, MatrixElliptic lam Λ (A z))
    (_hblock : boundary = true → ∀ z, NormalMatrixBlock k (A z))
    (hLip : ∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖)
    {p q : ℕ} (hpq : p + 2 * q ≤ 3) {t : ℝ} (ht : 0 < t) (ξ : E n) :
    IntegrableOn (fun η => modelMixedJet k boundary p q (A η) t ξ η)
      (modelDomain k boundary) ∧
    iteratedFDeriv ℝ p
        (fun z : E n =>
          iteratedDeriv q (fun s : ℝ => sourceFrozenMass k boundary A s z) t) ξ =
      ∫ η in modelDomain k boundary, modelMixedJet k boundary p q (A η) t ξ η := by
  have hq : q ≤ 1 := by omega
  let S := modelDomain k boundary
  let μ : Measure (E n) := volume.restrict S
  have hmid (s : ℝ) (hs : 0 < s) : s ∈ Ioo (s / 2) (2 * s) :=
    ⟨by linarith only [hs], by linarith only [hs]⟩
  have hcenter (x : E n) : x ∈ Metric.ball x 1 := Metric.mem_ball_self zero_lt_one
  have hcont (i j : ℕ) (hij : i + 2 * j ≤ 3) (s : ℝ) (hs : 0 < s) (x : E n) :
      Continuous (fun η => modelMixedJet k boundary i j (A η) s x η) :=
    rg_source_jet_cont hn k boundary hlam hlamΛ hL A hA hLip i j hij hs x
  have hint (i j : ℕ) (hij : i + 2 * j ≤ 3) (s : ℝ) (hs : 0 < s) (x : E n) :
      Integrable (fun η => modelMixedJet k boundary i j (A η) s x η) μ := by
    obtain ⟨b, hb, hbound⟩ :=
      rg_source_local_bound hn k boundary hlam hlamΛ A hA i j hij hs x
    have hb' : Integrable b μ := hb.integrableOn
    exact hb'.mono' (hcont i j hij s hs x).aestronglyMeasurable
      (Eventually.of_forall fun η => hbound s (hmid s hs) x (hcenter x) η)
  let L₀ := (continuousMultilinearCurryFin0 ℝ (E n) ℝ).toLinearIsometry.toContinuousLinearMap
  have hzero (j : ℕ) (s : ℝ) (x η : E n) :
      L₀ (modelMixedJet k boundary 0 j (A η) s x η) =
        iteratedDeriv j (fun r => modelGaussian k boundary (A η) r x η) s := by
    change (iteratedFDeriv ℝ 0 (fun z =>
      iteratedDeriv j (fun r => modelGaussian k boundary (A η) r z η) s) x) 0 = _
    rw [iteratedFDeriv_zero_apply]
  have hscalar (j : ℕ) (hj : j ≤ 1) (s : ℝ) (hs : 0 < s) (x : E n) :
      Integrable (fun η =>
        iteratedDeriv j (fun r => modelGaussian k boundary (A η) r x η) s) μ := by
    have hh := L₀.integrable_comp (hint 0 j (by omega) s hs x)
    simp only [hzero] at hh
    exact hh
  have htime (x : E n) :
      iteratedDeriv q (fun s => sourceFrozenMass k boundary A s x) t =
        ∫ η, iteratedDeriv q (fun s => modelGaussian k boundary (A η) s x η) t ∂μ := by
    have hq' : q = 0 ∨ q = 1 := by omega
    rcases hq' with rfl | rfl
    · rfl
    · simp only [iteratedDeriv_one]
      obtain ⟨b, hb, hbound⟩ := rg_source_local_bound hn k boundary hlam hlamΛ A hA
        0 1 (by norm_num) ht x
      let G : ℝ → E n → ℝ := fun s η => modelGaussian k boundary (A η) s x η
      let G' : ℝ → E n → ℝ := fun s η => deriv (fun r => G r η) s
      have hi (s : ℝ) (hs : 0 < s) : Integrable (G s) μ := by
        simpa only [iteratedDeriv_zero, G] using hscalar 0 (by norm_num) s hs x
      have hi' (s : ℝ) (hs : 0 < s) : Integrable (G' s) μ := by
        simpa only [iteratedDeriv_one, G', G] using hscalar 1 le_rfl s hs x
      have hd : HasDerivAt (fun s => ∫ η, G s η ∂μ)
          (∫ η, G' t η ∂μ) t := by
        apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F' := G') (s := Ioo (t / 2) (2 * t))
          (Ioo_mem_nhds (hmid t ht).1 (hmid t ht).2) ?_ (hi t ht)
          (hi' t ht).aestronglyMeasurable ?_ (hb.integrableOn : Integrable b μ) ?_).2
        · filter_upwards [Ioi_mem_nhds ht] with s hs
          exact (hi s hs).aestronglyMeasurable
        · apply Eventually.of_forall
          intro η s hs
          have hh := hbound s hs x (hcenter x) η
          unfold modelMixedJet at hh
          rw [norm_iteratedFDeriv_zero, iteratedDeriv_one] at hh
          exact hh
        · apply Eventually.of_forall
          intro η s hs
          exact rg_model_time_hasDerivAt k boundary
            (matrixElliptic_det_pos hlam hlamΛ (hA η))
            ((half_pos ht).trans hs.1) x η
      exact hd.deriv
  let F : E n → E n → ℝ := fun z η =>
    iteratedDeriv q (fun s => modelGaussian k boundary (A η) s z η) t
  have hF : ∀ η, ContDiff ℝ ∞ (fun z => F z η) :=
    fun η => rg_model_slice_smooth hn k boundary hlam hlamΛ (hA η) ht q hq η
  have hFi (i : ℕ) (hi : i ≤ p) (x : E n) :
      Integrable (fun η => iteratedFDeriv ℝ i (fun y => F y η) x) μ :=
    hint i q (by omega) t ht x
  have hFb (i : ℕ) (hi : i ≤ p) (x : E n) :
      ∃ b : E n → ℝ, Integrable b μ ∧ ∀ᵐ η ∂μ, ∀ y ∈ Metric.ball x 1,
        ‖iteratedFDeriv ℝ i (fun z => F z η) y‖ ≤ b η := by
    obtain ⟨b, hb, hbound⟩ :=
      rg_source_local_bound hn k boundary hlam hlamΛ A hA i q (by omega) ht x
    exact ⟨b, hb.integrableOn,
      Eventually.of_forall fun η y hy => hbound t (hmid t ht) y hy η⟩
  refine ⟨hint p q hpq t ht ξ, ?_⟩
  have he : (fun z => iteratedDeriv q (fun s => sourceFrozenMass k boundary A s z) t) =
      fun z => ∫ η, F z η ∂μ := funext htime
  rw [he]
  exact rg_integral_spatial μ F hF p hFi hFb ξ
/-- P07: derivatives of the mass of a genuinely frozen kernel vanish.
The matrix is held fixed throughout the differentiation. -/
theorem modelGaussian_derivative_mass_zero {n : ℕ} (hn : 0 < n)
    (k : Fin n) (boundary : Bool)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    {A : KernelMatrix n} (hA : MatrixElliptic lam Λ A)
    (hblock : boundary = true → NormalMatrixBlock k A)
    {p q : ℕ} (hpq0 : 0 < p + 2 * q) (hpq3 : p + 2 * q ≤ 3)
    {t : ℝ} (ht : 0 < t) (ξ : E n) :
    IntegrableOn (fun η => modelMixedJet k boundary p q A t ξ η)
      (modelDomain k boundary) ∧
    (∫ η in modelDomain k boundary, modelMixedJet k boundary p q A t ξ η) = 0 := by
  obtain ⟨hi, he⟩ := sourceFrozenMass_derivative_formula hn k boundary hlam hlamΛ
    (L := 0) le_rfl (fun _ => A) (fun _ => hA) (fun hb _ => hblock hb)
    (fun _ _ => by simp) (p := p) (q := q) hpq3 ht ξ
  refine ⟨hi, ?_⟩
  rw [← he]
  have hmass (s : ℝ) (hs : 0 < s) (z : E n) :
      sourceFrozenMass k boundary (fun _ => A) s z = 1 :=
    (modelGaussian_mass hn k boundary hlam hlamΛ hA hblock hs z).2
  have hq : q = 0 ∨ q = 1 := by omega
  rcases hq with rfl | rfl
  · have hp : p ≠ 0 := by omega
    simp only [iteratedDeriv_zero]
    change iteratedFDeriv ℝ p (sourceFrozenMass k boundary (fun _ => A) t) ξ = 0
    have hm : sourceFrozenMass k boundary (fun _ => A) t = fun _ : E n => (1 : ℝ) :=
      funext (hmass t ht)
    rw [hm]
    simp only [iteratedFDeriv_const_of_ne hp, Pi.zero_apply]
  · simp only [iteratedDeriv_one]
    have hm : (fun z : E n =>
        deriv (fun s : ℝ => sourceFrozenMass k boundary (fun _ => A) s z) t) =
        fun _ : E n => (0 : ℝ) := by
      funext z
      have heq : (fun s : ℝ => sourceFrozenMass k boundary (fun _ => A) s z) =ᶠ[𝓝 t]
          (fun _ => (1 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact hmass s hs z
      rw [heq.deriv_eq, deriv_const]
    rw [hm]
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply]
/-- An isotropic Gaussian is integrable for Euclidean volume, by the
one-dimensional Gaussian integral and the product-volume identity. -/
 theorem rg_radial_integrable {n : ℕ} {d : ℝ} (hd : 0 < d) :
    Integrable (fun y : E n => Real.exp (-d * ‖y‖ ^ 2)) := by
  let F : (Fin n → ℝ) → ℝ := fun y => ∏ i, Real.exp (-d * (y i) ^ 2)
  have heq (y : E n) : Real.exp (-d * ‖y‖ ^ 2) = F (WithLp.ofLp y) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change Real.exp (-d * ∑ i, (y i) ^ 2) = ∏ i, Real.exp (-d * (y i) ^ 2)
    rw [Finset.mul_sum, Real.exp_sum]
  have hi : (∫ y : E n, Real.exp (-d * ‖y‖ ^ 2)) =
      ∏ i : Fin n, Real.sqrt (Real.pi / d) := by
    calc
      _ = ∫ y : E n, F (WithLp.ofLp y) := integral_congr_ae (ae_of_all _ heq)
      _ = ∫ y : Fin n → ℝ, F y :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp' F
      _ = _ := by
        unfold F
        rw [integral_fintype_prod_volume_eq_prod
          (ι := Fin n) (E := fun _ => ℝ) (fun _ x => Real.exp (-d * x ^ 2))]
        apply Finset.prod_congr rfl
        intro i hi
        exact integral_gaussian d
  apply Integrable.of_integral_ne_zero
  rw [hi]
  exact ne_of_gt (Finset.prod_pos fun _ _ => Real.sqrt_pos.2 (div_pos Real.pi_pos hd))
/-- All real powers between zero and two can be absorbed into half the
Gaussian decay, with a constant independent of the exponent. -/
 theorem rg_weight_envelope {d r ρ : ℝ} (hd : 0 < d) (hr : 0 ≤ r)
    (hρ0 : 0 ≤ ρ) (hρ2 : ρ ≤ 2) :
    r ^ ρ * Real.exp (-(2 * d) * r ^ 2) ≤
      (1 + d⁻¹) * Real.exp (-d * r ^ 2) := by
  have hp : r ^ ρ ≤ 1 + r ^ 2 := by
    by_cases h : r ≤ 1
    · have h1 : r ^ ρ ≤ 1 := by
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_ge' hr h (le_refl (0 : ℝ)) hρ0
      linarith only [h1, sq_nonneg r]
    · have h1 : r ^ ρ ≤ r ^ 2 := by
        simpa only [Real.rpow_two] using
          Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge h)) hρ2
      linarith only [h1]
  have hu : 0 ≤ d * r ^ 2 := mul_nonneg hd.le (sq_nonneg r)
  have h1 : 1 ≤ Real.exp (d * r ^ 2) := Real.one_le_exp hu
  have h2 : d * r ^ 2 ≤ Real.exp (d * r ^ 2) := by
    linarith only [Real.add_one_le_exp (d * r ^ 2)]
  have h3 : r ^ 2 ≤ d⁻¹ * Real.exp (d * r ^ 2) := by
    calc
      r ^ 2 = d⁻¹ * (d * r ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hd.le)
  calc
    _ ≤ (1 + r ^ 2) * Real.exp (-(2 * d) * r ^ 2) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
    _ ≤ (Real.exp (d * r ^ 2) + d⁻¹ * Real.exp (d * r ^ 2)) *
        Real.exp (-(2 * d) * r ^ 2) :=
      mul_le_mul_of_nonneg_right (add_le_add h1 h3) (Real.exp_nonneg _)
    _ = (1 + d⁻¹) * (Real.exp (d * r ^ 2) *
        Real.exp (-(2 * d) * r ^ 2)) := by ring
    _ = _ := by
      have he : d * r ^ 2 + -(2 * d) * r ^ 2 = -d * r ^ 2 := by ring
      rw [← Real.exp_add, he]
/-- The radial envelope for a second-order jet difference after one Lipschitz gain. -/
 def rgCancelWeight {n : ℕ} (c t : ℝ) (z : E n) : ℝ :=
  t ^ (-(n : ℝ) / 2 - 1) * ‖z‖ * Real.exp (-c * ‖z‖ ^ 2 / t)
/-- The second-order cancellation envelope is nonnegative. -/
 theorem rg_cancel_weight_nonneg {n : ℕ} (c : ℝ) {t : ℝ}
    (ht : 0 < t) (z : E n) : 0 ≤ rgCancelWeight c t z := by
  unfold rgCancelWeight
  positivity
/-- Parabolic scaling gives the integral of the radial cancellation envelope
a uniform bound proportional to the inverse square root of time. -/
 theorem rg_cancel_weight_mass {n : ℕ} {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 < t →
      Integrable (rgCancelWeight (n := n) c t) ∧
      (∫ z : E n, rgCancelWeight c t z) ≤ K * t ^ (-(1 : ℝ) / 2) := by
  let d : ℝ := c / 2
  have hd : 0 < d := by dsimp only [d]; linarith only [hc]
  have hd2 : 2 * d = c := by dsimp only [d]; ring
  let g : E n → ℝ := fun y => ‖y‖ * Real.exp (-c * ‖y‖ ^ 2)
  have hgc : Continuous g := by
    dsimp only [g]
    fun_prop
  have hG : Integrable (fun y : E n => Real.exp (-d * ‖y‖ ^ 2)) :=
    rg_radial_integrable hd
  have hg : Integrable g := by
    refine (hG.const_mul (1 + d⁻¹)).mono' hgc.aestronglyMeasurable ?_
    refine ae_of_all _ fun y => ?_
    change ‖‖y‖ * Real.exp (-c * ‖y‖ ^ 2)‖ ≤
      (1 + d⁻¹) * Real.exp (-d * ‖y‖ ^ 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]
    simpa only [Real.rpow_one, hd2] using
      rg_weight_envelope (ρ := 1) hd (norm_nonneg y) (by norm_num) (by norm_num)
  let J : ℝ := ∫ y : E n, g y
  have hJ : 0 ≤ J := integral_nonneg fun y =>
    mul_nonneg (norm_nonneg y) (Real.exp_nonneg _)
  refine ⟨J + 1, by linarith only [hJ], ?_⟩
  intro t ht
  let s : ℝ := Real.sqrt t
  have hs : 0 < s := Real.sqrt_pos.2 ht
  have hs2 : s ^ 2 = t := Real.sq_sqrt ht.le
  let p : ℝ := -(n : ℝ) / 2 - 1
  let f := rgCancelWeight (n := n) c t
  have hscaled : (fun y : E n => f (s • y)) = fun y => (t ^ p * s) * g y := by
    funext y
    change t ^ p * ‖s • y‖ * Real.exp (-c * ‖s • y‖ ^ 2 / t) =
      (t ^ p * s) * (‖y‖ * Real.exp (-c * ‖y‖ ^ 2))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    have he : -c * (s * ‖y‖) ^ 2 / t = -c * ‖y‖ ^ 2 := by
      rw [mul_pow, hs2]
      field_simp [ht.ne']
    rw [he]
    ring
  have hgi : Integrable (fun y : E n => f (s • y)) := by
    rw [hscaled]
    exact hg.const_mul _
  have hfi : Integrable f :=
    (integrable_comp_smul_iff (volume : Measure (E n)) f hs.ne').mp hgi
  refine ⟨hfi, ?_⟩
  have hscale : (∫ y : E n, f (s • y)) = (s ^ n)⁻¹ * ∫ z : E n, f z := by
    simpa only [finrank_euclideanSpace_fin, smul_eq_mul] using
      Measure.integral_comp_smul_of_nonneg (volume : Measure (E n)) f s (hR := hs.le)
  have hpower : s ^ n * t ^ p * s = t ^ (-(1 : ℝ) / 2) := by
    dsimp only [s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_add ht,
      ← Real.rpow_add ht]
    congr 1
    dsimp only [p]
    ring
  change (∫ z : E n, f z) ≤ (J + 1) * t ^ (-(1 : ℝ) / 2)
  calc
    _ = s ^ n * (∫ y : E n, f (s • y)) := by
      rw [hscale, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hs.ne'), one_mul]
    _ = s ^ n * ((t ^ p * s) * J) := by
      rw [hscaled, integral_const_mul]
    _ = (s ^ n * t ^ p * s) * J := by ring
    _ = J * t ^ (-(1 : ℝ) / 2) := by rw [hpower, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht.le _)
/-- A matrix difference between the source and the evaluation point contributes
one displacement factor, also for the reflected displacement. -/
 theorem rg_cancel_pointwise {n : ℕ} (hn : 0 < n)
    (k : Fin n) (boundary : Bool) {lam Λ : ℝ}
    (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ L : ℝ, 0 ≤ L → ∀ A : E n → KernelMatrix n,
      (∀ z, MatrixElliptic lam Λ (A z)) →
      (∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) →
      ∀ p q : ℕ, p + 2 * q = 2 →
      ∀ t : ℝ, 0 < t →
      ∀ ξ ∈ modelDomain k boundary, ∀ η ∈ modelDomain k boundary,
        ‖modelMixedJet k boundary p q (A η) t ξ η -
          modelMixedJet k boundary p q (A ξ) t ξ η‖ ≤
          C * L * (rgCancelWeight c t (ξ - η) +
            rgCancelWeight c t (ξ - coordinateReflection k η)) := by
  obtain ⟨C, c, hC, hc, hD⟩ := gaussian_matrix_difference_majorant hn hlam hlamΛ
  refine ⟨C, c, hC, hc, ?_⟩
  intro L hL A hA hLip p q hpq t ht ξ hξ η hη
  have hpq3 : p + 2 * q ≤ 3 := by omega
  have hq : q ≤ 1 := by omega
  have hpqR : (p : ℝ) + 2 * (q : ℝ) = 2 := by exact_mod_cast hpq
  have hpow : -(n : ℝ) / 2 - (p : ℝ) / 2 - (q : ℝ) =
      -(n : ℝ) / 2 - 1 := by linarith only [hpqR]
  have hbound (z : E n) (hz : ‖ξ - η‖ ≤ ‖z‖) :
      ‖gaussianMixedJet p q (A η) t z - gaussianMixedJet p q (A ξ) t z‖ ≤
        C * L * rgCancelWeight c t z := by
    have hmat : ‖A η - A ξ‖ ≤ L * ‖z‖ := by
      calc
        _ ≤ L * ‖η - ξ‖ := hLip η ξ
        _ = L * ‖ξ - η‖ := by rw [norm_sub_rev η ξ]
        _ ≤ _ := mul_le_mul_of_nonneg_left hz hL
    have hb := hD (A η) (A ξ) (hA η) (hA ξ) p q hpq3 t ht z
    rw [hpow] at hb
    calc
      _ ≤ C * ‖A η - A ξ‖ * t ^ (-(n : ℝ) / 2 - 1) *
          Real.exp (-c * ‖z‖ ^ 2 / t) := hb
      _ ≤ C * (L * ‖z‖) * t ^ (-(n : ℝ) / 2 - 1) *
          Real.exp (-c * ‖z‖ ^ 2 / t) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmat hC.le)
            (Real.rpow_nonneg ht.le _)) (Real.exp_nonneg _)
      _ = _ := by unfold rgCancelWeight; ring
  have hfirst := hbound (ξ - η) le_rfl
  rw [rg_model_jet hn k boundary hlam hlamΛ (hA η) ht p q hq ξ η,
    rg_model_jet hn k boundary hlam hlamΛ (hA ξ) ht p q hq ξ η]
  by_cases hb : boundary = true
  · simp only [if_pos hb]
    have hξ' : ξ ∈ coordinateHalfSpace k := by
      simpa only [modelDomain, if_pos hb] using hξ
    have hη' : η ∈ coordinateHalfSpace k := by
      simpa only [modelDomain, if_pos hb] using hη
    have hsecond := hbound (ξ - coordinateReflection k η)
      (distance_le_reflected_distance k hξ' hη')
    rw [add_sub_add_comm]
    calc
      _ ≤ _ + _ := norm_add_le _ _
      _ ≤ C * L * rgCancelWeight c t (ξ - η) +
          C * L * rgCancelWeight c t (ξ - coordinateReflection k η) :=
        add_le_add hfirst hsecond
      _ = _ := by ring
  · simp only [if_neg hb]
    exact hfirst.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (rg_cancel_weight_nonneg c ht (ξ - coordinateReflection k η)))
      (mul_nonneg hC.le hL))
/-- The integral of the second-order jet difference is bounded by the two
translated radial envelopes, each with the same whole-space integral. -/
 theorem rg_cancel_difference_integral {n : ℕ} (hn : 0 < n)
    (k : Fin n) (boundary : Bool) {lam Λ : ℝ}
    (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ B : ℝ, 0 < B ∧
      ∀ L : ℝ, 0 ≤ L → ∀ A : E n → KernelMatrix n,
      (∀ z, MatrixElliptic lam Λ (A z)) →
      (∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) →
      ∀ p q : ℕ, p + 2 * q = 2 →
      ∀ t : ℝ, 0 < t → ∀ ξ ∈ modelDomain k boundary,
        ‖∫ η in modelDomain k boundary,
          modelMixedJet k boundary p q (A η) t ξ η -
            modelMixedJet k boundary p q (A ξ) t ξ η‖ ≤
          B * L * t ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C, c, hC, hc, hP⟩ := rg_cancel_pointwise hn k boundary hlam hlamΛ
  obtain ⟨K, hK, hW⟩ := rg_cancel_weight_mass (n := n) hc
  refine ⟨2 * C * K, by positivity, ?_⟩
  intro L hL A hA hLip p q hpq t ht ξ hξ
  obtain ⟨hWi, hWm⟩ := hW t ht
  let W := rgCancelWeight (n := n) c t
  let F : E n → ℝ := fun η => W (ξ - η)
  let R := rgReflection k
  let G : E n → ℝ := fun η => F (R η)
  have hF : Integrable F := hWi.comp_sub_left ξ
  have hFi : (∫ η, F η) ≤ K * t ^ (-(1 : ℝ) / 2) := by
    change (∫ η, W (ξ - η)) ≤ _
    rw [integral_sub_left_eq_self W volume ξ]
    exact hWm
  have hG : Integrable G := (MeasureTheory.integrable_comp R F).mpr hF
  have hGi : (∫ η, G η) ≤ K * t ^ (-(1 : ℝ) / 2) := by
    change (∫ η, F (R η)) ≤ _
    rw [MeasureTheory.integral_comp R F]
    exact hFi
  have hS : MeasurableSet (modelDomain k boundary) := by
    by_cases hb : boundary = true
    · simpa only [modelDomain, if_pos hb] using rg_half_measurable k
    · simp [modelDomain, hb]
  have hFG : Integrable (fun η => C * L * (F η + G η)) :=
    (hF.add hG).const_mul (C * L)
  have hFG0 (η : E n) : 0 ≤ C * L * (F η + G η) :=
    mul_nonneg (mul_nonneg hC.le hL)
      (add_nonneg (rg_cancel_weight_nonneg c ht (ξ - η))
        (rg_cancel_weight_nonneg c ht (ξ - R η)))
  calc
    _ ≤ ∫ η in modelDomain k boundary, C * L * (F η + G η) :=
      norm_integral_le_of_norm_le hFG.integrableOn
        (ae_restrict_of_forall_mem hS fun η hη =>
          hP L hL A hA hLip p q hpq t ht ξ hξ η hη)
    _ ≤ ∫ η, C * L * (F η + G η) :=
      setIntegral_le_integral hFG (ae_of_all _ hFG0)
    _ = C * L * ((∫ η, F η) + ∫ η, G η) := by
      rw [integral_const_mul, integral_add hF hG]
    _ ≤ C * L * (K * t ^ (-(1 : ℝ) / 2) + K * t ^ (-(1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hFi hGi) (mul_nonneg hC.le hL)
    _ = _ := by ring
/-- P07: comparing the source-frozen matrix with the matrix at the evaluation
point gains one spatial power. This is the residual mass cancellation estimate. -/
theorem sourceFrozenMass_second_order_cancellation {n : ℕ} (hn : 0 < n)
    (k : Fin n) (boundary : Bool)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ L : ℝ, 0 ≤ L →
      ∀ A : E n → KernelMatrix n,
      (∀ z, MatrixElliptic lam Λ (A z)) →
      (boundary = true → ∀ z, NormalMatrixBlock k (A z)) →
      (∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖) →
      ∀ t : ℝ, 0 < t →
      ∀ ξ ∈ modelDomain k boundary,
        ‖iteratedFDeriv ℝ 2 (sourceFrozenMass k boundary A t) ξ‖ +
          |deriv (fun s : ℝ => sourceFrozenMass k boundary A s ξ) t| ≤
            C * L * t ^ (-(1 : ℝ) / 2) := by
  obtain ⟨B, hB, hdiff⟩ := rg_cancel_difference_integral hn k boundary hlam hlamΛ
  refine ⟨2 * B, by positivity, ?_⟩
  intro L hL A hA hblock hLip t ht ξ hξ
  have hbound (p q : ℕ) (hpq : p + 2 * q = 2) :
      ‖iteratedFDeriv ℝ p
        (fun z : E n =>
          iteratedDeriv q (fun s : ℝ => sourceFrozenMass k boundary A s z) t) ξ‖ ≤
        B * L * t ^ (-(1 : ℝ) / 2) := by
    have hpq0 : 0 < p + 2 * q := by omega
    have hpq3 : p + 2 * q ≤ 3 := by omega
    obtain ⟨hi, he⟩ := sourceFrozenMass_derivative_formula hn k boundary hlam hlamΛ
      hL A hA hblock hLip (p := p) (q := q) hpq3 ht ξ
    obtain ⟨hi0, he0⟩ := modelGaussian_derivative_mass_zero hn k boundary hlam hlamΛ
      (hA ξ) (fun hb => hblock hb ξ) (p := p) (q := q) hpq0 hpq3 ht ξ
    have hsub :
        (∫ η in modelDomain k boundary, modelMixedJet k boundary p q (A η) t ξ η) =
        ∫ η in modelDomain k boundary,
          modelMixedJet k boundary p q (A η) t ξ η -
            modelMixedJet k boundary p q (A ξ) t ξ η := by
      rw [integral_sub hi hi0, he0, sub_zero]
    rw [he, hsub]
    exact hdiff L hL A hA hLip p q hpq t ht ξ hξ
  have hspace := hbound 2 0 (by norm_num)
  have htime := hbound 0 1 (by norm_num)
  simp only [iteratedDeriv_zero] at hspace
  simp only [iteratedDeriv_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at htime
  calc
    _ ≤ B * L * t ^ (-(1 : ℝ) / 2) + B * L * t ^ (-(1 : ℝ) / 2) :=
      add_le_add hspace htime
    _ = _ := by ring
end
end Chemotaxis.HigherDim.Existence
end


