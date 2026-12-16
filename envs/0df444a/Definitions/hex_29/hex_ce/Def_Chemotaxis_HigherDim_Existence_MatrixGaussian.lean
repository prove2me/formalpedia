-- Prove2me | Definitions.hex_29.hex_ce.Def_Chemotaxis_HigherDim_Existence_MatrixGaussian
-- name    : Chemotaxis_HigherDim_Existence_MatrixGaussian
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:03:53.544854+00:00
-- url     : https://prove2.me/theorems/29ce5809-8a62-564b-9239-08e9053f2c1c
-- title:
--   Constant-Coefficient Matrix Gaussian and Its Mixed Derivatives
-- statement:
--   For a real $n\times n$ matrix $A$, the quadratic form is $z^{\mathsf T}Az$. Ellipticity with bounds $\lambda$ and $\Lambda$ means that $A=A^{\mathsf T}$ and $\lambda\lVert z\rVert^2\le z^{\mathsf T}Az\le\Lambda\lVert z\rVert^2$ for every $z\in\mathbb R^n$. The definitions introduce the Gaussian and its mixed derivatives
--
--   $$
--   \begin{aligned}
--   G_A(t,z)&=(4\pi t)^{-n/2}(\det A)^{-1/2}\exp\!\left(-\frac{z^{\mathsf T}A^{-1}z}{4t}\right),\\
--   &\nabla_z^k\partial_t^jG_A(t,z),\qquad k,j\in\mathbb N.
--   \end{aligned}
--   $$
--
--   Derivatives in the matrix variable are measured in operator norm. Auxiliary facts include positivity of $\det A$ under ellipticity with $0<\lambda\le\Lambda$ and joint smoothness of the Gaussian on the open locus $\det A>0$ and $t>0$. For $n>0$, $0<\lambda\le\Lambda$, elliptic $A$ and $t>0$, the Gaussian is integrable over $\mathbb R^n$ with mass one and satisfies $\partial_tG_A=\sum_{i,j=1}^n A_{ij}\partial_{z_i}\partial_{z_j}G_A$ at every $z\in\mathbb R^n$. The bundle also includes parabolic scaling, majorants for mixed derivatives and a majorant for differences as the elliptic matrix varies.
--
--   This Gaussian is the normalized whole-space kernel for the frozen diffusion operator. The majorants control its mixed derivatives and their variation with the frozen coefficients.
-- source:
--   Chemotaxis/HigherDim/Existence/MatrixGaussian.lean, lines 26-1518, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_89.hex_de.Def_Chemotaxis_HigherDim_Existence_Base
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff Matrix.Norms.Elementwise
namespace Chemotaxis.HigherDim.Existence
noncomputable section
/-- Real square matrices acting on the ambient Euclidean coordinates. -/
abbrev KernelMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
/-- The operator norm on continuous linear maps out of matrices, supplied explicitly
because the matrix topology is not reducibly the elementwise-norm topology. -/
instance kernelMatrixCLMNorm {n : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] : Norm (KernelMatrix n →L[ℝ] G) :=
  ContinuousLinearMap.hasOpNorm
/-- The quadratic form associated with a real matrix. -/
def matrixQuadratic {n : ℕ} (A : KernelMatrix n) (z : E n) : ℝ :=
  ∑ i, ∑ j, z i * A i j * z j
/-- Symmetry and two specified Euclidean ellipticity bounds. -/
def MatrixElliptic {n : ℕ} (lam Λ : ℝ) (A : KernelMatrix n) : Prop :=
  A.transpose = A ∧
    ∀ z : E n,
      lam * ‖z‖ ^ 2 ≤ matrixQuadratic A z ∧
      matrixQuadratic A z ≤ Λ * ‖z‖ ^ 2
/-- The constant-coefficient Gaussian. Assertions concerning it use positive time
and positive-definite matrices. -/
def matrixGaussian {n : ℕ} (A : KernelMatrix n) (t : ℝ) (z : E n) : ℝ :=
  (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
    (Matrix.det A) ^ (-(1 : ℝ) / 2) *
    Real.exp (-matrixQuadratic A⁻¹ z / (4 * t))
/-- The spatial `k`-jet of the `j`-th time derivative of the Gaussian. -/
def gaussianMixedJet {n : ℕ} (k j : ℕ) (A : KernelMatrix n)
    (t : ℝ) (z : E n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => E n) ℝ :=
  iteratedFDeriv ℝ k
    (fun y : E n => iteratedDeriv j (fun s : ℝ => matrixGaussian A s y) t) z
/-- P01: positive ellipticity implies a positive determinant. -/
theorem matrixElliptic_det_pos {n : ℕ} {lam Λ : ℝ}
    (hlam : 0 < lam) (_hlamΛ : lam ≤ Λ) {A : KernelMatrix n}
    (hA : MatrixElliptic lam Λ A) :
    0 < Matrix.det A := by
  have hpA : A.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · rw [Matrix.IsHermitian]
      ext i j
      have hij := congrArg (fun M : KernelMatrix n => M i j) hA.1
      simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial] using hij
    · intro x hx
      let z : E n := WithLp.toLp 2 x
      have hz : z ≠ 0 := by
        intro he
        apply hx
        funext i
        have hi := congrArg (fun w : E n => w i) he
        change x i = 0 at hi
        exact hi
      have hp : 0 < matrixQuadratic A z :=
        lt_of_lt_of_le (mul_pos hlam (pow_pos (norm_pos_iff.mpr hz) 2)) (hA.2 z).1
      simpa only [matrixQuadratic, z, PiLp.toLp_apply, dotProduct, Matrix.mulVec,
        star_trivial, Finset.mul_sum, mul_assoc] using hp
  exact hpA.det_pos
/-- The determinant of a matrix-valued family with smooth entries is smooth,
by its finite Leibniz expansion. -/
 theorem gaussian_det_of_entries_contDiff {D : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ} {F : D → KernelMatrix n}
    (h : ∀ i j, ContDiff ℝ ∞ (fun x => F x i j)) :
    ContDiff ℝ ∞ (fun x => Matrix.det (F x)) := by
  simp only [Matrix.det_apply']
  apply ContDiff.sum
  intro σ hσ
  apply contDiff_const.mul
  apply contDiff_prod
  intro i hi
  exact h (σ i) i
/-- P01: the explicit formula is smooth wherever its time and determinant
arguments are positive. -/
theorem matrixGaussian_joint_contDiff {n : ℕ} :
    ContDiffOn ℝ ∞
      (fun q : KernelMatrix n × (ℝ × E n) =>
        matrixGaussian q.1 q.2.1 q.2.2)
      {q | 0 < Matrix.det q.1 ∧ 0 < q.2.1} := by
  intro q hq
  change 0 < Matrix.det q.1 ∧ 0 < q.2.1 at hq
  let Q := KernelMatrix n × (ℝ × E n)
  have ht : 0 < q.2.1 := hq.2
  have hM : ∀ i j : Fin n, ContDiff ℝ ∞ (fun p : Q => p.1 i j) := by
    intro i j
    have h : ContDiff ℝ ∞ (fun A : KernelMatrix n => A i j) :=
      contDiff_apply_apply ℝ ℝ i j
    exact h.comp contDiff_fst
  have hd : ContDiff ℝ ∞ (fun p : Q => Matrix.det p.1) :=
    gaussian_det_of_entries_contDiff hM
  have hAdj : ∀ i j : Fin n, ContDiff ℝ ∞ (fun p : Q => p.1.adjugate i j) := by
    intro i j
    simp only [Matrix.adjugate_apply]
    apply gaussian_det_of_entries_contDiff
    intro k l
    by_cases hk : k = j
    · simp only [Matrix.updateRow_apply, if_pos hk]
      exact contDiff_const
    · simp only [Matrix.updateRow_apply, if_neg hk]
      exact hM k l
  have hR : ∀ i j : Fin n, ContDiffAt ℝ ∞ (fun p : Q => (p.1⁻¹) i j) q := by
    intro i j
    have hsimpa := (hd.contDiffAt.inv hq.1.ne').mul (hAdj i j).contDiffAt
    first
      | exact hsimpa
      | (have hsimpa := hsimpa;
         simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,
                    smul_eq_mul] at hsimpa ⊢; exact hsimpa)
  have hvec : ContDiff ℝ ∞ (fun p : Q => p.2.2) := by fun_prop
  have hZ : ∀ i : Fin n, ContDiff ℝ ∞ (fun p : Q => p.2.2 i) := by
    intro i
    let L : E n →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n => ℝ) i
    exact L.contDiff.comp hvec
  have hQ : ContDiffAt ℝ ∞ (fun p : Q => matrixQuadratic (p.1⁻¹) p.2.2) q := by
    unfold matrixQuadratic
    apply ContDiffAt.sum
    intro i hi
    apply ContDiffAt.sum
    intro j hj
    exact ((hZ i).contDiffAt.mul (hR i j)).mul (hZ j).contDiffAt
  have hT : ContDiff ℝ ∞ (fun p : Q => 4 * Real.pi * p.2.1) := by fun_prop
  have h4t : ContDiff ℝ ∞ (fun p : Q => 4 * p.2.1) := by fun_prop
  have hpos : 0 < 4 * Real.pi * q.2.1 := by positivity
  have hden : 4 * q.2.1 ≠ 0 := by positivity
  have hpT : ContDiffAt ℝ ∞
      (fun p : Q => (4 * Real.pi * p.2.1) ^ (-(n : ℝ) / 2)) q :=
    hT.contDiffAt.rpow_const_of_ne hpos.ne'
  have hpD : ContDiffAt ℝ ∞
      (fun p : Q => (Matrix.det p.1) ^ (-(1 : ℝ) / 2)) q :=
    hd.contDiffAt.rpow_const_of_ne hq.1.ne'
  have he : ContDiffAt ℝ ∞
      (fun p : Q => Real.exp (-matrixQuadratic (p.1⁻¹) p.2.2 / (4 * p.2.1))) q :=
    (hQ.neg.div h4t.contDiffAt hden).exp
  exact ((hpT.mul hpD).mul he).contDiffWithinAt
/-- The ellipticity inequality is precisely the positive-definite matrix criterion
on the underlying coordinate vectors. -/
 theorem mg_posDef {n : ℕ} {lam Λ : ℝ} {A : KernelMatrix n}
    (hlam : 0 < lam) (hA : MatrixElliptic lam Λ A) : A.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [Matrix.IsHermitian]
    ext i j
    have hij := congrArg (fun M : KernelMatrix n => M i j) hA.1
    simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial] using hij
  · intro x hx
    let z : E n := WithLp.toLp 2 x
    have hz : z ≠ 0 := by
      intro he
      apply hx
      funext i
      have hi := congrArg (fun w : E n => w i) he
      change x i = 0 at hi
      exact hi
    have hp : 0 < matrixQuadratic A z :=
      lt_of_lt_of_le (mul_pos hlam (pow_pos (norm_pos_iff.mpr hz) 2)) (hA.2 z).1
    simpa only [matrixQuadratic, z, PiLp.toLp_apply, dotProduct, Matrix.mulVec,
      star_trivial, Finset.mul_sum, mul_assoc] using hp
/-- The quadratic form in Euclidean coordinates is diagonal in an orthonormal
eigenbasis of a Hermitian real matrix. -/
 theorem mg_quadratic_eigenbasis {n : ℕ} {B : KernelMatrix n}
    (hB : B.IsHermitian) (z : E n) :
    matrixQuadratic B z =
      ∑ i, hB.eigenvalues i * (hB.eigenvectorBasis.repr z i) ^ 2 := by
  let b := hB.eigenvectorBasis
  let d := hB.eigenvalues
  let L : E n →ₗ[ℝ] E n := Matrix.toEuclideanLin B
  have hL (j : Fin n) : L (b j) = d j • b j := by
    apply PiLp.ext
    intro i
    exact congrFun (hB.mulVec_eigenvectorBasis j) i
  have hLz : L z = ∑ i, (b.repr z i * d i) • b i := by
    calc
      L z = L (∑ i, b.repr z i • b i) := congrArg L (b.sum_repr z).symm
      _ = _ := by simp only [map_sum, map_smul, hL, smul_smul]
  calc
    matrixQuadratic B z = inner ℝ z (L z) := by
      rw [matrixQuadratic, PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Real.inner_apply, L, Matrix.toLpLin_apply, PiLp.toLp_apply,
        Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      rw [hLz, inner_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [real_inner_smul_right, real_inner_comm (b i) z, ← b.repr_apply_apply]
      change b.repr z i * d i * b.repr z i = d i * (b.repr z i) ^ 2
      ring
/-- P01: normalization of the matrix Gaussian with respect to Euclidean volume. -/
theorem matrixGaussian_mass {n : ℕ} (_hn : 0 < n)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    {A : KernelMatrix n} (hA : MatrixElliptic lam Λ A)
    {t : ℝ} (ht : 0 < t) :
    Integrable (matrixGaussian A t) ∧
      (∫ z : E n, matrixGaussian A t z) = 1 := by
  let B : KernelMatrix n := A⁻¹
  have hpB : B.PosDef := (mg_posDef hlam hA).inv
  let b := hpB.isHermitian.eigenvectorBasis
  let d := hpB.isHermitian.eigenvalues
  have hd (i : Fin n) : 0 < d i := hpB.eigenvalues_pos i
  have hdet : 0 < Matrix.det A := matrixElliptic_det_pos hlam hlamΛ hA
  have hprod : (∏ i, d i) = (Matrix.det A)⁻¹ := by
    calc
      (∏ i, d i) = Matrix.det B := by
        exact hpB.isHermitian.det_eq_prod_eigenvalues.symm
      _ = _ := by simp only [B, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  let F : (Fin n → ℝ) → ℝ := fun y =>
    ∏ i, Real.exp (-(d i / (4 * t)) * (y i) ^ 2)
  let G : E n → ℝ := fun y => F (WithLp.ofLp y)
  have hpoint (z : E n) :
      Real.exp (-matrixQuadratic B z / (4 * t)) = G (b.repr z) := by
    rw [mg_quadratic_eigenbasis hpB.isHermitian]
    change Real.exp (-(∑ i, d i * (b.repr z i) ^ 2) / (4 * t)) =
      ∏ i, Real.exp (-(d i / (4 * t)) * (b.repr z i) ^ 2)
    rw [← Real.exp_sum]
    congr 1
    rw [div_eq_mul_inv, ← Finset.sum_neg_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hint :
      (∫ z : E n, Real.exp (-matrixQuadratic B z / (4 * t))) =
        ∏ i, Real.sqrt (Real.pi / (d i / (4 * t))) := by
    calc
      _ = ∫ z : E n, G (b.repr z) := integral_congr_ae (ae_of_all _ hpoint)
      _ = ∫ y : E n, G y :=
        b.measurePreserving_measurableEquiv.integral_comp' G
      _ = ∫ y : Fin n → ℝ, F y :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp' F
      _ = _ := by
        unfold F
        rw [integral_fintype_prod_volume_eq_prod
          (ι := Fin n) (E := fun _ => ℝ)
          (fun i x => Real.exp (-(d i / (4 * t)) * x ^ 2))]
        apply Finset.prod_congr rfl
        intro i hi
        exact integral_gaussian (d i / (4 * t))
  let D : ℝ := 4 * Real.pi * t
  have hD : 0 < D := by dsimp [D]; positivity
  have hratio (i : Fin n) : Real.pi / (d i / (4 * t)) = D / d i := by
    dsimp [D]
    field_simp [(hd i).ne', ht.ne']
  have hint' :
      (∫ z : E n, Real.exp (-matrixQuadratic B z / (4 * t))) =
        D ^ ((n : ℝ) / 2) * (Matrix.det A) ^ (1 / 2 : ℝ) := by
    rw [hint]
    simp_rw [hratio, Real.sqrt_eq_rpow]
    rw [Real.finsetProd_rpow _ _ (fun i _ => (div_pos hD (hd i)).le),
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hprod, div_inv_eq_mul, Real.mul_rpow (pow_nonneg hD.le _) hdet.le]
    have he : (n : ℝ) * (1 / 2 : ℝ) = (n : ℝ) / 2 := by ring
    rw [← Real.rpow_natCast_mul hD.le, he]
  have hmass : (∫ z : E n, matrixGaussian A t z) = 1 := by
    change (∫ z : E n, D ^ (-(n : ℝ) / 2) *
      (Matrix.det A) ^ (-(1 : ℝ) / 2) *
        Real.exp (-matrixQuadratic B z / (4 * t))) = 1
    rw [integral_const_mul, hint']
    have h₁ : -(n : ℝ) / 2 = -((n : ℝ) / 2) := by ring
    have h₂ : -(1 : ℝ) / 2 = -(1 / 2 : ℝ) := by ring
    rw [h₁, h₂, Real.rpow_neg hD.le, Real.rpow_neg hdet.le]
    field_simp [(Real.rpow_pos_of_pos hD ((n : ℝ) / 2)).ne',
      (Real.rpow_pos_of_pos hdet (1 / 2 : ℝ)).ne']
  exact ⟨Integrable.of_integral_ne_zero (by rw [hmass]; norm_num), hmass⟩
/-- P01: the Gaussian solves the frozen constant-coefficient heat equation. -/
theorem matrixGaussian_heat_equation {n : ℕ} (_hn : 0 < n)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    {A : KernelMatrix n} (hA : MatrixElliptic lam Λ A)
    {t : ℝ} (ht : 0 < t) (z : E n) :
    deriv (fun s : ℝ => matrixGaussian A s z) t =
      ∑ i, ∑ j, A i j *
        fderiv ℝ (fderiv ℝ (matrixGaussian A t)) z
          (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ)) := by
  let B : KernelMatrix n := A⁻¹
  let g : E n → ℝ := matrixGaussian A t
  let P : Fin n → E n →L[ℝ] ℝ := fun i => EuclideanSpace.proj (𝕜 := ℝ) i
  let R : Fin n → E n →L[ℝ] ℝ := fun i => ∑ j, B i j • P j
  let e : Fin n → E n := fun i => EuclideanSpace.single i (1 : ℝ)
  let K : ℝ := (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
    (Matrix.det A) ^ (-(1 : ℝ) / 2)
  let a : ℝ := -(4 * t)⁻¹
  let c : ℝ := -(2 * t)⁻¹
  have ht0 : t ≠ 0 := ht.ne'
  have hB : B.transpose = B := by
    dsimp [B]
    rw [Matrix.transpose_nonsing_inv, hA.1]
  have hsym (i j : Fin n) : B i j = B j i :=
    congrArg (fun M : KernelMatrix n => M j i) hB
  have hAB : A * B = 1 :=
    Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr
      (matrixElliptic_det_pos hlam hlamΛ hA).ne')
  have hR (i : Fin n) (y : E n) : R i y = ∑ j, B i j * y j := by
    simp only [R, P, _root_.sum_apply, _root_.smul_apply,
      smul_eq_mul, EuclideanSpace.coe_proj]
  have hQ (y : E n) : matrixQuadratic B y = ∑ i, y i * R i y := by
    simp only [matrixQuadratic, hR, Finset.mul_sum, mul_assoc]
  have he (i j : Fin n) : P j (e i) = if j = i then 1 else 0 := by
    simp [P, e, PiLp.single_apply]
  have hRe (i j : Fin n) : R j (e i) = B j i := by
    simp [hR, e, PiLp.single_apply, mul_ite]
  have hq (y : E n) : HasFDerivAt (matrixQuadratic B)
      (∑ i, (y i • R i + (R i y) • P i)) y := by
    rw [funext hQ]
    exact HasFDerivAt.fun_sum fun i _ => (P i).hasFDerivAt.mul (R i).hasFDerivAt
  have hqe (y : E n) (i : Fin n) :
      (∑ j, (y j • R j + (R j y) • P j)) (e i) = 2 * R i y := by
    simp only [_root_.sum_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, hRe, he, Finset.sum_add_distrib]
    have hleft : (∑ j, y j * B j i) = R i y := by
      rw [hR]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hsym j i, mul_comm]
    rw [hleft]
    (simp [mul_ite]; ring)
  have hgform : g = fun y => K * Real.exp (a * matrixQuadratic B y) := by
    funext y
    change K * Real.exp (-matrixQuadratic B y / (4 * t)) =
      K * Real.exp (a * matrixQuadratic B y)
    have heq : -matrixQuadratic B y / (4 * t) = a * matrixQuadratic B y := by
      dsimp only [a]
      rw [div_eq_mul_inv]
      ring
    rw [heq]
  have hgD (y : E n) : HasFDerivAt g
      (K • (Real.exp (a * matrixQuadratic B y) •
        (a • (∑ i, (y i • R i + (R i y) • P i))))) y := by
    rw [hgform]
    exact (((hq y).const_mul a).exp).const_mul K
  have hca : 2 * a = c := by
    dsimp [a, c]
    (field_simp [ht0]; ring)
  have hg1 (y : E n) (i : Fin n) : fderiv ℝ g y (e i) = c * R i y * g y := by
    rw [(hgD y).fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, hqe]
    rw [hgform]
    calc
      _ = (2 * a) * R i y * (K * Real.exp (a * matrixQuadratic B y)) := by ring
      _ = _ := by rw [hca]
  have hgs : ContDiff ℝ 2 g := by
    rw [hgform]
    have hqs : ContDiff ℝ 2 (matrixQuadratic B) := by
      rw [funext hQ]
      apply ContDiff.sum
      intro i hi
      exact (P i).contDiff.mul (R i).contDiff
    exact contDiff_const.mul ((contDiff_const.mul hqs).exp)
  have hgd : DifferentiableAt ℝ (fderiv ℝ g) z := by
    have hs : ContDiff ℝ 1 (fderiv ℝ g) := hgs.fderiv_right (by norm_num)
    exact hs.contDiffAt.differentiableAt (by norm_num)
  have hhess (i j : Fin n) : fderiv ℝ (fderiv ℝ g) z (e i) (e j) =
      c * B j i * g z + c ^ 2 * R i z * R j z * g z := by
    let L : (E n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e j)
    have h1 := L.hasFDerivAt.comp z hgd.hasFDerivAt
    have heq : (fun y => L (fderiv ℝ g y)) = (fun y => c * R j y * g y) :=
      funext fun y => hg1 y j
    change HasFDerivAt (fun y => L (fderiv ℝ g y))
      (L.comp (fderiv ℝ (fderiv ℝ g) z)) z at h1
    rw [heq] at h1
    have h2 := (((R j).hasFDerivAt (x := z)).const_mul c).mul
      (hgD z).differentiableAt.hasFDerivAt
    have hCLM := h1.fderiv.symm.trans h2.fderiv
    have hap := congrArg (fun M : E n →L[ℝ] ℝ => M (e i)) hCLM
    change fderiv ℝ (fderiv ℝ g) z (e i) (e j) =
      ((c * R j z) • fderiv ℝ g z + g z • (c • R j)) (e i) at hap
    rw [hap]
    simp only [_root_.add_apply, _root_.smul_apply,
      smul_eq_mul, hg1, hRe]
    ring
  have hv : A.mulVec (fun j => R j z) = fun i => z i := by
    have hr : (fun j => R j z) = B.mulVec (fun j => z j) := by
      funext j
      exact hR j z
    rw [hr, Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  have htrace : (∑ i, ∑ j, A i j * B j i) = (n : ℝ) := by
    change (∑ i, (A * B) i i) = _
    rw [hAB]
    simp
  have hcontract : (∑ i, ∑ j, A i j * R i z * R j z) = matrixQuadratic B z := by
    calc
      _ = ∑ i, R i z * (A.mulVec (fun j => R j z)) i := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by
        rw [hv, hQ]
        apply Finset.sum_congr rfl
        intro i hi
        simp only
        ring
  have hsp : (∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ g) z (e i) (e j)) =
      g z * (c * (n : ℝ) + c ^ 2 * matrixQuadratic B z) := by
    simp only [hhess]
    calc
      _ = ∑ i, ∑ j, ((g z * c) * (A i j * B j i) +
          (g z * c ^ 2) * (A i j * R i z * R j z)) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, htrace, hcontract]
        ring
  let p : ℝ := -(n : ℝ) / 2
  let D : ℝ := (Matrix.det A) ^ (-(1 : ℝ) / 2)
  have hbase : 0 < 4 * Real.pi * t := by positivity
  have hbaseD : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (4 * Real.pi)
  have hpD := hbaseD.rpow_const (p := p) (Or.inl hbase.ne')
  have htD : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul 4
  have hE := ((hasDerivAt_const t (-matrixQuadratic B z)).fun_div htD
    (by positivity : 4 * t ≠ 0)).exp
  have htime := ((hpD.mul_const D).mul hE).deriv
  change deriv (fun s : ℝ => matrixGaussian A s z) t = _ at htime
  change deriv (fun s : ℝ => matrixGaussian A s z) t =
    ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ g) z (e i) (e j)
  rw [hsp, htime, Real.rpow_sub_one hbase.ne']
  dsimp [g, c, p, D, matrixGaussian, B]
  (field_simp [ht0, Real.pi_ne_zero]; ring)
/-- The joint variable used for estimates of derivatives at unit time. -/
 abbrev MGJoint (n : ℕ) := KernelMatrix n × (ℝ × E n)
/-- The open locus of joint smoothness. -/
 def mgOpen (n : ℕ) : Set (MGJoint n) :=
  {p | 0 < Matrix.det p.1 ∧ 0 < p.2.1}
/-- The Gaussian regarded as a function of all three variables. -/
 def mgJoint {n : ℕ} (p : MGJoint n) : ℝ :=
  matrixGaussian p.1 p.2.1 p.2.2
/-- The logarithm of the normalization factor. -/
 def mgLogZero {n : ℕ} (p : MGJoint n) : ℝ :=
  Real.log (matrixGaussian p.1 p.2.1 0)
/-- The logarithmic spatial factor of the Gaussian. -/
 def mgLogPart {n : ℕ} (p : MGJoint n) : ℝ :=
  Real.log (mgJoint p) - mgLogZero p
/-- The determinant is a smooth function of the real matrix entries. -/
 theorem mg_det_smooth {n : ℕ} :
    ContDiff ℝ ∞ (fun A : KernelMatrix n => Matrix.det A) :=
  gaussian_det_of_entries_contDiff (fun i j => contDiff_apply_apply ℝ ℝ i j)
/-- Positivity of the determinant and time defines an open set. -/
 theorem mg_open_isOpen (n : ℕ) : IsOpen (mgOpen n) := by
  exact (isOpen_lt continuous_const (mg_det_smooth.continuous.comp continuous_fst)).inter
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))
/-- The explicit positive-time Gaussian is strictly positive on the open locus. -/
 theorem mg_joint_pos {n : ℕ} {p : MGJoint n} (hp : p ∈ mgOpen n) :
    0 < mgJoint p := by
  change 0 < Matrix.det p.1 ∧ 0 < p.2.1 at hp
  have hb : 0 < 4 * Real.pi * p.2.1 :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) hp.2
  unfold mgJoint matrixGaussian
  exact mul_pos (mul_pos
    (Real.rpow_pos_of_pos hb _)
    (Real.rpow_pos_of_pos hp.1 _)) (Real.exp_pos _)
/-- A positive determinant gives joint smoothness of both logarithmic factors. -/
 theorem mg_log_smooth {n : ℕ} :
    ContDiffOn ℝ ∞ (mgLogZero (n := n)) (mgOpen n) ∧
      ContDiffOn ℝ ∞ (mgLogPart (n := n)) (mgOpen n) := by
  have hG : ContDiffOn ℝ ∞ (mgJoint (n := n)) (mgOpen n) :=
    matrixGaussian_joint_contDiff
  let Z : MGJoint n → MGJoint n := fun p => (p.1, (p.2.1, 0))
  have hZ : ContDiff ℝ ∞ Z := by dsimp [Z]; fun_prop
  have hZU : MapsTo Z (mgOpen n) (mgOpen n) := fun _ hp => hp
  have hGZ : ContDiffOn ℝ ∞ (fun p : MGJoint n => mgJoint (Z p)) (mgOpen n) :=
    hG.comp hZ.contDiffOn hZU
  have h0 : ContDiffOn ℝ ∞ (mgLogZero (n := n)) (mgOpen n) :=
    hGZ.log (fun p hp => (mg_joint_pos (hZU hp)).ne')
  exact ⟨h0, (hG.log (fun _ hp => (mg_joint_pos hp).ne')).sub h0⟩
/-- Taking the logarithm separates the normalization and the quadratic exponent. -/
 theorem mg_logpart_formula {n : ℕ} {p : MGJoint n} (hp : p ∈ mgOpen n) :
    mgLogPart p = -matrixQuadratic p.1⁻¹ p.2.2 / (4 * p.2.1) := by
  change 0 < Matrix.det p.1 ∧ 0 < p.2.1 at hp
  let K := (4 * Real.pi * p.2.1) ^ (-(n : ℝ) / 2) *
    (Matrix.det p.1) ^ (-(1 : ℝ) / 2)
  have hb : 0 < 4 * Real.pi * p.2.1 :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) hp.2
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos hb _)
    (Real.rpow_pos_of_pos hp.1 _)
  have hzero : matrixGaussian p.1 p.2.1 0 = K := by
    simp [matrixGaussian, matrixQuadratic, K]
  unfold mgLogPart mgLogZero
  rw [hzero]
  change Real.log (K * Real.exp (-matrixQuadratic p.1⁻¹ p.2.2 / (4 * p.2.1))) -
    Real.log K = _
  rw [Real.log_mul hK.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring
/-- The quadratic form has degree two in its vector argument. -/
 theorem mg_quad_smul {n : ℕ} (A : KernelMatrix n) (r : ℝ) (z : E n) :
    matrixQuadratic A (r • z) = r ^ 2 * matrixQuadratic A z := by
  simp only [matrixQuadratic, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring
/-- Positive definite matrices have strictly positive concrete quadratic forms. -/
 theorem mg_quad_pos {n : ℕ} {B : KernelMatrix n} (hB : B.PosDef)
    {z : E n} (hz : z ≠ 0) : 0 < matrixQuadratic B z := by
  have hz' : (fun i => z i) ≠ (0 : Fin n → ℝ) := by
    intro he
    apply hz
    apply PiLp.ext
    intro i
    exact congrFun he i
  simpa only [matrixQuadratic, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum,
    mul_assoc] using hB.dotProduct_mulVec_pos hz'
/-- Fixed ellipticity bounds give a compact set of matrices. -/
 theorem mg_elliptic_compact {n : ℕ} {lam Λ : ℝ}
    (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    IsCompact {A : KernelMatrix n | MatrixElliptic lam Λ A} := by
  let S : Set (KernelMatrix n) := {A | MatrixElliptic lam Λ A}
  have hΛ : 0 < Λ := hlam.trans_le hlamΛ
  have hentry (i j : Fin n) : Continuous (fun A : KernelMatrix n => A i j) :=
    (contDiff_apply_apply ℝ ℝ i j : ContDiff ℝ ∞ _).continuous
  have hquad (z : E n) : Continuous (fun A : KernelMatrix n => matrixQuadratic A z) := by
    have h : ContDiff ℝ ∞ (fun A : KernelMatrix n => matrixQuadratic A z) := by
      unfold matrixQuadratic
      apply ContDiff.sum
      intro i hi
      apply ContDiff.sum
      intro j hj
      exact (contDiff_const.mul (contDiff_apply_apply ℝ ℝ i j)).mul contDiff_const
    exact h.continuous
  have hS : S =
      (⋂ i : Fin n, ⋂ j : Fin n, {A : KernelMatrix n | A j i = A i j}) ∩
      (⋂ z : E n, {A : KernelMatrix n |
        lam * ‖z‖ ^ 2 ≤ matrixQuadratic A z ∧ matrixQuadratic A z ≤ Λ * ‖z‖ ^ 2}) := by
    ext A
    simp only [S, mem_ofPred_eq, mem_inter_iff, mem_iInter, MatrixElliptic]
    constructor
    · rintro ⟨h, hq⟩
      exact ⟨fun i j => congrArg (fun M : KernelMatrix n => M i j) h, hq⟩
    · rintro ⟨h, hq⟩
      refine ⟨?_, hq⟩
      ext i j
      exact h i j
  have hclosed : IsClosed S := by
    rw [hS]
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq (hentry j i) (hentry i j)
    · apply isClosed_iInter
      intro z
      exact (isClosed_le continuous_const (hquad z)).inter
        (isClosed_le (hquad z) continuous_const)
  apply (isCompact_closedBall (0 : KernelMatrix n) (2 * Λ)).of_isClosed_subset hclosed
  intro A hA
  change MatrixElliptic lam Λ A at hA
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (Matrix.norm_le_iff (by positivity : 0 ≤ 2 * Λ)).2
  let e : Fin n → E n := fun i => EuclideanSpace.single i (1 : ℝ)
  have hen (i : Fin n) : ‖e i‖ = 1 := by
    simp [e]
  have hdiag (i : Fin n) : matrixQuadratic A (e i) = A i i := by
    simp [matrixQuadratic, e, PiLp.single_apply, ite_mul, mul_ite]
  have hd (i : Fin n) : 0 ≤ A i i ∧ A i i ≤ Λ := by
    have h := hA.2 (e i)
    rw [hdiag, hen] at h
    norm_num at h
    exact ⟨hlam.le.trans h.1, h.2⟩
  intro i j
  have hsum : matrixQuadratic A (e i + e j) = A i i + A i j + A j i + A j j := by
    simp only [matrixQuadratic, PiLp.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    (simp [e, PiLp.single_apply, ite_mul, mul_ite]; ring)
  have hsym : A j i = A i j := congrArg (fun M : KernelMatrix n => M i j) hA.1
  have hn : ‖e i + e j‖ ≤ 2 := by
    have h := norm_add_le (e i) (e j)
    rw [hen, hen] at h
    linarith
  have hn' : 0 ≤ 2 + ‖e i + e j‖ := by positivity
  have hs : ‖e i + e j‖ ^ 2 ≤ 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn) hn']
  have hlo : 0 ≤ matrixQuadratic A (e i + e j) :=
    (by positivity : 0 ≤ lam * ‖e i + e j‖ ^ 2).trans (hA.2 _).1
  have hhi : matrixQuadratic A (e i + e j) ≤ Λ * 4 :=
    (hA.2 _).2.trans (mul_le_mul_of_nonneg_left hs hΛ.le)
  rw [hsum, hsym] at hlo hhi
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith only [hlo, (hd i).2, (hd j).2, hΛ],
    by linarith only [hhi, (hd i).1, (hd j).1]⟩
/-- The inverse quadratic forms have a uniform strictly positive lower bound
on the unit sphere, by compactness and positive definiteness. -/
 theorem mg_unit_decay {n : ℕ} {lam Λ : ℝ}
    (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ d : ℝ, 0 < d ∧ ∀ A : KernelMatrix n, MatrixElliptic lam Λ A →
      ∀ z : E n, mgLogPart (A, (1, z)) ≤ -d * ‖z‖ ^ 2 := by
  let S : Set (MGJoint n) :=
    {A | MatrixElliptic lam Λ A} ×ˢ ({1} ×ˢ Metric.sphere (0 : E n) 1)
  have hS : IsCompact S :=
    (mg_elliptic_compact hlam hlamΛ).prod
      (isCompact_singleton.prod (isCompact_sphere _ _))
  have hsub : S ⊆ mgOpen n := by
    intro p hp
    change MatrixElliptic lam Λ p.1 ∧ p.2.1 ∈ ({1} : Set ℝ) ∧
      p.2.2 ∈ Metric.sphere (0 : E n) 1 at hp
    change 0 < Matrix.det p.1 ∧ 0 < p.2.1
    exact ⟨matrixElliptic_det_pos hlam hlamΛ hp.1, by
      simpa only [Set.mem_singleton_iff.mp hp.2.1] using zero_lt_one⟩
  have hcont : ContinuousOn (fun p : MGJoint n => -mgLogPart p) S :=
    (mg_log_smooth.2.continuousOn.mono hsub).neg
  have hpos : ∀ p ∈ S, 0 < -mgLogPart p := by
    intro p hp
    have hpu := hsub hp
    change MatrixElliptic lam Λ p.1 ∧ p.2.1 ∈ ({1} : Set ℝ) ∧
      p.2.2 ∈ Metric.sphere (0 : E n) 1 at hp
    have hz : ‖p.2.2‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hp.2.2
    have hne : p.2.2 ≠ 0 := by
      intro he
      rw [he, norm_zero] at hz
      norm_num at hz
    have hQ := mg_quad_pos (mg_posDef hlam hp.1).inv hne
    rw [mg_logpart_formula hpu]
    have ht : 0 < p.2.1 := hpu.2
    rw [neg_div, neg_neg]
    exact div_pos hQ (by positivity)
  obtain ⟨d, hd, hmin⟩ := hS.exists_forall_le' hcont hpos
  refine ⟨d, hd, ?_⟩
  intro A hA z
  have hdet := matrixElliptic_det_pos hlam hlamΛ hA
  have hU : (A, (1, z)) ∈ mgOpen n := ⟨hdet, zero_lt_one⟩
  by_cases hz : z = 0
  · subst z
    rw [mg_logpart_formula hU]
    simp [matrixQuadratic]
  · let r := ‖z‖
    have hr : 0 < r := norm_pos_iff.mpr hz
    let y := r⁻¹ • z
    have hy : ‖y‖ = 1 := by
      dsimp only [y]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact inv_mul_cancel₀ hr.ne'
    have hyS : (A, (1, y)) ∈ S := by
      exact ⟨hA, Set.mem_singleton _, by simpa [Metric.mem_sphere, dist_zero_right] using hy⟩
    have hmin' := hmin (A, (1, y)) hyS
    rw [mg_logpart_formula (hsub hyS)] at hmin'
    change d ≤ -(-matrixQuadratic A⁻¹ y / (4 * (1 : ℝ))) at hmin'
    have hQ : d * 4 ≤ matrixQuadratic A⁻¹ y := by linarith
    have hzy : z = r • y := by
      dsimp only [y]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [mg_logpart_formula hU]
    change -matrixQuadratic A⁻¹ z / (4 * (1 : ℝ)) ≤ -d * r ^ 2
    have hscale : matrixQuadratic A⁻¹ z = r ^ 2 * matrixQuadratic A⁻¹ y := by
      rw [hzy, mg_quad_smul]
    rw [hscale]
    nlinarith only [mul_le_mul_of_nonneg_left hQ (sq_nonneg r)]
/-- Iterated derivatives pull back through a continuous linear map on an open
smoothness locus, without requiring smoothness on its complement. -/
 theorem mg_linear_jet {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set Y} (hU : IsOpen U)
    {f : Y → ℝ} (hf : ContDiffOn ℝ ∞ f U) (L : X →L[ℝ] Y)
    {x : X} (hx : L x ∈ U) (m : ℕ) :
    iteratedFDeriv ℝ m (f ∘ L) x =
      (iteratedFDeriv ℝ m f (L x)).compContinuousLinearMap (fun _ => L) := by
  have hV : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hx' : x ∈ L ⁻¹' U := hx
  have hf' : ContDiffOn ℝ m f U := contDiffOn_infty.mp hf m
  have he := L.iteratedFDerivWithin_comp_right hf' hU.uniqueDiffOn hV.uniqueDiffOn hx
    (i := m) le_rfl
  rw [iteratedFDerivWithin_of_isOpen m hV hx',
    iteratedFDerivWithin_of_isOpen m hU hx] at he
  exact he
/-- Affine pullback is linear pullback after translation of the smoothness locus. -/
 theorem mg_affine_jet {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set Y} (hU : IsOpen U)
    {f : Y → ℝ} (hf : ContDiffOn ℝ ∞ f U) (a : Y) (L : X →L[ℝ] Y)
    {x : X} (hx : a + L x ∈ U) (m : ℕ) :
    iteratedFDeriv ℝ m (fun y => f (a + L y)) x =
      (iteratedFDeriv ℝ m f (a + L x)).compContinuousLinearMap (fun _ => L) := by
  let V : Set Y := (fun y : Y => a + y) ⁻¹' U
  let g : Y → ℝ := fun y => f (a + y)
  have hV : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have ha : ContDiff ℝ ∞ (fun y : Y => a + y) := by fun_prop
  have hmap : MapsTo (fun y : Y => a + y) V U := fun _ h => h
  have hg : ContDiffOn ℝ ∞ g V := hf.comp ha.contDiffOn hmap
  have h := mg_linear_jet hV hg L (x := x) (by exact hx) m
  change iteratedFDeriv ℝ m (fun y => f (a + L y)) x =
    (iteratedFDeriv ℝ m (fun y => f (a + y)) (L x)).compContinuousLinearMap
      (fun _ => L) at h
  rw [iteratedFDeriv_comp_add_left] at h
  exact h
/-- A continuous linear contraction induces a contraction on every multilinear jet. -/
 theorem mg_pull_norm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {m : ℕ}
    (L : X →L[ℝ] Y) (hL : ‖L‖ ≤ 1) (D : Y [×m]→L[ℝ] ℝ) :
    ‖D.compContinuousLinearMap (fun _ => L)‖ ≤ ‖D‖ := by
  have hp : (∏ _ : Fin m, ‖L‖) ≤ (1 : ℝ) := by
    calc
      _ ≤ ∏ _ : Fin m, (1 : ℝ) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => hL)
      _ = 1 := by simp
  exact (D.norm_compContinuousLinearMap_le (fun _ => L)).trans
    ((mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans_eq (mul_one _))
/-- A pointwise contraction induces a contraction on all multilinear jets.
The operator-norm argument is elaborated over abstract normed spaces. -/
 theorem mg_pull_norm_of_pointwise {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {m : ℕ}
    (L : X →L[ℝ] Y) (hL : ∀ v, ‖L v‖ ≤ ‖v‖) (D : Y [×m]→L[ℝ] ℝ) :
    ‖D.compContinuousLinearMap (fun _ => L)‖ ≤ ‖D‖ := by
  have hLn : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound L zero_le_one
    intro v
    rw [one_mul]
    exact hL v
  exact mg_pull_norm L hLn D
/-- Local agreement with a smooth linear pullback bounds the jet by the
unrestricted jet at the image point. No concrete operator norm is needed. -/
 theorem mg_eventual_linear_jet_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {U : Set Y} (hU : IsOpen U) {f : Y → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (L : X →L[ℝ] Y)
    {x : X} (hx : L x ∈ U) (m : ℕ)
    (hL : ∀ v, ‖L v‖ ≤ ‖v‖) {g : X → ℝ}
    (heq : g =ᶠ[𝓝 x] (f ∘ L)) :
    ‖iteratedFDeriv ℝ m g x‖ ≤ ‖iteratedFDeriv ℝ m f (L x)‖ := by
  have he : iteratedFDeriv ℝ m g x =
      iteratedFDeriv ℝ m (f ∘ L) x :=
    (heq.iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds
  have he' := he.trans (mg_linear_jet hU hf L hx m)
  calc
    ‖iteratedFDeriv ℝ m g x‖ =
        ‖(iteratedFDeriv ℝ m f (L x)).compContinuousLinearMap (fun _ => L)‖ :=
      congrArg norm he'
    _ ≤ _ := mg_pull_norm_of_pointwise L hL _
/-- A fixed polynomial of degree eight is absorbed by a Gaussian with
half of the original decay rate. -/
 theorem mg_poly_envelope {d R : ℝ} (hd : 0 < d) (_hR : 0 ≤ R) :
    (2 + R ^ 2) ^ 4 * Real.exp (-d * R ^ 2) ≤
      (2 + (d / 8)⁻¹) ^ 4 * Real.exp (-(d / 2) * R ^ 2) := by
  let e := d / 8
  have he : 0 < e := by dsimp [e]; positivity
  have hx : 0 ≤ e * R ^ 2 := by positivity
  have h1 : 1 ≤ Real.exp (e * R ^ 2) := Real.one_le_exp hx
  have h2 : e * R ^ 2 ≤ Real.exp (e * R ^ 2) := by
    linarith only [Real.add_one_le_exp (e * R ^ 2)]
  have h3 : R ^ 2 ≤ e⁻¹ * Real.exp (e * R ^ 2) := by
    calc
      _ = e⁻¹ * (e * R ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ he.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr he.le)
  have h4 : 2 + R ^ 2 ≤ (2 + e⁻¹) * Real.exp (e * R ^ 2) := by
    calc
      _ ≤ 2 * Real.exp (e * R ^ 2) + e⁻¹ * Real.exp (e * R ^ 2) := by
        linarith only [h1, h3]
      _ = _ := by ring
  calc
    _ ≤ ((2 + e⁻¹) * Real.exp (e * R ^ 2)) ^ 4 * Real.exp (-d * R ^ 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h4 4)
        (Real.exp_nonneg _)
    _ = (2 + e⁻¹) ^ 4 * (Real.exp (e * R ^ 2) ^ 4 * Real.exp (-d * R ^ 2)) := by
      rw [mul_pow]
      ring
    _ = _ := by
      have h : Real.exp (e * R ^ 2) ^ 4 = Real.exp (4 * (e * R ^ 2)) := by
        simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul (e * R ^ 2) 4).symm
      have heq : 4 * (e * R ^ 2) + -d * R ^ 2 = -(d / 2) * R ^ 2 := by
        dsimp only [e]
        ring
      rw [h, ← Real.exp_add, heq]
/-- At unit time all joint derivatives through order four have one uniform
Gaussian majorant. The logarithmic factors have bounded jets on the
compact unit ball; scaling only the vector coordinate and the finite-order
chain rule give polynomial growth, absorbed by the strict Gaussian decay. -/
 theorem mg_joint_unit_bound {n : ℕ} {lam Λ : ℝ}
    (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ A : KernelMatrix n, MatrixElliptic lam Λ A →
      ∀ z : E n, ∀ m : ℕ, m ≤ 4 →
        ‖iteratedFDeriv ℝ m (mgJoint (n := n)) (A, (1, z))‖ ≤
          C * Real.exp (-c * ‖z‖ ^ 2) := by
  classical
  let U := mgOpen n
  have hU : IsOpen U := mg_open_isOpen n
  obtain ⟨h0, hq⟩ := mg_log_smooth (n := n)
  let T : Set (MGJoint n) :=
    {A | MatrixElliptic lam Λ A} ×ˢ ({1} ×ˢ Metric.closedBall (0 : E n) 1)
  have hT : IsCompact T := (mg_elliptic_compact hlam hlamΛ).prod
    (isCompact_singleton.prod (isCompact_closedBall _ _))
  have hTU : T ⊆ U := by
    intro p hp
    change MatrixElliptic lam Λ p.1 ∧ p.2.1 ∈ ({1} : Set ℝ) ∧
      p.2.2 ∈ Metric.closedBall (0 : E n) 1 at hp
    change 0 < Matrix.det p.1 ∧ 0 < p.2.1
    exact ⟨matrixElliptic_det_pos hlam hlamΛ hp.1, by
      simpa only [Set.mem_singleton_iff.mp hp.2.1] using zero_lt_one⟩
  have hK0 (i : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ T,
      ‖iteratedFDeriv ℝ i (mgLogZero (n := n)) p‖ +
        ‖iteratedFDeriv ℝ i (mgLogPart (n := n)) p‖ ≤ K := by
    have hc0 : ContinuousOn (iteratedFDeriv ℝ i (mgLogZero (n := n))) T :=
      (ContinuousOn.continuousOn_iteratedFDeriv
        (contDiffOn_infty.mp h0 i) hU le_rfl).mono hTU
    have hcq : ContinuousOn (iteratedFDeriv ℝ i (mgLogPart (n := n))) T :=
      (ContinuousOn.continuousOn_iteratedFDeriv
        (contDiffOn_infty.mp hq i) hU le_rfl).mono hTU
    obtain ⟨K, hK⟩ := hT.bddAbove_image (hc0.norm.add hcq.norm)
    exact ⟨max 0 K, le_max_left _ _, fun p hp =>
      (hK (Set.mem_image_of_mem _ hp)).trans (le_max_right _ _)⟩
  choose K hK0 hK using hK0
  let B := 1 + ∑ i ∈ Finset.range 5, K i
  have hB : 1 ≤ B := by
    dsimp [B]
    linarith only [Finset.sum_nonneg (s := Finset.range 5) (fun i _ => hK0 i)]
  have hBd (i : ℕ) (hi : i ≤ 4) (p : MGJoint n) (hp : p ∈ T) :
      ‖iteratedFDeriv ℝ i mgLogZero p‖ ≤ B ∧
        ‖iteratedFDeriv ℝ i mgLogPart p‖ ≤ B := by
    have hi' : i ∈ Finset.range 5 := Finset.mem_range.mpr (by omega)
    have hsum : K i ≤ ∑ l ∈ Finset.range 5, K l :=
      Finset.single_le_sum (fun l _ => hK0 l) hi'
    have hsumB : (∑ l ∈ Finset.range 5, K l) ≤ B := by
      change (∑ l ∈ Finset.range 5, K l) ≤ 1 + ∑ l ∈ Finset.range 5, K l
      linarith
    have h := (hK i p hp).trans (hsum.trans hsumB)
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans h,
      (le_add_of_nonneg_left (norm_nonneg _)).trans h⟩
  obtain ⟨d, hd, hdecay⟩ := mg_unit_decay (n := n) hlam hlamΛ
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hd8 : 0 < d / 8 := div_pos hd (by norm_num)
  have hden : 0 < 2 + (d / 8)⁻¹ :=
    add_pos_of_pos_of_nonneg (by norm_num) (inv_nonneg.mpr hd8.le)
  refine ⟨24 * Real.exp B * B ^ 4 * (2 + (d / 8)⁻¹) ^ 4, d / 2,
    mul_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos B)) (pow_pos hBp 4))
      (pow_pos hden 4), div_pos hd (by norm_num), ?_⟩
  intro A hA z m hm
  let p : MGJoint n := (A, (1, z))
  let R := max 1 ‖z‖
  have hR : 1 ≤ R := le_max_left _ _
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hRi : 0 ≤ R⁻¹ := inv_nonneg.mpr hRp.le
  have hRi1 : R⁻¹ ≤ 1 := (inv_le_one₀ hRp).2 hR
  let L : MGJoint n →L[ℝ] MGJoint n :=
    (ContinuousLinearMap.id ℝ (KernelMatrix n)).prodMap
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (R⁻¹ • ContinuousLinearMap.id ℝ (E n)))
  have hL (x : MGJoint n) : ‖L x‖ ≤ ‖x‖ := by
    change ‖(x.1, (x.2.1, R⁻¹ • x.2.2))‖ ≤ ‖x‖
    simp only [Prod.norm_def, norm_smul, Real.norm_of_nonneg hRi]
    exact max_le_max le_rfl (max_le_max le_rfl
      ((mul_le_mul_of_nonneg_right hRi1 (norm_nonneg _)).trans_eq (one_mul _)))
  let q := L p
  have hqT : q ∈ T := by
    change MatrixElliptic lam Λ A ∧ (1 : ℝ) ∈ ({1} : Set ℝ) ∧
      R⁻¹ • z ∈ Metric.closedBall (0 : E n) 1
    refine ⟨hA, Set.mem_singleton _, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hRi]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hRi).trans_eq
      (inv_mul_cancel₀ hRp.ne')
  have hpU : p ∈ U := ⟨matrixElliptic_det_pos hlam hlamΛ hA, zero_lt_one⟩
  have hqU : q ∈ U := hTU hqT
  let H : MGJoint n → ℝ := mgLogZero + (R ^ 2) • mgLogPart
  have hqR : ContDiffOn ℝ ∞ ((R ^ 2) • mgLogPart) U := by
    change ContDiffOn ℝ ∞ (fun x : MGJoint n => (R ^ 2) • mgLogPart x) U
    exact hq.const_smul (R ^ 2)
  have hHs : ContDiffOn ℝ ∞ H U := h0.add hqR
  let D := B * (1 + R ^ 2)
  have hD : 1 ≤ D := by
    have h : 1 ≤ 1 + R ^ 2 := le_add_of_nonneg_right (sq_nonneg R)
    simpa only [one_mul] using (mul_le_mul hB h (by norm_num : (0 : ℝ) ≤ 1)
      (zero_le_one.trans hB))
  have hHD (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) :
      ‖iteratedFDeriv ℝ i H q‖ ≤ D ^ i := by
    have h0' : ContDiffAt ℝ i mgLogZero q :=
      (contDiffOn_infty.mp h0 i).contDiffAt (hU.mem_nhds hqU)
    have hq' : ContDiffAt ℝ i mgLogPart q :=
      (contDiffOn_infty.mp hq i).contDiffAt (hU.mem_nhds hqU)
    have hqR' : ContDiffAt ℝ i ((R ^ 2) • mgLogPart) q :=
      (contDiffOn_infty.mp hqR i).contDiffAt (hU.mem_nhds hqU)
    have heq : iteratedFDeriv ℝ i H q = iteratedFDeriv ℝ i mgLogZero q +
        (R ^ 2) • iteratedFDeriv ℝ i mgLogPart q := by
      change iteratedFDeriv ℝ i (mgLogZero + (R ^ 2) • mgLogPart) q = _
      rw [iteratedFDeriv_add_apply h0' hqR',
        iteratedFDeriv_const_smul_apply hq']
    obtain ⟨hb0, hbq⟩ := hBd i (him.trans hm) q hqT
    rw [heq]
    calc
      _ ≤ ‖iteratedFDeriv ℝ i mgLogZero q‖ +
          ‖(R ^ 2) • iteratedFDeriv ℝ i mgLogPart q‖ := norm_add_le _ _
      _ ≤ B + R ^ 2 * B := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg R)]
        exact add_le_add hb0 (mul_le_mul_of_nonneg_left hbq (sq_nonneg R))
      _ = D := by dsimp [D]; ring
      _ ≤ D ^ i := by simpa only [pow_one] using pow_le_pow_right₀ hD hi
  have hcomp : ‖iteratedFDeriv ℝ m (Real.exp ∘ H) q‖ ≤
      (m.factorial : ℝ) * Real.exp (H q) * D ^ m := by
    have hE : ContDiffOn ℝ m Real.exp Set.univ := Real.contDiff_exp.contDiffOn
    have hHm : ContDiffOn ℝ m H U := contDiffOn_infty.mp hHs m
    have h := norm_iteratedFDerivWithin_comp_le
      (𝕜 := ℝ) (g := Real.exp) (f := H) (n := m) (s := U) (t := Set.univ)
      hE hHm le_rfl uniqueDiffOn_univ hU.uniqueDiffOn
      (mapsTo_univ _ _) hqU (C := Real.exp (H q)) (D := D)
      (fun i _ => by
        rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
        exact le_of_eq (Real.norm_of_nonneg (Real.exp_nonneg _)))
      (fun i hi him => by
        rw [iteratedFDerivWithin_of_isOpen i hU hqU]
        exact hHD i hi him)
    rwa [iteratedFDerivWithin_of_isOpen m hU hqU] at h
  have hH (x : MGJoint n) (hx : x ∈ U) : H (L x) = mgLogZero x + mgLogPart x := by
    have hLu : L x ∈ U := hx
    have he : R ^ 2 * mgLogPart (L x) = mgLogPart x := by
      rw [mg_logpart_formula hLu, mg_logpart_formula hx]
      change R ^ 2 * (-matrixQuadratic x.1⁻¹ (R⁻¹ • x.2.2) / (4 * x.2.1)) =
        -matrixQuadratic x.1⁻¹ x.2.2 / (4 * x.2.1)
      rw [mg_quad_smul, inv_pow]
      field_simp [hRp.ne', hx.2.ne']
    change mgLogZero x + R ^ 2 * mgLogPart (L x) = _
    rw [he]
  have heq : mgJoint =ᶠ[𝓝 p] ((Real.exp ∘ H) ∘ L) := by
    filter_upwards [hU.mem_nhds hpU] with x hx
    change mgJoint x = Real.exp (H (L x))
    rw [hH x hx]
    have hsum : mgLogZero x + mgLogPart x = Real.log (mgJoint x) := by
      unfold mgLogPart
      ring
    rw [hsum, Real.exp_log (mg_joint_pos hx)]
  have hExpH : ContDiffOn ℝ ∞ (Real.exp ∘ H) U :=
    Real.contDiff_exp.comp_contDiffOn hHs
  have hjet : ‖iteratedFDeriv ℝ m mgJoint p‖ ≤
      ‖iteratedFDeriv ℝ m (Real.exp ∘ H) q‖ :=
    mg_eventual_linear_jet_bound (X := MGJoint n) (Y := MGJoint n)
      hU hExpH L (x := p) hqU m hL heq
  have hnorm : ‖iteratedFDeriv ℝ m mgJoint p‖ ≤
      (m.factorial : ℝ) * Real.exp (H q) * D ^ m :=
    hjet.trans hcomp
  have hLog : mgLogZero p ≤ B := by
    have hh := (hBd 0 (by omega) q hqT).1
    rw [norm_iteratedFDeriv_zero] at hh
    change ‖mgLogZero p‖ ≤ B at hh
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hh)
  have hExp : Real.exp (H q) ≤ Real.exp B * Real.exp (-d * ‖z‖ ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change H (L p) ≤ B + -d * ‖z‖ ^ 2
    rw [hH p hpU]
    exact add_le_add hLog (hdecay A hA z)
  have hR2 : R ^ 2 ≤ 1 + ‖z‖ ^ 2 := by
    dsimp only [R]
    rcases le_total 1 ‖z‖ with hh | hh
    · rw [max_eq_right hh]
      linarith
    · rw [max_eq_left hh]
      nlinarith only [sq_nonneg ‖z‖]
  have hD2 : D ≤ B * (2 + ‖z‖ ^ 2) := by
    dsimp only [D]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hB)
    linarith only [hR2]
  have hfact : (m.factorial : ℝ) ≤ 24 := by interval_cases m <;> norm_num
  have hpow : D ^ m ≤ (B * (2 + ‖z‖ ^ 2)) ^ 4 :=
    (pow_le_pow_right₀ hD hm).trans (pow_le_pow_left₀ (zero_le_one.trans hD) hD2 4)
  change ‖iteratedFDeriv ℝ m mgJoint p‖ ≤ _
  calc
    _ ≤ (m.factorial : ℝ) * Real.exp (H q) * D ^ m := hnorm
    _ ≤ 24 * (Real.exp B * Real.exp (-d * ‖z‖ ^ 2)) *
        (B * (2 + ‖z‖ ^ 2)) ^ 4 := by
      exact mul_le_mul
        (mul_le_mul hfact hExp (Real.exp_nonneg _) (by norm_num))
        hpow (pow_nonneg (zero_le_one.trans hD) _)
        (mul_nonneg (by norm_num) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
    _ = (24 * Real.exp B * B ^ 4) *
        ((2 + ‖z‖ ^ 2) ^ 4 * Real.exp (-d * ‖z‖ ^ 2)) := by rw [mul_pow]; ring
    _ ≤ (24 * Real.exp B * B ^ 4) *
        ((2 + (d / 8)⁻¹) ^ 4 * Real.exp (-(d / 2) * ‖z‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mg_poly_envelope hd (norm_nonneg z))
        (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg B)) (pow_nonneg hBp.le 4))
    _ = _ := by ring
/-- The time direction in the joint product. -/
 def mgTimeDir (n : ℕ) : MGJoint n := (0, (1, 0))
/-- Only time orders zero and one are needed. Their joint functions are the
Gaussian itself and evaluation of its first derivative on the time direction. -/
 def mgTimeFun {n : ℕ} (j : ℕ) (p : MGJoint n) : ℝ :=
  if j = 0 then mgJoint p else fderiv ℝ mgJoint p (mgTimeDir n)
/-- Directional evaluation of a derivative preserves smoothness on an open set. -/
 theorem mg_eval_fderiv_smooth {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} (hU : IsOpen U)
    {g : X → ℝ} (hg : ContDiffOn ℝ ∞ g U) (v : X) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ g x v) U := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ g) U :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hg).2
  exact hd.clm_apply contDiffOn_const
/-- The auxiliary time function at order zero is the original joint function. -/
 theorem mg_timeFun_zero {n : ℕ} : mgTimeFun (n := n) 0 = mgJoint := by
  funext x
  rfl
/-- The auxiliary time function at a nonzero order evaluates the first derivative. -/
 theorem mg_timeFun_ne_zero {n j : ℕ} (hj : j ≠ 0) :
    mgTimeFun (n := n) j = fun x => fderiv ℝ mgJoint x (mgTimeDir n) := by
  funext x
  change (if j = 0 then mgJoint x else fderiv ℝ mgJoint x (mgTimeDir n)) = _
  exact if_neg hj
/-- The joint time-jet functions are smooth on the positive locus. -/
 theorem mg_time_smooth {n : ℕ} (j : ℕ) :
    ContDiffOn ℝ ∞ (mgTimeFun (n := n) j) (mgOpen n) := by
  have hf : ContDiffOn ℝ ∞ (mgJoint (n := n)) (mgOpen n) :=
    matrixGaussian_joint_contDiff
  by_cases hj : j = 0
  · subst j
    rw [mg_timeFun_zero]
    exact hf
  · rw [mg_timeFun_ne_zero hj]
    exact mg_eval_fderiv_smooth (X := MGJoint n) (mg_open_isOpen n) hf (mgTimeDir n)
/-- The joint time-jet function agrees with the original iterated time derivative. -/
 theorem mg_time_eq {n : ℕ} (j : ℕ) (hj : j ≤ 1) {A : KernelMatrix n}
    (hA : 0 < Matrix.det A) {t : ℝ} (ht : 0 < t) (z : E n) :
    mgTimeFun j (A, (t, z)) =
      iteratedDeriv j (fun s : ℝ => matrixGaussian A s z) t := by
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · simp [mgTimeFun, mgJoint, iteratedDeriv_zero]
  · simp only [mgTimeFun, Nat.one_ne_zero, if_false, iteratedDeriv_one]
    let L : ℝ →L[ℝ] MGJoint n :=
      (ContinuousLinearMap.inr ℝ (KernelMatrix n) (ℝ × E n)).comp
        (ContinuousLinearMap.inl ℝ ℝ (E n))
    have hL : HasFDerivAt (fun s : ℝ => (A, (s, z))) L t := by
      have h := (L.hasFDerivAt (x := t)).const_add (A, (0, z))
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
        change (A, (s, z)) = (A, (0, z)) + (0, (s, 0))
        simp)
    have hG : ContDiffOn ℝ ∞ (mgJoint (n := n)) (mgOpen n) :=
      matrixGaussian_joint_contDiff
    have hp : (A, (t, z)) ∈ mgOpen n := ⟨hA, ht⟩
    have hd : DifferentiableAt ℝ mgJoint (A, (t, z)) :=
      ((contDiffOn_infty.mp hG 1).contDiffAt
        ((mg_open_isOpen n).mem_nhds hp)).differentiableAt_one
    have he := (hd.hasFDerivAt.comp t hL).hasDerivAt
    change HasDerivAt (fun s : ℝ => matrixGaussian A s z)
      (fderiv ℝ mgJoint (A, (t, z)) (mgTimeDir n)) t at he
    exact he.deriv.symm
/-- Evaluation in a unit-bounded direction costs one derivative and no norm inflation.
The continuous-linear-map normed-space instances are synthesized abstractly. -/
 theorem mg_eval_fderiv_jet_norm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} (hU : IsOpen U)
    {g : X → ℝ} (hg : ContDiffOn ℝ ∞ g U) {p : X} (hp : p ∈ U)
    (m : ℕ) (v : X) (hv : ‖v‖ ≤ 1) :
    ‖iteratedFDeriv ℝ m (fun x => fderiv ℝ g x v) p‖ ≤
      ‖iteratedFDeriv ℝ (m + 1) g p‖ := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ g) U :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hg).2
  have hd : ContDiffAt ℝ m (fderiv ℝ g) p :=
    (contDiffOn_infty.mp hD m).contDiffAt (hU.mem_nhds hp)
  have he := norm_iteratedFDeriv_clm_apply_const (n := m) (c := v) hd le_rfl
  rw [norm_iteratedFDeriv_fderiv] at he
  exact he.trans ((mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans_eq (one_mul _))
/-- Time evaluation does not increase the norm of the appropriate joint jet. -/
 theorem mg_time_jet_norm {n : ℕ} (j m : ℕ) (hj : j ≤ 1)
    {p : MGJoint n} (hp : p ∈ mgOpen n) :
    ‖iteratedFDeriv ℝ m (mgTimeFun j) p‖ ≤
      ‖iteratedFDeriv ℝ (m + j) mgJoint p‖ := by
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · simp only [mg_timeFun_zero, Nat.add_zero, le_refl]
  · rw [mg_timeFun_ne_zero Nat.one_ne_zero]
    have hG : ContDiffOn ℝ ∞ (mgJoint (n := n)) (mgOpen n) :=
      matrixGaussian_joint_contDiff
    have hdir : ‖mgTimeDir n‖ ≤ 1 := by
      change ‖((0 : KernelMatrix n), ((1 : ℝ), (0 : E n)))‖ ≤ 1
      simp [Prod.norm_def]
    exact mg_eval_fderiv_jet_norm (X := MGJoint n) (mg_open_isOpen n)
      hG hp m (mgTimeDir n) hdir
/-- The fixed inclusion of spatial directions into the joint space. -/
 def mgSpaceIn (n : ℕ) : E n →L[ℝ] MGJoint n :=
  (ContinuousLinearMap.inr ℝ (KernelMatrix n) (ℝ × E n)).comp
    (ContinuousLinearMap.inr ℝ ℝ (E n))
/-- The fixed inclusion of matrix directions into the joint space. -/
 def mgMatrixIn (n : ℕ) : KernelMatrix n →L[ℝ] MGJoint n :=
  ContinuousLinearMap.inl ℝ (KernelMatrix n) (ℝ × E n)
/-- The spatial inclusion is a pointwise contraction for the product norm. -/
 theorem mg_spaceIn_norm (n : ℕ) (x : E n) : ‖mgSpaceIn n x‖ ≤ ‖x‖ := by
  change ‖((0 : KernelMatrix n), ((0 : ℝ), x))‖ ≤ ‖x‖
  simp [Prod.norm_def]
/-- The matrix inclusion is a pointwise contraction for the product norm. -/
 theorem mg_matrixIn_norm (n : ℕ) (x : KernelMatrix n) : ‖mgMatrixIn n x‖ ≤ ‖x‖ := by
  change ‖(x, (0 : ℝ × E n))‖ ≤ ‖x‖
  simp [Prod.norm_def]
/-- Restrict a smooth jet along two affine directions. Abstract normed spaces
avoid instance search on nested operators between concrete matrix/jet types. -/
 theorem mg_affine_partial_bound {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set Y} (hU : IsOpen U) {g : Y → ℝ} (hg : ContDiffOn ℝ ∞ g U)
    (L : Z →L[ℝ] Y) (I : X →L[ℝ] Y)
    (hL : ∀ v, ‖L v‖ ≤ ‖v‖) (hI : ∀ v, ‖I v‖ ≤ ‖v‖)
    (a : Y) (x : X) (z : Z) (k : ℕ) (hp : a + I x + L z ∈ U) :
    let J := fun b : X => iteratedFDeriv ℝ k (fun y : Z => g (a + I b + L y)) z
    DifferentiableAt ℝ J x ∧
      ‖J x‖ ≤ ‖iteratedFDeriv ℝ k g (a + I x + L z)‖ ∧
      ‖fderiv ℝ J x‖ ≤ ‖iteratedFDeriv ℝ (k + 1) g (a + I x + L z)‖ := by
  let J := fun b : X => iteratedFDeriv ℝ k (fun y : Z => g (a + I b + L y)) z
  let Q : X → Y := fun b => a + I b + L z
  let p := Q x
  let P := Q ⁻¹' U
  change DifferentiableAt ℝ J x ∧
    ‖J x‖ ≤ ‖iteratedFDeriv ℝ k g p‖ ∧
    ‖fderiv ℝ J x‖ ≤ ‖iteratedFDeriv ℝ (k + 1) g p‖
  have hQc : Continuous Q := (continuous_const.add I.continuous).add continuous_const
  have hP : IsOpen P := hU.preimage hQc
  have hxP : x ∈ P := hp
  have hQ : HasFDerivAt Q I x :=
    ((I.hasFDerivAt (x := x)).const_add a).add_const (L z)
  let R : (Y [×k]→L[ℝ] ℝ) →L[ℝ] (Z [×k]→L[ℝ] ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => L)
  have hR (D : Y [×k]→L[ℝ] ℝ) : ‖R D‖ ≤ ‖D‖ := by
    change ‖D.compContinuousLinearMap (fun _ => L)‖ ≤ ‖D‖
    exact mg_pull_norm_of_pointwise L hL D
  have hJ (b : X) (hb : b ∈ P) :
      J b = R (iteratedFDeriv ℝ k g (Q b)) := by
    change iteratedFDeriv ℝ k (fun y : Z => g (a + I b + L y)) z =
      (iteratedFDeriv ℝ k g (Q b)).compContinuousLinearMap (fun _ => L)
    exact mg_affine_jet hU hg (a + I b) L (x := z) hb k
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k g) p :=
    (hg.contDiffAt (hU.mem_nhds hp)).differentiableAt_iteratedFDeriv
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl k)
  let D := fderiv ℝ (iteratedFDeriv ℝ k g) p
  have hderQ : HasFDerivAt (fun b => iteratedFDeriv ℝ k g (Q b)) (D.comp I) x :=
    hd.hasFDerivAt.comp x hQ
  have hder : HasFDerivAt (fun b => R (iteratedFDeriv ℝ k g (Q b)))
      (R.comp (D.comp I)) x :=
    R.hasFDerivAt.comp x hderQ
  have heq : J =ᶠ[𝓝 x] fun b => R (iteratedFDeriv ℝ k g (Q b)) := by
    filter_upwards [hP.mem_nhds hxP] with b hb
    exact hJ b hb
  have hder' := hder.congr_of_eventuallyEq heq
  have hval : ‖J x‖ ≤ ‖iteratedFDeriv ℝ k g p‖ := by
    rw [hJ x hxP]
    exact hR _
  have hfd : fderiv ℝ J x = R.comp (D.comp I) := hder'.fderiv
  refine ⟨hder'.differentiableAt, hval, ?_⟩
  have hDnorm : ‖D‖ = ‖iteratedFDeriv ℝ (k + 1) g p‖ :=
    norm_fderiv_iteratedFDeriv
  rw [hfd, ← hDnorm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D)
  intro v
  change ‖R (D (I v))‖ ≤ ‖D‖ * ‖v‖
  calc
    _ ≤ ‖D (I v)‖ := hR _
    _ ≤ ‖D‖ * ‖I v‖ := D.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hI v) (norm_nonneg D)
/-- Spatial derivatives of a smooth joint function are restrictions of the
joint derivatives. Differentiating this restriction in the matrix variable
costs one further joint derivative, with no norm inflation. -/
 theorem mg_partial_bound {n : ℕ} {g : MGJoint n → ℝ}
    (hg : ContDiffOn ℝ ∞ g (mgOpen n)) {A : KernelMatrix n}
    (hA : 0 < Matrix.det A) {t : ℝ} (ht : 0 < t) (z : E n) (k : ℕ) :
    let J := fun B : KernelMatrix n => iteratedFDeriv ℝ k (fun y => g (B, (t, y))) z
    DifferentiableAt ℝ J A ∧
      ‖J A‖ ≤ ‖iteratedFDeriv ℝ k g (A, (t, z))‖ ∧
      ‖fderiv ℝ J A‖ ≤ ‖iteratedFDeriv ℝ (k + 1) g (A, (t, z))‖ := by
  let a : MGJoint n := (0, (t, 0))
  have hcoord (B : KernelMatrix n) (y : E n) :
      a + mgMatrixIn n B + mgSpaceIn n y = (B, (t, y)) := by
    change ((0 : KernelMatrix n) + B + 0, (t + 0 + 0, (0 : E n) + 0 + y)) =
      (B, (t, y))
    simp
  have hp : a + mgMatrixIn n A + mgSpaceIn n z ∈ mgOpen n := by
    rw [hcoord]
    exact ⟨hA, ht⟩
  have h := mg_affine_partial_bound (X := KernelMatrix n) (Y := MGJoint n) (Z := E n)
    (mg_open_isOpen n) hg (mgSpaceIn n) (mgMatrixIn n)
    (mg_spaceIn_norm n) (mg_matrixIn_norm n) a A z k hp
  let J₀ := fun B : KernelMatrix n =>
    iteratedFDeriv ℝ k (fun y : E n => g (a + mgMatrixIn n B + mgSpaceIn n y)) z
  let J₁ := fun B : KernelMatrix n =>
    iteratedFDeriv ℝ k (fun y : E n => g (B, (t, y))) z
  have hJ : J₀ = J₁ := by
    funext B
    have he : (fun y : E n => g (a + mgMatrixIn n B + mgSpaceIn n y)) =
        (fun y : E n => g (B, (t, y))) :=
      funext fun y => congrArg g (hcoord B y)
    change iteratedFDeriv ℝ k (fun y : E n => g (a + mgMatrixIn n B + mgSpaceIn n y)) z =
      iteratedFDeriv ℝ k (fun y : E n => g (B, (t, y))) z
    rw [he]
  change DifferentiableAt ℝ J₀ A ∧
    ‖J₀ A‖ ≤ ‖iteratedFDeriv ℝ k g (a + mgMatrixIn n A + mgSpaceIn n z)‖ ∧
    ‖fderiv ℝ J₀ A‖ ≤
      ‖iteratedFDeriv ℝ (k + 1) g (a + mgMatrixIn n A + mgSpaceIn n z)‖ at h
  rw [hJ, hcoord A z] at h
  exact h
/-- The spatial time slices are smooth for all spatial points at positive time. -/
 theorem mg_slice_smooth {n : ℕ} {A : KernelMatrix n}
    (hA : 0 < Matrix.det A) {t : ℝ} (ht : 0 < t) (j : ℕ) (hj : j ≤ 1) :
    ContDiff ℝ ∞ (fun y : E n => iteratedDeriv j (fun s => matrixGaussian A s y) t) := by
  have hmap : ContDiff ℝ ∞ (fun y : E n => (A, (t, y))) := by fun_prop
  have h : ContDiff ℝ ∞ (fun y : E n => mgTimeFun j (A, (t, y))) :=
    (mg_time_smooth j).comp_contDiff hmap (fun _ => ⟨hA, ht⟩)
  have he : (fun y : E n => mgTimeFun j (A, (t, y))) =
      fun y => iteratedDeriv j (fun s => matrixGaussian A s y) t :=
    funext (mg_time_eq j hj hA ht)
  rwa [he] at h
/-- The Gaussian itself obeys parabolic scaling, including the determinant
normalization, for all positive time arguments. -/
 theorem mg_parabolic_scale {n : ℕ} (A : KernelMatrix n) {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) (z : E n) :
    matrixGaussian A s z = t ^ (-(n : ℝ) / 2) *
      matrixGaussian A (t⁻¹ * s) ((Real.sqrt t)⁻¹ • z) := by
  have hb : 4 * Real.pi * s = t * (4 * Real.pi * (t⁻¹ * s)) := by
    field_simp [ht.ne']
  have he : -matrixQuadratic A⁻¹ z / (4 * s) =
      -matrixQuadratic A⁻¹ ((Real.sqrt t)⁻¹ • z) / (4 * (t⁻¹ * s)) := by
    rw [mg_quad_smul, inv_pow, Real.sq_sqrt ht.le]
    field_simp [ht.ne', hs.ne']
  unfold matrixGaussian
  rw [hb, Real.mul_rpow ht.le (by positivity), he]
  ring
/-- The exact parabolic scaling law for time slices of order zero or one. -/
 theorem mg_time_scaling {n : ℕ} {A : KernelMatrix n}
    (hA : 0 < Matrix.det A) {t : ℝ} (ht : 0 < t) (j : ℕ) (hj : j ≤ 1) :
    (fun y : E n => iteratedDeriv j (fun s => matrixGaussian A s y) t) =
      (t ^ (-(n : ℝ) / 2) * (t⁻¹) ^ j) •
        (fun y => iteratedDeriv j
          (fun s => matrixGaussian A s ((Real.sqrt t)⁻¹ • y)) 1) := by
  funext y
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · simpa only [iteratedDeriv_zero, pow_zero, mul_one, Pi.smul_apply, smul_eq_mul,
      inv_mul_cancel₀ ht.ne'] using mg_parabolic_scale A ht ht y
  · let a := t ^ (-(n : ℝ) / 2)
    let v := (Real.sqrt t)⁻¹ • y
    let f : ℝ → ℝ := fun s => matrixGaussian A s v
    have hG : ContDiffOn ℝ ∞ (mgJoint (n := n)) (mgOpen n) :=
      matrixGaussian_joint_contDiff
    have hp : (A, (1, v)) ∈ mgOpen n := ⟨hA, zero_lt_one⟩
    have hmap : ContDiff ℝ ∞ (fun s : ℝ => (A, (s, v))) := by fun_prop
    have hf : DifferentiableAt ℝ f 1 := by
      have h := (hG.contDiffAt ((mg_open_isOpen n).mem_nhds hp)).comp
        (1 : ℝ) hmap.contDiffAt
      exact h.differentiableAt (by simp)
    have hLin : HasDerivAt (fun s : ℝ => t⁻¹ * s) t⁻¹ t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul t⁻¹
    have h1 : HasDerivAt f (deriv f 1) (t⁻¹ * t) := by
      rw [inv_mul_cancel₀ ht.ne']
      exact hf.hasDerivAt
    have hnear : (fun s : ℝ => matrixGaussian A s y) =ᶠ[𝓝 t]
        (fun s => a * f (t⁻¹ * s)) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact mg_parabolic_scale A ht hs y
    have h2 := ((h1.comp t hLin).const_mul a).congr_of_eventuallyEq hnear
    simp only [iteratedDeriv_one, Pi.smul_apply, smul_eq_mul, pow_one]
    change deriv (fun s : ℝ => matrixGaussian A s y) t = (a * t⁻¹) * deriv f 1
    rw [h2.deriv]
    ring
/-- Spatial differentiation of the parabolic scaling law costs exactly
one inverse square-root factor per derivative. -/
 theorem mg_jet_scaling {n : ℕ} {A : KernelMatrix n}
    (hA : 0 < Matrix.det A) {t : ℝ} (ht : 0 < t) (k j : ℕ) (hj : j ≤ 1) (z : E n) :
    gaussianMixedJet k j A t z =
      (t ^ (-(n : ℝ) / 2) * (t⁻¹) ^ j * ((Real.sqrt t)⁻¹) ^ k) •
        gaussianMixedJet k j A 1 ((Real.sqrt t)⁻¹ • z) := by
  let f : E n → ℝ := fun y => iteratedDeriv j (fun s => matrixGaussian A s y) 1
  let b := (Real.sqrt t)⁻¹
  let a := t ^ (-(n : ℝ) / 2) * (t⁻¹) ^ j
  have hf : ContDiff ℝ k f :=
    contDiff_infty.mp (mg_slice_smooth hA zero_lt_one j hj) k
  have hb : ContDiff ℝ k (fun y : E n => b • y) :=
    (b • ContinuousLinearMap.id ℝ (E n)).contDiff
  have hfb : ContDiff ℝ k (fun y : E n => f (b • y)) := hf.comp hb
  have he : (fun y : E n => iteratedDeriv j (fun s => matrixGaussian A s y) t) =
      a • (fun y => f (b • y)) := mg_time_scaling hA ht j hj
  unfold gaussianMixedJet
  rw [he, iteratedFDeriv_const_smul_apply hfb.contDiffAt,
    iteratedFDeriv_comp_const_smul b hf]
  change a • (b ^ k • iteratedFDeriv ℝ k f (b • z)) =
    (a * b ^ k) • iteratedFDeriv ℝ k f (b • z)
  rw [smul_smul]
/-- The scalar factor in the scaling law is the stated real power of time. -/
 theorem mg_scaling_power {n k j : ℕ} {t : ℝ} (ht : 0 < t) :
    t ^ (-(n : ℝ) / 2) * (t⁻¹) ^ j * ((Real.sqrt t)⁻¹) ^ k =
      t ^ (-(n : ℝ) / 2 - (k : ℝ) / 2 - (j : ℝ)) := by
  have hj : (t⁻¹) ^ j = t ^ (-(j : ℝ)) := by
    rw [Real.rpow_neg ht.le, Real.rpow_natCast, inv_pow]
  have hk : ((Real.sqrt t)⁻¹) ^ k = t ^ (-((k : ℝ) / 2)) := by
    rw [Real.rpow_neg ht.le, inv_pow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast ht.le]
    congr 2
    ring
  rw [hj, hk, ← Real.rpow_add ht, ← Real.rpow_add ht]
  congr 1
  ring
/-- P01: uniform Gaussian majorants for the required derivatives and their first
derivatives with respect to the matrix parameter. -/
theorem gaussian_mixed_majorants {n : ℕ} (_hn : 0 < n)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ A : KernelMatrix n, MatrixElliptic lam Λ A →
      ∀ k j : ℕ, k + 2 * j ≤ 3 →
      ∀ t : ℝ, 0 < t →
      ∀ z : E n,
        DifferentiableAt ℝ
          (fun B : KernelMatrix n => gaussianMixedJet k j B t z) A ∧
        ‖gaussianMixedJet k j A t z‖ +
            ‖fderiv ℝ
              (fun B : KernelMatrix n => gaussianMixedJet k j B t z) A‖ ≤
          C * t ^ (-(n : ℝ) / 2 - (k : ℝ) / 2 - (j : ℝ)) *
            Real.exp (-c * ‖z‖ ^ 2 / t) := by
  obtain ⟨C, c, hC, hc, hfull⟩ := mg_joint_unit_bound (n := n) hlam hlamΛ
  refine ⟨2 * C, c, by positivity, hc, ?_⟩
  intro A hA k j hkj t ht z
  have hj : j ≤ 1 := by omega
  have hdet := matrixElliptic_det_pos hlam hlamΛ hA
  let y := (Real.sqrt t)⁻¹ • z
  let p : MGJoint n := (A, (1, y))
  let J := fun B : KernelMatrix n => gaussianMixedJet k j B 1 y
  let W := fun B : KernelMatrix n =>
    iteratedFDeriv ℝ k (fun w => mgTimeFun j (B, (1, w))) y
  have hdetOpen : IsOpen {B : KernelMatrix n | 0 < Matrix.det B} :=
    isOpen_lt continuous_const mg_det_smooth.continuous
  have hJW : J =ᶠ[𝓝 A] W := by
    filter_upwards [hdetOpen.mem_nhds hdet] with B hB
    have he : (fun w : E n => iteratedDeriv j (fun s => matrixGaussian B s w) 1) =
        fun w => mgTimeFun j (B, (1, w)) :=
      funext fun w => (mg_time_eq j hj hB zero_lt_one w).symm
    change iteratedFDeriv ℝ k (fun w => iteratedDeriv j
      (fun s => matrixGaussian B s w) 1) y = W B
    rw [he]
  obtain ⟨hWd, hW0, hW1⟩ := mg_partial_bound (mg_time_smooth j) hdet zero_lt_one y k
  have hJd : DifferentiableAt ℝ J A := hWd.congr_of_eventuallyEq hJW
  have hp : p ∈ mgOpen n := ⟨hdet, zero_lt_one⟩
  have h0 : ‖J A‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2) := by
    rw [hJW.self_of_nhds]
    exact hW0.trans ((mg_time_jet_norm j k hj hp).trans
      (hfull A hA y (k + j) (by omega)))
  have h1 : ‖fderiv ℝ J A‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2) := by
    rw [hJW.fderiv_eq]
    exact hW1.trans ((mg_time_jet_norm j (k + 1) hj hp).trans
      (hfull A hA y (k + 1 + j) (by omega)))
  let a := t ^ (-(n : ℝ) / 2) * (t⁻¹) ^ j * ((Real.sqrt t)⁻¹) ^ k
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hscale : (fun B : KernelMatrix n => gaussianMixedJet k j B t z) =ᶠ[𝓝 A]
      (fun B => a • J B) := by
    filter_upwards [hdetOpen.mem_nhds hdet] with B hB
    exact mg_jet_scaling hB ht k j hj z
  have hder := (hJd.hasFDerivAt.const_smul a).congr_of_eventuallyEq hscale
  refine ⟨hder.differentiableAt, ?_⟩
  have hfd : fderiv ℝ (fun B : KernelMatrix n => gaussianMixedJet k j B t z) A =
      a • fderiv ℝ J A := hder.fderiv
  have hval : gaussianMixedJet k j A t z = a • J A := hscale.self_of_nhds
  have hy : ‖y‖ ^ 2 = ‖z‖ ^ 2 / t := by
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg t)),
      mul_pow, inv_pow, Real.sq_sqrt ht.le, div_eq_mul_inv, mul_comm]
  have ha' : a = t ^ (-(n : ℝ) / 2 - (k : ℝ) / 2 - (j : ℝ)) :=
    mg_scaling_power ht
  have hfdNorm : ‖a • fderiv ℝ J A‖ ≤ a * ‖fderiv ℝ J A‖ := by
    have h := ContinuousLinearMap.opNorm_smul_le a (fderiv ℝ J A)
    have hsimpa := h
    simp only [Real.norm_of_nonneg ha] at hsimpa
    exact hsimpa
  have hexp : -c * (‖z‖ ^ 2 / t) = -c * ‖z‖ ^ 2 / t := by ring
  rw [hval, hfd]
  calc
    _ ≤ a * ‖J A‖ + a * ‖fderiv ℝ J A‖ := by
      apply add_le_add _ hfdNorm
      rw [norm_smul, Real.norm_of_nonneg ha]
    _ ≤ a * (C * Real.exp (-c * ‖y‖ ^ 2)) +
        a * (C * Real.exp (-c * ‖y‖ ^ 2)) :=
      add_le_add (mul_le_mul_of_nonneg_left h0 ha) (mul_le_mul_of_nonneg_left h1 ha)
    _ = (2 * C) * a * Real.exp (-c * ‖y‖ ^ 2) := by ring
    _ = _ := by rw [ha', hy, hexp]
/-- The symmetric matrices satisfying the fixed lower and upper quadratic-form
bounds constitute a convex set in the space of matrix entries. -/
 theorem gaussian_elliptic_convex {n : ℕ} (lam Λ : ℝ) :
    Convex ℝ {A : KernelMatrix n | MatrixElliptic lam Λ A} := by
  intro A hA B hB a b ha hb hab
  change MatrixElliptic lam Λ A at hA
  change MatrixElliptic lam Λ B at hB
  change MatrixElliptic lam Λ (a • A + b • B)
  constructor
  · ext i j
    have haij : A j i = A i j := congrArg (fun M : KernelMatrix n => M i j) hA.1
    have hbij : B j i = B i j := congrArg (fun M : KernelMatrix n => M i j) hB.1
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, haij, hbij]
  · intro z
    have hlin : matrixQuadratic (a • A + b • B) z =
        a * matrixQuadratic A z + b * matrixQuadratic B z := by
      unfold matrixQuadratic
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hlin]
    constructor
    · calc
        lam * ‖z‖ ^ 2 = a * (lam * ‖z‖ ^ 2) + b * (lam * ‖z‖ ^ 2) := by
          rw [← add_mul, hab, one_mul]
        _ ≤ a * matrixQuadratic A z + b * matrixQuadratic B z :=
          add_le_add (mul_le_mul_of_nonneg_left (hA.2 z).1 ha)
            (mul_le_mul_of_nonneg_left (hB.2 z).1 hb)
    · calc
        a * matrixQuadratic A z + b * matrixQuadratic B z ≤
            a * (Λ * ‖z‖ ^ 2) + b * (Λ * ‖z‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (hA.2 z).2 ha)
            (mul_le_mul_of_nonneg_left (hB.2 z).2 hb)
        _ = Λ * ‖z‖ ^ 2 := by rw [← add_mul, hab, one_mul]
/-- P01: changing the frozen matrix preserves a Gaussian majorant and costs one
factor of the matrix difference. -/
theorem gaussian_matrix_difference_majorant {n : ℕ} (hn : 0 < n)
    {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ A B : KernelMatrix n,
      MatrixElliptic lam Λ A → MatrixElliptic lam Λ B →
      ∀ k j : ℕ, k + 2 * j ≤ 3 →
      ∀ t : ℝ, 0 < t →
      ∀ z : E n,
        ‖gaussianMixedJet k j A t z - gaussianMixedJet k j B t z‖ ≤
          C * ‖A - B‖ *
            t ^ (-(n : ℝ) / 2 - (k : ℝ) / 2 - (j : ℝ)) *
            Real.exp (-c * ‖z‖ ^ 2 / t) := by
  obtain ⟨C, c, hC, hc, h⟩ := gaussian_mixed_majorants hn hlam hlamΛ
  refine ⟨C, c, hC, hc, ?_⟩
  intro A B hA hB k j hkj t ht z
  let S : Set (KernelMatrix n) := {M | MatrixElliptic lam Λ M}
  let f := fun M : KernelMatrix n => gaussianMixedJet k j M t z
  let K : ℝ := C * t ^ (-(n : ℝ) / 2 - (k : ℝ) / 2 - (j : ℝ)) *
    Real.exp (-c * ‖z‖ ^ 2 / t)
  have hconv : Convex ℝ S := gaussian_elliptic_convex lam Λ
  have hAs : A ∈ S := hA
  have hBs : B ∈ S := hB
  have hdiff : ∀ M ∈ S, DifferentiableAt ℝ f M := by
    intro M hM
    exact (h M hM k j hkj t ht z).1
  have hbound : ∀ M ∈ S, ‖fderiv ℝ f M‖ ≤ K := by
    intro M hM
    exact (le_add_of_nonneg_left (norm_nonneg (f M))).trans (h M hM k j hkj t ht z).2
  calc
    ‖gaussianMixedJet k j A t z - gaussianMixedJet k j B t z‖ ≤ K * ‖A - B‖ :=
      hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hbound hBs hAs
    _ = C * ‖A - B‖ * t ^ (-(n : ℝ) / 2 - (k : ℝ) / 2 - (j : ℝ)) *
        Real.exp (-c * ‖z‖ ^ 2 / t) := by
      dsimp [K]
      ring
end
end Chemotaxis.HigherDim.Existence
end


