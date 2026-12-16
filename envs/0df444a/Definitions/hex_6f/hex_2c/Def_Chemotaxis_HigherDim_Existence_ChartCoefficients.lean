-- Prove2me | Definitions.hex_6f.hex_2c.Def_Chemotaxis_HigherDim_Existence_ChartCoefficients
-- name    : Chemotaxis_HigherDim_Existence_ChartCoefficients
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:21:36.38373+00:00
-- url     : https://prove2.me/theorems/6f2c0c70-7614-54fa-a442-b77203627223
-- title:
--   Normal chart coefficients and local Gaussian operators
-- statement:
--   For a normal chart of a smooth bounded domain in dimension $n>0$, and for every working radius $R$ strictly between zero and the chart radius, there exists a globally smooth extension of the chart principal matrix that agrees with it on the closed working box. The extension has uniform positive lower and finite upper quadratic-form bounds, a unit entry in the normal direction $k$, zero mixed normal and tangential entries in both directions, and bounded derivatives of every order. One such extension is selected for each chart at its atlas working radius. Every extension $M$ has a global bound $\|M(x)-M(y)\|\le L\|x-y\|$ for some $L\ge0$ and all $x,y\in\mathbb R^n$.
--
--   Writing $\Psi$ for the map from chart coordinates to physical points and $g=f\circ\Psi$, the exact Laplacian formula for $f$ of class $C^2$ on the chart target and $z$ in the open chart box is
--   $$
--   (\Delta f)(\Psi(z))=\sum_{i,j=1}^n a_{ij}(z)\,\partial_i\partial_j g(z)+\sum_{j=1}^n b_j(z)\,\partial_j g(z).
--   $$
--   For a boundary chart, $f$ of class $C^1$ on its target, and $z$ in the open chart box with $z_k=0$, the outward normal derivative at $\Psi(z)$ equals $-\partial_k g(z)$. For $f$ integrable on the intersection of the chart target with $\Omega$, the change of variables gives an integrable pullback on the intersection of the chart box with the model domain and preserves the integral when the pullback is multiplied by $|\det D\Psi|$. The model domain is the full space for an interior chart and the inward half-space for a boundary chart. The boundary hyperplane has zero Euclidean volume.
--
--   The coordinate input pulls back the product of a cutoff and the scalar datum and is zero outside the chart source. The local Gaussian uses the extended principal matrix frozen at the source point. The local approximate operator integrates this kernel against the coordinate input over the model domain. Its physical-volume representation includes the cutoff and the inverse Jacobian factor. Auxiliary facts concern box topology and compactness, smooth cutoffs valued in $[0,1]$ that equal one on a closed box of radius $r$ and vanish outside a closed box of radius $s$ for $0<r<s$, preservation of common ellipticity bounds and the normal block under convex combinations, bounded derivatives for smooth matrices equal to the identity off a compact set, and kernel continuity.
--
--   The extensions supply globally defined source matrices for the local Gaussian operators without changing the principal coefficients on the working boxes. The differential and volume identities specify how the local operators are related to the physical Laplacian, the homogeneous Neumann condition, and physical volume.
-- source:
--   Chemotaxis/HigherDim/Existence/ChartCoefficients.lean, lines 21-623, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ca.hex_db.Def_Chemotaxis_HigherDim_Existence_NormalBoundaryCharts
import Definitions.hex_47.hex_b5.Def_Chemotaxis_HigherDim_Existence_ReflectedGaussian
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology Laplacian
open scoped BigOperators ContDiff Matrix.Norms.Elementwise
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
/-- A bounded smooth elliptic extension of a chart's principal matrix.
Agreement is required on a closed working box strictly inside the chart. -/
structure ExtendedPrincipalCoefficients (c : NormalChart Ω φ k) (R : ℝ) where
  /-- The globally defined source-freezing matrix. -/
  matrix : E n → KernelMatrix n
  /-- Smoothness on the whole coordinate space. -/
  smooth : ContDiff ℝ ∞ matrix
  /-- A positive lower ellipticity constant. -/
  lower : ℝ
  /-- An upper ellipticity constant. -/
  upper : ℝ
  /-- Positivity of the lower constant. -/
  lower_pos : 0 < lower
  /-- The two bounds are ordered. -/
  lower_le_upper : lower ≤ upper
  /-- Uniform ellipticity on all coordinate points. -/
  elliptic : ∀ z, MatrixElliptic lower upper (matrix z)
  /-- Agreement with the actual transformed Laplacian on the working box. -/
  agrees : EqOn matrix (chartA c) (closedCoordBox n R)
  /-- Boundary charts retain their constant normal and zero mixed blocks. -/
  normal_block : c.boundary = true → ∀ z, NormalMatrixBlock k (matrix z)
  /-- The finitely many derivatives used by the parametrix estimates are bounded. -/
  derivative_bounds :
    ∀ p : ℕ, p ≤ 3 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : E n, ‖iteratedFDeriv ℝ p matrix z‖ ≤ C
/-- The coordinate functions are continuous. -/
 lemma cc_coord_cont (j : Fin n) : Continuous (fun z : E n => z j) :=
  PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j
/-- Open coordinate boxes are open in the Euclidean topology. -/
 lemma cc_box_open (r : ℝ) : IsOpen (coordBox n r) := by
  have he : coordBox n r = ⋂ j : Fin n, {z : E n | |z j| < r} := by
    ext z
    simp [coordBox]
  rw [he]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (cc_coord_cont j).abs continuous_const
/-- Closed coordinate boxes are compact, by the finite product of closed intervals. -/
 lemma cc_box_compact (r : ℝ) : IsCompact (closedCoordBox n r) := by
  let e : E n ≃ₜ (Fin n → ℝ) := PiLp.homeomorph 2 (fun _ : Fin n => ℝ)
  let K : Set (Fin n → ℝ) := {w | ∀ j, w j ∈ Icc (-r) r}
  have hK : IsCompact K := isCompact_pi_infinite (fun _ : Fin n => isCompact_Icc)
  have he : closedCoordBox n r = e.symm '' K := by
    ext z
    constructor
    · intro hz
      refine ⟨e z, ?_, e.symm_apply_apply z⟩
      intro j
      exact abs_le.mp (hz j)
    · rintro ⟨w, hw, rfl⟩
      intro j
      exact abs_le.mpr (hw j)
  rw [he]
  exact hK.image e.symm.continuous
/-- A smooth product cutoff equals one on the inner box and vanishes outside the outer box. -/
 lemma cc_box_cutoff {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ∃ w : E n → ℝ, ContDiff ℝ ∞ w ∧ (∀ z, 0 ≤ w z ∧ w z ≤ 1) ∧
      (∀ z ∈ closedCoordBox n r, w z = 1) ∧
      (∀ z, z ∉ closedCoordBox n s → w z = 0) := by
  have hs : 0 < s := hr.trans hrs
  have hden : 0 < s ^ 2 - r ^ 2 := by
    have h := mul_pos (sub_pos.mpr hrs) (add_pos hs hr)
    nlinarith only [h]
  let v (j : Fin n) (z : E n) :=
    Real.smoothTransition ((s ^ 2 - (z j) ^ 2) / (s ^ 2 - r ^ 2))
  let w (z : E n) := ∏ j : Fin n, v j z
  have hvcd (j : Fin n) : ContDiff ℝ ∞ (v j) := by
    let L : E n →L[ℝ] ℝ :=
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j
    have hL : ContDiff ℝ ∞ (fun z : E n => z j) := L.contDiff
    have harg : ContDiff ℝ ∞ (fun z : E n =>
        (s ^ 2 - (z j) ^ 2) / (s ^ 2 - r ^ 2)) :=
      (contDiff_const.sub (hL.pow 2)).div contDiff_const (fun _ => hden.ne')
    exact Real.smoothTransition.contDiff.comp harg
  refine ⟨w, contDiff_prod (fun j _ => hvcd j), ?_, ?_, ?_⟩
  · intro z
    exact ⟨Finset.prod_nonneg (fun j _ => Real.smoothTransition.nonneg _),
      Finset.prod_le_one (fun j _ => Real.smoothTransition.nonneg _)
        (fun j _ => Real.smoothTransition.le_one _)⟩
  · intro z hz
    have hvone (j : Fin n) : v j z = 1 := by
      have hsq : (z j) ^ 2 ≤ r ^ 2 := sq_le_sq.mpr
        (by simpa only [abs_of_nonneg hr.le] using hz j)
      apply Real.smoothTransition.one_of_one_le
      exact (le_div_iff₀ hden).mpr (by linarith only [hsq])
    simp [w, hvone]
  · intro z hz
    change ¬ ∀ j : Fin n, |z j| ≤ s at hz
    push Not at hz
    obtain ⟨j, hj⟩ := hz
    have hsq : s ^ 2 < (z j) ^ 2 := sq_lt_sq.mpr
      (by simpa only [abs_of_nonneg hs.le] using hj)
    have hvzero : v j z = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq.le) hden.le)
    exact Finset.prod_eq_zero (Finset.mem_univ j) hvzero
/-- The quadratic form of the identity is the squared Euclidean norm. -/
 lemma cc_identity_quadratic (z : E n) :
    matrixQuadratic (1 : KernelMatrix n) z = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold matrixQuadratic
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.one_apply, mul_ite, ite_mul, pow_two]
/-- Matrix quadratic forms are linear in the coefficient matrix. -/
 lemma cc_quadratic_mix (A B : KernelMatrix n) (w : ℝ) (z : E n) :
    matrixQuadratic (w • A + (1 - w) • B) z =
      w * matrixQuadratic A z + (1 - w) * matrixQuadratic B z := by
  unfold matrixQuadratic
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
/-- Convex combinations preserve common ellipticity bounds. -/
 lemma cc_elliptic_mix {l u : ℝ} {A B : KernelMatrix n}
    (hA : MatrixElliptic l u A) (hB : MatrixElliptic l u B)
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    MatrixElliptic l u (w • A + (1 - w) • B) := by
  refine ⟨?_, ?_⟩
  · ext i j
    have hAij : A j i = A i j := congrArg (fun M : KernelMatrix n => M i j) hA.1
    have hBij : B j i = B i j := congrArg (fun M : KernelMatrix n => M i j) hB.1
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, hAij, hBij]
  · intro z
    rw [cc_quadratic_mix]
    have hcomp : 0 ≤ 1 - w := sub_nonneg.mpr hw1
    constructor
    · have h₁ := mul_le_mul_of_nonneg_left (hA.2 z).1 hw0
      have h₂ := mul_le_mul_of_nonneg_left (hB.2 z).1 hcomp
      nlinarith only [h₁, h₂]
    · have h₁ := mul_le_mul_of_nonneg_left (hA.2 z).2 hw0
      have h₂ := mul_le_mul_of_nonneg_left (hB.2 z).2 hcomp
      nlinarith only [h₁, h₂]
/-- The identity has the normal block prescribed in a normal chart. -/
 lemma cc_identity_block (k : Fin n) : NormalMatrixBlock k (1 : KernelMatrix n) := by
  refine ⟨Matrix.one_apply_eq k, ?_⟩
  intro j hj
  exact ⟨Matrix.one_apply_ne hj.symm, Matrix.one_apply_ne hj⟩
/-- Convex combinations preserve the unit normal and the two zero mixed blocks. -/
 lemma cc_block_mix {A B : KernelMatrix n}
    (hA : NormalMatrixBlock k A) (hB : NormalMatrixBlock k B) (w : ℝ) :
    NormalMatrixBlock k (w • A + (1 - w) • B) := by
  constructor
  · simp only [Matrix.add_apply, Matrix.smul_apply, hA.1, hB.1, smul_eq_mul]
    ring
  · intro j hj
    obtain ⟨hAk, hAj⟩ := hA.2 j hj
    obtain ⟨hBk, hBj⟩ := hB.2 j hj
    simp [hAk, hAj, hBk, hBj]
/-- A smooth matrix equal to a constant off a compact set has bounded derivatives. -/
 lemma cc_global_derivative_bounds {M : E n → KernelMatrix n} {K : Set (E n)}
    (hM : ContDiff ℝ ∞ M) (hK : IsCompact K) (hconst : ∀ z, z ∉ K → M z = 1)
    (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖iteratedFDeriv ℝ p M z‖ ≤ C := by
  have hcont : Continuous (fun z => ‖iteratedFDeriv ℝ p M z‖) :=
    (contDiff_infty.mp hM p).continuous_iteratedFDeriv'.norm
  obtain ⟨B, hB⟩ := hK.bddAbove_image hcont.continuousOn
  let C := max 0 (max B ‖(1 : KernelMatrix n)‖)
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨C, hC, ?_⟩
  intro z
  by_cases hz : z ∈ K
  · exact (hB (mem_image_of_mem _ hz)).trans
      ((le_max_left B _).trans (le_max_right 0 _))
  · have he : M =ᶠ[𝓝 z] (fun _ => (1 : KernelMatrix n)) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with y hy
      exact hconst y hy
    have he' := (he.iteratedFDeriv (𝕜 := ℝ) p).self_of_nhds
    rw [he']
    by_cases hp : p = 0
    · subst p
      rw [norm_iteratedFDeriv_zero]
      exact (le_max_right B _).trans (le_max_right 0 _)
    · rw [iteratedFDeriv_const_of_ne hp]
      simpa only [Pi.zero_apply, norm_zero] using hC
/-- P03: cut off the chart coefficients before the chart edge and interpolate
with the identity matrix. Ellipticity is preserved by convexity. -/
theorem extended_principal_nonempty (_hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (c : NormalChart Ω φ k)
    {R : ℝ} (hR : 0 < R) (hRc : R < c.radius) :
    Nonempty (ExtendedPrincipalCoefficients c R) := by
  classical
  let s : ℝ := (R + c.radius) / 2
  have hRs : R < s := by dsimp [s]; linarith only [hRc]
  have hs : 0 < s := hR.trans hRs
  have hsc : s < c.radius := by dsimp [s]; linarith only [hRc]
  let K := closedCoordBox n s
  have hK : IsCompact K := cc_box_compact s
  have hKQ : K ⊆ coordBox n c.radius :=
    closedCoordBox_subset_coordBox hs.le hsc
  obtain ⟨w, hwcd, hw, hwone, hwzero⟩ := cc_box_cutoff (n := n) hR hRs
  obtain ⟨lam, Λ, hlam, hlamΛ, hell⟩ := chart_ellipticity c hs hsc
  let l := min lam 1
  let u := max Λ 1
  have hl : 0 < l := lt_min hlam zero_lt_one
  have hl1 : l ≤ 1 := min_le_right _ _
  have hu1 : 1 ≤ u := le_max_right _ _
  have hI : MatrixElliptic l u (1 : KernelMatrix n) := by
    refine ⟨by simp, ?_⟩
    intro z
    rw [cc_identity_quadratic]
    exact ⟨by simpa using mul_le_mul_of_nonneg_right hl1 (sq_nonneg ‖z‖),
      by simpa using mul_le_mul_of_nonneg_right hu1 (sq_nonneg ‖z‖)⟩
  have hA (z : E n) (hz : z ∈ K) : MatrixElliptic l u (chartA c z) := by
    refine ⟨?_, ?_⟩
    · ext i j
      exact chartA_symmetric c z j i
    · intro v
      have he : matrixQuadratic (chartA c z) v =
          ∑ i : Fin n, ∑ j : Fin n, chartA c z i j * v i * v j := by
        unfold matrixQuadratic
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [he]
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left lam 1)
          (sq_nonneg ‖v‖)).trans (hell z hz v).1,
        (hell z hz v).2.trans (mul_le_mul_of_nonneg_right (le_max_left Λ 1)
          (sq_nonneg ‖v‖))⟩
  let M (z : E n) : KernelMatrix n := w z • chartA c z + (1 - w z) • 1
  have hMconst : ∀ z, z ∉ K → M z = 1 := by
    intro z hz
    simp [M, hwzero z hz]
  have hMcd : ContDiff ℝ ∞ M := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ K
    · have hAz := (chart_coefficients_smooth c).1.contDiffAt
        ((cc_box_open c.radius).mem_nhds (hKQ hz))
      have hconst : ContDiffAt ℝ ∞ (fun _ : E n => (1 : KernelMatrix n)) z :=
        contDiffAt_const
      have hwz : ContDiffAt ℝ ∞ w z := hwcd.contDiffAt
      have hwz' : ContDiffAt ℝ ∞ (fun y => 1 - w y) z := contDiffAt_const.sub hwz
      exact (hwz.smul hAz).add (hwz'.smul hconst)
    · have he : M =ᶠ[𝓝 z] (fun _ => (1 : KernelMatrix n)) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with y hy
        exact hMconst y hy
      exact contDiffAt_const.congr_of_eventuallyEq he
  refine ⟨⟨M, hMcd, l, u, hl, hl1.trans hu1, ?_, ?_, ?_, ?_⟩⟩
  · intro z
    by_cases hz : z ∈ K
    · exact cc_elliptic_mix (hA z hz) hI (hw z).1 (hw z).2
    · rw [hMconst z hz]
      exact hI
  · intro z hz
    simp [M, hwone z hz]
  · intro hc z
    by_cases hz : z ∈ K
    · obtain ⟨hkk, hmix⟩ := normal_chart_principal_block hΩ c hc (hKQ hz)
      have hblock : NormalMatrixBlock k (chartA c z) := by
        refine ⟨hkk, ?_⟩
        intro j hj
        exact ⟨hmix j hj, (chartA_symmetric c z j k).trans (hmix j hj)⟩
      exact cc_block_mix hblock (cc_identity_block k) (w z)
    · rw [hMconst z hz]
      exact cc_identity_block k
  · intro p _
    exact cc_global_derivative_bounds hMcd hK hMconst p
/-- P03: choose one of the extensions proved to exist for each atlas chart. -/
def extendedAtlasCoefficients (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k) :
    ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i) :=
  fun i => Classical.choice
    (extended_principal_nonempty hn hΩ (A.chart i)
      (A.workRadius_pos i) (A.workRadius_lt i))
/-- P03: the extension's first-derivative bound gives a global matrix Lipschitz
bound, including points outside the original chart. -/
theorem extended_principal_lipschitz (c : NormalChart Ω φ k) {R : ℝ}
    (a : ExtendedPrincipalCoefficients c R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : E n, ‖a.matrix x - a.matrix y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨L, hL, hbound⟩ := a.derivative_bounds 1 (by decide)
  have hd : Differentiable ℝ a.matrix := a.smooth.differentiable (by simp)
  refine ⟨L, hL, ?_⟩
  intro x y
  refine Convex.norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := a.matrix) (s := (univ : Set (E n))) (fun z _ => hd z)
    ?_ (convex_univ : Convex ℝ (univ : Set (E n))) (mem_univ y) (mem_univ x)
  intro z _
  exact (norm_iteratedFDeriv_one (𝕜 := ℝ) (x := z) a.matrix).ge.trans (hbound z)
/-- P04: exact pullback formula for the Euclidean Laplacian. -/
theorem laplacian_chart_pullback (c : NormalChart Ω φ k)
    {f : Scalar n} (hf : ContDiffOn ℝ 2 f c.target)
    {z : E n} (hz : z ∈ coordBox n c.radius) :
    Δ f (c.ofChart z) =
      (∑ i, ∑ j, chartA c z i j *
        fderiv ℝ (fderiv ℝ (fun y => f (c.ofChart y))) z
          (coordBasis n i) (coordBasis n j)) +
      ∑ j, chartB c z j *
        fderiv ℝ (fun y => f (c.ofChart y)) z (coordBasis n j) := by
  exact chart_laplacian_formula c hf hz
/-- P04: the outward normal derivative is minus the inward coordinate derivative
at a boundary-chart boundary point. -/
theorem normal_derivative_chart_pullback
    (hΩ : IsSmoothBoundedDomain Ω φ) (c : NormalChart Ω φ k)
    (hc : c.boundary = true) {f : Scalar n}
    (hf : ContDiffOn ℝ 1 f c.target)
    {z : E n} (hz : z ∈ coordBox n c.radius) (hzk : z k = 0) :
    fderiv ℝ f (c.ofChart z) (outwardNormal φ (c.ofChart z)) =
      -fderiv ℝ (fun y => f (c.ofChart y)) z (coordBasis n k) := by
  exact chart_normal_derivative_formula hΩ c hc hf hz hzk
/-- The determinant in the orthonormal coordinate basis is the derivative determinant. -/
 lemma cc_jacobian_det (c : NormalChart Ω φ k) (z : E n) :
    chartJacobian c z = |(fderiv ℝ c.ofChart z).det| := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hm : (fun i j : Fin n => (fderiv ℝ c.ofChart z (coordBasis n j)) i) =
      LinearMap.toMatrix b b (fderiv ℝ c.ofChart z).toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [b, coordBasis]
  unfold chartJacobian
  rw [hm, LinearMap.det_toMatrix]
/-- The coordinate hyperplane is null for Euclidean volume. -/
 lemma cc_hyperplane_null (k : Fin n) :
    volume {z : E n | z k = 0} = 0 := by
  classical
  let S : Fin n → Set ℝ := fun i => if i = k then {0} else univ
  have hS : volume (Set.pi univ S) = 0 := by
    rw [volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [S])
  let e : E n ≃ᵐ (Fin n → ℝ) := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have he : MeasurePreserving e :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have heq : {z : E n | z k = 0} = e ⁻¹' Set.pi univ S := by
    ext z
    constructor
    · intro hz
      change z k = 0 at hz
      change ∀ i ∈ (univ : Set (Fin n)), z i ∈ S i
      intro i _
      by_cases hi : i = k
      · subst i
        simpa [S] using hz
      · simp [S, hi]
    · intro hz
      change ∀ i ∈ (univ : Set (Fin n)), z i ∈ S i at hz
      have hk := hz k (mem_univ k)
      simpa [S] using hk
  rw [heq, he.measure_preimage_equiv]
  exact hS
/-- The model domain is measurable for both chart kinds. -/
 lemma cc_model_measurable (k : Fin n) (b : Bool) :
    MeasurableSet (modelDomain k b) := by
  by_cases hb : b = true
  · rw [modelDomain, if_pos hb, coordinateHalfSpace]
    exact (isClosed_le continuous_const (cc_coord_cont k)).measurableSet
  · simp [modelDomain, hb]
/-- P04: the exact volume change of variables. The difference between the open
and closed model half-space is a null hyperplane. -/
theorem chart_integral_change_of_variables
    (_hn : 0 < n) (_hΩ : IsSmoothBoundedDomain Ω φ)
    (c : NormalChart Ω φ k) {f : Scalar n}
    (hf : IntegrableOn f (c.target ∩ Ω)) :
    IntegrableOn
      (fun z => chartJacobian c z * f (c.ofChart z))
      (coordBox n c.radius ∩ modelDomain k c.boundary) ∧
    (∫ x in c.target ∩ Ω, f x) =
      ∫ z in coordBox n c.radius ∩ modelDomain k c.boundary,
        chartJacobian c z * f (c.ofChart z) := by
  classical
  let Q := coordBox n c.radius
  let S : Set (E n) := Q ∩ (if c.boundary = true then {z | 0 < z k} else univ)
  have hQ : IsOpen Q := cc_box_open c.radius
  have hSopen : IsOpen S := by
    dsimp only [S]
    apply hQ.inter
    split
    · exact isOpen_lt continuous_const (cc_coord_cont k)
    · exact isOpen_univ
  have hphys (z : E n) (hz : z ∈ Q) :
      z ∈ S ↔ c.ofChart z ∈ Ω := by
    by_cases hc : c.boundary = true
    · simpa only [S, if_pos hc, mem_inter_iff, hz, true_and, mem_ofPred_eq] using
        (c.boundary_domain hc z hz).symm
    · have hc' : c.boundary = false := by cases hb : c.boundary <;> simp_all
      have hmem : c.ofChart z ∈ Ω := c.interior_domain hc' (c.maps_of hz)
      simp [S, hc, hz, hmem]
  have himage : c.ofChart '' S = c.target ∩ Ω := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨c.maps_of hz.1, (hphys z hz.1).mp hz⟩
    · intro hx
      refine ⟨c.toChart x, (hphys _ (c.maps_to hx.1)).mpr ?_, c.right_inv x hx.1⟩
      rw [c.right_inv x hx.1]
      exact hx.2
  have hinj : InjOn c.ofChart S := by
    intro x hx y hy he
    calc
      x = c.toChart (c.ofChart x) := (c.left_inv x hx.1).symm
      _ = c.toChart (c.ofChart y) := congrArg c.toChart he
      _ = y := c.left_inv y hy.1
  have hd (z : E n) (hz : z ∈ S) :
      HasFDerivWithinAt c.ofChart (fderiv ℝ c.ofChart z) S z :=
    ((c.smooth_of.contDiffAt (hQ.mem_nhds hz.1)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hf' : IntegrableOn f (c.ofChart '' S) := by rwa [himage]
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    volume hSopen.measurableSet hd hinj f).mp hf'
  have hi' : IntegrableOn (fun z => chartJacobian c z * f (c.ofChart z)) S := by
    simpa only [← cc_jacobian_det, smul_eq_mul] using hi
  have hval : (∫ x in c.target ∩ Ω, f x) =
      ∫ z in S, chartJacobian c z * f (c.ofChart z) := by
    simpa only [himage, ← cc_jacobian_det, smul_eq_mul] using
      integral_image_eq_integral_abs_det_fderiv_smul volume hSopen.measurableSet hd hinj f
  have hnz : ∀ᵐ z : E n ∂volume, z k ≠ 0 := by
    rw [ae_iff]
    simpa using cc_hyperplane_null k
  let D : Set (E n) := Q ∩ modelDomain k c.boundary
  have hsets : S =ᵐ[volume] D := by
    filter_upwards [hnz] with z hz
    apply propext
    change z ∈ S ↔ z ∈ D
    by_cases hc : c.boundary = true
    · simp only [S, D, modelDomain, if_pos hc, coordinateHalfSpace,
        mem_inter_iff, mem_ofPred_eq]
      constructor
      · exact fun h => ⟨h.1, h.2.le⟩
      · exact fun h => ⟨h.1, lt_of_le_of_ne h.2 hz.symm⟩
    · simp [S, D, modelDomain, hc]
  exact ⟨hi'.congr_set_ae hsets.symm, hval.trans (setIntegral_congr_set hsets)⟩
/-- A coordinate input with explicit zero extension outside the chart source. -/
def chartCoordinateInput (c : NormalChart Ω φ k)
    (χ f : Scalar n) (η : E n) : ℝ := by
  classical
  exact if η ∈ coordBox n c.radius then χ (c.ofChart η) * f (c.ofChart η) else 0
/-- The source-frozen kernel belonging to one extended chart. -/
def chartKernel (c : NormalChart Ω φ k) {R : ℝ}
    (a : ExtendedPrincipalCoefficients c R)
    (t : ℝ) (ξ η : E n) : ℝ :=
  modelGaussian k c.boundary (a.matrix η) t ξ η
/-- The local approximate operator uses coordinate volume. -/
def chartApprox (c : NormalChart Ω φ k) {R : ℝ}
    (a : ExtendedPrincipalCoefficients c R) (χ : Scalar n)
    (t : ℝ) (f : Scalar n) (ξ : E n) : ℝ :=
  ∫ η in modelDomain k c.boundary,
    chartKernel c a t ξ η * chartCoordinateInput c χ f η
/-- The same local kernel expressed against physical volume. Its inverse
Jacobian factor is essential. -/
def chartPhysicalKernel (c : NormalChart Ω φ k) {R : ℝ}
    (a : ExtendedPrincipalCoefficients c R) (χ : Scalar n)
    (t : ℝ) (ξ y : E n) : ℝ := by
  classical
  exact if y ∈ c.target then
    χ y * chartKernel c a t ξ (c.toChart y) /
      chartJacobian c (c.toChart y)
  else 0
/-- The source-frozen coordinate kernel is continuous for each positive time. -/
 lemma cc_kernel_continuous (c : NormalChart Ω φ k) {R : ℝ}
    (a : ExtendedPrincipalCoefficients c R) {t : ℝ} (ht : 0 < t) (ξ : E n) :
    Continuous (fun η => chartKernel c a t ξ η) := by
  have ha := a.smooth.continuous
  have hgauss := (matrixGaussian_joint_contDiff (n := n)).continuousOn
  have hcomp (v : E n → E n) (hv : Continuous v) :
      Continuous (fun η => matrixGaussian (a.matrix η) t (ξ - v η)) := by
    let F : E n → KernelMatrix n × (ℝ × E n) :=
      fun η => (a.matrix η, (t, ξ - v η))
    have hF : Continuous F := ha.prodMk (continuous_const.prodMk (continuous_const.sub hv))
    have hmap : MapsTo F univ {q | 0 < Matrix.det q.1 ∧ 0 < q.2.1} :=
      fun η _ => ⟨matrixElliptic_det_pos a.lower_pos a.lower_le_upper (a.elliptic η), ht⟩
    exact continuousOn_univ.mp (hgauss.comp hF.continuousOn hmap)
  by_cases hc : c.boundary = true
  · have href : Continuous (coordinateReflection k : E n → E n) := by
      have hs : Continuous (fun z : E n => (2 : ℝ) * z k) :=
        continuous_const.mul (cc_coord_cont k)
      exact continuous_id.sub (hs.smul continuous_const)
    have hsimpa := (hcomp id continuous_id).add (hcomp _ href)
    first
      | exact hsimpa
      | (have hsimpa := hsimpa;
         simp only [chartKernel, modelGaussian, if_pos hc, reflectedGaussian, id_eq] at hsimpa ⊢;
         exact hsimpa)
  · simpa only [chartKernel, modelGaussian, if_neg hc, id_eq] using hcomp id continuous_id
/-- A compactly supported cutoff removes the possible discontinuity at the chart edge. -/
 lemma cc_physical_continuous (c : NormalChart Ω φ k) {R : ℝ}
    (a : ExtendedPrincipalCoefficients c R) {χ : Scalar n}
    (hχ : Continuous χ) (hχs : tsupport χ ⊆ c.target)
    {t : ℝ} (ht : 0 < t) (ξ : E n) :
    Continuous (fun y => chartPhysicalKernel c a χ t ξ y) := by
  classical
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ c.target
  · have hto := c.smooth_to.continuousOn.continuousAt (c.target_open.mem_nhds hy)
    have hK := (cc_kernel_continuous c a ht ξ).continuousAt.comp hto
    have hJ := ((chart_coefficients_smooth c).2.2.continuousOn.continuousAt
      ((cc_box_open c.radius).mem_nhds (c.maps_to hy))).comp hto
    have hJ0 : chartJacobian c (c.toChart y) ≠ 0 :=
      (chartJacobian_pos c (c.maps_to hy)).ne'
    have hformula : ContinuousAt (fun z =>
        χ z * chartKernel c a t ξ (c.toChart z) / chartJacobian c (c.toChart z)) y :=
      (hχ.continuousAt.mul hK).div hJ hJ0
    apply hformula.congr_of_eventuallyEq
    filter_upwards [c.target_open.mem_nhds hy] with z hz
    simp [chartPhysicalKernel, hz]
  · have hys : y ∉ tsupport χ := fun h => hy (hχs h)
    have hclosed : IsClosed (tsupport χ) := isClosed_closure
    have he : (fun z => chartPhysicalKernel c a χ t ξ z) =ᶠ[𝓝 y]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hclosed.isOpen_compl.mem_nhds hys] with z hz
      have hzero : χ z = 0 := by
        by_contra hne
        exact hz (subset_closure (show z ∈ Function.support χ from hne))
      by_cases hzt : z ∈ c.target <;> simp [chartPhysicalKernel, hzt, hzero]
    exact continuousAt_const.congr_of_eventuallyEq he
/-- P04: the coordinate-volume and physical-volume formulas agree. -/
theorem chartApprox_eq_physical_integral
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) {t : ℝ} (ht : 0 < t)
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) (ξ : E n) :
    IntegrableOn
        (fun y => chartPhysicalKernel (A.chart i) (a i) (A.cutoff i) t ξ y * f y)
        Ω ∧
      chartApprox (A.chart i) (a i) (A.cutoff i) t f ξ =
        ∫ y in Ω,
          chartPhysicalKernel (A.chart i) (a i) (A.cutoff i) t ξ y * f y := by
  classical
  let c := A.chart i
  let χ := A.cutoff i
  let Q := coordBox n c.radius
  let D := modelDomain k c.boundary
  let F (y : E n) := chartPhysicalKernel c (a i) χ t ξ y * f y
  let G (z : E n) := chartKernel c (a i) t ξ z * chartCoordinateInput c χ f z
  have hFcont : ContinuousOn F (closure Ω) :=
    (cc_physical_continuous c (a i) (A.cutoff_smooth i).continuous
      (A.cutoff_support i) ht ξ).continuousOn.mul hf
  have hFint : IntegrableOn F Ω :=
    (hFcont.integrableOn_compact (compact_closure hΩ)).mono_set subset_closure
  refine ⟨hFint, ?_⟩
  have hFint' : IntegrableOn F (c.target ∩ Ω) := hFint.mono_set inter_subset_right
  have hcov := (chart_integral_change_of_variables hn hΩ c hFint').2
  have hphys : (∫ y in Ω, F y) = ∫ y in c.target ∩ Ω, F y := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.isOpen.measurableSet
      inter_subset_right
    intro y hy
    have hyt : y ∉ c.target := fun h => hy.2 ⟨h, hy.1⟩
    simp [F, chartPhysicalKernel, hyt]
  have hcoord : (∫ z in D, G z) = ∫ z in Q ∩ D, G z := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (cc_model_measurable k c.boundary) inter_subset_right
    intro z hz
    have hzQ : z ∉ Q := fun h => hz.2 ⟨h, hz.1⟩
    simp [G, chartCoordinateInput, Q, hzQ]
  have heq : EqOn G (fun z => chartJacobian c z * F (c.ofChart z)) (Q ∩ D) := by
    intro z hz
    have hzQ : z ∈ coordBox n c.radius := hz.1
    have hzt : c.ofChart z ∈ c.target := c.maps_of hzQ
    have hJ : chartJacobian c z ≠ 0 := (chartJacobian_pos c hzQ).ne'
    dsimp only [G, F]
    rw [chartCoordinateInput, if_pos hzQ, chartPhysicalKernel, if_pos hzt, c.left_inv z hzQ]
    field_simp [hJ]
  calc
    chartApprox c (a i) χ t f ξ = (∫ z in D, G z) := rfl
    _ = (∫ z in Q ∩ D, G z) := hcoord
    _ = (∫ z in Q ∩ D, chartJacobian c z * F (c.ofChart z)) :=
      setIntegral_congr_fun ((cc_box_open c.radius).measurableSet.inter
        (cc_model_measurable k c.boundary)) heq
    _ = (∫ y in c.target ∩ Ω, F y) := hcov.symm
    _ = (∫ y in Ω, F y) := hphys.symm
end
end Chemotaxis.HigherDim.Existence
end


