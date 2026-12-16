-- Prove2me | Definitions.hex_ca.hex_db.Def_Chemotaxis_HigherDim_Existence_NormalBoundaryCharts
-- name    : Chemotaxis_HigherDim_Existence_NormalBoundaryCharts
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:10:27.64756+00:00
-- url     : https://prove2.me/theorems/cadb7f5d-289f-527a-9a0a-99f1a31339cf
-- title:
--   Boundary-normal coordinates for the Neumann Laplacian
-- statement:
--   The bundle introduces smooth interior and boundary charts for a domain $\Omega\subset\mathbb R^n$ with defining function $\phi$. Each chart has an open coordinate box of radius $R>0$ and a designated coordinate $k\in\{1,\ldots,n\}$. The integration model is the corresponding half-space for boundary charts and $\mathbb R^n$ for interior charts. If $\Psi$ maps physical points to coordinates and $\Phi$ is its inverse, the principal matrix, first-order coefficients, and physical volume density are
--   $$
--    A_{ij}(z)=\sum_{\ell=1}^n\partial_\ell\Psi_i(\Phi(z))\,\partial_\ell\Psi_j(\Phi(z)),\qquad B_j(z)=(\Delta\Psi_j)(\Phi(z)),\qquad J(z)=|\det D\Phi(z)|.
--   $$
--   The matrix is symmetric at every coordinate point. All three coefficients are smooth on the open coordinate box, where $J>0$. For every $0<r<R$, there exist $0<\lambda\le\Lambda$ such that
--   $$
--    \lambda\|\xi\|^2\le\sum_{i,j=1}^n A_{ij}(z)\xi_i\xi_j\le\Lambda\|\xi\|^2\qquad\text{for all }z\in[-r,r]^n\text{ and all }\xi\in\mathbb R^n.
--   $$
--   For a smooth bounded domain, every interior point is the image of the coordinate origin under an interior translation chart. The bundle also treats boundary chart existence, the normal block of the principal matrix, the coordinate formulas for the Laplacian and outward normal derivative, and the construction of an atlas with smooth cutoffs and coefficient bounds.
--
--   The charts express the Laplacian and physical volume in local coordinates and identify the homogeneous Neumann condition with vanishing differentiation in the designated normal coordinate at the flattened boundary. The cutoffs with vanishing normal derivative allow localization without changing that boundary condition.
-- source:
--   Chemotaxis/HigherDim/Existence/NormalBoundaryCharts.lean, lines 30-1986, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_71.hex_01.Def_Chemotaxis_HigherDim_Existence_Geometry
import Mathlib

set_option maxSynthPendingDepth 3

section
open Set Filter Topology InnerProductSpace
open Laplacian
open scoped ContDiff BigOperators Matrix.Norms.Elementwise
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ}
/-- A smooth interior or boundary chart with a specified normal coordinate. -/
structure NormalChart (Ω : Set (E n)) (φ : Scalar n) (k : Fin n) where
  /-- Whether this is a boundary chart. -/
  boundary : Bool
  /-- Radius of the open coordinate source box. -/
  radius : ℝ
  /-- The source box has positive radius. -/
  radius_pos : 0 < radius
  /-- The ambient target neighborhood. -/
  target : Set (E n)
  /-- The target is open. -/
  target_open : IsOpen target
  /-- The map from physical points to coordinates. -/
  toChart : E n → E n
  /-- The map from coordinates to physical points. -/
  ofChart : E n → E n
  /-- Smoothness of the inverse coordinate map. -/
  smooth_to : ContDiffOn ℝ ∞ toChart target
  /-- Smoothness of the parametrization. -/
  smooth_of : ContDiffOn ℝ ∞ ofChart (coordBox n radius)
  /-- Physical points in the target have valid coordinates. -/
  maps_to : MapsTo toChart target (coordBox n radius)
  /-- Coordinates in the source map into the target. -/
  maps_of : MapsTo ofChart (coordBox n radius) target
  /-- The coordinate inverse identity. -/
  left_inv :
    ∀ z ∈ coordBox n radius, toChart (ofChart z) = z
  /-- The physical inverse identity. -/
  right_inv :
    ∀ x ∈ target, ofChart (toChart x) = x
  /-- Positive normal coordinates describe the domain in a boundary chart. -/
  boundary_domain :
    boundary = true →
      ∀ z ∈ coordBox n radius, ofChart z ∈ Ω ↔ 0 < z k
  /-- Zero normal coordinates describe the boundary in a boundary chart. -/
  boundary_frontier :
    boundary = true →
      ∀ z ∈ coordBox n radius, ofChart z ∈ frontier Ω ↔ z k = 0
  /-- Boundary chart fibers are inward unit normal line segments. -/
  normal_form :
    boundary = true →
      ∀ z ∈ coordBox n radius,
        ofChart z =
          ofChart (normalProjection k z) -
            z k • outwardNormal φ (ofChart (normalProjection k z))
  /-- An interior chart has its entire target in the domain. -/
  interior_domain :
    boundary = false → target ⊆ Ω
  /-- Interior charts may be chosen as translations. -/
  interior_translation :
    boundary = false →
      ∃ center : E n, ∀ z ∈ coordBox n radius, ofChart z = center + z
/-- The principal matrix of the Laplacian in the coordinates of a chart. -/
noncomputable def chartA {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) (z : E n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    ∑ ℓ : Fin n,
      (fderiv ℝ c.toChart (c.ofChart z) (coordBasis n ℓ)) i *
        (fderiv ℝ c.toChart (c.ofChart z) (coordBasis n ℓ)) j
/-- The first-order coefficient of the Laplacian in chart coordinates. -/
noncomputable def chartB {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) (z : E n) (j : Fin n) : ℝ :=
  ∑ ℓ : Fin n,
    (fderiv ℝ (fderiv ℝ c.toChart) (c.ofChart z)
      (coordBasis n ℓ) (coordBasis n ℓ)) j
/-- The absolute Jacobian determinant for physical volume in chart coordinates. -/
noncomputable def chartJacobian {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) (z : E n) : ℝ :=
  |Matrix.det
    (fun i j : Fin n =>
      (fderiv ℝ c.ofChart z (coordBasis n j)) i)|
/-- The coordinate integration domain of a chart. -/
def chartModel {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) : Set (E n) :=
  if c.boundary then modelHalfSpace k else Set.univ
/-- An open coordinate box is a finite intersection of strict coordinate inequalities. -/
 lemma na_coordBox_open (R : ℝ) : IsOpen (coordBox n R) := by
  have he : coordBox n R = ⋂ j : Fin n, {z : E n | |z j| < R} := by
    ext z
    simp only [coordBox, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [he]
  apply isOpen_iInter_of_finite
  intro j
  have hc : Continuous (fun z : E n => z j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  exact isOpen_lt hc.abs continuous_const
/-- The Euclidean norm on a closed coordinate box has a simple uniform bound. -/
 lemma na_closed_box_norm_le {R : ℝ} (hR : 0 ≤ R)
    {z : E n} (hz : z ∈ closedCoordBox n R) :
    ‖z‖ ≤ ((n : ℝ) + 1) * R := by
  have hsq (j : Fin n) : (z j) ^ 2 ≤ R ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg hR]
    exact hz j
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hN : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    nlinarith only [hn, sq_nonneg (n : ℝ)]
  have hbound : ‖z‖ ^ 2 ≤ (((n : ℝ) + 1) * R) ^ 2 := by
    calc
      _ = ∑ j : Fin n, (z j) ^ 2 := EuclideanSpace.real_norm_sq_eq z
      _ ≤ ∑ _j : Fin n, R ^ 2 := Finset.sum_le_sum (fun j _ => hsq j)
      _ = (n : ℝ) * R ^ 2 := by simp
      _ ≤ ((n : ℝ) + 1) ^ 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_right hN (sq_nonneg R)
      _ = _ := by ring
  have h := abs_le_of_sq_le_sq hbound (mul_nonneg (by positivity) hR)
  simpa only [abs_of_nonneg (norm_nonneg z)] using h
/-- Closed coordinate boxes are compact in finite-dimensional Euclidean space. -/
 lemma na_closed_box_compact {R : ℝ} (hR : 0 ≤ R) :
    IsCompact (closedCoordBox n R) := by
  have he : closedCoordBox n R = ⋂ j : Fin n, {z : E n | |z j| ≤ R} := by
    ext z
    simp only [closedCoordBox, Set.mem_ofPred_eq, Set.mem_iInter]
  have hc : IsClosed (closedCoordBox n R) := by
    rw [he]
    apply isClosed_iInter
    intro j
    have h : Continuous (fun z : E n => z j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    exact isClosed_le h.abs continuous_const
  apply (isCompact_closedBall (0 : E n) (((n : ℝ) + 1) * R)).of_isClosed_subset hc
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
  exact na_closed_box_norm_le hR hz
/-- An interior point admits an interior translation chart. -/
theorem exists_interior_chart {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) (k : Fin n) {x : E n}
    (hx : x ∈ Ω) :
    ∃ c : NormalChart Ω φ k,
      c.boundary = false ∧ c.ofChart 0 = x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ.isOpen x hx
  let R : ℝ := (ε / 2) / ((n : ℝ) + 1)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hRval : ((n : ℝ) + 1) * R = ε / 2 := by
    dsimp only [R]
    rw [mul_comm ((n : ℝ) + 1), div_mul_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
  let T : Set (E n) := (fun y : E n => y - x) ⁻¹' coordBox n R
  have hT : IsOpen T :=
    (na_coordBox_open R).preimage (continuous_id.sub continuous_const)
  have hTΩ : T ⊆ Ω := by
    intro y hy
    change y - x ∈ coordBox n R at hy
    have hc : y - x ∈ closedCoordBox n R := fun j => (hy j).le
    have hn := na_closed_box_norm_le hR.le hc
    rw [hRval] at hn
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    exact hn.trans_lt (by linarith only [hε])
  let c : NormalChart Ω φ k :=
    { boundary := false
      radius := R
      radius_pos := hR
      target := T
      target_open := hT
      toChart := fun y => y - x
      ofChart := fun z => x + z
      smooth_to := (contDiff_id.sub contDiff_const).contDiffOn
      smooth_of := (contDiff_const.add contDiff_id).contDiffOn
      maps_to := fun _ hy => hy
      maps_of := by
        intro z hz
        change x + z - x ∈ coordBox n R
        have he : x + z - x = z := by abel
        rw [he]
        exact hz
      left_inv := by
        intro z _
        abel
      right_inv := by
        intro y _
        abel
      boundary_domain := by simp
      boundary_frontier := by simp
      normal_form := by simp
      interior_domain := fun _ => hTΩ
      interior_translation := fun _ => ⟨x, fun _ _ => rfl⟩ }
  exact ⟨c, rfl, by change x + 0 = x; simp⟩
/-- The principal matrix is symmetric at every coordinate point. -/
theorem chartA_symmetric {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) (z : E n) (i j : Fin n) :
    chartA c z i j = chartA c z j i := by
  unfold chartA
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
/-- Differentiating the coordinate inverse identity gives a left inverse. -/
 lemma na_deriv_inverse {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) {z : E n} (hz : z ∈ coordBox n c.radius) :
    (fderiv ℝ c.toChart (c.ofChart z)).comp (fderiv ℝ c.ofChart z) =
      ContinuousLinearMap.id ℝ (E n) := by
  have hbox := (na_coordBox_open (n := n) c.radius).mem_nhds hz
  have hto : DifferentiableAt ℝ c.toChart (c.ofChart z) :=
    (c.smooth_to.contDiffAt (c.target_open.mem_nhds (c.maps_of hz))).differentiableAt
      (by simp)
  have hof : DifferentiableAt ℝ c.ofChart z :=
    (c.smooth_of.contDiffAt hbox).differentiableAt (by simp)
  have he : (id : E n → E n) =ᶠ[𝓝 z] c.toChart ∘ c.ofChart := by
    filter_upwards [hbox] with y hy
    exact (c.left_inv y hy).symm
  have hd := (hto.hasFDerivAt.comp z hof.hasFDerivAt).congr_of_eventuallyEq he
  have h := hd.fderiv
  rw [fderiv_id] at h
  exact h.symm
/-- In the standard coordinate basis the derivative of the chart is invertible. -/
 lemma na_jacobian_pos {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) {z : E n} (hz : z ∈ coordBox n c.radius) :
    0 < chartJacobian c z := by
  classical
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let L := fderiv ℝ c.toChart (c.ofChart z)
  let M := fderiv ℝ c.ofChart z
  let A := LinearMap.toMatrix b b L.toLinearMap
  let B := LinearMap.toMatrix b b M.toLinearMap
  have hinv : L.comp M = ContinuousLinearMap.id ℝ (E n) := na_deriv_inverse c hz
  have hlin : L.toLinearMap.comp M.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    have h := congrArg (fun P : E n →L[ℝ] E n => P v) hinv
    exact h
  have hmat : A * B = 1 := by
    change LinearMap.toMatrix b b L.toLinearMap *
      LinearMap.toMatrix b b M.toLinearMap = 1
    rw [← LinearMap.toMatrix_comp b b b, hlin, LinearMap.toMatrix_id]
  have hdet : B.det ≠ 0 := by
    intro he
    have hd := congrArg Matrix.det hmat
    rw [Matrix.det_mul, he, mul_zero, Matrix.det_one] at hd
    exact zero_ne_one hd
  have hB : B = (fun i j : Fin n => (M (coordBasis n j)) i) := by
    apply Matrix.ext
    intro i j
    change LinearMap.toMatrix b b M.toLinearMap i j = (M (coordBasis n j)) i
    rw [LinearMap.toMatrix_apply]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, coordBasis]
    rfl
  unfold chartJacobian
  change 0 < |Matrix.det (fun i j : Fin n => (M (coordBasis n j)) i)|
  rw [← hB]
  exact abs_pos.mpr hdet
/-- Chart coefficients and the Jacobian are smooth on the coordinate source. -/
theorem chart_coefficients_smooth {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) :
    ContDiffOn ℝ ∞ (chartA c) (coordBox n c.radius) ∧
      ContDiffOn ℝ ∞ (fun z => chartB c z) (coordBox n c.radius) ∧
      ContDiffOn ℝ ∞ (chartJacobian c) (coordBox n c.radius) := by
  classical
  let S := coordBox n c.radius
  have hS : IsOpen S := na_coordBox_open _
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ c.toChart) c.target :=
    (contDiffOn_infty_iff_fderiv_of_isOpen c.target_open).mp c.smooth_to |>.2
  have hDD : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ c.toChart)) c.target :=
    (contDiffOn_infty_iff_fderiv_of_isOpen c.target_open).mp hD |>.2
  have hDo : ContDiffOn ℝ ∞ (fderiv ℝ c.ofChart) S :=
    (contDiffOn_infty_iff_fderiv_of_isOpen hS).mp c.smooth_of |>.2
  have hDA : ContDiffOn ℝ ∞ (fun z => fderiv ℝ c.toChart (c.ofChart z)) S :=
    hD.comp c.smooth_of c.maps_of
  have hDB : ContDiffOn ℝ ∞
      (fun z => fderiv ℝ (fderiv ℝ c.toChart) (c.ofChart z)) S :=
    hDD.comp c.smooth_of c.maps_of
  have hA (i j : Fin n) : ContDiffOn ℝ ∞
      (fun z => (fderiv ℝ c.toChart (c.ofChart z) (coordBasis n j)) i) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      (hDA.clm_apply contDiffOn_const)
  have hB (i j : Fin n) : ContDiffOn ℝ ∞
      (fun z => (fderiv ℝ (fderiv ℝ c.toChart) (c.ofChart z)
        (coordBasis n j) (coordBasis n j)) i) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      ((hDB.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  have hJ (i j : Fin n) : ContDiffOn ℝ ∞
      (fun z => (fderiv ℝ c.ofChart z (coordBasis n j)) i) S :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      (hDo.clm_apply contDiffOn_const)
  refine ⟨?_, ?_, ?_⟩
  · change ContDiffOn ℝ ∞
      (fun z i j => ∑ l : Fin n,
        (fderiv ℝ c.toChart (c.ofChart z) (coordBasis n l)) i *
          (fderiv ℝ c.toChart (c.ofChart z) (coordBasis n l)) j) S
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    exact ContDiffOn.sum (fun l _ => (hA i l).mul (hA j l))
  · apply contDiffOn_pi.mpr
    intro j
    unfold chartB
    exact ContDiffOn.sum (fun l _ => hB j l)
  · let J : E n → ℝ := fun z =>
      Matrix.det (Matrix.of fun i j : Fin n => (fderiv ℝ c.ofChart z (coordBasis n j)) i)
    have hJs : ContDiffOn ℝ ∞ J S := by
      dsimp only [J]
      simp_rw [Matrix.det_apply', Matrix.of_apply]
      exact ContDiffOn.sum (fun p _ => contDiffOn_const.mul
        (contDiffOn_prod (fun i _ => hJ (p i) i)))
    intro z hz
    have hj := hJs.contDiffAt (hS.mem_nhds hz)
    have hne : J z ≠ 0 := by
      intro he
      have hp := na_jacobian_pos c hz
      change 0 < |J z| at hp
      rw [he, abs_zero] at hp
      exact (lt_irrefl 0) hp
    rcases lt_or_gt_of_ne hne with hn | hp
    · have he : (fun y => |J y|) =ᶠ[𝓝 z] fun y => -J y := by
        have hnear : ∀ᶠ y in 𝓝 z, J y < 0 :=
          hj.continuousAt.tendsto (Iio_mem_nhds hn)
        filter_upwards [hnear] with y hy
        exact abs_of_neg hy
      exact (hj.neg.congr_of_eventuallyEq he).contDiffWithinAt
    · have he : (fun y => |J y|) =ᶠ[𝓝 z] J := by
        have hnear : ∀ᶠ y in 𝓝 z, 0 < J y :=
          hj.continuousAt.tendsto (Ioi_mem_nhds hp)
        filter_upwards [hnear] with y hy
        exact abs_of_pos hy
      exact (hj.congr_of_eventuallyEq he).contDiffWithinAt
/-- The Jacobian determinant does not vanish inside a chart. -/
theorem chartJacobian_pos {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) {z : E n}
    (hz : z ∈ coordBox n c.radius) :
    0 < chartJacobian c z := by
  exact na_jacobian_pos c hz
/-- Apply a continuous linear map to the coordinate expansion of a vector. -/
 lemma na_linear_expand {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : E n →L[ℝ] V) (v : E n) :
    L v = ∑ i : Fin n, v i • L (coordBasis n i) := by
  have he : (∑ i : Fin n, v i • coordBasis n i) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, coordBasis]
      using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  calc
    L v = L (∑ i : Fin n, v i • coordBasis n i) := congrArg L he.symm
    _ = _ := by simp only [map_sum, map_smul]
/-- Expand both arguments of a continuous bilinear form in coordinates. -/
 lemma na_bilinear_expand (B : E n →L[ℝ] (E n →L[ℝ] ℝ)) (u v : E n) :
    B u v = ∑ i : Fin n, ∑ j : Fin n,
      (u i * v j) * B (coordBasis n i) (coordBasis n j) := by
  calc
    _ = (∑ i : Fin n, u i • B (coordBasis n i)) v :=
      congrArg (fun L : E n →L[ℝ] ℝ => L v) (na_linear_expand B u)
    _ = _ := by
      simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [na_linear_expand (B (coordBasis n i)) v]
      simp only [smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
/-- Contract a coefficient array against the Gram matrix of a linear map. -/
 lemma na_gram_contract (L : E n →L[ℝ] E n) (a : Fin n → Fin n → ℝ) :
    (∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      (L (coordBasis n l)) i * (L (coordBasis n l)) j * a i j) =
      ∑ i : Fin n, ∑ j : Fin n,
        (∑ l : Fin n, (L (coordBasis n l)) i * (L (coordBasis n l)) j) * a i j := by
  calc
    _ = ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n,
        (L (coordBasis n l)) i * (L (coordBasis n l)) j * a i j :=
      Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        (L (coordBasis n l)) i * (L (coordBasis n l)) j * a i j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by simp only [Finset.sum_mul]
/-- The principal matrix has uniform ellipticity bounds on a smaller closed box. -/
theorem chart_ellipticity {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) {r : ℝ} (hr : 0 < r)
    (hrc : r < c.radius) :
    ∃ lam Λ : ℝ, 0 < lam ∧ lam ≤ Λ ∧
      ∀ z ∈ closedCoordBox n r, ∀ ξ : E n,
        lam * ‖ξ‖ ^ 2 ≤
          ∑ i : Fin n, ∑ j : Fin n, chartA c z i j * ξ i * ξ j ∧
        (∑ i : Fin n, ∑ j : Fin n, chartA c z i j * ξ i * ξ j) ≤
          Λ * ‖ξ‖ ^ 2 := by
  classical
  let K := closedCoordBox n r
  let U := Metric.sphere (0 : E n) 1
  let Q : E n × E n → ℝ := fun p =>
    ∑ i : Fin n, ∑ j : Fin n, chartA c p.1 i j * p.2 i * p.2 j
  have hsub : K ⊆ coordBox n c.radius :=
    closedCoordBox_subset_coordBox hr.le hrc
  have hQ (z v : E n) :
      Q (z, v) = ∑ l : Fin n,
        (∑ i : Fin n, (fderiv ℝ c.toChart (c.ofChart z) (coordBasis n l)) i * v i) ^ 2 := by
    let L := fderiv ℝ c.toChart (c.ofChart z)
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n,
          (∑ l : Fin n, (L (coordBasis n l)) i * (L (coordBasis n l)) j) *
            (v i * v j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        change chartA c z i j * v i * v j = chartA c z i j * (v i * v j)
        ring
      _ = ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (L (coordBasis n l)) i * (L (coordBasis n l)) j * (v i * v j) :=
        (na_gram_contract L (fun i j => v i * v j)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro l _
        rw [pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        change (L (coordBasis n l)) i * (L (coordBasis n l)) j * (v i * v j) =
          ((L (coordBasis n l)) i * v i) * ((L (coordBasis n l)) j * v j)
        ring
  have hpos (z v : E n) (hz : z ∈ K) (hv : v ≠ 0) : 0 < Q (z, v) := by
    let L := fderiv ℝ c.toChart (c.ofChart z)
    let M := fderiv ℝ c.ofChart z
    let P : E n →L[ℝ] ℝ := ∑ i : Fin n, v i • EuclideanSpace.proj (𝕜 := ℝ) i
    have hP (w : E n) : P w = ∑ i : Fin n, w i * v i := by
      simp only [P, _root_.sum_apply, _root_.smul_apply]
      apply Finset.sum_congr rfl
      intro i _
      change v i * w i = w i * v i
      exact mul_comm _ _
    by_contra hn
    have hs : (∑ l : Fin n, (P (L (coordBasis n l))) ^ 2) ≤ 0 := by
      simp only [hP, L]
      rw [← hQ z v]
      exact le_of_not_gt hn
    have hzero (l : Fin n) : P (L (coordBasis n l)) = 0 := by
      have hl : (P (L (coordBasis n l))) ^ 2 ≤
          ∑ j : Fin n, (P (L (coordBasis n j))) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (P (L (coordBasis n j))))
          (Finset.mem_univ l)
      by_contra hne
      exact (not_lt_of_ge (hl.trans hs)) (sq_pos_of_ne_zero hne)
    have hLM : L.comp M = ContinuousLinearMap.id ℝ (E n) :=
      na_deriv_inverse c (hsub hz)
    have hLMv : L (M v) = v :=
      congrArg (fun F : E n →L[ℝ] E n => F v) hLM
    have hzero' : P (L (M v)) = 0 := by
      change (P.comp L) (M v) = 0
      rw [na_linear_expand (P.comp L) (M v)]
      simp only [ContinuousLinearMap.comp_apply, hzero, smul_zero, Finset.sum_const_zero]
    rw [hLMv, hP] at hzero'
    have hnorm : ‖v‖ ^ 2 = 0 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa only [pow_two] using hzero'
    exact (ne_of_gt (pow_pos (norm_pos_iff.mpr hv) 2)) hnorm
  have hcompact : IsCompact (K ×ˢ U) :=
    (na_closed_box_compact hr.le).prod (isCompact_sphere (0 : E n) 1)
  have hne : (K ×ˢ U).Nonempty := by
    refine ⟨(0, coordBasis n k), ?_, ?_⟩
    · change ∀ j : Fin n, |(0 : E n) j| ≤ r
      intro j
      simpa using hr.le
    · change coordBasis n k ∈ Metric.sphere (0 : E n) 1
      simp [coordBasis]
  have hA := (chart_coefficients_smooth c).1
  have hAc (i j : Fin n) : ContDiffOn ℝ ∞
      (fun p : E n × E n => chartA c p.1 i j) (K ×ˢ U) :=
    ((contDiffOn_pi.mp ((contDiffOn_pi.mp hA) i)) j).comp
      contDiff_fst.contDiffOn (fun p hp => hsub hp.1)
  have hvc (i : Fin n) : ContDiffOn ℝ ∞
      (fun p : E n × E n => p.2 i) (K ×ˢ U) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).contDiffOn
  have hQc : ContinuousOn Q (K ×ˢ U) := by
    have hc : ContDiffOn ℝ ∞ Q (K ×ˢ U) := by
      unfold Q
      exact ContDiffOn.sum (fun i _ =>
        ContDiffOn.sum (fun j _ => ((hAc i j).mul (hvc i)).mul (hvc j)))
    exact hc.continuousOn
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn hne hQc
  obtain ⟨q, hq, hmax⟩ := hcompact.exists_isMaxOn hne hQc
  have hpv : ‖p.2‖ = 1 := by
    simpa only [U, Metric.mem_sphere, dist_eq_norm, sub_zero] using hp.2
  have hpne : p.2 ≠ 0 := by
    intro he
    rw [he, norm_zero] at hpv
    exact zero_ne_one hpv
  have hlam : 0 < Q p := hpos p.1 p.2 hp.1 hpne
  have hscale (z v : E n) (s : ℝ) : Q (z, s • v) = s ^ 2 * Q (z, v) := by
    simp only [Q, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  refine ⟨Q p, Q q, hlam, hmin hq, ?_⟩
  intro z hz v
  by_cases hv : v = 0
  · subst v
    simp
  · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
        inv_mul_cancel₀ hnorm.ne']
    have huv : ‖v‖ • u = v := by
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
    have hzu : (z, u) ∈ K ×ˢ U := by
      refine ⟨hz, ?_⟩
      simpa only [U, Metric.mem_sphere, dist_eq_norm, sub_zero] using hu
    have hb : Q (z, v) = ‖v‖ ^ 2 * Q (z, u) := by
      calc
        _ = Q (z, ‖v‖ • u) := by rw [huv]
        _ = _ := hscale z u ‖v‖
    change Q p * ‖v‖ ^ 2 ≤ Q (z, v) ∧ Q (z, v) ≤ Q q * ‖v‖ ^ 2
    rw [hb]
    exact ⟨by
      rw [mul_comm (Q p) (‖v‖ ^ 2)]
      exact mul_le_mul_of_nonneg_left (hmin hzu) (sq_nonneg _), by
      rw [mul_comm (Q q) (‖v‖ ^ 2)]
      exact mul_le_mul_of_nonneg_left (hmax hzu) (sq_nonneg _)⟩
/-- Projection of a point of a boundary chart lies on the physical frontier. -/
 lemma na_projected_frontier {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) (hc : c.boundary = true)
    {y : E n} (hy : y ∈ coordBox n c.radius) :
    c.ofChart (normalProjection k y) ∈ frontier Ω := by
  have hy' := normalProjection_mem_box c.radius_pos k hy
  apply (c.boundary_frontier hc (normalProjection k y) hy').2
  rw [normalProjection, PiLp.sub_apply, PiLp.smul_apply, coordBasis,
    PiLp.single_apply, if_pos rfl, smul_eq_mul, mul_one, sub_self]
/-- The projected chart is differentiable and its normal-coordinate derivative vanishes. -/
 lemma na_projected_derivative {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) {z : E n} (hz : z ∈ coordBox n c.radius) :
    DifferentiableAt ℝ (fun y => c.ofChart (normalProjection k y)) z ∧
      fderiv ℝ (fun y => c.ofChart (normalProjection k y)) z (coordBasis n k) = 0 := by
  let e := coordBasis n k
  let P : E n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  let D : E n →L[ℝ] E n := ContinuousLinearMap.id ℝ (E n) - P.smulRight e
  let q : E n → E n := fun y => c.ofChart (normalProjection k y)
  have hek : e k = 1 := by simp [e, coordBasis]
  have hcoord : HasFDerivAt (fun y : E n => y k) P z := P.hasFDerivAt
  have hpD : HasFDerivAt (normalProjection k) D z :=
    (hasFDerivAt_id z).sub (hcoord.smul_const e)
  have hDe : D e = 0 := by
    change e - e k • e = 0
    rw [hek, one_smul, sub_self]
  have hqD : HasFDerivAt q
      ((fderiv ℝ c.ofChart (normalProjection k z)).comp D) z := by
    have hp := normalProjection_mem_box c.radius_pos k hz
    have hd : DifferentiableAt ℝ c.ofChart (normalProjection k z) :=
      (c.smooth_of.contDiffAt ((na_coordBox_open c.radius).mem_nhds hp)).differentiableAt
        (by simp)
    exact hd.hasFDerivAt.comp z hpD
  refine ⟨hqD.differentiableAt, ?_⟩
  change fderiv ℝ q z e = 0
  rw [hqD.fderiv, ContinuousLinearMap.comp_apply, hDe, map_zero]
/-- The unit normal is differentiable at every zero of the defining function. -/
 lemma na_outwardNormal_diff {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {x : E n} (hx : φ x = 0) :
    DifferentiableAt ℝ (outwardNormal φ) x := by
  have hgc : Continuous (gradient φ) := by
    change Continuous
      (fun y => (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ φ y))
    exact (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp
      ((contDiff_infty_iff_fderiv.mp hΩ.smooth).2.continuous)
  have hO : IsOpen {y : E n | gradient φ y ≠ 0} :=
    (isClosed_eq hgc continuous_const).isOpen_compl
  exact ((outwardNormal_smooth hΩ).contDiffAt
    (hO.mem_nhds (hΩ.gradient_ne_zero x hx))).differentiableAt (by simp)
/-- Derivatives of a parametrized zero level are orthogonal to its normal. -/
 lemma na_zero_level_tangent {φ : Scalar n} {q : E n → E n} {z : E n}
    (hf : DifferentiableAt ℝ φ (q z)) (hq : DifferentiableAt ℝ q z)
    (he : φ ∘ q =ᶠ[𝓝 z] (fun _ => (0 : ℝ))) (v : E n) :
    inner ℝ (outwardNormal φ (q z)) (fderiv ℝ q z v) = 0 := by
  have hzero : HasFDerivAt (φ ∘ q) (0 : E n →L[ℝ] ℝ) z :=
    (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq he
  have hd := hf.hasFDerivAt.comp z hq.hasFDerivAt
  have hh := congrArg (fun F : E n →L[ℝ] ℝ => F v) (hd.unique hzero)
  change fderiv ℝ φ (q z) (fderiv ℝ q z v) = 0 at hh
  change inner ℝ (‖gradient φ (q z)‖⁻¹ • gradient φ (q z)) (fderiv ℝ q z v) = 0
  rw [real_inner_smul_left, inner_gradient_left, hh, mul_zero]
/-- A locally unit-length vector field has derivative orthogonal to itself. -/
 lemma na_unit_field_tangent {F : E n → E n} {z : E n}
    (hd : DifferentiableAt ℝ F z)
    (he : (fun y => ‖F y‖ ^ 2) =ᶠ[𝓝 z] (fun _ => (1 : ℝ))) (v : E n) :
    inner ℝ (F z) (fderiv ℝ F z v) = 0 := by
  have hzero : HasFDerivAt (fun y => ‖F y‖ ^ 2) (0 : E n →L[ℝ] ℝ) z :=
    (hasFDerivAt_const (1 : ℝ) z).congr_of_eventuallyEq he
  have hh := congrArg (fun D : E n →L[ℝ] ℝ => D v)
    (hd.hasFDerivAt.norm_sq.unique hzero)
  have hh' : 2 * inner ℝ (F z) (fderiv ℝ F z v) = 0 := by
    simpa only [two_nsmul, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul, two_mul,
      _root_.zero_apply] using hh
  linarith only [hh']
/-- Evaluate the derivative of a normal-fiber parametrization on a vector. -/
 lemma na_normal_form_derivative {f q N : E n → E n} {z : E n} (k : Fin n)
    (hq : DifferentiableAt ℝ q z) (hN : DifferentiableAt ℝ N z)
    (he : f =ᶠ[𝓝 z] (fun y => q y - y k • N y)) (v : E n) :
    fderiv ℝ f z v = fderiv ℝ q z v - (z k • fderiv ℝ N z v + v k • N z) := by
  let P : E n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  have hcoord : HasFDerivAt (fun y : E n => y k) P z := P.hasFDerivAt
  have hd : HasFDerivAt f
      (fderiv ℝ q z - (z k • fderiv ℝ N z + P.smulRight (N z))) z :=
    (hq.hasFDerivAt.sub (hcoord.smul hN.hasFDerivAt)).congr_of_eventuallyEq he
  have hh := congrArg (fun D : E n →L[ℝ] E n => D v) hd.fderiv
  have hsimpa := hh
  simp only [_root_.sub_apply, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.smulRight_apply] at hsimpa
  exact hsimpa
/-- The physical normal extracts the negative normal-coordinate component of the derivative. -/
 lemma na_chart_normal_differential {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {k : Fin n}
    (c : NormalChart Ω φ k) (hc : c.boundary = true)
    {z : E n} (hz : z ∈ coordBox n c.radius) :
    (∀ v : E n, inner ℝ (outwardNormal φ (c.ofChart (normalProjection k z)))
        (fderiv ℝ c.ofChart z v) = -v k) ∧
      fderiv ℝ c.ofChart z (coordBasis n k) =
        -outwardNormal φ (c.ofChart (normalProjection k z)) := by
  let S := coordBox n c.radius
  let e := coordBasis n k
  let q : E n → E n := fun y => c.ofChart (normalProjection k y)
  let N : E n → E n := fun y => outwardNormal φ (q y)
  let M := fderiv ℝ c.ofChart z
  have hSn : S ∈ 𝓝 z := (na_coordBox_open c.radius).mem_nhds hz
  have hfront (y : E n) (hy : y ∈ S) : q y ∈ frontier Ω :=
    na_projected_frontier c hc hy
  have hphi (y : E n) (hy : y ∈ S) : φ (q y) = 0 := by
    have h := hfront y hy
    rw [criterion_eq_zero_level hΩ] at h
    exact h
  have hek : e k = 1 := by simp [e, coordBasis]
  have hproj : DifferentiableAt ℝ q z ∧ fderiv ℝ q z e = 0 :=
    na_projected_derivative c hz
  obtain ⟨hqd, hqe⟩ := hproj
  have hN0 : DifferentiableAt ℝ (outwardNormal φ) (q z) :=
    na_outwardNormal_diff hΩ (hphi z hz)
  have hND : HasFDerivAt N
      ((fderiv ℝ (outwardNormal φ) (q z)).comp (fderiv ℝ q z)) z :=
    hN0.hasFDerivAt.comp z hqd.hasFDerivAt
  have hNd := hND.differentiableAt
  have hNe : fderiv ℝ N z e = 0 := by
    rw [hND.fderiv, ContinuousLinearMap.comp_apply, hqe, map_zero]
  have hlev : φ ∘ q =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
    filter_upwards [hSn] with y hy
    exact hphi y hy
  have hf : DifferentiableAt ℝ φ (q z) := hΩ.smooth.differentiable (by simp) (q z)
  have hqt (v : E n) : inner ℝ (N z) (fderiv ℝ q z v) = 0 :=
    na_zero_level_tangent hf hqd hlev v
  have hunit : (fun y => ‖N y‖ ^ 2) =ᶠ[𝓝 z] (fun _ => (1 : ℝ)) := by
    filter_upwards [hSn] with y hy
    change ‖outwardNormal φ (q y)‖ ^ 2 = 1
    rw [outwardNormal_norm hΩ (hfront y hy), one_pow]
  have hNt (v : E n) : inner ℝ (N z) (fderiv ℝ N z v) = 0 :=
    na_unit_field_tangent hNd hunit v
  have hNN : inner ℝ (N z) (N z) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    change ‖outwardNormal φ (q z)‖ ^ 2 = 1
    rw [outwardNormal_norm hΩ (hfront z hz), one_pow]
  have hform : c.ofChart =ᶠ[𝓝 z] (fun y => q y - y k • N y) := by
    filter_upwards [hSn] with y hy
    exact c.normal_form hc y hy
  have hM (v : E n) : M v =
      fderiv ℝ q z v - (z k • fderiv ℝ N z v + v k • N z) :=
    na_normal_form_derivative k hqd hNd hform v
  change (∀ v : E n, inner ℝ (N z) (M v) = -v k) ∧ M e = -N z
  refine ⟨?_, ?_⟩
  · intro v
    simp only [hM v, inner_sub_right, inner_add_right, real_inner_smul_right,
      hqt v, hNt v, hNN, mul_zero, mul_one, zero_add, zero_sub]
  · rw [hM e, hqe, hNe, hek, smul_zero, one_smul, zero_add, zero_sub]
/-- Differentiating the physical inverse identity gives a right inverse. -/
 lemma na_deriv_inverse_right {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) {z : E n} (hz : z ∈ coordBox n c.radius) :
    (fderiv ℝ c.ofChart z).comp (fderiv ℝ c.toChart (c.ofChart z)) =
      ContinuousLinearMap.id ℝ (E n) := by
  have hSn := (na_coordBox_open (n := n) c.radius).mem_nhds hz
  have hL : DifferentiableAt ℝ c.toChart (c.ofChart z) :=
    (c.smooth_to.contDiffAt (c.target_open.mem_nhds (c.maps_of hz))).differentiableAt
      (by simp)
  have hdo : HasFDerivAt c.ofChart (fderiv ℝ c.ofChart z) (c.toChart (c.ofChart z)) := by
    rw [c.left_inv z hz]
    exact ((c.smooth_of.contDiffAt hSn).differentiableAt (by simp)).hasFDerivAt
  have he : (id : E n → E n) =ᶠ[𝓝 (c.ofChart z)] c.ofChart ∘ c.toChart := by
    filter_upwards [c.target_open.mem_nhds (c.maps_of hz)] with y hy
    exact (c.right_inv y hy).symm
  have hd := (hdo.comp (c.ofChart z) hL.hasFDerivAt).congr_of_eventuallyEq he
  exact hd.unique (hasFDerivAt_id (c.ofChart z))
/-- An inverse pair of derivatives transfers the physical normal to the coordinate row. -/
 lemma na_inverse_normal_row {k : Fin n} (L M : E n →L[ℝ] E n) (ν : E n)
    (hML : M.comp L = ContinuousLinearMap.id ℝ (E n))
    (hLM : L.comp M = ContinuousLinearMap.id ℝ (E n))
    (hMnormal : ∀ v : E n, inner ℝ ν (M v) = -v k)
    (hMe : M (coordBasis n k) = -ν) :
    (∀ v : E n, (L v) k = -inner ℝ ν v) ∧ L ν = -coordBasis n k := by
  refine ⟨?_, ?_⟩
  · intro v
    have hMLv : M (L v) = v :=
      congrArg (fun F : E n →L[ℝ] E n => F v) hML
    have hh := hMnormal (L v)
    rw [hMLv] at hh
    calc
      (L v) k = -(-(L v) k) := (neg_neg _).symm
      _ = -inner ℝ ν v := congrArg Neg.neg hh.symm
  · have hh : L (M (coordBasis n k)) = coordBasis n k :=
      congrArg (fun F : E n →L[ℝ] E n => F (coordBasis n k)) hLM
    rw [hMe, map_neg] at hh
    calc
      L ν = -(-L ν) := (neg_neg _).symm
      _ = -coordBasis n k := congrArg Neg.neg hh
/-- The normal row of the Gram matrix is the corresponding coordinate basis row. -/
 lemma na_normal_gram {k : Fin n} (L : E n →L[ℝ] E n) (ν : E n)
    (hrow : ∀ v : E n, (L v) k = -inner ℝ ν v)
    (hLN : L ν = -coordBasis n k) (j : Fin n) :
    (∑ l : Fin n, (L (coordBasis n l)) k * (L (coordBasis n l)) j) =
      (coordBasis n k) j := by
  have hb (l : Fin n) : inner ℝ ν (coordBasis n l) = ν l := by
    simpa only [EuclideanSpace.basisFun_apply, coordBasis] using
      EuclideanSpace.inner_basisFun_real (Fin n) ν l
  let Q : E n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
  have hsum : (L ν) j = ∑ l : Fin n, ν l * (L (coordBasis n l)) j := by
    have hsimpa := na_linear_expand (Q.comp L) ν
    simp only [ContinuousLinearMap.comp_apply, smul_eq_mul] at hsimpa
    exact hsimpa
  calc
    _ = ∑ l : Fin n, (-(ν l)) * (L (coordBasis n l)) j := by
      apply Finset.sum_congr rfl
      intro l _
      rw [hrow, hb]
    _ = -(∑ l : Fin n, ν l * (L (coordBasis n l)) j) := by
      simp only [neg_mul, Finset.sum_neg_distrib]
    _ = -(L ν) j := by rw [← hsum]
    _ = (coordBasis n k) j := by rw [hLN, PiLp.neg_apply, neg_neg]
/-- Normal coordinates have unit normal diffusion and no mixed normal terms. -/
theorem normal_chart_principal_block {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {k : Fin n}
    (c : NormalChart Ω φ k) (hc : c.boundary = true)
    {z : E n} (hz : z ∈ coordBox n c.radius) :
    chartA c z k k = 1 ∧
      ∀ j : Fin n, j ≠ k → chartA c z k j = 0 := by
  classical
  let ν := outwardNormal φ (c.ofChart (normalProjection k z))
  let M := fderiv ℝ c.ofChart z
  let L := fderiv ℝ c.toChart (c.ofChart z)
  have hgeom : (∀ v : E n, inner ℝ ν (M v) = -v k) ∧
      M (coordBasis n k) = -ν :=
    na_chart_normal_differential hΩ c hc hz
  have hML : M.comp L = ContinuousLinearMap.id ℝ (E n) :=
    na_deriv_inverse_right c hz
  have hLM : L.comp M = ContinuousLinearMap.id ℝ (E n) :=
    na_deriv_inverse c hz
  obtain ⟨hrow, hLN⟩ := na_inverse_normal_row L M ν hML hLM hgeom.1 hgeom.2
  have hA (j : Fin n) : chartA c z k j = (coordBasis n k) j :=
    na_normal_gram L ν hrow hLN j
  have hek : (coordBasis n k) k = 1 := by simp [coordBasis]
  refine ⟨(hA k).trans hek, ?_⟩
  intro j hj
  rw [hA j]
  simp [coordBasis, hj]
/-- The ordinary Laplacian transforms to the stated second-order operator. -/
theorem chart_laplacian_formula {Ω : Set (E n)} {φ : Scalar n}
    {k : Fin n} (c : NormalChart Ω φ k) {f : Scalar n}
    (hf : ContDiffOn ℝ 2 f c.target) {z : E n}
    (hz : z ∈ coordBox n c.radius) :
    Δ f (c.ofChart z) =
      (∑ i : Fin n, ∑ j : Fin n,
        chartA c z i j *
          fderiv ℝ (fderiv ℝ (fun y => f (c.ofChart y))) z
            (coordBasis n i) (coordBasis n j)) +
      ∑ j : Fin n,
        chartB c z j *
          fderiv ℝ (fun y => f (c.ofChart y)) z (coordBasis n j) := by
  classical
  let S := coordBox n c.radius
  let g : Scalar n := fun y => f (c.ofChart y)
  let x := c.ofChart z
  let L := fderiv ℝ c.toChart x
  let B := fderiv ℝ (fderiv ℝ c.toChart) x
  let P := fderiv ℝ g z
  let H := fderiv ℝ (fderiv ℝ g) z
  have hS : IsOpen S := na_coordBox_open _
  have hx : x ∈ c.target := c.maps_of hz
  have hchart : c.toChart x = z := c.left_inv z hz
  have hof2 : ContDiffOn ℝ 2 c.ofChart S := contDiffOn_infty.mp c.smooth_of 2
  have hg : ContDiffOn ℝ 2 g S := hf.comp hof2 c.maps_of
  have hDg : ContDiffOn ℝ 1 (fderiv ℝ g) S :=
    hg.fderiv_of_isOpen hS (by norm_num)
  have hDt : ContDiffOn ℝ ∞ (fderiv ℝ c.toChart) c.target :=
    c.smooth_to.fderiv_of_isOpen c.target_open (by simp)
  have hto (y : E n) (hy : y ∈ c.target) : DifferentiableAt ℝ c.toChart y :=
    (c.smooth_to.contDiffAt (c.target_open.mem_nhds hy)).differentiableAt (by simp)
  have hgd (y : E n) (hy : y ∈ S) : DifferentiableAt ℝ g y :=
    (hg.contDiffAt (hS.mem_nhds hy)).differentiableAt (by norm_num)
  have he : fderiv ℝ f =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ g (c.toChart y)).comp (fderiv ℝ c.toChart y)) := by
    filter_upwards [c.target_open.mem_nhds hx] with y hy
    have he' : f =ᶠ[𝓝 y] g ∘ c.toChart := by
      filter_upwards [c.target_open.mem_nhds hy] with w hw
      change f w = f (c.ofChart (c.toChart w))
      rw [c.right_inv w hw]
    rw [he'.fderiv_eq, fderiv_comp y (hgd _ (c.maps_to hy)) (hto y hy)]
  have hD1 : HasFDerivAt (fun y => fderiv ℝ g (c.toChart y)) (H.comp L) x := by
    have hd : DifferentiableAt ℝ (fderiv ℝ g) (c.toChart x) := by
      rw [hchart]
      exact (hDg.contDiffAt (hS.mem_nhds hz)).differentiableAt_one
    have hh := hd.hasFDerivAt.comp x (hto x hx).hasFDerivAt
    rw [hchart] at hh
    exact hh
  have hD2 : HasFDerivAt (fderiv ℝ c.toChart) B x :=
    ((hDt.contDiffAt (c.target_open.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt
  have hd := ((hD1.clm_comp hD2).congr_of_eventuallyEq he).fderiv
  have hhess (v : E n) :
      fderiv ℝ (fderiv ℝ f) x v v = H (L v) (L v) + P (B v v) := by
    have h := congrArg (fun D : E n →L[ℝ] (E n →L[ℝ] ℝ) => D v v) hd
    rw [hchart] at h
    change fderiv ℝ (fderiv ℝ f) x v v = P (B v v) + H (L v) (L v) at h
    exact h.trans (add_comm _ _)
  have hlap : Δ f x = ∑ l : Fin n,
      fderiv ℝ (fderiv ℝ f) x (coordBasis n l) (coordBasis n l) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin n) ℝ)]
    simp [coordBasis, iteratedFDeriv_two_apply]
  have hsecond : (∑ l : Fin n, H (L (coordBasis n l)) (L (coordBasis n l))) =
      ∑ i : Fin n, ∑ j : Fin n, chartA c z i j * H (coordBasis n i) (coordBasis n j) := by
    calc
      _ = ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (L (coordBasis n l)) i * (L (coordBasis n l)) j *
            H (coordBasis n i) (coordBasis n j) := by
        apply Finset.sum_congr rfl
        intro l _
        exact na_bilinear_expand H _ _
      _ = _ := na_gram_contract L (fun i j => H (coordBasis n i) (coordBasis n j))
  have hfirst : (∑ l : Fin n, P (B (coordBasis n l) (coordBasis n l))) =
      ∑ j : Fin n, chartB c z j * P (coordBasis n j) := by
    calc
      _ = ∑ l : Fin n, ∑ j : Fin n,
          (B (coordBasis n l) (coordBasis n l)) j * P (coordBasis n j) := by
        apply Finset.sum_congr rfl
        intro l _
        simpa only [smul_eq_mul] using na_linear_expand P
          (B (coordBasis n l) (coordBasis n l))
      _ = ∑ j : Fin n, ∑ l : Fin n,
          (B (coordBasis n l) (coordBasis n l)) j * P (coordBasis n j) :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        change _ = (∑ l : Fin n, (B (coordBasis n l) (coordBasis n l)) j) *
          P (coordBasis n j)
        rw [Finset.sum_mul]
  change Δ f x = (∑ i : Fin n, ∑ j : Fin n,
    chartA c z i j * H (coordBasis n i) (coordBasis n j)) +
    ∑ j : Fin n, chartB c z j * P (coordBasis n j)
  rw [hlap]
  simp_rw [hhess, Finset.sum_add_distrib]
  rw [hsecond, hfirst]
/-- On the boundary, the outward normal derivative is minus the normal coordinate derivative. -/
theorem chart_normal_derivative_formula {Ω : Set (E n)} {φ : Scalar n}
    (_hΩ : IsSmoothBoundedDomain Ω φ) {k : Fin n}
    (c : NormalChart Ω φ k) (hc : c.boundary = true)
    {f : Scalar n} (hf : ContDiffOn ℝ 1 f c.target)
    {z : E n} (hz : z ∈ coordBox n c.radius) (hzk : z k = 0) :
    fderiv ℝ f (c.ofChart z) (outwardNormal φ (c.ofChart z)) =
      -fderiv ℝ (fun y => f (c.ofChart y)) z (coordBasis n k) := by
  let e := coordBasis n k
  let p : ℝ → E n := fun s => z + s • e
  have hp : HasDerivAt p e 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add z
  have hp0 : p 0 = z := by simp [p]
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), p s ∈ coordBox n c.radius := by
    have hmem := (na_coordBox_open (n := n) c.radius).mem_nhds hz
    rw [← hp0] at hmem
    exact hp.continuousAt.tendsto hmem
  have hpcoord (s : ℝ) : p s k = s := by
    dsimp only [p, e]
    rw [PiLp.add_apply, PiLp.smul_apply, coordBasis, PiLp.single_apply, if_pos rfl,
      smul_eq_mul, mul_one, hzk, zero_add]
  have hproj (s : ℝ) : normalProjection k (p s) = z := by
    rw [normalProjection, hpcoord]
    dsimp only [p, e]
    abel
  let N := outwardNormal φ (c.ofChart z)
  have hevent : (c.ofChart ∘ p) =ᶠ[𝓝 (0 : ℝ)] fun s => c.ofChart z - s • N := by
    filter_upwards [hnear] with s hs
    change c.ofChart (p s) = c.ofChart z - s • N
    rw [c.normal_form hc _ hs, hproj, hpcoord]
  have hof : DifferentiableAt ℝ c.ofChart z := by
    have hbox := (na_coordBox_open (n := n) c.radius).mem_nhds hz
    exact (c.smooth_of.contDiffAt hbox).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ => c.ofChart z - s • N) (-N) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const N).const_sub (c.ofChart z)
  have hd := hof.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp0.symm
  have hnormal : fderiv ℝ c.ofChart z e = -N :=
    hd.unique (hline.congr_of_eventuallyEq hevent)
  have hf' : DifferentiableAt ℝ f (c.ofChart z) :=
    (hf.contDiffAt (c.target_open.mem_nhds (c.maps_of hz))).differentiableAt_one
  rw [_root_.fderiv_fun_comp z hf' hof, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (c.ofChart z) N =
    -fderiv ℝ f (c.ofChart z) (fderiv ℝ c.ofChart z e)
  rw [hnormal, map_neg, neg_neg]
/-- An injective continuous linear endomorphism in finite dimension is invertible. -/
 def na_linearEquiv (L : E n →L[ℝ] E n) (hL : Function.Injective L) :
    E n ≃L[ℝ] E n :=
  ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL)
    (LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hL))
/-- The equivalence just constructed has the original underlying derivative. -/
 lemma na_linearEquiv_coe (L : E n →L[ℝ] E n) (hL : Function.Injective L) :
    (na_linearEquiv L hL : E n →L[ℝ] E n) = L :=
  ContinuousLinearEquiv.coe_ofBijective _ _ _
/-- Units are open in a complete normed ring, using an explicit geometric-series proof. -/
 lemma na_units_open {R : Type*} [NormedRing R] [CompleteSpace R] :
    IsOpen {A : R | IsUnit A} := by
  let : HasSummableGeomSeries R := by
    constructor
    intro A hA
    have h : Summable (fun m : ℕ => ‖A‖ ^ m) :=
      summable_geometric_of_lt_one (norm_nonneg A) hA
    exact h.of_norm_bounded_eventually_nat (eventually_norm_pow_le A)
  exact Units.isOpen
/-- A smooth map with injective derivative is a smooth local coordinate map.
Shrink the inverse-function neighborhood to the open set of invertible derivatives. -/
 lemma na_smooth_inverse {f : E n → E n} {U : Set (E n)} {a : E n}
    (hU : IsOpen U) (ha : a ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hI : Function.Injective (fderiv ℝ f a)) :
    ∃ e : OpenPartialHomeomorph (E n) (E n), ∃ V : Set (E n),
      IsOpen V ∧ a ∈ V ∧ V ⊆ e.source ∧ (e : E n → E n) = f ∧
        ContDiffOn ℝ ∞ (e.symm : E n → E n) (e '' V) := by
  have hf0 := hf.contDiffAt (hU.mem_nhds ha)
  let L := na_linearEquiv (fderiv ℝ f a) hI
  have hd : HasFDerivAt f (L : E n →L[ℝ] E n) a := by
    change HasFDerivAt f (na_linearEquiv (fderiv ℝ f a) hI : E n →L[ℝ] E n) a
    rw [na_linearEquiv_coe]
    exact (hf0.differentiableAt (by simp)).hasFDerivAt
  let e := hf0.toOpenPartialHomeomorph f hd (by simp)
  have he : (e : E n → E n) = f := rfl
  have haE : a ∈ e.source := hf0.mem_toOpenPartialHomeomorph_source hd (by simp)
  let V := (e.source ∩ U) ∩ (fderiv ℝ f) ⁻¹' {A : E n →L[ℝ] E n | IsUnit A}
  have hdc : ContinuousOn (fderiv ℝ f) (e.source ∩ U) :=
    (hf.continuousOn_fderiv_of_isOpen hU (by simp)).mono inter_subset_right
  have hV : IsOpen V := by
    let : CompleteSpace (E n) := FiniteDimensional.complete ℝ (E n)
    let : CompleteSpace (E n →L[ℝ] E n) := ContinuousLinearMap.instCompleteSpace
    exact hdc.isOpen_inter_preimage (e.open_source.inter hU) na_units_open
  have haI : IsUnit (fderiv ℝ f a) :=
    ContinuousLinearMap.isUnit_iff_bijective.mpr
      ⟨hI, (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ f a).toLinearMap)).mp hI⟩
  have haV : a ∈ V := ⟨⟨haE, ha⟩, haI⟩
  refine ⟨e, V, hV, haV, fun _ hz => hz.1.1, he, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hzs : z ∈ e.source := hz.1.1
  have hzu : z ∈ U := hz.1.2
  have hzi : IsUnit (fderiv ℝ f z) := hz.2
  have hI' := (ContinuousLinearMap.isUnit_iff_bijective.mp hzi).1
  let M := na_linearEquiv (fderiv ℝ f z) hI'
  have hs : ContDiffAt ℝ ∞ (e : E n → E n) z := by
    rw [he]
    exact hf.contDiffAt (hU.mem_nhds hzu)
  have hm : HasFDerivAt (e : E n → E n) (M : E n →L[ℝ] E n) z := by
    change HasFDerivAt (e : E n → E n)
      (na_linearEquiv (fderiv ℝ f z) hI' : E n →L[ℝ] E n) z
    rw [na_linearEquiv_coe, he]
    exact ((hf.contDiffAt (hU.mem_nhds hzu)).differentiableAt (by simp)).hasFDerivAt
  apply ContDiffAt.contDiffWithinAt
  apply e.contDiffAt_symm (e.map_source hzs)
  · rw [e.left_inv hzs]
    exact hm
  · rw [e.left_inv hzs]
    exact hs
/-- There is a transverse vector with normal coordinate one and nonzero level derivative. -/
 lemma na_transverse {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) (k : Fin n) {x : E n} (hx : φ x = 0) :
    ∃ v : E n, v k = 1 ∧ fderiv ℝ φ x v ≠ 0 := by
  let e := coordBasis n k
  have he : e k = 1 := by simp [e, coordBasis]
  by_cases h : fderiv ℝ φ x e = 0
  · let v := gradient φ x + (1 - gradient φ x k) • e
    refine ⟨v, ?_, ?_⟩
    · change (gradient φ x + (1 - gradient φ x k) • e) k = 1
      rw [PiLp.add_apply, PiLp.smul_apply, he, smul_eq_mul, mul_one]
      ring
    · change fderiv ℝ φ x (gradient φ x + (1 - gradient φ x k) • e) ≠ 0
      rw [map_add, map_smul, h, smul_zero, add_zero, fderiv_gradient_self]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hΩ.gradient_ne_zero x hx))
  · exact ⟨e, he, h⟩
/-- The defining function can be used as one of the coordinates near a regular zero. -/
 lemma na_level_coordinates {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) (k : Fin n) {x : E n} (hx : φ x = 0) :
    ∃ G : E n → E n, ∃ U : Set (E n),
      IsOpen U ∧ (0 : E n) ∈ U ∧ G 0 = x ∧ ContDiffOn ℝ ∞ G U ∧
        (∀ z ∈ U, φ (G z) = z k) ∧ Function.Injective (fderiv ℝ G 0) := by
  obtain ⟨v, hv, hvd⟩ := na_transverse hΩ k hx
  let e := coordBasis n k
  let J : E n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  let P := ContinuousLinearMap.id ℝ (E n) - J.smulRight v
  let F : E n → E n := fun y => P (y - x) + φ y • e
  let D := P + (fderiv ℝ φ x).smulRight e
  have he : e k = 1 := by simp [e, coordBasis]
  have hPk (y : E n) : P y k = 0 := by
    change (y - y k • v) k = 0
    rw [PiLp.sub_apply, PiLp.smul_apply, hv, smul_eq_mul, mul_one, sub_self]
  have hDk (y : E n) : D y k = fderiv ℝ φ x y := by
    change (P y + fderiv ℝ φ x y • e) k = _
    rw [PiLp.add_apply, PiLp.smul_apply, hPk, he, smul_eq_mul, mul_one, zero_add]
  have hFcoord (y : E n) : F y k = φ y := by
    change (P (y - x) + φ y • e) k = _
    rw [PiLp.add_apply, PiLp.smul_apply, hPk, he, smul_eq_mul, mul_one, zero_add]
  have hDI : Function.Injective D := by
    intro u w huw
    have h0 : D (u - w) = 0 := by rw [map_sub, huw, sub_self]
    have hd0 : fderiv ℝ φ x (u - w) = 0 := by
      (rw [← hDk, h0]; rfl)
    have hp0 := h0
    change P (u - w) + fderiv ℝ φ x (u - w) • e = 0 at hp0
    rw [hd0, zero_smul, add_zero] at hp0
    have hv' : u - w = (u - w) k • v := sub_eq_zero.mp hp0
    have hh := congrArg (fun z : E n => fderiv ℝ φ x z) hv'
    change fderiv ℝ φ x (u - w) = fderiv ℝ φ x ((u - w) k • v) at hh
    rw [hd0, map_smul, smul_eq_mul] at hh
    have hk0 : (u - w) k = 0 := (mul_eq_zero.mp hh.symm).resolve_right hvd
    rw [hk0, zero_smul] at hv'
    exact sub_eq_zero.mp hv'
  have hf : ContDiff ℝ ∞ F :=
    (P.contDiff.comp (contDiff_id.sub contDiff_const)).add
      (hΩ.smooth.smul contDiff_const)
  have hd : HasFDerivAt F D x :=
    (P.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).add
      ((hΩ.smooth.differentiable (by simp) x).hasFDerivAt.smul_const e)
  have hI : Function.Injective (fderiv ℝ F x) := by rw [hd.fderiv]; exact hDI
  have hf0 : F x = 0 := by
    change P (x - x) + φ x • e = 0
    rw [sub_self, map_zero, hx, zero_smul, add_zero]
  obtain ⟨a, V, hV, hxV, hVs, ha, hG⟩ :=
    na_smooth_inverse isOpen_univ (mem_univ x) hf.contDiffOn hI
  let G : E n → E n := a.symm
  let U := a '' V
  have hU : IsOpen U := a.isOpen_image_of_subset_source hV hVs
  have hax : a x = 0 := (congrFun ha x).trans hf0
  have hU0 : (0 : E n) ∈ U := ⟨x, hxV, hax⟩
  have hG0 : G 0 = x := by
    change a.symm 0 = x
    rw [← hax, a.left_inv (hVs hxV)]
  have hFG (z : E n) (hz : z ∈ U) : F (G z) = z := by
    obtain ⟨y, hy, rfl⟩ := hz
    change F (a.symm (a y)) = a y
    rw [a.left_inv (hVs hy)]
    exact (congrFun ha y).symm
  have hGd : DifferentiableAt ℝ G 0 :=
    (hG.contDiffAt (hU.mem_nhds hU0)).differentiableAt (by simp)
  have hcomp : HasFDerivAt (F ∘ G)
      ((fderiv ℝ F (G 0)).comp (fderiv ℝ G 0)) 0 :=
    (hf.differentiable (by simp) (G 0)).hasFDerivAt.comp 0 hGd.hasFDerivAt
  have hev : (id : E n → E n) =ᶠ[𝓝 0] F ∘ G := by
    filter_upwards [hU.mem_nhds hU0] with z hz
    exact (hFG z hz).symm
  have hinv := (hcomp.congr_of_eventuallyEq hev).unique (hasFDerivAt_id (0 : E n))
  have hl : Function.LeftInverse (fderiv ℝ F (G 0)) (fderiv ℝ G 0) := by
    intro w
    exact congrArg (fun A : E n →L[ℝ] E n => A w) hinv
  refine ⟨G, U, hU, hU0, hG0, hG, ?_, hl.injective⟩
  intro z hz
  have h := congrArg (fun w : E n => w k) (hFG z hz)
  change F (G z) k = z k at h
  rwa [hFcoord] at h
/-- The coordinate projection deletes precisely its normal coordinate. -/
 lemma na_projection_apply (k : Fin n) (z : E n) (j : Fin n) :
    normalProjection k z j = if j = k then 0 else z j := by
  classical
  by_cases hj : j = k
  · subst j
    rw [normalProjection, PiLp.sub_apply, PiLp.smul_apply, coordBasis,
      PiLp.single_apply, if_pos rfl, smul_eq_mul, mul_one, sub_self, if_pos rfl]
  · rw [normalProjection, PiLp.sub_apply, PiLp.smul_apply, coordBasis,
      PiLp.single_apply, if_neg hj, smul_eq_mul, mul_zero, sub_zero, if_neg hj]
/-- The normal projection fixes zero. -/
 lemma na_projection_zero (k : Fin n) : normalProjection k (0 : E n) = 0 := by
  apply PiLp.ext
  intro j
  classical
  by_cases hj : j = k <;> simp [na_projection_apply, hj]
/-- Projecting a point twice is the same as projecting once. -/
 lemma na_projection_idem (k : Fin n) (z : E n) :
    normalProjection k (normalProjection k z) = normalProjection k z := by
  change normalProjection k z - normalProjection k z k • coordBasis n k = _
  rw [na_projection_apply k z k, if_pos rfl, zero_smul, sub_zero]
/-- A coordinate fiber remains in the box when its normal parameter remains in range. -/
 lemma na_fiber_box (k : Fin n) {R : ℝ} {z : E n} {t : ℝ}
    (hz : z ∈ coordBox n R) (ht : |t| < R) :
    let w := normalProjection k z + t • coordBasis n k
    w ∈ coordBox n R ∧ normalProjection k w = normalProjection k z ∧ w k = t := by
  classical
  dsimp only
  let w := normalProjection k z + t • coordBasis n k
  have hw (j : Fin n) : w j = if j = k then t else z j := by
    change (normalProjection k z + t • coordBasis n k) j = _
    rw [PiLp.add_apply, PiLp.smul_apply, na_projection_apply, coordBasis, PiLp.single_apply]
    by_cases hj : j = k <;> simp [hj, smul_eq_mul]
  refine ⟨?_, ?_, by rw [hw, if_pos rfl]⟩
  · intro j
    rw [hw]
    by_cases hj : j = k
    · rw [if_pos hj]
      exact ht
    · rw [if_neg hj]
      exact hz j
  · apply PiLp.ext
    intro j
    change normalProjection k w j = normalProjection k z j
    rw [na_projection_apply k w j, na_projection_apply k z j]
    by_cases hj : j = k
    · simp only [if_pos hj]
    · simpa only [if_neg hj] using hw j
/-- Near the origin the derivative of the normal parametrization is injective. -/
 lemma na_normal_param_injective {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) (k : Fin n) {x : E n} (hx : x ∈ frontier Ω)
    {G : E n → E n} {U : Set (E n)} (hU : IsOpen U) (hU0 : (0 : E n) ∈ U)
    (hG0 : G 0 = x) (hG : ContDiffOn ℝ ∞ G U)
    (hlev : ∀ z ∈ U, φ (G z) = z k)
    (hI : Function.Injective (fderiv ℝ G 0)) :
    Function.Injective (fderiv ℝ
      (fun z => G (normalProjection k z) -
        z k • outwardNormal φ (G (normalProjection k z))) 0) := by
  let J : E n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  let P := ContinuousLinearMap.id ℝ (E n) - J.smulRight (coordBasis n k)
  let q : E n → E n := fun z => G (normalProjection k z)
  let N : E n → E n := fun z => outwardNormal φ (q z)
  let p : E n → E n := fun z => q z - z k • N z
  have hq0 : q 0 = x := by
    change G (normalProjection k 0) = x
    rw [na_projection_zero, hG0]
  have hpd : HasFDerivAt (normalProjection k) P 0 := P.hasFDerivAt
  have hGd : DifferentiableAt ℝ G (normalProjection k 0) := by
    rw [na_projection_zero]
    exact (hG.contDiffAt (hU.mem_nhds hU0)).differentiableAt (by simp)
  have hqd' := hGd.hasFDerivAt.comp (0 : E n) hpd
  rw [na_projection_zero] at hqd'
  have hqd : HasFDerivAt q ((fderiv ℝ G 0).comp P) 0 := hqd'
  have hx0 : φ x = 0 := by
    have h := hx
    rw [criterion_eq_zero_level hΩ] at h
    exact h
  have hN0 : DifferentiableAt ℝ (outwardNormal φ) (q 0) := by
    rw [hq0]
    exact na_outwardNormal_diff hΩ hx0
  have hNd : DifferentiableAt ℝ N 0 := hN0.comp 0 hqd.differentiableAt
  have hpU : ∀ᶠ z in 𝓝 (0 : E n), normalProjection k z ∈ U := by
    have hc : ContinuousAt (normalProjection k) (0 : E n) := P.continuous.continuousAt
    have hm : U ∈ 𝓝 (normalProjection k (0 : E n)) := by
      rw [na_projection_zero]
      exact hU.mem_nhds hU0
    exact hc.tendsto hm
  have hzero : φ ∘ q =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) := by
    filter_upwards [hpU] with z hz
    change φ (G (normalProjection k z)) = 0
    rw [hlev _ hz, na_projection_apply, if_pos rfl]
  have ht (w : E n) : inner ℝ (N 0) (fderiv ℝ q 0 w) = 0 :=
    na_zero_level_tangent (hΩ.smooth.differentiable (by simp) (q 0))
      hqd.differentiableAt hzero w
  have hNN : inner ℝ (N 0) (N 0) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    change ‖outwardNormal φ (q 0)‖ ^ 2 = 1
    rw [hq0, outwardNormal_norm hΩ hx, one_pow]
  have hM (w : E n) : fderiv ℝ p 0 w = fderiv ℝ q 0 w - w k • N 0 := by
    have h := na_normal_form_derivative (f := p) k hqd.differentiableAt hNd
      (Eventually.of_forall fun _ => rfl) w
    have h0 : (0 : E n) k = 0 := rfl
    rwa [h0, zero_smul, zero_add] at h
  have hrow (w : E n) : inner ℝ (N 0) (fderiv ℝ p 0 w) = -w k := by
    rw [hM, inner_sub_right, ht, real_inner_smul_right, hNN, mul_one, zero_sub]
  change Function.Injective (fderiv ℝ p 0)
  intro u v huv
  have h := congrArg (fun w : E n => inner ℝ (N 0) w) huv
  change inner ℝ (N 0) (fderiv ℝ p 0 u) =
    inner ℝ (N 0) (fderiv ℝ p 0 v) at h
  rw [hrow, hrow] at h
  have hk : u k = v k := by linarith only [h]
  rw [hM u, hM v, hk] at huv
  have hqeq : fderiv ℝ q 0 u = fderiv ℝ q 0 v := sub_left_inj.mp huv
  rw [hqd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hqeq
  have hP := hI hqeq
  change u - u k • coordBasis n k = v - v k • coordBasis n k at hP
  rw [hk] at hP
  exact sub_left_inj.mp hP
/-- The defining function strictly decreases along the inward normal fibers of a small box. -/
 lemma na_normal_fiber_sign {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) (k : Fin n) (G : E n → E n)
    {R : ℝ} (hR : 0 < R)
    (hzero : ∀ z ∈ coordBox n R, φ (G (normalProjection k z)) = 0)
    (hpos : ∀ z ∈ coordBox n R,
      0 < fderiv ℝ φ (G (normalProjection k z) -
        z k • outwardNormal φ (G (normalProjection k z)))
        (outwardNormal φ (G (normalProjection k z)))) {z : E n}
    (hz : z ∈ coordBox n R) :
    (φ (G (normalProjection k z) - z k • outwardNormal φ (G (normalProjection k z))) < 0
        ↔ 0 < z k) ∧
      (φ (G (normalProjection k z) - z k • outwardNormal φ (G (normalProjection k z))) = 0
        ↔ z k = 0) := by
  let y := G (normalProjection k z)
  let ν := outwardNormal φ y
  let g : ℝ → ℝ := fun t => φ (y - t • ν)
  have hg : Continuous g :=
    hΩ.smooth.continuous.comp (continuous_const.sub (continuous_id.smul continuous_const))
  have hg0 : g 0 = 0 := by
    change φ (y - (0 : ℝ) • ν) = 0
    simpa only [zero_smul, sub_zero] using hzero z hz
  have hneg (t : ℝ) (ht : t ∈ interior (Ioo (-R) R)) : deriv g t < 0 := by
    rw [isOpen_Ioo.interior_eq] at ht
    obtain ⟨hw, hproj, hk⟩ := na_fiber_box k hz (abs_lt.mpr ht)
    have hp := hpos _ hw
    rw [hproj, hk] at hp
    have hl : HasDerivAt (fun s : ℝ => y - s • ν) (-ν) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const ν).const_sub y
    have hd : HasDerivAt g (fderiv ℝ φ (y - t • ν) (-ν)) t :=
      (hΩ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hl
    rw [hd.deriv, map_neg]
    exact neg_lt_zero.mpr hp
  have hanti : StrictAntiOn g (Ioo (-R) R) :=
    strictAntiOn_of_deriv_neg (convex_Ioo _ _) hg.continuousOn hneg
  have hmem0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr hR, hR⟩
  have hmemz : z k ∈ Ioo (-R) R := abs_lt.mp (hz k)
  change (g (z k) < 0 ↔ 0 < z k) ∧ (g (z k) = 0 ↔ z k = 0)
  rcases lt_trichotomy (z k) 0 with h | h | h
  · have hp := hanti hmemz hmem0 h
    rw [hg0] at hp
    constructor <;> constructor <;> intro hh <;> linarith only [h, hp, hh]
  · simp [h, hg0]
  · have hp := hanti hmem0 hmemz h
    rw [hg0] at hp
    constructor <;> constructor <;> intro hh <;> linarith only [h, hp, hh]
/-- A boundary point admits a normal chart with any chosen coordinate index. -/
theorem exists_boundary_normal_chart {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) (k : Fin n) {x : E n}
    (hx : x ∈ frontier Ω) :
    ∃ c : NormalChart Ω φ k,
      c.boundary = true ∧ c.ofChart 0 = x := by
  classical
  have hx0 : φ x = 0 := by
    have h := hx
    rw [criterion_eq_zero_level hΩ] at h
    exact h
  obtain ⟨G, U, hU, hU0, hG0, hG, hlev, hI⟩ := na_level_coordinates hΩ k hx0
  let J : E n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) k
  let P := ContinuousLinearMap.id ℝ (E n) - J.smulRight (coordBasis n k)
  let W := (normalProjection k) ⁻¹' U
  let q : E n → E n := fun z => G (normalProjection k z)
  let N : E n → E n := fun z => outwardNormal φ (q z)
  let p : E n → E n := fun z => q z - z k • N z
  have hW : IsOpen W := hU.preimage (P.continuous : Continuous (normalProjection k))
  have hW0 : (0 : E n) ∈ W := by
    change normalProjection k 0 ∈ U
    rwa [na_projection_zero]
  have hq : ContDiffOn ℝ ∞ q W :=
    hG.comp (P.contDiff.contDiffOn : ContDiffOn ℝ ∞ (normalProjection k) W)
      (fun _ hz => hz)
  have hqlev (z : E n) (hz : z ∈ W) : φ (q z) = 0 := by
    change φ (G (normalProjection k z)) = 0
    rw [hlev _ hz, na_projection_apply, if_pos rfl]
  have hN : ContDiffOn ℝ ∞ N W :=
    (outwardNormal_smooth hΩ).comp hq
      (fun z hz => hΩ.gradient_ne_zero (q z) (hqlev z hz))
  have hp : ContDiffOn ℝ ∞ p W := hq.sub (J.contDiff.contDiffOn.smul hN)
  have hq0 : q 0 = x := by
    change G (normalProjection k 0) = x
    rw [na_projection_zero, hG0]
  have hp0 : p 0 = x := by
    change q 0 - (0 : ℝ) • N 0 = x
    rw [zero_smul, sub_zero, hq0]
  have hpI : Function.Injective (fderiv ℝ p 0) :=
    na_normal_param_injective hΩ k hx hU hU0 hG0 hG hlev hI
  obtain ⟨a, V, hV, hV0, hVs, ha, hInv⟩ := na_smooth_inverse hW hW0 hp hpI
  let H : E n → ℝ := fun z => fderiv ℝ φ (p z) (N z)
  have hH : ContinuousOn H W :=
    (((contDiff_infty_iff_fderiv.mp hΩ.smooth).2.continuous.comp_continuousOn
      hp.continuousOn).clm_apply hN.continuousOn)
  have hH0 : 0 < H 0 := by
    change 0 < fderiv ℝ φ (p 0) (outwardNormal φ (q 0))
    rw [hp0, hq0, outwardNormal, map_smul, smul_eq_mul, fderiv_gradient_self]
    have hg := norm_pos_iff.mpr (hΩ.gradient_ne_zero x hx0)
    exact mul_pos (inv_pos.mpr hg) (pow_pos hg 2)
  let S := V ∩ (W ∩ H ⁻¹' Ioi 0)
  have hS : IsOpen S := hV.inter (hH.isOpen_inter_preimage hW isOpen_Ioi)
  have hS0 : (0 : E n) ∈ S := ⟨hV0, hW0, hH0⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS 0 hS0
  let R := (ε / 2) / ((n : ℝ) + 1)
  have hR : 0 < R := by dsimp only [R]; positivity
  have hRval : ((n : ℝ) + 1) * R = ε / 2 := by
    dsimp only [R]
    rw [mul_comm ((n : ℝ) + 1), div_mul_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
  have hbox (z : E n) (hz : z ∈ coordBox n R) : z ∈ S := by
    have hc : z ∈ closedCoordBox n R := fun j => (hz j).le
    have hn := na_closed_box_norm_le hR.le hc
    rw [hRval] at hn
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    exact hn.trans_lt (by linarith only [hε])
  have hsub : coordBox n R ⊆ a.source := fun z hz => hVs (hbox z hz).1
  have hsign (z : E n) (hz : z ∈ coordBox n R) :
      (φ (p z) < 0 ↔ 0 < z k) ∧ (φ (p z) = 0 ↔ z k = 0) :=
    na_normal_fiber_sign hΩ k G hR
      (fun w hw => hqlev w (hbox w hw).2.1) (fun w hw => (hbox w hw).2.2) hz
  let c : NormalChart Ω φ k :=
    { boundary := true
      radius := R
      radius_pos := hR
      target := a '' coordBox n R
      target_open := a.isOpen_image_of_subset_source (na_coordBox_open R) hsub
      toChart := a.symm
      ofChart := p
      smooth_to := hInv.mono (image_mono (fun z hz => (hbox z hz).1))
      smooth_of := hp.mono (fun z hz => (hbox z hz).2.1)
      maps_to := by
        rintro _ ⟨z, hz, rfl⟩
        rw [a.left_inv (hsub hz)]
        exact hz
      maps_of := fun z hz => ⟨z, hz, congrFun ha z⟩
      left_inv := by
        intro z hz
        rw [← congrFun ha z]
        exact a.left_inv (hsub hz)
      right_inv := by
        rintro _ ⟨z, hz, rfl⟩
        rw [a.left_inv (hsub hz)]
        exact (congrFun ha z).symm
      boundary_domain := by
        intro _ z hz
        rw [hΩ.eq_sublevel]
        exact (hsign z hz).1
      boundary_frontier := by
        intro _ z hz
        rw [criterion_eq_zero_level hΩ]
        exact (hsign z hz).2
      normal_form := by
        intro _ z _
        have hproj : p (normalProjection k z) = q z := by
          change G (normalProjection k (normalProjection k z)) -
            normalProjection k z k • N (normalProjection k z) = _
          rw [na_projection_idem, na_projection_apply, if_pos rfl, zero_smul, sub_zero]
        change p z = p (normalProjection k z) -
          z k • outwardNormal φ (p (normalProjection k z))
        rw [hproj]
      interior_domain := by simp
      interior_translation := by simp }
  exact ⟨c, rfl, hp0⟩
/-- A finite normal atlas with compactly supported, normal-flat square cutoffs. -/
structure NormalAtlas (Ω : Set (E n)) (φ : Scalar n) (k : Fin n) where
  /-- Number of charts. -/
  count : ℕ
  /-- The finite chart family. -/
  chart : Fin count → NormalChart Ω φ k
  /-- The smooth ambient cutoffs. -/
  cutoff : Fin count → Scalar n
  /-- Radius of the compact working region for each chart. -/
  workRadius : Fin count → ℝ
  /-- Every working radius is positive. -/
  workRadius_pos : ∀ i, 0 < workRadius i
  /-- Every working region has a buffer inside its chart source. -/
  workRadius_lt : ∀ i, workRadius i < (chart i).radius
  /-- Each cutoff is smooth on the ambient Euclidean space. -/
  cutoff_smooth : ∀ i, ContDiff ℝ ∞ (cutoff i)
  /-- Each cutoff has compact support. -/
  cutoff_compact : ∀ i, HasCompactSupport (cutoff i)
  /-- The support lies in the chart target. -/
  cutoff_support : ∀ i, tsupport (cutoff i) ⊆ (chart i).target
  /-- The support lies in the buffered working part of the chart. -/
  cutoff_working :
    ∀ i, tsupport (cutoff i) ⊆
      (chart i).ofChart '' coordBox n (workRadius i)
  /-- The squares of the cutoffs form a partition of unity on the closure. -/
  square_partition :
    ∀ x ∈ closure Ω, ∑ i : Fin count, (cutoff i x) ^ 2 = 1
  /-- Every cutoff has zero normal derivative on the boundary. -/
  cutoff_neumann : ∀ i, NeumannBC Ω φ (cutoff i)
  /-- Interior cutoff supports stay inside the domain. -/
  interior_support :
    ∀ i, (chart i).boundary = false → tsupport (cutoff i) ⊆ Ω
  /-- Boundary cutoffs are constant on sufficiently short normal fibers. -/
  boundary_flat :
    ∀ i, (chart i).boundary = true →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ z ∈ coordBox n (chart i).radius, |z k| < ε →
          cutoff i ((chart i).ofChart z) =
            cutoff i ((chart i).ofChart (normalProjection k z))
/-- A product of one-dimensional plateau bumps, extended by zero off the chart. -/
 def na_raw_bump {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) (b : ContDiffBump (0 : ℝ)) : Scalar n := by
  classical
  exact fun x => if x ∈ c.target then ∏ j : Fin n, b (c.toChart x j) else 0
/-- Evaluation on the chart source removes the zero extension. -/
 lemma na_raw_bump_chart {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) (b : ContDiffBump (0 : ℝ))
    {z : E n} (hz : z ∈ coordBox n c.radius) :
    na_raw_bump c b (c.ofChart z) = ∏ j : Fin n, b (z j) := by
  classical
  rw [na_raw_bump, if_pos (c.maps_of hz), c.left_inv z hz]
/-- The zero-extended product has support inside the image of the closed outer box. -/
 lemma na_raw_bump_support {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) (b : ContDiffBump (0 : ℝ)) (hb : b.rOut < c.radius) :
    IsCompact (c.ofChart '' closedCoordBox n b.rOut) ∧
      tsupport (na_raw_bump c b) ⊆ c.ofChart '' closedCoordBox n b.rOut := by
  classical
  have hsub := closedCoordBox_subset_coordBox (n := n) b.rOut_pos.le hb
  have hK : IsCompact (c.ofChart '' closedCoordBox n b.rOut) :=
    (na_closed_box_compact b.rOut_pos.le).image_of_continuousOn
      (c.smooth_of.continuousOn.mono hsub)
  refine ⟨hK, hK.isClosed.closure_subset_iff.mpr ?_⟩
  intro x hx
  have hnz : na_raw_bump c b x ≠ 0 := hx
  by_cases hxt : x ∈ c.target
  · refine ⟨c.toChart x, ?_, c.right_inv x hxt⟩
    intro j
    by_contra hj
    have hzero : b (c.toChart x j) = 0 := by
      apply b.zero_of_le_dist
      rw [Real.dist_eq, sub_zero]
      exact (lt_of_not_ge hj).le
    apply hnz
    rw [na_raw_bump, if_pos hxt]
    exact Finset.prod_eq_zero (Finset.mem_univ j) hzero
  · exact (hnz (by simp [na_raw_bump, hxt])).elim
/-- The supported chart bump is smooth on the whole ambient space. -/
 lemma na_raw_bump_smooth {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (c : NormalChart Ω φ k) (b : ContDiffBump (0 : ℝ))
    (hs : tsupport (na_raw_bump c b) ⊆ c.target) :
    ContDiff ℝ ∞ (na_raw_bump c b) := by
  classical
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ c.target
  · have hp : ContDiffOn ℝ ∞
        (fun y => ∏ j : Fin n, b (c.toChart y j)) c.target := by
      apply contDiffOn_prod
      intro j _
      let P : E n →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
      exact b.contDiff.comp_contDiffOn (P.contDiff.comp_contDiffOn c.smooth_to)
    have he : na_raw_bump c b =ᶠ[𝓝 x]
        (fun y => ∏ j : Fin n, b (c.toChart y j)) := by
      filter_upwards [c.target_open.mem_nhds hx] with y hy
      simp only [na_raw_bump, if_pos hy]
    exact (hp.contDiffAt (c.target_open.mem_nhds hx)).congr_of_eventuallyEq he
  · have hx' : x ∉ tsupport (na_raw_bump c b) := fun h => hx (hs h)
    have he : na_raw_bump c b =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
      by_contra h
      exact hy (subset_closure h)
    exact contDiffAt_const.congr_of_eventuallyEq he
/-- A chart bump is flat along every sufficiently short physical normal fiber.
The compact support gives a uniform buffer, including at chart edges. -/
 lemma na_raw_bump_flat {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (hΩ : IsSmoothBoundedDomain Ω φ) (c : NormalChart Ω φ k)
    (b : ContDiffBump (0 : ℝ)) (hb : b.rOut < c.radius)
    (hcompact : HasCompactSupport (na_raw_bump c b))
    (hs : tsupport (na_raw_bump c b) ⊆ c.target) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ frontier Ω, ∀ t : ℝ, |t| < ε →
      na_raw_bump c b (q - t • outwardNormal φ q) = na_raw_bump c b q := by
  classical
  have hK : IsCompact (tsupport (na_raw_bump c b)) := hcompact
  obtain ⟨δ, hδ, hδsub⟩ := hK.exists_thickening_subset_open c.target_open hs
  refine ⟨min δ b.rIn, lt_min hδ b.rIn_pos, ?_⟩
  intro q hq t ht
  let p := q - t • outwardNormal φ q
  change na_raw_bump c b p = na_raw_bump c b q
  by_cases hqt : q ∈ c.target
  · by_cases hc : c.boundary = true
    · let z := c.toChart q
      have hz : z ∈ coordBox n c.radius := c.maps_to hqt
      have hzq : c.ofChart z = q := c.right_inv q hqt
      have hzk : z k = 0 :=
        (c.boundary_frontier hc z hz).mp (by rw [hzq]; exact hq)
      have hprojz : normalProjection k z = z := by
        rw [normalProjection, hzk, zero_smul, sub_zero]
      have htI : |t| < b.rIn := ht.trans_le (min_le_right _ _)
      have htR : |t| < c.radius := htI.trans (b.rIn_lt_rOut.trans hb)
      let u := normalProjection k z + t • coordBasis n k
      have hu' : u ∈ coordBox n c.radius ∧
          normalProjection k u = normalProjection k z ∧ u k = t :=
        na_fiber_box k hz htR
      obtain ⟨hu, hproj, huk⟩ := hu'
      have hup : c.ofChart u = p := by
        rw [c.normal_form hc u hu, hproj, hprojz, hzq, huk]
      have h1 := na_raw_bump_chart c b hu
      have h2 := na_raw_bump_chart c b hz
      rw [hup] at h1
      rw [hzq] at h2
      rw [h1, h2]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = k
      · subst j
        rw [huk, hzk]
        have ht1 : b t = 1 := by
          apply b.one_of_mem_closedBall
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
          exact htI.le
        rw [ht1, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
      · have he : u j = z j := by
          dsimp only [u]
          rw [PiLp.add_apply, PiLp.smul_apply, na_projection_apply, coordBasis,
            PiLp.single_apply, if_neg hj, if_neg hj, smul_eq_mul, mul_zero, add_zero]
        rw [he]
    · have hc' : c.boundary = false := by cases h : c.boundary <;> simp_all
      have hqΩ := c.interior_domain hc' hqt
      exact (hq.2 (by rwa [hΩ.isOpen.interior_eq])).elim
  · have hq0 : na_raw_bump c b q = 0 := by simp [na_raw_bump, hqt]
    have hp0 : na_raw_bump c b p = 0 := by
      by_contra hp
      have hps : p ∈ tsupport (na_raw_bump c b) := subset_closure hp
      have hd : dist q p < δ := by
        rw [dist_eq_norm]
        have he : q - p = t • outwardNormal φ q := by dsimp only [p]; abel
        rw [he, norm_smul, outwardNormal_norm hΩ hq, mul_one, Real.norm_eq_abs]
        exact ht.trans_le (min_le_left _ _)
      exact hqt (hδsub (Metric.mem_thickening_iff.mpr ⟨p, hps, hd⟩))
    rw [hp0, hq0]
/-- Each chart provides a compactly supported smooth cutoff equal to one at its center. -/
 lemma na_local_cutoff {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (hΩ : IsSmoothBoundedDomain Ω φ) (c : NormalChart Ω φ k) :
    ∃ (w : Scalar n) (ε : ℝ), ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      tsupport w ⊆ c.ofChart '' coordBox n (c.radius / 2) ∧
      w (c.ofChart 0) = 1 ∧ 0 < ε ∧
      ∀ q ∈ frontier Ω, ∀ t : ℝ, |t| < ε →
        w (q - t • outwardNormal φ q) = w q := by
  classical
  let b : ContDiffBump (0 : ℝ) :=
    ⟨c.radius / 8, c.radius / 4, by linarith [c.radius_pos],
      by linarith [c.radius_pos]⟩
  have hb : b.rOut < c.radius := by
    change c.radius / 4 < c.radius
    linarith [c.radius_pos]
  have hb' : b.rOut < c.radius / 2 := by
    change c.radius / 4 < c.radius / 2
    linarith [c.radius_pos]
  obtain ⟨hK, hs⟩ := na_raw_bump_support c b hb
  have hcompact : HasCompactSupport (na_raw_bump c b) :=
    hK.of_isClosed_subset isClosed_closure hs
  have hs' : tsupport (na_raw_bump c b) ⊆ c.ofChart '' coordBox n (c.radius / 2) :=
    hs.trans (image_mono (closedCoordBox_subset_coordBox b.rOut_pos.le hb'))
  have htarget : tsupport (na_raw_bump c b) ⊆ c.target := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hs hx
    exact c.maps_of (closedCoordBox_subset_coordBox b.rOut_pos.le hb hz)
  have hz : (0 : E n) ∈ coordBox n c.radius := by
    intro j
    simpa only [PiLp.zero_apply, abs_zero] using c.radius_pos
  have hzero : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hone : na_raw_bump c b (c.ofChart 0) = 1 := by
    rw [na_raw_bump_chart c b hz]
    simp only [PiLp.zero_apply, hzero, Finset.prod_const_one]
  obtain ⟨ε, hε, hflat⟩ := na_raw_bump_flat hΩ c b hb hcompact htarget
  exact ⟨na_raw_bump c b, ε, na_raw_bump_smooth c b htarget,
    hcompact, hs', hone, hε, hflat⟩
/-- A finite family of positive normal-fiber widths has a positive common lower bound. -/
 lemma na_common_width {m : ℕ} (r : Fin m → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ r i := by
  classical
  have h (s : Finset (Fin m)) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ r i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨δ, hδ, hd⟩ := ih
      refine ⟨min (r i) δ, lt_min (hr i) hδ, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with hji | hjs
      · rw [hji]
        exact min_le_left _ _
      · exact (min_le_right _ _).trans (hd j hjs)
  obtain ⟨δ, hδ, hd⟩ := h Finset.univ
  exact ⟨δ, hδ, fun i => hd i (Finset.mem_univ i)⟩
/-- Normalize the finite raw family by a smooth strictly positive denominator.
The scalar correction is zero on the closed domain, and depends only on the
sum of squares, so it preserves the common normal-fiber identity. -/
 lemma na_normalize_cutoffs {Ω : Set (E n)} {φ : Scalar n} {m : ℕ}
    (hΩ : IsSmoothBoundedDomain Ω φ) (w : Fin m → Scalar n)
    (hsm : ∀ i, ContDiff ℝ ∞ (w i))
    (hcover : ∀ x ∈ closure Ω, ∃ i, w i x ≠ 0)
    (r : Fin m → ℝ) (hr : ∀ i, 0 < r i)
    (hflat : ∀ i, ∀ q ∈ frontier Ω, ∀ t : ℝ, |t| < r i →
      w i (q - t • outwardNormal φ q) = w i q) :
    ∃ (χ : Fin m → Scalar n) (δ : ℝ),
      (∀ i, ContDiff ℝ ∞ (χ i)) ∧
      (∀ i, tsupport (χ i) ⊆ tsupport (w i)) ∧
      (∀ x ∈ closure Ω, ∑ i : Fin m, (χ i x) ^ 2 = 1) ∧
      0 < δ ∧ ∀ i, ∀ q ∈ frontier Ω, ∀ t : ℝ, |t| < δ →
        χ i (q - t • outwardNormal φ q) = χ i q := by
  classical
  let S : Scalar n := fun x => ∑ i : Fin m, (w i x) ^ 2
  have hSsm : ContDiff ℝ ∞ S := ContDiff.sum fun i _ => (hsm i).pow 2
  have hS0 (x : E n) : 0 ≤ S x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSpos (x : E n) (hx : x ∈ closure Ω) : 0 < S x := by
    obtain ⟨i, hi⟩ := hcover x hx
    exact (sq_pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (f := fun j : Fin m => (w j x) ^ 2)
        (fun j _ => sq_nonneg (w j x)) (Finset.mem_univ i))
  obtain ⟨x₀, hx₀⟩ := domain_nonempty hΩ
  obtain ⟨z, hz, hmin⟩ := (compact_closure hΩ).exists_isMinOn
    ⟨x₀, subset_closure hx₀⟩ hSsm.continuous.continuousOn
  let a := S z
  have ha : 0 < a := hSpos z hz
  let b : ContDiffBump (0 : ℝ) :=
    ⟨a / 4, a / 2, by linarith only [ha], by linarith only [ha]⟩
  let D : Scalar n := fun x => S x + b (S x)
  have hDsm : ContDiff ℝ ∞ D := hSsm.add (b.contDiff.comp hSsm)
  have hDpos (x : E n) : 0 < D x := by
    change 0 < S x + b (S x)
    by_cases h : S x = 0
    · rw [h, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), zero_add]
      exact one_pos
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hS0 x) (Ne.symm h)) b.nonneg
  have hD_eq (x : E n) (hx : x ∈ closure Ω) : D x = S x := by
    have hle : a ≤ S x := hmin hx
    have hb : b (S x) = 0 := by
      apply b.zero_of_le_dist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hS0 x)]
      change a / 2 ≤ S x
      linarith only [hle, ha]
    change S x + b (S x) = S x
    rw [hb, add_zero]
  let F : Scalar n := fun x => Real.sqrt (D x)
  have hFsm : ContDiff ℝ ∞ F := by
    have he : F = fun x => D x ^ (1 / (2 : ℝ)) := by
      funext x
      exact Real.sqrt_eq_rpow (D x)
    rw [he]
    exact hDsm.rpow_const_of_ne (fun x => (hDpos x).ne')
  let χ : Fin m → Scalar n := fun i x => w i x / F x
  have hχsm (i : Fin m) : ContDiff ℝ ∞ (χ i) :=
    (hsm i).div hFsm (fun x => (Real.sqrt_pos.2 (hDpos x)).ne')
  have hχsupp (i : Fin m) : tsupport (χ i) ⊆ tsupport (w i) := by
    apply closure_mono
    intro x hx
    change χ i x ≠ 0 at hx
    change w i x ≠ 0
    intro h
    apply hx
    change w i x / F x = 0
    rw [h, zero_div]
  have hpart (x : E n) (hx : x ∈ closure Ω) : ∑ i : Fin m, (χ i x) ^ 2 = 1 := by
    change (∑ i : Fin m, (w i x / F x) ^ 2) = 1
    simp_rw [div_pow]
    rw [← Finset.sum_div]
    change S x / F x ^ 2 = 1
    have he : F x ^ 2 = S x := (Real.sq_sqrt (hDpos x).le).trans (hD_eq x hx)
    rw [he, div_self (hSpos x hx).ne']
  obtain ⟨δ, hδ, hδr⟩ := na_common_width r hr
  refine ⟨χ, δ, hχsm, hχsupp, hpart, hδ, ?_⟩
  intro i q hq t ht
  let p := q - t • outwardNormal φ q
  have hw (j : Fin m) : w j p = w j q :=
    hflat j q hq t (ht.trans_le (hδr j))
  have hSp : S p = S q := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hw j]
  change w i p / Real.sqrt (S p + b (S p)) = w i q / Real.sqrt (S q + b (S q))
  rw [hw i, hSp]
/-- Constancy along physical normal segments implies the within-domain Neumann condition. -/
 lemma na_flat_neumann {Ω : Set (E n)} {φ f : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) (hf : ContDiff ℝ ∞ f)
    {δ : ℝ} (hδ : 0 < δ)
    (hflat : ∀ q ∈ frontier Ω, ∀ t : ℝ, |t| < δ →
      f (q - t • outwardNormal φ q) = f q) :
    NeumannBC Ω φ f := by
  rw [neumann_iff_unit_normal hΩ]
  intro q hq
  have hfd : DifferentiableAt ℝ f q := hf.differentiable (by simp) q
  rw [fderivWithin_eq_fderiv (uniqueDiffOn_closure hΩ q (frontier_subset_closure hq)) hfd]
  let ν := outwardNormal φ q
  let p : ℝ → E n := fun t => q - t • ν
  have hp : HasDerivAt p (-ν) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const ν).const_sub q
  have hp0 : p 0 = q := by simp [p]
  have he : (fun t => f (p t)) =ᶠ[𝓝 (0 : ℝ)] (fun _ => f q) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    have ht' : |t| < δ := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
    exact hflat q hq t ht'
  have hd := hfd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp0.symm
  have hzero : HasDerivAt (fun t => f (p t)) 0 0 :=
    (hasDerivAt_const (x := (0 : ℝ)) (c := f q)).congr_of_eventuallyEq he
  have hh : fderiv ℝ f q (-ν) = 0 := hd.unique hzero
  rw [map_neg, neg_eq_zero] at hh
  exact hh
/-- A smooth bounded domain has a finite normal atlas with a chosen normal index. -/
theorem exists_normal_atlas_at_index {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) (k : Fin n) :
    Nonempty (NormalAtlas Ω φ k) := by
  classical
  have hcharts (x : ↥(closure Ω)) : ∃ c : NormalChart Ω φ k, c.ofChart 0 = x := by
    by_cases hx : (x : E n) ∈ Ω
    · obtain ⟨c, _, hc⟩ := exists_interior_chart hΩ k hx
      exact ⟨c, hc⟩
    · have hx' : (x : E n) ∈ frontier Ω :=
        ⟨x.property, fun h => hx (interior_subset h)⟩
      obtain ⟨c, _, hc⟩ := exists_boundary_normal_chart hΩ k hx'
      exact ⟨c, hc⟩
  choose c hc using hcharts
  have hlocal (x : ↥(closure Ω)) := na_local_cutoff hΩ (c x)
  choose w r hwsm hwcomp hwsupp hwone hr hwflat using hlocal
  have hone (x : ↥(closure Ω)) : w x x = 1 := by
    simpa only [hc x] using hwone x
  let U (x : ↥(closure Ω)) : Set (E n) := {y | w x y ≠ 0}
  have hU (x : ↥(closure Ω)) : IsOpen (U x) :=
    (isClosed_eq (hwsm x).continuous continuous_const).isOpen_compl
  have hcover : closure Ω ⊆ ⋃ x, U x := by
    intro y hy
    refine mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    change w ⟨y, hy⟩ y ≠ 0
    rw [hone ⟨y, hy⟩]
    exact one_ne_zero
  obtain ⟨s, hs⟩ := (compact_closure hΩ).elim_finite_subcover U hU hcover
  let e : Fin s.card ≃ ↥s := s.equivFin.symm
  let idx (i : Fin s.card) : ↥(closure Ω) := (e i).1
  let C (i : Fin s.card) := c (idx i)
  let W (i : Fin s.card) := w (idx i)
  have hWcover (x : E n) (hx : x ∈ closure Ω) : ∃ i, W i x ≠ 0 := by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hs hx)
    refine ⟨e.symm ⟨j, hj⟩, ?_⟩
    change w (e (e.symm ⟨j, hj⟩)).1 x ≠ 0
    rw [e.apply_symm_apply]
    exact hxj
  obtain ⟨χ, δ, hχsm, hχsupp, hpart, hδ, hflat⟩ :=
    na_normalize_cutoffs hΩ W (fun i => hwsm (idx i)) hWcover
      (fun i => r (idx i)) (fun i => hr (idx i)) (fun i => hwflat (idx i))
  have hworking (i : Fin s.card) :
      tsupport (χ i) ⊆ (C i).ofChart '' coordBox n ((C i).radius / 2) :=
    (hχsupp i).trans (hwsupp (idx i))
  have htarget (i : Fin s.card) : tsupport (χ i) ⊆ (C i).target := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hworking i hx
    have hR : (C i).radius / 2 < (C i).radius := half_lt_self (C i).radius_pos
    exact (C i).maps_of (fun j => (hz j).trans hR)
  refine ⟨{
    count := s.card
    chart := C
    cutoff := χ
    workRadius := fun i => (C i).radius / 2
    workRadius_pos := fun i => half_pos (C i).radius_pos
    workRadius_lt := fun i => half_lt_self (C i).radius_pos
    cutoff_smooth := hχsm
    cutoff_compact := fun i => (hwcomp (idx i)).of_isClosed_subset
      isClosed_closure (hχsupp i)
    cutoff_support := htarget
    cutoff_working := hworking
    square_partition := hpart
    cutoff_neumann := fun i => na_flat_neumann hΩ (hχsm i) hδ (hflat i)
    interior_support := fun i hi => (htarget i).trans ((C i).interior_domain hi)
    boundary_flat := ?_ }⟩
  intro i hi
  refine ⟨δ, hδ, ?_⟩
  intro z hz hzk
  have hfront := na_projected_frontier (C i) hi hz
  have he := (C i).normal_form hi z hz
  rw [he]
  exact hflat i _ hfront (z k) hzk
/-- In positive dimension a smooth bounded domain has a finite normal atlas. -/
theorem exists_normal_atlas (hn : 0 < n) {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    ∃ k : Fin n, Nonempty (NormalAtlas Ω φ k) := by
  exact ⟨⟨0, hn⟩, exists_normal_atlas_at_index hΩ ⟨0, hn⟩⟩
/-- All finite-order derivatives of a smooth function are continuous on its open set. -/
 lemma na_iterated_cont {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : Set (E n)} {f : E n → Y} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (r : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ r f) s := by
  intro x hx
  have hr : (r : ℕ∞ω) < ∞ := ENat.natCast_lt_of_coe_top_le_withTop le_rfl r
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ r f) x :=
    (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt_iteratedFDeriv hr
  exact hd.continuousAt.continuousWithinAt
/-- All specified finite-order chart and coefficient derivatives are uniformly bounded. -/
theorem atlas_coeff_bounds {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
    (A : NormalAtlas Ω φ k) (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ i : Fin A.count, ∀ z ∈ closedCoordBox n (A.workRadius i),
        ‖iteratedFDeriv ℝ r (A.chart i).ofChart z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ r (A.chart i).toChart ((A.chart i).ofChart z)‖ ≤ C ∧
        ‖iteratedFDeriv ℝ r (chartA (A.chart i)) z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ r (fun y => chartB (A.chart i) y) z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ r (chartJacobian (A.chart i)) z‖ ≤ C := by
  classical
  have hb (i : Fin A.count) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ z ∈ closedCoordBox n (A.workRadius i),
        ‖iteratedFDeriv ℝ r (A.chart i).ofChart z‖ +
          ‖iteratedFDeriv ℝ r (A.chart i).toChart ((A.chart i).ofChart z)‖ +
          ‖iteratedFDeriv ℝ r (chartA (A.chart i)) z‖ +
          ‖iteratedFDeriv ℝ r (fun y => chartB (A.chart i) y) z‖ +
          ‖iteratedFDeriv ℝ r (chartJacobian (A.chart i)) z‖ ≤ C := by
    let c := A.chart i
    let K := closedCoordBox n (A.workRadius i)
    let S := coordBox n c.radius
    have hK : IsCompact K := na_closed_box_compact (A.workRadius_pos i).le
    have hsub : K ⊆ S :=
      closedCoordBox_subset_coordBox (A.workRadius_pos i).le (A.workRadius_lt i)
    have hS : IsOpen S := na_coordBox_open _
    obtain ⟨hA, hB, hJ⟩ := chart_coefficients_smooth c
    have h1 := (na_iterated_cont hS c.smooth_of r).norm
    have h2 := ((na_iterated_cont c.target_open c.smooth_to r).comp
      c.smooth_of.continuousOn c.maps_of).norm
    have h3 := (na_iterated_cont hS hA r).norm
    have h4 := (na_iterated_cont hS hB r).norm
    have h5 := (na_iterated_cont hS hJ r).norm
    let g : E n → ℝ := fun z =>
      ‖iteratedFDeriv ℝ r c.ofChart z‖ +
        ‖iteratedFDeriv ℝ r c.toChart (c.ofChart z)‖ +
        ‖iteratedFDeriv ℝ r (chartA c) z‖ +
        ‖iteratedFDeriv ℝ r (fun y => chartB c y) z‖ +
        ‖iteratedFDeriv ℝ r (chartJacobian c) z‖
    have hg : ContinuousOn g K :=
      ((((h1.add h2).add h3).add h4).add h5).mono hsub
    obtain ⟨C, hC⟩ := hK.bddAbove_image hg
    refine ⟨max 0 C, le_max_left _ _, ?_⟩
    intro z hz
    exact (hC (Set.mem_image_of_mem g hz)).trans (le_max_right _ _)
  choose B hB0 hB using hb
  let C := 1 + ∑ i : Fin A.count, B i
  have hsum0 : 0 ≤ ∑ i : Fin A.count, B i :=
    Finset.sum_nonneg (fun i _ => hB0 i)
  refine ⟨C, by dsimp only [C]; linarith only [hsum0], ?_⟩
  intro i z hz
  have hsum : B i ≤ ∑ j : Fin A.count, B j :=
    Finset.single_le_sum (fun j _ => hB0 j) (Finset.mem_univ i)
  have hbound := hB i z hz
  have hC : B i ≤ C := by dsimp only [C]; linarith only [hsum]
  have htot := hbound.trans hC
  have h1 := norm_nonneg (iteratedFDeriv ℝ r (A.chart i).ofChart z)
  have h2 := norm_nonneg
    (iteratedFDeriv ℝ r (A.chart i).toChart ((A.chart i).ofChart z))
  have h3 := norm_nonneg (iteratedFDeriv ℝ r (chartA (A.chart i)) z)
  have h4 := norm_nonneg (iteratedFDeriv ℝ r (fun y => chartB (A.chart i) y) z)
  have h5 := norm_nonneg (iteratedFDeriv ℝ r (chartJacobian (A.chart i)) z)
  exact ⟨by linarith only [htot, h2, h3, h4, h5],
    by linarith only [htot, h1, h3, h4, h5],
    by linarith only [htot, h1, h2, h4, h5],
    by linarith only [htot, h1, h2, h3, h5],
    by linarith only [htot, h1, h2, h3, h4]⟩
end
end Chemotaxis.HigherDim.Existence
end


