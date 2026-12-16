-- Prove2me | Definitions.hex_b4.hex_b5.Def_Chemotaxis_HigherDim_Existence_ApproximateBounds
-- name    : Chemotaxis_HigherDim_Existence_ApproximateBounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:42:04.880255+00:00
-- url     : https://prove2.me/theorems/b4b5e265-0241-54cb-a6fb-1095856f5f24
-- title:
--   Initial trace and residual bounds for a heat parametrix
-- statement:
--   Let $n>0$ and let $\Omega\subset\mathbb R^n$ be a smooth bounded domain equipped with a normal atlas and extensions of the principal coefficients on its chart neighborhoods. The approximate heat operator $P_t$ has a quantitative initial trace estimate for Hölder inputs with exponent $0<\sigma<1$. For fixed domain, atlas, coefficient extensions, and exponent, the estimate has a positive constant chosen before $t\in(0,1]$. No initial normal compatibility is required. The heat residual $E_t$ and its local kernel before spatial localization are defined by
--   $$
--   E_t f=\partial_tP_t f-\Delta P_t f,\qquad R_t(\xi,\zeta)=\sum_{i,j}\bigl(\widetilde A_{ij}(\zeta)-A_{ij}(\xi)\bigr)\partial_{\xi_i\xi_j}K_t(\xi,\zeta)-\sum_j B_j(\xi)\partial_{\xi_j}K_t(\xi,\zeta).
--   $$
--   Here $K_t$ is the local heat kernel, $\widetilde A$ is the extended principal matrix, and $A$ and $B$ are the principal and first-order coefficients in normal coordinates. The principal coefficient difference is the source matrix minus the evaluation matrix. For positive time and data continuous on $\overline\Omega$, the exact interior residual is a sum of localized chart residuals and both cutoff terms. For a localized factor $\chi g$, those terms are $-2\langle\nabla\chi,\nabla g\rangle$ and $-(\Delta\chi)g$.
--
--   Auxiliary facts give supremum and Hölder norm comparisons on the closure, identify the relative first and second derivatives of smooth representatives with their ambient derivatives there, and bound the Laplacian by the coordinate trace estimate for the Hessian. They also relate joint derivatives to time and spatial derivatives at positive times. The accompanying results give spatial regularity and second-order Hölder bounds for the approximation, positive-time joint smoothness and supremum, first-order, and Hölder bounds for the residual, and time continuity of the residual for Hölder data.
--
--   The collection specifies a family of linear heat-parametrix operators through its initial trace, time differentiation, spatial regularity, and quantitative bounds. The residual identity identifies the defect in the heat equation and separates the coefficient mismatch from the two errors due to spatial localization.
-- source:
--   Chemotaxis/HigherDim/Existence/ApproximateBounds.lean, lines 75-2283, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f8.hex_3e.Def_Chemotaxis_HigherDim_Existence_ApproximateOperator
import Definitions.hex_e1.hex_9c.Def_Chemotaxis_HigherDim_Existence_JetEstimates
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology Laplacian
open scoped BigOperators ContDiff
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n} {k : Fin n}
/-- P08: a quantitative initial trace estimate for Hölder inputs, with no
initial normal compatibility assumption. -/
theorem approxOp_holder_initial_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n,
      ContinuousOn f (closure Ω) → HolderFinite Ω η f →
        supNorm Ω (fun x => approxOp A a t f x - f x) ≤
          C * t ^ (η / 2) * holderNorm Ω η f := by
  exact approxOp_holder_initial_estimate hn hΩ A a hη0 hη1
/-- The residual of the approximate heat equation. -/
def errorOp (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (t : ℝ) (f : Scalar n) (x : E n) : ℝ :=
  timeApproxOp A a t f x - Δ (approxOp A a t f) x
/-- The residual kernel before cutoff commutators.
The sign is source matrix minus evaluation matrix. -/
def chartResidualKernel (c : NormalChart Ω φ k) {R : ℝ}
    (a : ExtendedPrincipalCoefficients c R)
    (t : ℝ) (ξ η : E n) : ℝ :=
  (∑ i, ∑ j,
    (a.matrix η i j - chartA c ξ i j) *
      fderiv ℝ (fderiv ℝ (fun z => chartKernel c a t z η)) ξ
        (coordBasis n i) (coordBasis n j)) -
  ∑ j, chartB c ξ j *
    fderiv ℝ (fun z => chartKernel c a t z η) ξ (coordBasis n j)
/-- Equality of pointwise norms on the closure preserves the concrete supremum. -/
 lemma ab_sup_norm_congr {Y Z : Type*} [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] {f : E n → Y} {g : E n → Z}
    (h : ∀ x ∈ closure Ω, ‖f x‖ = ‖g x‖) :
    supNorm Ω f = supNorm Ω g := by
  have he : normValues Ω f = normValues Ω g := by
    ext r
    simp only [normValues, Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hx, h x hx⟩
    · rintro (rfl | ⟨x, hx, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hx, (h x hx).symm⟩
  exact congrArg sSup he
/-- The supremum depends only on the restriction to the closure. -/
 lemma ab_sup_congr {Y : Type*} [NormedAddCommGroup Y] {f g : E n → Y}
    (h : EqOn f g (closure Ω)) : supNorm Ω f = supNorm Ω g :=
  ab_sup_norm_congr (fun _x hx => congrArg norm (h hx))
/-- A nonnegative pointwise bound controls the concrete supremum. -/
 lemma ab_sup_le {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ x ∈ closure Ω, ‖g x‖ ≤ B) :
    supNorm Ω g ≤ B := by
  apply csSup_le ⟨0, Set.mem_insert 0 _⟩
  intro r hr
  change r ∈ insert 0 {v | ∃ x ∈ closure Ω, v = ‖g x‖} at hr
  rcases Set.mem_insert_iff.mp hr with he | he
  · rw [he]
    exact hB
  · obtain ⟨x, hx, rfl⟩ := he
    exact h x hx
/-- Continuity on the compact closure supplies bounded norm values. -/
 lemma ab_bounded {Y : Type*} [NormedAddCommGroup Y]
    (hΩ : IsSmoothBoundedDomain Ω φ) {g : E n → Y}
    (hg : ContinuousOn g (closure Ω)) : ValuesBounded Ω g := by
  obtain ⟨B, hB⟩ := (compact_closure hΩ).exists_bound_of_continuousOn hg
  refine ⟨max 0 B, ?_⟩
  intro r hr
  change r ∈ insert 0 {v | ∃ x ∈ closure Ω, v = ‖g x‖} at hr
  rcases Set.mem_insert_iff.mp hr with he | he
  · rw [he]
    exact le_max_left _ _
  · obtain ⟨x, hx, rfl⟩ := he
    exact (hB x hx).trans (le_max_right _ _)
/-- Inserting zero makes each bounded concrete supremum nonnegative. -/
 lemma ab_sup_nonneg {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (hg : ValuesBounded Ω g) : 0 ≤ supNorm Ω g :=
  le_csSup hg (Set.mem_insert 0 _)
/-- Each pointwise norm is dominated by its finite concrete supremum. -/
 lemma ab_point_le {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (hg : ValuesBounded Ω g) {x : E n} (hx : x ∈ closure Ω) :
    ‖g x‖ ≤ supNorm Ω g :=
  le_csSup hg (Set.mem_insert_of_mem 0 ⟨x, hx, rfl⟩)
/-- The concrete C¹ and C² norms are nonnegative on their finite classes. -/
 lemma ab_c2_nonneg {g : Scalar n} (hg : C2Regular Ω g) :
    0 ≤ c2Norm Ω g :=
  add_nonneg (add_nonneg (ab_sup_nonneg hg.2.1) (ab_sup_nonneg hg.2.2.1))
    (ab_sup_nonneg hg.2.2.2)
/-- Hölder finiteness and the Hölder norm depend only on the closed-domain values. -/
 lemma ab_holder_congr {f g : Scalar n} {η : ℝ}
    (he : EqOn f g (closure Ω)) :
    (HolderFinite Ω η f ↔ HolderFinite Ω η g) ∧
      holderNorm Ω η f = holderNorm Ω η g := by
  have h : holderValues Ω η f = holderValues Ω η g := by
    ext r
    simp only [holderValues, Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨x, hx, y, hy, hxy, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hx, y, hy, hxy, by rw [he hx, he hy]⟩
    · rintro (rfl | ⟨x, hx, y, hy, hxy, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨x, hx, y, hy, hxy, by rw [he hx, he hy]⟩
  constructor
  · unfold HolderFinite
    rw [h]
  · unfold holderNorm holderSeminorm
    rw [ab_sup_congr he, h]
/-- Restriction of joint smoothness to a positive-time spatial slice. -/
 lemma ab_space_smooth {G : ℝ × E n → ℝ}
    (hG : ContDiffOn ℝ ∞ G (Ioi 0 ×ˢ univ)) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (fun x => G (t, x)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hO : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) :=
    isOpen_Ioi.prod isOpen_univ
  have htx : (t, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (E n)) := ⟨ht, mem_univ x⟩
  have hc := hG.contDiffAt (hO.mem_nhds htx)
  exact hc.comp x (by fun_prop : ContDiffAt ℝ ∞ (fun y : E n => (t, y)) x)
/-- Time differentiation of a jointly smooth function is evaluation of its first jet. -/
 lemma ab_time_deriv {G : ℝ × E n → ℝ}
    (hG : ContDiffOn ℝ ∞ G (Ioi 0 ×ˢ univ)) {t : ℝ} (ht : 0 < t) (x : E n) :
    HasDerivAt (fun s => G (s, x)) (fderiv ℝ G (t, x) (1, 0)) t := by
  have hO : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) :=
    isOpen_Ioi.prod isOpen_univ
  have htx : (t, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (E n)) := ⟨ht, mem_univ x⟩
  have hd := (hG.contDiffAt (hO.mem_nhds htx)).differentiableAt (by simp)
  have hh := hd.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)
  exact hh.hasDerivAt
/-- The pointwise time derivative is jointly smooth at positive times. -/
 lemma ab_time_smooth (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E n => timeApproxOp A a q.1 f q.2)
      (Ioi 0 ×ˢ univ) := by
  let G : ℝ × E n → ℝ := fun q => approxOp A a q.1 f q.2
  have hG : ContDiffOn ℝ ∞ G (Ioi 0 ×ˢ univ) :=
    approxOp_joint_contDiff hn hΩ A a hf
  have hO : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) :=
    isOpen_Ioi.prod isOpen_univ
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ G) (Ioi 0 ×ˢ univ) :=
    hG.fderiv_of_isOpen hO (by simp)
  apply (hD.clm_apply (contDiffOn_const :
    ContDiffOn ℝ ∞ (fun _ : ℝ × E n => ((1 : ℝ), (0 : E n)))
      (Ioi 0 ×ˢ univ))).congr
  intro q hq
  exact (ab_time_deriv hG hq.1 q.2).deriv
/-- Partial spatial derivatives are obtained by restricting the joint derivative. -/
 lemma ab_space_deriv {G : ℝ × E n → ℝ}
    (hG : ContDiffOn ℝ ∞ G (Ioi 0 ×ˢ univ)) {t : ℝ} (ht : 0 < t)
    (x v : E n) :
    fderiv ℝ (fun y => G (t, y)) x v = fderiv ℝ G (t, x) (0, v) := by
  have hO : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (E n))) :=
    isOpen_Ioi.prod isOpen_univ
  have htx : (t, x) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (E n)) := ⟨ht, mem_univ x⟩
  have hd := (hG.contDiffAt (hO.mem_nhds htx)).differentiableAt (by simp)
  have hh := hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  exact congrArg (fun L : E n →L[ℝ] ℝ => L v) hh.fderiv
/-- A globally smooth representative has its ordinary first and second jets on the closure. -/
 lemma ab_within_jets (hΩ : IsSmoothBoundedDomain Ω φ) {g : Scalar n}
    (hg : ContDiff ℝ ∞ g) :
    EqOn (dWithin Ω g) (fderiv ℝ g) (closure Ω) ∧
      EqOn (d2Within Ω g) (fderiv ℝ (fderiv ℝ g)) (closure Ω) := by
  have h₁ : EqOn (dWithin Ω g) (fderiv ℝ g) (closure Ω) := by
    intro x hx
    exact fderivWithin_eq_fderiv (uniqueDiffOn_closure hΩ x hx)
      (hg.differentiable (by simp) x)
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  refine ⟨h₁, ?_⟩
  intro x hx
  unfold d2Within
  rw [fderivWithin_congr' (𝕜 := ℝ) h₁ hx]
  exact fderivWithin_eq_fderiv (uniqueDiffOn_closure hΩ x hx)
    (hd.differentiable (by simp) x)
/-- The ordinary Laplacian is the coordinate trace of the ordinary Hessian. -/
 lemma ab_lap_eq (g : Scalar n) (x : E n) :
    Δ g x = ∑ i : Fin n, fderiv ℝ (fderiv ℝ g) x (coordBasis n i)
      (coordBasis n i) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [coordBasis, iteratedFDeriv_two_apply]
/-- The Laplacian product rule on an open neighborhood, with no regularity
required outside that neighborhood. -/
 lemma ab_residual_lap_mul {U : Set (E n)} (hU : IsOpen U)
    {g χ : Scalar n} (hg : ContDiffOn ℝ ∞ g U) (hχ : ContDiffOn ℝ ∞ χ U)
    {x : E n} (hx : x ∈ U) :
    Δ (fun y => χ y * g y) x =
      χ x * Δ g x + 2 * inner ℝ (gradient χ x) (gradient g x) + Δ χ x * g x := by
  classical
  let p : Scalar n := fun y => χ y * g y
  have hp : ContDiffOn ℝ ∞ p U := hχ.mul hg
  have hd (q : Scalar n) (hq : ContDiffOn ℝ ∞ q U) (y : E n) (hy : y ∈ U) :
      DifferentiableAt ℝ q y :=
    (hq.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hdir (q : Scalar n) (hq : ContDiffOn ℝ ∞ q U) (e : E n) :
      HasFDerivAt (fun y => fderiv ℝ q y e)
        ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ q) x)) x := by
    have hq' : ContDiffOn ℝ ∞ (fderiv ℝ q) U := hq.fderiv_of_isOpen hU (by simp)
    have hqd : DifferentiableAt ℝ (fderiv ℝ q) x :=
      (hq'.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x hqd.hasFDerivAt
  have hhess (e : E n) : fderiv ℝ (fderiv ℝ p) x e e =
      χ x * fderiv ℝ (fderiv ℝ g) x e e +
      2 * (fderiv ℝ χ x e * fderiv ℝ g x e) +
      fderiv ℝ (fderiv ℝ χ) x e e * g x := by
    have he : (fun y => fderiv ℝ p y e) =ᶠ[𝓝 x]
        (fun y => χ y * fderiv ℝ g y e + g y * fderiv ℝ χ y e) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      change fderiv ℝ (fun z => χ z * g z) y e = _
      rw [fderiv_fun_mul (hd χ hχ y hy) (hd g hg y hy)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    have hs := ((hd χ hχ x hx).hasFDerivAt.mul (hdir g hg e)).add
      ((hd g hg x hx).hasFDerivAt.mul (hdir χ hχ e))
    have hs' : HasFDerivAt
        (fun y => χ y * fderiv ℝ g y e + g y * fderiv ℝ χ y e)
        (χ x • ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ g) x)) +
          fderiv ℝ g x e • fderiv ℝ χ x +
          (g x • ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ χ) x)) +
            fderiv ℝ χ x e • fderiv ℝ g x)) x := hs
    have h := congrArg (fun L : E n →L[ℝ] ℝ => L e)
      ((hdir p hp e).fderiv.symm.trans (hs'.congr_of_eventuallyEq he).fderiv)
    change fderiv ℝ (fderiv ℝ p) x e e =
      (χ x * fderiv ℝ (fderiv ℝ g) x e e + fderiv ℝ g x e * fderiv ℝ χ x e) +
      (g x * fderiv ℝ (fderiv ℝ χ) x e e + fderiv ℝ χ x e * fderiv ℝ g x e) at h
    rw [h]
    ring
  have hinner : (∑ i : Fin n, fderiv ℝ χ x (coordBasis n i) *
      fderiv ℝ g x (coordBasis n i)) = inner ℝ (gradient χ x) (gradient g x) := by
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have hb (i : Fin n) : b i = coordBasis n i := by simp [b, coordBasis]
    calc
      _ = ∑ i : Fin n, inner ℝ (gradient χ x) (b i) *
          inner ℝ (b i) (gradient g x) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hb, ← inner_gradient_eq_fderiv χ x (coordBasis n i),
          ← inner_gradient_eq_fderiv g x (coordBasis n i),
          real_inner_comm (gradient g x) (coordBasis n i)]
      _ = _ := b.sum_inner_mul_inner (gradient χ x) (gradient g x)
  change Δ p x = _
  rw [ab_lap_eq p, ab_lap_eq g, ab_lap_eq χ, ← hinner]
  simp_rw [hhess, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
/-- A cutoff vanishes on a neighborhood of any point outside its support. -/
 lemma ab_residual_cutoff_zero {χ : Scalar n} {x : E n}
    (hx : x ∉ tsupport χ) : χ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
  have hc : IsClosed (tsupport χ) := isClosed_closure
  filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy
  by_contra hne
  exact hy (subset_closure hne)
/-- A coordinate box is open. -/
 lemma ab_residual_box_open (r : ℝ) : IsOpen (coordBox n r) := by
  have he : coordBox n r = ⋂ j : Fin n, {z : E n | |z j| < r} := by
    ext z
    simp [coordBox]
  rw [he]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) j).abs continuous_const
/-- P09: exact residual identity, including both cutoff commutators. -/
theorem errorOp_expansion (hn : 0 < n)
    (_hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) {f : Scalar n}
    (hf : ContinuousOn f (closure Ω)) {x : E n} (_hx : x ∈ Ω) :
    errorOp A a t f x =
      ∑ i : Fin A.count,
        ((A.cutoff i x *
          ∫ η in modelDomain k (A.chart i).boundary,
            chartResidualKernel (A.chart i) (a i) t ((A.chart i).toChart x) η *
              chartCoordinateInput (A.chart i) (A.cutoff i) f η) -
        2 * inner ℝ (gradient (A.cutoff i) x)
          (gradient (pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f) x) -
        Δ (A.cutoff i) x *
          pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f x) := by
  classical
  let χ := A.cutoff
  let g (i : Fin A.count) (s : ℝ) :=
    pulledChartApprox (A.chart i) (a i) (χ i) s f
  let P (i : Fin A.count) : Scalar n := fun y => χ i y * g i t y
  have hC (i : Fin A.count) := chartApprox_joint_contDiff A a i hf
  have hloc (i : Fin A.count) : ContDiffOn ℝ ∞ (g i t) (A.chart i).target :=
    (ab_space_smooth (hC i) ht).comp_contDiffOn (A.chart i).smooth_to
  have htd (i : Fin A.count) :
      HasDerivAt (fun s => g i s x) (deriv (fun s => g i s x) t) t :=
    (ab_time_deriv (hC i) ht ((A.chart i).toChart x)).differentiableAt.hasDerivAt
  have hPzero (i : Fin A.count) (hs : x ∉ tsupport (χ i)) :
      P i =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [ab_residual_cutoff_zero hs] with y hy
    change χ i y = 0 at hy
    change χ i y * g i t y = 0
    rw [hy, zero_mul]
  have hP (i : Fin A.count) : ContDiffAt ℝ ∞ (P i) x := by
    by_cases hxt : x ∈ (A.chart i).target
    · exact (A.cutoff_smooth i).contDiffAt.mul
        ((hloc i).contDiffAt ((A.chart i).target_open.mem_nhds hxt))
    · have hs : x ∉ tsupport (χ i) := fun h => hxt (A.cutoff_support i h)
      exact contDiffAt_const.congr_of_eventuallyEq (hPzero i hs)
  have htime : timeApproxOp A a t f x = ∑ i, χ i x * deriv (fun s => g i s x) t := by
    unfold timeApproxOp approxOp
    exact (HasDerivAt.fun_sum fun i _ => (htd i).const_mul (χ i x)).deriv
  have hlap : Δ (approxOp A a t f) x = ∑ i, Δ (P i) x := by
    have he : approxOp A a t f = fun y => ∑ i, P i y := rfl
    rw [he]
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin n) ℝ)]
    have hd (i : Fin A.count) : ContDiffAt ℝ 2 (P i) x :=
      contDiffAt_infty.mp (hP i) 2
    rw [iteratedFDeriv_fun_sum_apply (u := Finset.univ) (n := 2) (x := x)
      (fun i _ => hd i)]
    simp only [_root_.sum_apply]
    exact Finset.sum_comm
  unfold errorOp
  rw [htime, hlap, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let c := A.chart i
  let ξ := c.toChart x
  by_cases hxt : x ∈ c.target
  · have hz : ξ ∈ coordBox n c.radius := c.maps_to hxt
    have hzx : c.ofChart ξ = x := c.right_inv x hxt
    have hcomp : (fun z => g i t (c.ofChart z)) =ᶠ[𝓝 ξ]
        chartApprox c (a i) (χ i) t f := by
      filter_upwards [(ab_residual_box_open c.radius).mem_nhds hz] with z hz'
      change chartApprox c (a i) (χ i) t f (c.toChart (c.ofChart z)) =
        chartApprox c (a i) (χ i) t f z
      rw [c.left_inv z hz']
    have hfirst := hcomp.fderiv_eq (𝕜 := ℝ)
    have hsecond := (hcomp.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
    have hl := laplacian_chart_pullback c (contDiffOn_infty.mp (hloc i) 2) hz
    rw [hzx, hsecond, hfirst] at hl
    have hr := chartApprox_residual_identity hn A a i hf ht ξ
    dsimp only at hr
    have hres : deriv (fun s => g i s x) t - Δ (g i t) x =
        ∫ y in modelDomain k c.boundary, chartResidualKernel c (a i) t ξ y *
          chartCoordinateInput c (χ i) f y := by
      rw [hl]
      exact hr
    have hprod := ab_residual_lap_mul c.target_open (hloc i)
      (A.cutoff_smooth i).contDiffOn hxt
    change χ i x * deriv (fun s => g i s x) t -
      Δ (fun y => χ i y * g i t y) x =
      χ i x * (∫ y in modelDomain k c.boundary,
        chartResidualKernel c (a i) t ξ y * chartCoordinateInput c (χ i) f y) -
        2 * inner ℝ (gradient (χ i) x) (gradient (g i t) x) -
        Δ (χ i) x * g i t x
    rw [hprod, ← hres]
    ring
  · have hs : x ∉ tsupport (χ i) := fun h => hxt (A.cutoff_support i h)
    have he := ab_residual_cutoff_zero hs
    have hχ0 : χ i x = 0 := he.self_of_nhds
    have hχd : fderiv ℝ (χ i) x = 0 := by
      rw [he.fderiv_eq]
      simp
    have hχg : gradient (χ i) x = 0 := by
      simp [gradient, hχd]
    have hχl : Δ (χ i) x = 0 := by
      simpa using (InnerProductSpace.laplacian_congr_nhds he).self_of_nhds
    have hPl : Δ (P i) x = 0 := by
      simpa using (InnerProductSpace.laplacian_congr_nhds (hPzero i hs)).self_of_nhds
    change χ i x * deriv (fun s => g i s x) t - Δ (P i) x =
      χ i x * (∫ y in modelDomain k c.boundary,
        chartResidualKernel c (a i) t ξ y * chartCoordinateInput c (χ i) f y) -
        2 * inner ℝ (gradient (χ i) x) (gradient (g i t) x) -
        Δ (χ i) x * g i t x
    rw [hχ0, hχg, hχl, hPl]
    simp
/-- The ordinary Laplacian of a smooth representative equals the within trace. -/
 lemma ab_lap_within (hΩ : IsSmoothBoundedDomain Ω φ) {g : Scalar n}
    (hg : ContDiff ℝ ∞ g) {x : E n} (hx : x ∈ closure Ω) :
    Δ g x = ∑ i : Fin n, d2Within Ω g x (coordBasis n i) (coordBasis n i) := by
  rw [ab_lap_eq, (ab_within_jets hΩ hg).2 hx]
/-- A smooth difference has the difference of the ordinary Laplacians. -/
 lemma ab_lap_sub {g h : Scalar n} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (x : E n) :
    Δ (fun y => g y - h y) x = Δ g x - Δ h x := by
  have h₁ : fderiv ℝ (fun y => g y - h y) =
      fun y => fderiv ℝ g y - fderiv ℝ h y := by
    funext y
    exact fderiv_fun_sub (hg.differentiable (by simp) y) (hh.differentiable (by simp) y)
  have hg' : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hh' : ContDiff ℝ ∞ (fderiv ℝ h) := hh.fderiv_right (by simp)
  simp only [ab_lap_eq, h₁, fderiv_fun_sub (hg'.differentiable (by simp) x)
    (hh'.differentiable (by simp) x), _root_.sub_apply, Finset.sum_sub_distrib]
/-- The norm of the coordinate trace is bounded by the within Hessian norm. -/
 lemma ab_lap_bound (hΩ : IsSmoothBoundedDomain Ω φ) {g : Scalar n}
    (hg : ContDiff ℝ ∞ g) :
    supNorm Ω (Δ g) ≤
      (∑ i : Fin n, ‖coordBasis n i‖ * ‖coordBasis n i‖) *
        supNorm Ω (d2Within Ω g) := by
  have hr := c2Regular_of_contDiffOn hΩ (contDiff_infty.mp hg 2).contDiffOn
  have hD := hr.2.2.2
  have hD0 := ab_sup_nonneg hD
  have hK : 0 ≤ ∑ i : Fin n, ‖coordBasis n i‖ * ‖coordBasis n i‖ :=
    Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  apply ab_sup_le (mul_nonneg hK hD0)
  intro x hx
  rw [ab_lap_within hΩ hg hx, Finset.sum_mul]
  calc
    _ ≤ ∑ i : Fin n, ‖d2Within Ω g x (coordBasis n i) (coordBasis n i)‖ :=
      norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have h := (d2Within Ω g x).le_opNorm₂ (coordBasis n i) (coordBasis n i)
      calc
        _ ≤ ‖d2Within Ω g x‖ * ‖coordBasis n i‖ * ‖coordBasis n i‖ := h
        _ ≤ supNorm Ω (d2Within Ω g) * ‖coordBasis n i‖ * ‖coordBasis n i‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (ab_point_le hD hx) (norm_nonneg _))
            (norm_nonneg _)
        _ = _ := by ring
/-- The concrete C² norm is invariant under changing the ambient representative. -/
 lemma ab_c2_congr (hΩ : IsSmoothBoundedDomain Ω φ) {g h : Scalar n}
    (he : EqOn g h (closure Ω)) : c2Norm Ω g = c2Norm Ω h := by
  obtain ⟨h₁, h₂⟩ := within_jets_congr hΩ he
  unfold c2Norm c1Norm
  rw [ab_sup_congr he, ab_sup_congr h₁, ab_sup_congr h₂]
/-- The concrete C¹ norm is invariant under changing the ambient representative. -/
 lemma ab_c1_congr (hΩ : IsSmoothBoundedDomain Ω φ) {g h : Scalar n}
    (he : EqOn g h (closure Ω)) : c1Norm Ω g = c1Norm Ω h := by
  unfold c1Norm
  rw [ab_sup_congr he, ab_sup_congr (within_jets_congr hΩ he).1]
/-- A bounded continuous input has a relatively continuous ambient representative. -/
 lemma ab_ambient_cont (f : KFun Ω) : ContinuousOn (ambient Ω f) (closure Ω) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun x : ↥(closure Ω) => ambient Ω f x)
  have he : (fun x : ↥(closure Ω) => ambient Ω f x) = fun x => f x :=
    funext fun x => ambient_apply f x.property
  rw [he]
  exact f.continuous
/-- An equality of closed-domain values identifies the concrete and Banach norms. -/
 lemma ab_norm_eq {f : KFun Ω} {g : Scalar n}
    (he : EqOn (ambient Ω f) g (closure Ω)) : ‖f‖ = supNorm Ω g :=
  (supNorm_ambient Ω f).2.symm.trans (ab_sup_congr he)
/-- Subtraction of ambient representatives agrees with pointwise subtraction. -/
 lemma ab_ambient_sub (f g : KFun Ω) :
    ambient Ω (f - g) = ambient Ω f - ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]
/-- The norm of a difference of two represented functions is the concrete supremum. -/
 lemma ab_norm_sub_eq {f g : KFun Ω} {F G : Scalar n}
    (hf : EqOn (ambient Ω f) F (closure Ω))
    (hg : EqOn (ambient Ω g) G (closure Ω)) :
    ‖f - g‖ = supNorm Ω (fun x => F x - G x) := by
  apply ab_norm_eq
  intro x hx
  rw [ab_ambient_sub, Pi.sub_apply, hf hx, hg hx]
/-- The joint approximate operator gives a smooth spatial slice at every positive time. -/
 lemma ab_approx_smooth (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) {f : Scalar n} (hf : ContinuousOn f (closure Ω)) :
    ContDiff ℝ ∞ (approxOp A a t f) :=
  ab_space_smooth (approxOp_joint_contDiff hn hΩ A a hf) ht
/-- Spatial bounds for the ordinary iterated jets are exactly bounds for the within jets. -/
 lemma ab_spatial_norms (hΩ : IsSmoothBoundedDomain Ω φ) {g : Scalar n}
    (hg : ContDiff ℝ ∞ g) :
    supNorm Ω g = supNorm Ω (iteratedFDeriv ℝ 0 g) ∧
      supNorm Ω (dWithin Ω g) = supNorm Ω (iteratedFDeriv ℝ 1 g) ∧
      supNorm Ω (d2Within Ω g) = supNorm Ω (iteratedFDeriv ℝ 2 g) := by
  obtain ⟨h₁, h₂⟩ := ab_within_jets hΩ hg
  refine ⟨?_, ?_, ?_⟩
  · apply ab_sup_norm_congr
    intro x hx
    rw [norm_iteratedFDeriv_zero]
  · apply ab_sup_norm_congr
    intro x hx
    rw [h₁ hx, norm_iteratedFDeriv_one]
  · apply ab_sup_norm_congr
    intro x hx
    rw [h₂ hx, ← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
/-- P08: spatial Hölder cancellation makes the second-order singularity
integrable in time. -/
theorem approxOp_holder_second_order_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n,
      ContinuousOn f (closure Ω) → HolderFinite Ω η f →
        c2Norm Ω (approxOp A a t f) +
          supNorm Ω (timeApproxOp A a t f) ≤
            C * t ^ (-1 + η / 2) * holderNorm Ω η f := by
  obtain ⟨C, hC, hb⟩ := approxOp_cancelled_bounds hn hΩ A a hη0 hη1.le
  refine ⟨4 * C, mul_pos (by norm_num) hC, ?_⟩
  intro t ht f hf hfin
  obtain ⟨hsp, htime⟩ := hb t ht f hf hfin
  obtain ⟨h₀, h₁, h₂⟩ := ab_spatial_norms hΩ (ab_approx_smooth hn hΩ A a ht.1 hf)
  have b₀ := hsp 0 (by decide)
  have b₁ := hsp 1 (by decide)
  have b₂ := hsp 2 (by decide)
  unfold c2Norm c1Norm
  rw [h₀, h₁, h₂]
  linarith only [b₀, b₁, b₂, htime]
/-- A uniform bound for operator differences implies positive-time norm continuity. -/
 lemma ab_operator_cont (Q : ℝ → KFun Ω →L[ℝ] KFun Ω)
    (h : ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ s : ℝ, 0 < s → |s - t| < ρ →
        ‖Q s - Q t‖ ≤ ε) : ContinuousOn Q (Ioi 0) := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨ρ, hρ, hb⟩ := h t ht (ε / 2) (half_pos hε)
  refine ⟨ρ, hρ, ?_⟩
  intro s hs hd
  rw [Real.dist_eq] at hd
  rw [dist_eq_norm]
  exact (hb s hs hd).trans_lt (half_lt_self hε)
/-- P09: the residual remains smooth in the ambient variables at positive
times. -/
theorem errorOp_joint_contDiff (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {f : Scalar n} (hf : ContinuousOn f (closure Ω)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E n => errorOp A a q.1 f q.2)
      (Ioi 0 ×ˢ univ) := by
  let G : ℝ × E n → ℝ := fun q => approxOp A a q.1 f q.2
  let S : Set (ℝ × E n) := Ioi 0 ×ˢ univ
  have hO : IsOpen S := isOpen_Ioi.prod isOpen_univ
  have hG : ContDiffOn ℝ ∞ G S := approxOp_joint_contDiff hn hΩ A a hf
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ G) S := hG.fderiv_of_isOpen hO (by simp)
  let J (i : Fin n) (q : ℝ × E n) := fderiv ℝ G q (0, coordBasis n i)
  have hJ (i : Fin n) : ContDiffOn ℝ ∞ (J i) S :=
    hD.clm_apply contDiffOn_const
  have hJd (i : Fin n) : ContDiffOn ℝ ∞ (fderiv ℝ (J i)) S :=
    (hJ i).fderiv_of_isOpen hO (by simp)
  have hL : ContDiffOn ℝ ∞
      (fun q : ℝ × E n => ∑ i : Fin n, fderiv ℝ (J i) q (0, coordBasis n i)) S := by
    apply ContDiffOn.sum
    intro i _
    exact (hJd i).clm_apply contDiffOn_const
  have htime := ab_time_smooth hn hΩ A a hf
  apply (htime.sub hL).congr
  intro q hq
  change timeApproxOp A a q.1 f q.2 - Δ (approxOp A a q.1 f) q.2 =
    timeApproxOp A a q.1 f q.2 -
      ∑ i : Fin n, fderiv ℝ (J i) q (0, coordBasis n i)
  congr 1
  rw [ab_lap_eq]
  apply Finset.sum_congr rfl
  intro i _
  let e := coordBasis n i
  let g := approxOp A a q.1 f
  have hg : ContDiff ℝ ∞ g := ab_approx_smooth hn hΩ A a hq.1 hf
  have hg' : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have h₁ : (fun x => fderiv ℝ g x e) = fun x => J i (q.1, x) :=
    funext fun x => ab_space_deriv hG hq.1 x e
  have hd := (hg'.differentiable (by simp) q.2).hasFDerivAt
  have he := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp q.2 hd
  change fderiv ℝ (fderiv ℝ g) q.2 e e = fderiv ℝ (J i) q (0, e)
  calc
    _ = fderiv ℝ (fun x => fderiv ℝ g x e) q.2 e := by
      exact (congrArg (fun L : E n →L[ℝ] ℝ => L e) he.fderiv).symm
    _ = _ := by
      rw [h₁]
      exact ab_space_deriv (hJ i) hq.1 q.2 e
/-- P09: one spatial power in the coefficient difference makes the residual
integrable in time as an operator on continuous functions. -/
theorem errorOp_sup_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
        supNorm Ω (errorOp A a t f) ≤
          C * t ^ (-(1 : ℝ) / 2) * supNorm Ω f := by
  classical
  have hlocal (i : Fin A.count) := chartApprox_residual_support_bounds hn hΩ A a i
  choose B hB hbound using hlocal
  have hcut (i : Fin A.count) : ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ closure Ω,
        ‖A.cutoff i x‖ + 2 * ‖gradient (A.cutoff i) x‖ + ‖Δ (A.cutoff i) x‖ ≤ L := by
    let χ := A.cutoff i
    have hχ := A.cutoff_smooth i
    have hd : Continuous (fderiv ℝ χ) :=
      (contDiff_infty_iff_fderiv.mp hχ).2.continuous
    have hg : Continuous (gradient χ) := by
      change Continuous (fun x => (InnerProductSpace.toDual ℝ (E n)).symm
        (fderiv ℝ χ x))
      exact (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp hd
    have h₂ := (contDiff_infty_iff_fderiv.mp
      (contDiff_infty_iff_fderiv.mp hχ).2).2
    have hl : Continuous (Δ χ) := by
      have he : Δ χ = fun x => ∑ j : Fin n,
          fderiv ℝ (fderiv ℝ χ) x (coordBasis n j) (coordBasis n j) :=
        funext (ab_lap_eq χ)
      rw [he]
      exact (ContDiff.sum (fun j _ =>
        (h₂.clm_apply contDiff_const).clm_apply contDiff_const) :
        ContDiff ℝ ∞ (fun x => ∑ j : Fin n,
          fderiv ℝ (fderiv ℝ χ) x (coordBasis n j) (coordBasis n j))).continuous
    let Q : E n → ℝ := fun x => ‖χ x‖ + 2 * ‖gradient χ x‖ + ‖Δ χ x‖
    have hQ : Continuous Q := (hχ.continuous.norm.add
      (continuous_const.mul hg.norm)).add hl.norm
    obtain ⟨L, hL⟩ := (compact_closure hΩ).bddAbove_image hQ.continuousOn
    exact ⟨max 0 L, le_max_left _ _, fun x hx =>
      (hL (Set.mem_image_of_mem Q hx)).trans (le_max_right _ _)⟩
  choose L hL hcutB using hcut
  let C := 1 + ∑ i : Fin A.count, L i * B i
  have hsum : 0 ≤ ∑ i : Fin A.count, L i * B i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hL i) (hB i))
  have hC : 0 < C := by dsimp only [C]; linarith only [hsum]
  refine ⟨C, hC, ?_⟩
  intro t ht f hf
  let T := t ^ (-(1 : ℝ) / 2)
  let N := supNorm Ω f
  have hT : 0 ≤ T := Real.rpow_nonneg ht.1.le _
  have hN : 0 ≤ N := ab_sup_nonneg (ab_bounded hΩ hf)
  have hnorm (g : Scalar n) (x : E n) :
      ‖gradient g x‖ = ‖fderiv ℝ g x‖ := by
    change ‖(InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ g x)‖ = _
    exact (InnerProductSpace.toDual ℝ (E n)).symm.norm_map _
  have hpt (x : E n) (hx : x ∈ Ω) :
      ‖errorOp A a t f x‖ ≤ C * T * N := by
    have hxcl := subset_closure hx
    rw [errorOp_expansion hn hΩ A a ht.1 hf hx]
    let g (i : Fin A.count) := pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f
    let I (i : Fin A.count) := ∫ y in modelDomain k (A.chart i).boundary,
      chartResidualKernel (A.chart i) (a i) t ((A.chart i).toChart x) y *
        chartCoordinateInput (A.chart i) (A.cutoff i) f y
    let R (i : Fin A.count) := A.cutoff i x * I i -
      2 * inner ℝ (gradient (A.cutoff i) x) (gradient (g i) x) -
      Δ (A.cutoff i) x * g i x
    change ‖∑ i, R i‖ ≤ _
    have hi (i : Fin A.count) : ‖R i‖ ≤ (L i * B i) * T * N := by
      by_cases hs : x ∈ tsupport (A.cutoff i)
      · obtain ⟨hI, hv, hd⟩ := hbound i t ht f hf x hxcl hs
        have hI' : ‖I i‖ ≤ B i * T * N := hI
        have hv' : ‖g i x‖ ≤ B i * T * N := hv
        have hd' : ‖gradient (g i) x‖ ≤ B i * T * N := by
          rw [hnorm]
          exact hd
        have hb : 0 ≤ B i * T * N := mul_nonneg (mul_nonneg (hB i) hT) hN
        calc
          ‖R i‖ ≤ ‖A.cutoff i x * I i -
              2 * inner ℝ (gradient (A.cutoff i) x) (gradient (g i) x)‖ +
              ‖Δ (A.cutoff i) x * g i x‖ := norm_sub_le _ _
          _ ≤ ‖A.cutoff i x * I i‖ +
              ‖2 * inner ℝ (gradient (A.cutoff i) x) (gradient (g i) x)‖ +
              ‖Δ (A.cutoff i) x * g i x‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ ‖A.cutoff i x‖ * (B i * T * N) +
              2 * (‖gradient (A.cutoff i) x‖ * (B i * T * N)) +
              ‖Δ (A.cutoff i) x‖ * (B i * T * N) := by
            have htwo : ‖(2 : ℝ)‖ = 2 := by norm_num
            simp only [norm_mul, htwo]
            exact add_le_add
              (add_le_add (mul_le_mul_of_nonneg_left hI' (norm_nonneg _))
                (mul_le_mul_of_nonneg_left
                  ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans
                    (mul_le_mul_of_nonneg_left hd' (norm_nonneg _))) (by norm_num)))
              (mul_le_mul_of_nonneg_left hv' (norm_nonneg _))
          _ = (‖A.cutoff i x‖ + 2 * ‖gradient (A.cutoff i) x‖ +
              ‖Δ (A.cutoff i) x‖) * (B i * T * N) := by ring
          _ ≤ L i * (B i * T * N) := mul_le_mul_of_nonneg_right (hcutB i x hxcl) hb
          _ = _ := by ring
      · have he := ab_residual_cutoff_zero hs
        have hχ : A.cutoff i x = 0 := he.self_of_nhds
        have hd : fderiv ℝ (A.cutoff i) x = 0 := by rw [he.fderiv_eq]; simp
        have hg : gradient (A.cutoff i) x = 0 := by simp [gradient, hd]
        have hl : Δ (A.cutoff i) x = 0 := by
          simpa using (InnerProductSpace.laplacian_congr_nhds he).self_of_nhds
        have hz : R i = 0 := by simp [R, hχ, hg, hl]
        rw [hz, norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (hL i) (hB i)) hT) hN
    calc
      _ ≤ ∑ i, ‖R i‖ := norm_sum_le _ _
      _ ≤ ∑ i, (L i * B i) * T * N := Finset.sum_le_sum (fun i _ => hi i)
      _ = (∑ i, L i * B i) * T * N := by rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hT) hN
  have hr := ab_space_smooth (errorOp_joint_contDiff hn hΩ A a hf) ht.1
  apply ab_sup_le (mul_nonneg (mul_nonneg hC.le hT) hN)
  intro x hx
  exact le_on_closure hpt hr.continuous.norm.continuousOn continuousOn_const hx
/-- The real inner product of two gradients is their coordinate contraction. -/
 lemma ab_res_inner_trace (g h : Scalar n) (x : E n) :
    (∑ i : Fin n, fderiv ℝ g x (coordBasis n i) *
      fderiv ℝ h x (coordBasis n i)) = inner ℝ (gradient g x) (gradient h x) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hb (i : Fin n) : b i = coordBasis n i := by simp [b, coordBasis]
  calc
    _ = ∑ i : Fin n, inner ℝ (gradient g x) (b i) *
        inner ℝ (b i) (gradient h x) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hb, ← inner_gradient_eq_fderiv g x (coordBasis n i),
        ← inner_gradient_eq_fderiv h x (coordBasis n i),
        real_inner_comm (gradient h x) (coordBasis n i)]
    _ = _ := b.sum_inner_mul_inner (gradient g x) (gradient h x)
/-- A smooth cutoff has a smooth ordinary Laplacian. -/
 lemma ab_res_cutoff_lap_smooth {χ : Scalar n} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (Δ χ) := by
  have he : (Δ χ) = (fun x => ∑ j : Fin n,
      fderiv ℝ (fderiv ℝ χ) x (coordBasis n j) (coordBasis n j)) :=
    funext (ab_lap_eq χ)
  rw [he]
  have h₁ := (contDiff_infty_iff_fderiv.mp hχ).2
  have h₂ := (contDiff_infty_iff_fderiv.mp h₁).2
  exact ContDiff.sum (fun j _ => (h₂.clm_apply contDiff_const).clm_apply contDiff_const)
/-- The fixed cutoff and the derivatives used by the residual commutator
have a common bound on the compact closure. -/
 lemma ab_res_cutoff_constants (hΩ : IsSmoothBoundedDomain Ω φ)
    {χ : Scalar n} (hχ : ContDiff ℝ ∞ χ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ closure Ω,
      ‖χ x‖ ≤ L ∧ ‖fderiv ℝ χ x‖ ≤ L ∧
      ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ L ∧ ‖Δ χ x‖ ≤ L ∧
      ‖fderiv ℝ (Δ χ) x‖ ≤ L := by
  have h₁ : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  have h₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ χ)) := h₁.fderiv_right (by simp)
  have hl := ab_res_cutoff_lap_smooth hχ
  have hld : ContDiff ℝ ∞ (fderiv ℝ (Δ χ)) := hl.fderiv_right (by simp)
  let Q : E n → ℝ := fun x => ‖χ x‖ + ‖fderiv ℝ χ x‖ +
    ‖fderiv ℝ (fderiv ℝ χ) x‖ + ‖Δ χ x‖ + ‖fderiv ℝ (Δ χ) x‖
  have hQ : Continuous Q := (((hχ.continuous.norm.add h₁.continuous.norm).add
    h₂.continuous.norm).add hl.continuous.norm).add hld.continuous.norm
  obtain ⟨B, hB⟩ := (compact_closure hΩ).bddAbove_image hQ.continuousOn
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  intro x hx
  have hb : Q x ≤ max 0 B :=
    (hB (Set.mem_image_of_mem Q hx)).trans (le_max_right _ _)
  dsimp only [Q] at hb
  have h0 := norm_nonneg (χ x)
  have h1 := norm_nonneg (fderiv ℝ χ x)
  have h2 := norm_nonneg (fderiv ℝ (fderiv ℝ χ) x)
  have h3 := norm_nonneg (Δ χ x)
  have h4 := norm_nonneg (fderiv ℝ (Δ χ) x)
  exact ⟨by linarith only [hb, h1, h2, h3, h4],
    by linarith only [hb, h0, h2, h3, h4],
    by linarith only [hb, h0, h1, h3, h4],
    by linarith only [hb, h0, h1, h2, h4],
    by linarith only [hb, h0, h1, h2, h3]⟩
/-- The single-chart residual, with its commutators expressed by coordinate traces. -/
 def ab_res_patch (χ I g : Scalar n) : Scalar n := fun x =>
  χ x * I x - 2 * (∑ j : Fin n, fderiv ℝ χ x (coordBasis n j) *
    fderiv ℝ g x (coordBasis n j)) - Δ χ x * g x
/-- A cutoff-patched residual vanishes locally off the cutoff support,
even if its other factors are not differentiable there. -/
 lemma ab_res_patch_zero {χ I g : Scalar n} {x : E n}
    (hx : x ∉ tsupport χ) :
    ab_res_patch χ I g =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
  have hc : IsClosed (tsupport χ) := isClosed_closure
  filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy
  have he := ab_residual_cutoff_zero hy
  have hχ : χ y = 0 := he.self_of_nhds
  have hd : fderiv ℝ χ y = 0 := by rw [he.fderiv_eq]; simp
  have hl : Δ χ y = 0 := by
    simpa using (InnerProductSpace.laplacian_congr_nhds he).self_of_nhds
  simp [ab_res_patch, hχ, hd, hl]
/-- Leibniz estimates for all three cutoff-patched residual terms.
Only differentiability of the unpatched factors at the evaluation point is needed. -/
 lemma ab_res_patch_fderiv_bound {χ I g : Scalar n} {x : E n}
    (hχ : ContDiff ℝ ∞ χ) (hI : DifferentiableAt ℝ I x)
    (hg : DifferentiableAt ℝ g x) (hgd : DifferentiableAt ℝ (fderiv ℝ g) x)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hχ₀ : ‖χ x‖ ≤ L) (hχ₁ : ‖fderiv ℝ χ x‖ ≤ L)
    (hχ₂ : ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ L)
    (hχl : ‖Δ χ x‖ ≤ L) (hχld : ‖fderiv ℝ (Δ χ) x‖ ≤ L)
    (hI₀ : ‖I x‖ ≤ M) (hI₁ : ‖fderiv ℝ I x‖ ≤ M)
    (hg₀ : ‖g x‖ ≤ M) (hg₁ : ‖fderiv ℝ g x‖ ≤ M)
    (hg₂ : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M) :
    DifferentiableAt ℝ (ab_res_patch χ I g) x ∧
      ‖fderiv ℝ (ab_res_patch χ I g) x‖ ≤ (4 + 4 * (n : ℝ)) * L * M := by
  classical
  have hχd : DifferentiableAt ℝ χ x := hχ.differentiable (by simp) x
  have hχs' : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  have hχd' : DifferentiableAt ℝ (fderiv ℝ χ) x := hχs'.differentiable (by simp) x
  have hld : DifferentiableAt ℝ (Δ χ) x :=
    (ab_res_cutoff_lap_smooth hχ).differentiable (by simp) x
  let P (j : Fin n) : (E n →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (coordBasis n j)
  have hP (j : Fin n) (D : E n →L[ℝ] ℝ) : ‖P j D‖ ≤ ‖D‖ := by
    have he : ‖coordBasis n j‖ = 1 := by simp [coordBasis]
    change ‖D (coordBasis n j)‖ ≤ ‖D‖
    simpa only [he, mul_one] using D.le_opNorm (coordBasis n j)
  let U (j : Fin n) : Scalar n := fun z => P j (fderiv ℝ χ z)
  let V (j : Fin n) : Scalar n := fun z => P j (fderiv ℝ g z)
  have hUd (j : Fin n) : DifferentiableAt ℝ (U j) x :=
    (P j).differentiableAt.comp x hχd'
  have hVd (j : Fin n) : DifferentiableAt ℝ (V j) x :=
    (P j).differentiableAt.comp x hgd
  have hUb (j : Fin n) : ‖U j x‖ ≤ L := (hP j _).trans hχ₁
  have hVb (j : Fin n) : ‖V j x‖ ≤ M := (hP j _).trans hg₁
  have hUdb (j : Fin n) : ‖fderiv ℝ (U j) x‖ ≤ L :=
    (residual_eval_fderiv_le (P j) (hP j) hχd').trans hχ₂
  have hVdb (j : Fin n) : ‖fderiv ℝ (V j) x‖ ≤ M :=
    (residual_eval_fderiv_le (P j) (hP j) hgd).trans hg₂
  let W (j : Fin n) : Scalar n := fun z => U j z * V j z
  have hWd (j : Fin n) : DifferentiableAt ℝ (W j) x := (hUd j).mul (hVd j)
  have hWb (j : Fin n) : ‖fderiv ℝ (W j) x‖ ≤ 2 * L * M := by
    calc
      _ ≤ ‖U j x‖ * ‖fderiv ℝ (V j) x‖ + ‖V j x‖ * ‖fderiv ℝ (U j) x‖ :=
        residual_mul_fderiv_le (hUd j) (hVd j)
      _ ≤ L * M + M * L :=
        add_le_add (mul_le_mul (hUb j) (hVdb j) (norm_nonneg _) hL)
          (mul_le_mul (hVb j) (hUdb j) (norm_nonneg _) hM)
      _ = _ := by ring
  let S : Scalar n := fun z => ∑ j, W j z
  have hSd : DifferentiableAt ℝ S x :=
    (HasFDerivAt.fun_sum fun j _ => (hWd j).hasFDerivAt).differentiableAt
  have hSb : ‖fderiv ℝ S x‖ ≤ (n : ℝ) * (2 * L * M) := by
    calc
      _ ≤ ∑ j : Fin n, ‖fderiv ℝ (W j) x‖ := residual_sum_fderiv_le W x hWd
      _ ≤ ∑ _j : Fin n, 2 * L * M := Finset.sum_le_sum fun j _ => hWb j
      _ = _ := by simp
  let F : Scalar n := fun z => χ z * I z
  let G : Scalar n := fun z => 2 * S z
  let H : Scalar n := fun z => Δ χ z * g z
  have hFd : DifferentiableAt ℝ F x := hχd.mul hI
  have hGd : DifferentiableAt ℝ G x := (hSd.hasFDerivAt.const_mul (2 : ℝ)).differentiableAt
  have hHd : DifferentiableAt ℝ H x := hld.mul hg
  have hFb : ‖fderiv ℝ F x‖ ≤ 2 * L * M := by
    calc
      _ ≤ ‖χ x‖ * ‖fderiv ℝ I x‖ + ‖I x‖ * ‖fderiv ℝ χ x‖ :=
        residual_mul_fderiv_le hχd hI
      _ ≤ L * M + M * L := add_le_add (mul_le_mul hχ₀ hI₁ (norm_nonneg _) hL)
        (mul_le_mul hI₀ hχ₁ (norm_nonneg _) hM)
      _ = _ := by ring
  have hGb : ‖fderiv ℝ G x‖ ≤ 2 * ((n : ℝ) * (2 * L * M)) := by
    change ‖fderiv ℝ (fun z => 2 * S z) x‖ ≤ _
    have hd := (hSd.hasFDerivAt.const_mul (2 : ℝ)).fderiv
    rw [hd, norm_smul]
    have he : ‖(2 : ℝ)‖ = 2 := by norm_num
    rw [he]
    exact mul_le_mul_of_nonneg_left hSb (by norm_num)
  have hHb : ‖fderiv ℝ H x‖ ≤ 2 * L * M := by
    calc
      _ ≤ ‖Δ χ x‖ * ‖fderiv ℝ g x‖ + ‖g x‖ * ‖fderiv ℝ (Δ χ) x‖ :=
        residual_mul_fderiv_le hld hg
      _ ≤ L * M + M * L := add_le_add (mul_le_mul hχl hg₁ (norm_nonneg _) hL)
        (mul_le_mul hg₀ hχld (norm_nonneg _) hM)
      _ = _ := by ring
  have he : ab_res_patch χ I g = fun z => F z - G z - H z := rfl
  rw [he]
  refine ⟨(hFd.sub hGd).sub hHd, ?_⟩
  have hder : HasFDerivAt (fun z => F z - G z - H z)
      (fderiv ℝ F x - fderiv ℝ G x - fderiv ℝ H x) x :=
    (hFd.hasFDerivAt.sub hGd.hasFDerivAt).sub hHd.hasFDerivAt
  rw [hder.fderiv]
  calc
    _ ≤ ‖fderiv ℝ F x - fderiv ℝ G x‖ + ‖fderiv ℝ H x‖ := norm_sub_le _ _
    _ ≤ ‖fderiv ℝ F x‖ + ‖fderiv ℝ G x‖ + ‖fderiv ℝ H x‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ 2 * L * M + 2 * ((n : ℝ) * (2 * L * M)) + 2 * L * M :=
      add_le_add (add_le_add hFb hGb) hHb
    _ = _ := by ring
/-- The physical residual contribution of a single chart has derivative
bounded by the inverse time, including at points outside the chart support. -/
 lemma ab_res_chart_first (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (i : Fin A.count) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) → ∀ x ∈ closure Ω,
        let c := A.chart i
        let g := pulledChartApprox c (a i) (A.cutoff i) t f
        let I : Scalar n := fun z => ∫ y in modelDomain k c.boundary,
          chartResidualKernel c (a i) t (c.toChart z) y *
            chartCoordinateInput c (A.cutoff i) f y
        DifferentiableAt ℝ (ab_res_patch (A.cutoff i) I g) x ∧
          ‖fderiv ℝ (ab_res_patch (A.cutoff i) I g) x‖ ≤
            C * t ^ (-(1 : ℝ)) * supNorm Ω f := by
  let c := A.chart i
  let χ := A.cutoff i
  obtain ⟨B, hB, hb⟩ := chartApprox_residual_support_bounds hn hΩ A a i
  obtain ⟨D, hD, hd⟩ := chartApprox_residual_first_order_support_bounds hn hΩ A a i
  obtain ⟨L, hL, hcut⟩ := ab_res_cutoff_constants hΩ (A.cutoff_smooth i)
  let C := (4 + 4 * (n : ℝ)) * L * (B + D)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro t ht f hf x hx
  let g := pulledChartApprox c (a i) χ t f
  let I : Scalar n := fun z => ∫ y in modelDomain k c.boundary,
    chartResidualKernel c (a i) t (c.toChart z) y * chartCoordinateInput c χ f y
  let N := supNorm Ω f
  let T := t ^ (-(1 : ℝ))
  let M := (B + D) * T * N
  have hN : 0 ≤ N := ab_sup_nonneg (ab_bounded hΩ hf)
  have hT : 0 ≤ T := Real.rpow_nonneg ht.1.le _
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (add_nonneg hB hD) hT) hN
  change DifferentiableAt ℝ (ab_res_patch χ I g) x ∧
    ‖fderiv ℝ (ab_res_patch χ I g) x‖ ≤ C * T * N
  by_cases hs : x ∈ tsupport χ
  · have hxt : x ∈ c.target := A.cutoff_support i hs
    have hg : ContDiffOn ℝ ∞ g c.target :=
      (ab_space_smooth (chartApprox_joint_contDiff A a i hf) ht.1).comp_contDiffOn c.smooth_to
    have hgd : DifferentiableAt ℝ g x :=
      (hg.contDiffAt (c.target_open.mem_nhds hxt)).differentiableAt (by simp)
    have hg' : ContDiffOn ℝ ∞ (fderiv ℝ g) c.target :=
      hg.fderiv_of_isOpen c.target_open (by simp)
    have hgd' : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (hg'.contDiffAt (c.target_open.mem_nhds hxt)).differentiableAt (by simp)
    obtain ⟨hI₀, hg₀, hg₁⟩ := hb t ht f hf x hx hs
    obtain ⟨hI, hI₁, hg₂⟩ := hd t ht f hf x hx hs
    have hId : DifferentiableAt ℝ I x := hI
    have hweak : B * t ^ (-(1 : ℝ) / 2) * N ≤ M := by
      have hp : t ^ (-(1 : ℝ) / 2) ≤ T :=
        Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by norm_num)
      calc
        _ ≤ B * T * N := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp hB) hN
        _ ≤ M := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hT) hN
    have hstrong : D * T * N ≤ M := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) hT) hN
    obtain ⟨hχ₀, hχ₁, hχ₂, hχl, hχld⟩ := hcut x hx
    have hI₀' : ‖I x‖ ≤ M := (hI₀.trans hweak)
    have hg₀' : ‖g x‖ ≤ M := hg₀.trans hweak
    have hg₁' : ‖fderiv ℝ g x‖ ≤ M := hg₁.trans hweak
    have hI₁' : ‖fderiv ℝ I x‖ ≤ M := hI₁.trans hstrong
    have hg₂' : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M := hg₂.trans hstrong
    obtain ⟨hR, hRb⟩ := ab_res_patch_fderiv_bound (A.cutoff_smooth i)
      hId hgd hgd' hL hM hχ₀ hχ₁ hχ₂ hχl hχld hI₀' hI₁' hg₀' hg₁' hg₂'
    exact ⟨hR, hRb.trans_eq (by dsimp only [C, M]; ring)⟩
  · have he := ab_res_patch_zero (I := I) (g := g) hs
    have hder : HasFDerivAt (ab_res_patch χ I g) (0 : E n →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq he
    refine ⟨hder.differentiableAt, ?_⟩
    rw [hder.fderiv, norm_zero]
    exact mul_nonneg (mul_nonneg hC hT) hN
/-- The patched residual derivative is a finite sum of the estimated chart
derivatives on the open physical domain. -/
 lemma ab_res_first_ordinary (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) → ∀ x ∈ Ω,
        ‖fderiv ℝ (errorOp A a t f) x‖ ≤ C * t ^ (-(1 : ℝ)) * supNorm Ω f := by
  classical
  choose B hB hb using (fun i : Fin A.count => ab_res_chart_first hn hΩ A a i)
  let C := ∑ i : Fin A.count, B i
  refine ⟨C, Finset.sum_nonneg (fun i _ => hB i), ?_⟩
  intro t ht f hf x hx
  let g (i : Fin A.count) := pulledChartApprox (A.chart i) (a i) (A.cutoff i) t f
  let I (i : Fin A.count) : Scalar n := fun z =>
    ∫ y in modelDomain k (A.chart i).boundary,
      chartResidualKernel (A.chart i) (a i) t ((A.chart i).toChart z) y *
        chartCoordinateInput (A.chart i) (A.cutoff i) f y
  let R (i : Fin A.count) := ab_res_patch (A.cutoff i) (I i) (g i)
  have hR (i : Fin A.count) : DifferentiableAt ℝ (R i) x ∧
      ‖fderiv ℝ (R i) x‖ ≤ B i * t ^ (-(1 : ℝ)) * supNorm Ω f :=
    hb i t ht f hf x (subset_closure hx)
  have he : errorOp A a t f =ᶠ[𝓝 x] (fun z => ∑ i, R i z) := by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
    rw [errorOp_expansion hn hΩ A a ht.1 hf hy]
    apply Finset.sum_congr rfl
    intro i _
    change _ = A.cutoff i y * I i y -
      2 * (∑ j : Fin n, fderiv ℝ (A.cutoff i) y (coordBasis n j) *
        fderiv ℝ (g i) y (coordBasis n j)) - Δ (A.cutoff i) y * g i y
    rw [ab_res_inner_trace]
  rw [he.fderiv_eq]
  calc
    _ ≤ ∑ i, ‖fderiv ℝ (R i) x‖ :=
      residual_sum_fderiv_le R x (fun i => (hR i).1)
    _ ≤ ∑ i, B i * t ^ (-(1 : ℝ)) * supNorm Ω f :=
      Finset.sum_le_sum (fun i _ => (hR i).2)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]
/-- P09: differentiating the residual once costs an additional half-power of
time. -/
theorem errorOp_first_order_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
        c1Norm Ω (errorOp A a t f) ≤
          C * t ^ (-(1 : ℝ)) * supNorm Ω f := by
  obtain ⟨B, hB, hb⟩ := errorOp_sup_bound hn hΩ A a
  obtain ⟨D, hD, hd⟩ := ab_res_first_ordinary hn hΩ A a
  refine ⟨B + D, add_pos_of_pos_of_nonneg hB hD, ?_⟩
  intro t ht f hf
  let g := errorOp A a t f
  let N := supNorm Ω f
  let T := t ^ (-(1 : ℝ))
  have hN : 0 ≤ N := ab_sup_nonneg (ab_bounded hΩ hf)
  have hT : 0 ≤ T := Real.rpow_nonneg ht.1.le _
  have hp : t ^ (-(1 : ℝ) / 2) ≤ T :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by norm_num)
  have hval : supNorm Ω g ≤ B * T * N :=
    (hb t ht f hf).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp hB.le) hN)
  have hg : ContDiff ℝ ∞ g := ab_space_smooth
    (errorOp_joint_contDiff hn hΩ A a hf) ht.1
  have hgc : Continuous (fderiv ℝ g) :=
    (contDiff_infty_iff_fderiv.mp hg).2.continuous
  have hpt (x : E n) (hx : x ∈ Ω) : ‖fderiv ℝ g x‖ ≤ D * T * N :=
    hd t ht f hf x hx
  have hgrad : supNorm Ω (dWithin Ω g) ≤ D * T * N := by
    apply ab_sup_le (mul_nonneg (mul_nonneg hD hT) hN)
    intro x hx
    rw [(ab_within_jets hΩ hg).1 hx]
    exact le_on_closure hpt hgc.norm.continuousOn continuousOn_const hx
  change c1Norm Ω g ≤ (B + D) * T * N
  unfold c1Norm
  calc
    _ ≤ B * T * N + D * T * N := add_le_add hval hgrad
    _ = _ := by ring
/-- P10: interpolation gives the residual's Hölder operator estimate. -/
theorem errorOp_holder_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
        HolderFinite Ω η (errorOp A a t f) ∧
        holderNorm Ω η (errorOp A a t f) ≤
          C * t ^ (-(1 + η) / 2) * supNorm Ω f := by
  obtain ⟨B, hB, hsup⟩ := errorOp_sup_bound hn hΩ A a
  obtain ⟨D, hD, hfirst⟩ := errorOp_first_order_bound hn hΩ A a
  obtain ⟨I, hI, hinterp⟩ := c1_to_holder_interpolation hΩ hη0 hη1
  let C := max B D
  have hC : 0 < C := hB.trans_le (le_max_left _ _)
  refine ⟨I * C, mul_pos (zero_lt_one.trans_le hI) hC, ?_⟩
  intro t ht f hf
  let g := errorOp A a t f
  have hg : ContDiff ℝ ∞ g := ab_space_smooth
    (errorOp_joint_contDiff hn hΩ A a hf) ht.1
  have hr : C1Regular Ω g := c1Regular_of_contDiffOn hΩ
    ((hg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn)
  obtain ⟨hh, hi⟩ := hinterp g hr
  have hF := ab_sup_nonneg (ab_bounded hΩ hf)
  have hv := ab_sup_nonneg hr.2.1
  have hd : 0 ≤ c1Norm Ω g := add_nonneg hv (ab_sup_nonneg hr.2.2)
  let M := C * supNorm Ω f
  have hM : 0 ≤ M := mul_nonneg hC.le hF
  have h₀ : supNorm Ω g ≤ M * t ^ (-(1 : ℝ) / 2) := by
    calc
      _ ≤ B * t ^ (-(1 : ℝ) / 2) * supNorm Ω f := hsup t ht f hf
      _ ≤ C * t ^ (-(1 : ℝ) / 2) * supNorm Ω f :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left B D) (Real.rpow_nonneg ht.1.le _)) hF
      _ = _ := by dsimp only [M]; ring
  have h₁ : c1Norm Ω g ≤ M * t ^ (-(1 : ℝ)) := by
    calc
      _ ≤ D * t ^ (-(1 : ℝ)) * supNorm Ω f := hfirst t ht f hf
      _ ≤ C * t ^ (-(1 : ℝ)) * supNorm Ω f :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right B D) (Real.rpow_nonneg ht.1.le _)) hF
      _ = _ := by dsimp only [M]; ring
  have hpow : (M * t ^ (-(1 : ℝ) / 2)) ^ (1 - η) *
      (M * t ^ (-(1 : ℝ))) ^ η = M * t ^ (-(1 + η) / 2) := by
    rw [Real.mul_rpow hM (Real.rpow_nonneg ht.1.le _),
      Real.mul_rpow hM (Real.rpow_nonneg ht.1.le _),
      ← Real.rpow_mul ht.1.le, ← Real.rpow_mul ht.1.le]
    calc
      _ = (M ^ (1 - η) * M ^ η) *
          (t ^ (-(1 : ℝ) / 2 * (1 - η)) * t ^ (-(1 : ℝ) * η)) := by ring
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg hM (sub_nonneg.mpr hη1.le) hη0.le,
          ← Real.rpow_add ht.1]
        have he : 1 - η + η = 1 := by ring
        have he' : -(1 : ℝ) / 2 * (1 - η) + -(1 : ℝ) * η = -(1 + η) / 2 := by
          ring
        rw [he, he', Real.rpow_one]
  refine ⟨hh.2.2, hi.trans ?_⟩
  calc
    _ ≤ I * (M * t ^ (-(1 : ℝ) / 2)) ^ (1 - η) *
        (M * t ^ (-(1 : ℝ))) ^ η := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hv h₀ (sub_nonneg.mpr hη1.le)) (zero_le_one.trans hI)
      · exact Real.rpow_le_rpow hd h₁ hη0.le
      · exact Real.rpow_nonneg hd _
      · exact mul_nonneg (zero_le_one.trans hI)
          (Real.rpow_nonneg (mul_nonneg hM (Real.rpow_nonneg ht.1.le _)) _)
    _ = I * (M * t ^ (-(1 + η) / 2)) := by rw [mul_assoc, hpow]
    _ = _ := by dsimp only [M]; ring
/-- The Laplacian of a smooth ambient function is smooth. -/
 lemma ab_lap_smooth {g : Scalar n} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (Δ g) := by
  have he : (Δ g) = (fun x => ∑ i : Fin n,
      fderiv ℝ (fderiv ℝ g) x (coordBasis n i) (coordBasis n i)) :=
    funext (ab_lap_eq g)
  rw [he]
  have h1 := (contDiff_infty_iff_fderiv.mp hg).2
  have h2 := (contDiff_infty_iff_fderiv.mp h1).2
  exact ContDiff.sum (fun i _ =>
    (h2.clm_apply contDiff_const).clm_apply contDiff_const)
/-- The Laplacian is additive on smooth ambient functions. -/
 lemma ab_lap_add {g h : Scalar n} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (x : E n) :
    Δ (fun y => g y + h y) x = Δ g x + Δ h x := by
  have h1 : fderiv ℝ (fun y => g y + h y) =
      fun y => fderiv ℝ g y + fderiv ℝ h y := by
    funext y
    exact fderiv_fun_add (hg.differentiable (by simp) y) (hh.differentiable (by simp) y)
  have hg' := (contDiff_infty_iff_fderiv.mp hg).2
  have hh' := (contDiff_infty_iff_fderiv.mp hh).2
  simp only [ab_lap_eq, h1, fderiv_fun_add (hg'.differentiable (by simp) x)
    (hh'.differentiable (by simp) x), _root_.add_apply, Finset.sum_add_distrib]
/-- The Laplacian commutes with scalar multiplication of smooth functions. -/
 lemma ab_lap_smul {g : Scalar n} (hg : ContDiff ℝ ∞ g) (r : ℝ) (x : E n) :
    Δ (fun y => r * g y) x = r * Δ g x := by
  have h1 : fderiv ℝ (fun y => r * g y) = fun y => r • fderiv ℝ g y := by
    funext y
    exact fderiv_const_smul (hg.differentiable (by simp) y) r
  have hg' := (contDiff_infty_iff_fderiv.mp hg).2
  have h2 : fderiv ℝ (fun y => r • fderiv ℝ g y) x =
      r • fderiv ℝ (fderiv ℝ g) x :=
    fderiv_const_smul (hg'.differentiable (by simp) x) r
  simp only [ab_lap_eq, h1, h2, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
/-- All three scalar operators have a common uniform local time modulus for their values. -/
 lemma ab_local_value_modulus (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t e : ℝ} (ht : 0 < t) (he : 0 < e) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ s : ℝ, 0 < s → |s - t| < ρ →
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
      ∀ x ∈ closure Ω,
        ‖approxOp A a s f x - approxOp A a t f x‖ ≤ e * supNorm Ω f ∧
        ‖timeApproxOp A a s f x - timeApproxOp A a t f x‖ ≤ e * supNorm Ω f ∧
        ‖errorOp A a s f x - errorOp A a t f x‖ ≤ e * supNorm Ω f := by
  let K := ∑ i : Fin n, ‖coordBasis n i‖ * ‖coordBasis n i‖
  have hK : 0 ≤ K :=
    Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hK1 : 0 < K + 1 := by linarith only [hK]
  obtain ⟨ρ, hρ, hb⟩ := approxOp_jet_time_continuity hn hΩ A a ht (div_pos he hK1)
  refine ⟨ρ, hρ, ?_⟩
  intro s hs hst f hf x hx
  let g := fun y => approxOp A a s f y - approxOp A a t f y
  let d := fun y => timeApproxOp A a s f y - timeApproxOp A a t f y
  have hgs := ab_approx_smooth hn hΩ A a hs hf
  have hgt := ab_approx_smooth hn hΩ A a ht hf
  have hg : ContDiff ℝ ∞ g := hgs.sub hgt
  have hr := c2Regular_of_contDiffOn hΩ (contDiff_infty.mp hg 2).contDiffOn
  have htj := ab_time_smooth hn hΩ A a hf
  have hdB : ValuesBounded Ω d := ab_bounded hΩ
    (((ab_space_smooth htj hs).continuous.sub
      (ab_space_smooth htj ht).continuous).continuousOn)
  have hG0 := ab_c2_nonneg hr
  have hd0 := ab_sup_nonneg hdB
  have hsum : c2Norm Ω g + supNorm Ω d ≤ e / (K + 1) * supNorm Ω f :=
    hb s hs hst f hf
  have hfinal : (K + 1) * (c2Norm Ω g + supNorm Ω d) ≤ e * supNorm Ω f := by
    calc
      _ ≤ (K + 1) * (e / (K + 1) * supNorm Ω f) :=
        mul_le_mul_of_nonneg_left hsum hK1.le
      _ = _ := by field_simp [hK1.ne']
  have hgK := mul_nonneg hK hG0
  have hdK := mul_nonneg hK hd0
  have hgv : c2Norm Ω g ≤ (K + 1) * (c2Norm Ω g + supNorm Ω d) := by
    nlinarith only [hd0, hgK, hdK]
  have hdv : supNorm Ω d ≤ (K + 1) * (c2Norm Ω g + supNorm Ω d) := by
    nlinarith only [hG0, hgK, hdK]
  have hgval : supNorm Ω g ≤ c2Norm Ω g :=
    (c1_controls_values (c2_controls_c1 hΩ hr).1).trans (c2_controls_c1 hΩ hr).2
  have hD : supNorm Ω (d2Within Ω g) ≤ c2Norm Ω g :=
    le_add_of_nonneg_left (add_nonneg (ab_sup_nonneg hr.2.1)
      (ab_sup_nonneg hr.2.2.1))
  have hL : supNorm Ω (Δ g) ≤ K * c2Norm Ω g :=
    (ab_lap_bound hΩ hg).trans (mul_le_mul_of_nonneg_left hD hK)
  have hlB : ValuesBounded Ω (Δ g) :=
    ab_bounded hΩ (ab_lap_smooth hg).continuous.continuousOn
  have hR : errorOp A a s f x - errorOp A a t f x = d x - Δ g x := by
    dsimp only [d, g, errorOp]
    rw [ab_lap_sub hgs hgt]
    ring
  refine ⟨(ab_point_le hr.2.1 hx).trans (hgval.trans (hgv.trans hfinal)),
    (ab_point_le hdB hx).trans (hdv.trans hfinal), ?_⟩
  rw [hR]
  calc
    _ ≤ ‖d x‖ + ‖Δ g x‖ := norm_sub_le _ _
    _ ≤ supNorm Ω d + K * c2Norm Ω g :=
      add_le_add (ab_point_le hdB hx) ((ab_point_le hlB hx).trans hL)
    _ ≤ (K + 1) * (c2Norm Ω g + supNorm Ω d) := by
      nlinarith only [hG0, hdK]
    _ ≤ _ := hfinal
/-- Local bounded differences propagate an operator bound throughout positive time. -/
 lemma ab_propagate_bound (_hΩ : IsSmoothBoundedDomain Ω φ)
    (F : ℝ → Scalar n → Scalar n)
    (hbase : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Scalar n, ContinuousOn f (closure Ω) →
      ∀ x ∈ closure Ω, ‖F 1 f x‖ ≤ C * supNorm Ω f)
    (hlocal : ∀ t : ℝ, 0 < t → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s : ℝ, 0 < s → |s - t| < ρ →
      ∀ f : Scalar n, ContinuousOn f (closure Ω) → ∀ x ∈ closure Ω,
        ‖F s f x - F t f x‖ ≤ supNorm Ω f) :
    ∀ t : ℝ, 0 < t → ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
      ∀ x ∈ closure Ω, ‖F t f x‖ ≤ C * supNorm Ω f := by
  let P : ℝ → Prop := fun t => ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : Scalar n, ContinuousOn f (closure Ω) →
    ∀ x ∈ closure Ω, ‖F t f x‖ ≤ C * supNorm Ω f
  let U : Set ℝ := {t | 0 < t ∧ P t}
  have hmove (s t : ℝ)
      (hd : ∀ f : Scalar n, ContinuousOn f (closure Ω) → ∀ x ∈ closure Ω,
        ‖F s f x - F t f x‖ ≤ supNorm Ω f) (ht : P t) : P s := by
    obtain ⟨C, hC, hbound⟩ := ht
    refine ⟨C + 1, by linarith only [hC], ?_⟩
    intro f hf x hx
    calc
      ‖F s f x‖ = ‖(F s f x - F t f x) + F t f x‖ := by rw [sub_add_cancel]
      _ ≤ ‖F s f x - F t f x‖ + ‖F t f x‖ := norm_add_le _ _
      _ ≤ supNorm Ω f + C * supNorm Ω f := add_le_add (hd f hf x hx) (hbound f hf x hx)
      _ = _ := by ring
  have hU : IsOpen U := by
    apply Metric.isOpen_iff.mpr
    intro t ht
    obtain ⟨ht0, htP⟩ := ht
    obtain ⟨ρ, hρ, hρb⟩ := hlocal t ht0
    refine ⟨min ρ (t / 2), lt_min hρ (half_pos ht0), ?_⟩
    intro s hs
    have hd : |s - t| < min ρ (t / 2) := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hs
    have hs0 : 0 < s := by
      have h := abs_lt.mp (hd.trans_le (min_le_right _ _))
      linarith only [h.1, ht0]
    exact ⟨hs0, hmove s t (hρb s hs0 (hd.trans_le (min_le_left _ _))) htP⟩
  have hclosed : closure U ∩ Ioi (0 : ℝ) ⊆ U := by
    intro t ht
    have ht0 : 0 < t := ht.2
    obtain ⟨ρ, hρ, hρb⟩ := hlocal t ht0
    obtain ⟨s, hs, hd⟩ := Metric.mem_closure_iff.mp ht.1 ρ hρ
    have hs0 : 0 < s := hs.1
    have hst : |s - t| < ρ := by
      rw [dist_comm, Real.dist_eq] at hd
      exact hd
    have hrev (f : Scalar n) (hf : ContinuousOn f (closure Ω))
        (x : E n) (hx : x ∈ closure Ω) :
        ‖F t f x - F s f x‖ ≤ supNorm Ω f := by
      rw [norm_sub_rev]
      exact hρb s hs0 hst f hf x hx
    exact ⟨ht0, hmove t s hrev hs.2⟩
  have hne : (Ioi (0 : ℝ) ∩ U).Nonempty := by
    refine ⟨1, ?_⟩
    change (0 : ℝ) < 1 ∧ 0 < (1 : ℝ) ∧ P 1
    exact ⟨one_pos, one_pos, hbase⟩
  have hall : Ioi (0 : ℝ) ⊆ U :=
    isPreconnected_Ioi.subset_of_closure_inter_subset hU hne hclosed
  intro t ht
  exact (hall ht).2
/-- Pointwise bounds for all three operators, including times greater than one. -/
 lemma ab_positive_bounds (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (t : ℝ) (ht : 0 < t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : Scalar n, ContinuousOn f (closure Ω) →
      ∀ x ∈ closure Ω,
        ‖approxOp A a t f x‖ ≤ B * supNorm Ω f ∧
        ‖timeApproxOp A a t f x‖ ≤ B * supNorm Ω f ∧
        ‖errorOp A a t f x‖ ≤ B * supNorm Ω f := by
  obtain ⟨C, hC, hsp⟩ := approxOp_spatial_bounds hn hΩ A a
  obtain ⟨D, hD, htm⟩ := approxOp_time_bounds hn hΩ A a
  obtain ⟨R, hR, herr⟩ := errorOp_sup_bound hn hΩ A a
  have h1 : (1 : ℝ) ∈ Ioc 0 1 := ⟨one_pos, le_rfl⟩
  have hz0 : ∃ B : ℝ, 0 ≤ B ∧ ∀ f : Scalar n, ContinuousOn f (closure Ω) →
      ∀ x ∈ closure Ω, ‖approxOp A a 1 f x‖ ≤ B * supNorm Ω f := by
    refine ⟨C, hC.le, ?_⟩
    intro f hf x hx
    have hg := ab_approx_smooth hn hΩ A a one_pos hf
    have hb := ab_point_le (ab_bounded hΩ hg.continuous.continuousOn) hx
    have he := (ab_spatial_norms hΩ hg).1
    rw [he] at hb
    have hb₀ := hsp 1 h1 f hf 0 (by norm_num)
    exact hb.trans (by simpa only [Real.one_rpow, mul_one] using hb₀)
  have hd0 : ∃ B : ℝ, 0 ≤ B ∧ ∀ f : Scalar n, ContinuousOn f (closure Ω) →
      ∀ x ∈ closure Ω, ‖timeApproxOp A a 1 f x‖ ≤ B * supNorm Ω f := by
    refine ⟨D, hD.le, ?_⟩
    intro f hf x hx
    have hg := ab_space_smooth (ab_time_smooth hn hΩ A a hf) one_pos
    exact (ab_point_le (ab_bounded hΩ hg.continuous.continuousOn) hx).trans
      (by simpa only [Real.one_rpow, mul_one] using (htm 1 h1 f hf).1)
  have he0 : ∃ B : ℝ, 0 ≤ B ∧ ∀ f : Scalar n, ContinuousOn f (closure Ω) →
      ∀ x ∈ closure Ω, ‖errorOp A a 1 f x‖ ≤ B * supNorm Ω f := by
    refine ⟨R, hR.le, ?_⟩
    intro f hf x hx
    have hg := ab_space_smooth (errorOp_joint_contDiff hn hΩ A a hf) one_pos
    exact (ab_point_le (ab_bounded hΩ hg.continuous.continuousOn) hx).trans
      (by simpa only [Real.one_rpow, mul_one] using herr 1 h1 f hf)
  have hz := ab_propagate_bound hΩ (approxOp A a) hz0 (by
    intro u hu
    obtain ⟨ρ, hρ, hb⟩ := ab_local_value_modulus hn hΩ A a hu one_pos
    refine ⟨ρ, hρ, ?_⟩
    intro s hs hsu f hf x hx
    simpa only [one_mul] using (hb s hs hsu f hf x hx).1)
  have hd := ab_propagate_bound hΩ (timeApproxOp A a) hd0 (by
    intro u hu
    obtain ⟨ρ, hρ, hb⟩ := ab_local_value_modulus hn hΩ A a hu one_pos
    refine ⟨ρ, hρ, ?_⟩
    intro s hs hsu f hf x hx
    simpa only [one_mul] using (hb s hs hsu f hf x hx).2.1)
  have he := ab_propagate_bound hΩ (errorOp A a) he0 (by
    intro u hu
    obtain ⟨ρ, hρ, hb⟩ := ab_local_value_modulus hn hΩ A a hu one_pos
    refine ⟨ρ, hρ, ?_⟩
    intro s hs hsu f hf x hx
    simpa only [one_mul] using (hb s hs hsu f hf x hx).2.2)
  obtain ⟨Bz, hzB, hzb⟩ := hz t ht
  obtain ⟨Bd, hdB, hdb⟩ := hd t ht
  obtain ⟨Be, heB, heb⟩ := he t ht
  let B := Bz + Bd + Be
  refine ⟨B, add_nonneg (add_nonneg hzB hdB) heB, ?_⟩
  intro f hf x hx
  have hF := ab_sup_nonneg (ab_bounded hΩ hf)
  have hzle : Bz ≤ B := by dsimp only [B]; linarith only [hdB, heB]
  have hdle : Bd ≤ B := by dsimp only [B]; linarith only [hzB, heB]
  have hele : Be ≤ B := by dsimp only [B]; linarith only [hzB, hdB]
  exact ⟨(hzb f hf x hx).trans (mul_le_mul_of_nonneg_right hzle hF),
    (hdb f hf x hx).trans (mul_le_mul_of_nonneg_right hdle hF),
    (heb f hf x hx).trans (mul_le_mul_of_nonneg_right hele hF)⟩
/-- The scalar operator is additive on zero-extended bounded continuous inputs. -/
 lemma ab_approx_input_add (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) (f g : KFun Ω) :
    approxOp A a t (ambient Ω (f + g)) =
      fun x => approxOp A a t (ambient Ω f) x + approxOp A a t (ambient Ω g) x := by
  have he : ambient Ω (f + g) = fun x => ambient Ω f x + ambient Ω g x := by
    classical
    funext x
    by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]
  rw [he]
  exact approxOp_add hn hΩ A a ht (ab_ambient_cont f) (ab_ambient_cont g)
/-- The scalar operator is homogeneous on zero-extended bounded continuous inputs. -/
 lemma ab_approx_input_smul (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (f : KFun Ω) :
    approxOp A a t (ambient Ω (r • f)) =
      fun x => r * approxOp A a t (ambient Ω f) x := by
  have he : ambient Ω (r • f) = fun x => r * ambient Ω f x := by
    classical
    funext x
    by_cases hx : x ∈ closure Ω <;> simp [ambient, hx, smul_eq_mul]
  rw [he]
  exact approxOp_smul hn hΩ A a ht (ab_ambient_cont f) r
/-- The pointwise time derivative of the approximate operator is its named time operator. -/
 lemma ab_approx_hasDeriv (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) (f : KFun Ω) (x : E n) :
    HasDerivAt (fun s => approxOp A a s (ambient Ω f) x)
      (timeApproxOp A a t (ambient Ω f) x) t := by
  have hd := ab_time_deriv
    (approxOp_joint_contDiff hn hΩ A a (ab_ambient_cont f)) ht x
  exact hd.differentiableAt.hasDerivAt
/-- The time derivative is additive, by local equality of differentiable functions. -/
 lemma ab_time_input_add (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) (f g : KFun Ω) (x : E n) :
    timeApproxOp A a t (ambient Ω (f + g)) x =
      timeApproxOp A a t (ambient Ω f) x + timeApproxOp A a t (ambient Ω g) x := by
  have he : (fun s => approxOp A a s (ambient Ω (f + g)) x) =ᶠ[𝓝 t]
      (fun s => approxOp A a s (ambient Ω f) x + approxOp A a s (ambient Ω g) x) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact congrFun (ab_approx_input_add hn hΩ A a hs f g) x
  exact (((ab_approx_hasDeriv hn hΩ A a ht f x).add
    (ab_approx_hasDeriv hn hΩ A a ht g x)).congr_of_eventuallyEq he).deriv
/-- The time derivative is homogeneous. -/
 lemma ab_time_input_smul (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (f : KFun Ω) (x : E n) :
    timeApproxOp A a t (ambient Ω (r • f)) x =
      r * timeApproxOp A a t (ambient Ω f) x := by
  have he : (fun s => approxOp A a s (ambient Ω (r • f)) x) =ᶠ[𝓝 t]
      (fun s => r * approxOp A a s (ambient Ω f) x) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact congrFun (ab_approx_input_smul hn hΩ A a hs r f) x
  have hd := (ab_approx_hasDeriv hn hΩ A a ht f x).const_mul r
  exact (hd.congr_of_eventuallyEq he).deriv
/-- Additivity of the residual follows from additivity of both differential operations. -/
 lemma ab_error_input_add (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) (f g : KFun Ω) (x : E n) :
    errorOp A a t (ambient Ω (f + g)) x =
      errorOp A a t (ambient Ω f) x + errorOp A a t (ambient Ω g) x := by
  unfold errorOp
  rw [ab_time_input_add hn hΩ A a ht f g x, ab_approx_input_add hn hΩ A a ht f g,
    ab_lap_add (ab_approx_smooth hn hΩ A a ht (ab_ambient_cont f))
      (ab_approx_smooth hn hΩ A a ht (ab_ambient_cont g))]
  ring
/-- Homogeneity of the residual follows from homogeneity of the differential operations. -/
 lemma ab_error_input_smul (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {t : ℝ} (ht : 0 < t) (r : ℝ) (f : KFun Ω) (x : E n) :
    errorOp A a t (ambient Ω (r • f)) x = r * errorOp A a t (ambient Ω f) x := by
  unfold errorOp
  rw [ab_time_input_smul hn hΩ A a ht r f x, ab_approx_input_smul hn hΩ A a ht r f,
    ab_lap_smul (ab_approx_smooth hn hΩ A a ht (ab_ambient_cont f))]
  ring
/-- Package a relatively continuous, linearly dependent scalar output with a uniform bound. -/
 lemma ab_exists_continuousLinearMap (hΩ : IsSmoothBoundedDomain Ω φ) (F : KFun Ω → Scalar n)
    (hcont : ∀ f, ContinuousOn (F f) (closure Ω))
    (hadd : ∀ f g : KFun Ω, ∀ x ∈ closure Ω, F (f + g) x = F f x + F g x)
    (hsmul : ∀ (r : ℝ) (f : KFun Ω), ∀ x ∈ closure Ω, F (r • f) x = r * F f x)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ f : KFun Ω, ∀ x ∈ closure Ω, ‖F f x‖ ≤ B * ‖f‖) :
    ∃ L : KFun Ω →L[ℝ] KFun Ω, ∀ f : KFun Ω, ∀ x : ↥(closure Ω), L f x = F f x := by
  let : CompactSpace (↥(closure Ω)) :=
    isCompact_iff_compactSpace.mp (compact_closure hΩ)
  let L₀ : KFun Ω → KFun Ω := fun f =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => F f x, continuous_restrict (hcont f)⟩
  have hrep (f : KFun Ω) (x : ↥(closure Ω)) : L₀ f x = F f x := rfl
  let L : KFun Ω →ₗ[ℝ] KFun Ω :=
    { toFun := L₀
      map_add' := by
        intro f g
        ext x
        change L₀ (f + g) x = L₀ f x + L₀ g x
        simp only [hrep]
        exact hadd f g x x.property
      map_smul' := by
        intro r f
        ext x
        change L₀ (r • f) x = r * L₀ f x
        simp only [hrep]
        exact hsmul r f x x.property }
  have hb : ∀ f : KFun Ω, ‖L f‖ ≤ B * ‖f‖ := by
    intro f
    apply (BoundedContinuousFunction.norm_le (mul_nonneg hB (norm_nonneg f))).2
    intro x
    change ‖L₀ f x‖ ≤ _
    rw [hrep]
    exact hbound f x x.property
  exact ⟨L.mkContinuous B hb, hrep⟩
/-- At any positive time, all three explicit scalar operators admit bounded realizations. -/
 lemma ab_positive_realizations (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count, ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (t : ℝ) (ht : 0 < t) :
    ∃ Z Zd R : KFun Ω →L[ℝ] KFun Ω,
      (∀ f : KFun Ω, ∀ x : ↥(closure Ω),
        Z f x = approxOp A a t (ambient Ω f) x) ∧
      (∀ f : KFun Ω, ∀ x : ↥(closure Ω),
        Zd f x = timeApproxOp A a t (ambient Ω f) x) ∧
      (∀ f : KFun Ω, ∀ x : ↥(closure Ω),
        R f x = errorOp A a t (ambient Ω f) x) := by
  obtain ⟨B, hB, hb⟩ := ab_positive_bounds hn hΩ A a t ht
  have hbound (f : KFun Ω) (x : E n) (hx : x ∈ closure Ω) :=
    hb (ambient Ω f) (ab_ambient_cont f) x hx
  have hnorm (f : KFun Ω) := (supNorm_ambient Ω f).2
  obtain ⟨Z, hZ⟩ := ab_exists_continuousLinearMap hΩ (fun f => approxOp A a t (ambient Ω f))
    (fun f => (ab_approx_smooth hn hΩ A a ht (ab_ambient_cont f)).continuous.continuousOn)
    (fun f g x _ => congrFun (ab_approx_input_add hn hΩ A a ht f g) x)
    (fun r f x _ => congrFun (ab_approx_input_smul hn hΩ A a ht r f) x)
    hB (fun f x hx => by rw [← hnorm f]; exact (hbound f x hx).1)
  obtain ⟨Zd, hZd⟩ := ab_exists_continuousLinearMap hΩ (fun f => timeApproxOp A a t (ambient Ω f))
    (fun f => by
      have hg := ab_space_smooth (ab_time_smooth hn hΩ A a (ab_ambient_cont f)) ht
      exact hg.continuous.continuousOn)
    (fun f g x _ => ab_time_input_add hn hΩ A a ht f g x)
    (fun r f x _ => ab_time_input_smul hn hΩ A a ht r f x)
    hB (fun f x hx => by rw [← hnorm f]; exact (hbound f x hx).2.1)
  obtain ⟨R, hR⟩ := ab_exists_continuousLinearMap hΩ (fun f => errorOp A a t (ambient Ω f))
    (fun f => by
      have hg := ab_space_smooth (errorOp_joint_contDiff hn hΩ A a (ab_ambient_cont f)) ht
      exact hg.continuous.continuousOn)
    (fun f g x _ => ab_error_input_add hn hΩ A a ht f g x)
    (fun r f x _ => ab_error_input_smul hn hΩ A a ht r f x)
    hB (fun f x hx => by rw [← hnorm f]; exact (hbound f x hx).2.2)
  exact ⟨Z, Zd, R, hZ, hZd, hR⟩
/-- Differentiating the coordinate trace bounds the Laplacian's derivative
by the third ordinary derivative, without choosing a matrix norm. -/
 lemma ab_lap_fderiv_bound {g : Scalar n} (hg : ContDiff ℝ ∞ g)
    (x : E n) :
    ‖fderiv ℝ (Δ g) x‖ ≤
      (∑ i : Fin n, ‖coordBasis n i‖ * ‖coordBasis n i‖) *
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x‖ := by
  classical
  let H := fderiv ℝ (fderiv ℝ g)
  let D := fderiv ℝ H x
  let L (i : Fin n) : (E n →L[ℝ] (E n →L[ℝ] ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (coordBasis n i)).comp
      (ContinuousLinearMap.apply ℝ (E n →L[ℝ] ℝ) (coordBasis n i))
  have hG : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hH : ContDiff ℝ ∞ H := hG.fderiv_right (by simp)
  have he : (Δ g) = fun y => ∑ i : Fin n, L i (H y) := by
    funext y
    exact ab_lap_eq g y
  have hd : HasFDerivAt (Δ g) (∑ i : Fin n, (L i).comp D) x := by
    rw [he]
    exact HasFDerivAt.fun_sum fun i _ =>
      (L i).hasFDerivAt.comp x (hH.differentiable (by simp) x).hasFDerivAt
  let K := ∑ i : Fin n, ‖coordBasis n i‖ * ‖coordBasis n i‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  change ‖fderiv ℝ (Δ g) x‖ ≤ K * ‖D‖
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (norm_nonneg _))
  intro v
  rw [hd.fderiv, _root_.sum_apply]
  change ‖∑ i : Fin n, D v (coordBasis n i) (coordBasis n i)‖ ≤
    K * ‖D‖ * ‖v‖
  calc
    _ ≤ ∑ i : Fin n, ‖D v (coordBasis n i) (coordBasis n i)‖ := norm_sum_le _ _
    _ ≤ _ := by
      dsimp only [K]
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      let e := coordBasis n i
      calc
        ‖D v e e‖ ≤ ‖D v e‖ * ‖e‖ := (D v e).le_opNorm e
        _ ≤ (‖D v‖ * ‖e‖) * ‖e‖ :=
          mul_le_mul_of_nonneg_right ((D v).le_opNorm e) (norm_nonneg _)
        _ ≤ ((‖D‖ * ‖v‖) * ‖e‖) * ‖e‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (D.le_opNorm v) (norm_nonneg _))
            (norm_nonneg _)
        _ = _ := by ring
/-- P10: positive-time continuity in the operator norm from continuous inputs
to Hölder outputs, expressed without requiring a separate Hölder-space instance. -/
theorem errorOp_holder_time_continuity (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s : ℝ, 0 < s → |s - t| < ρ →
      ∀ f : Scalar n, ContinuousOn f (closure Ω) →
        HolderFinite Ω η (fun x => errorOp A a s f x - errorOp A a t f x) ∧
        holderNorm Ω η (fun x => errorOp A a s f x - errorOp A a t f x) ≤
          ε * supNorm Ω f := by
  obtain ⟨I, hI, hinterp⟩ := c1_to_holder_interpolation hΩ hη0 hη1
  have hI0 : 0 < I := zero_lt_one.trans_le hI
  let K := ∑ i : Fin n, ‖coordBasis n i‖ * ‖coordBasis n i‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hK1 : 0 < K + 1 := by linarith only [hK]
  let b := ε / (2 * I)
  have hb : 0 < b := div_pos hε (mul_pos (by norm_num) hI0)
  let δ := b / (K + 1)
  have hδ : 0 < δ := div_pos hb hK1
  have hδeq : (K + 1) * δ = b := by
    dsimp only [δ]
    field_simp [hK1.ne']
  have hbeq : I * (2 * b) = ε := by
    dsimp only [b]
    field_simp [hI0.ne']
  obtain ⟨ρ₀, hρ₀, hlow⟩ := ab_local_value_modulus hn hΩ A a ht hb
  obtain ⟨ρ₁, hρ₁, hhigh⟩ := approxOp_high_jet_time_continuity hΩ A a ht hδ
  refine ⟨min ρ₀ ρ₁, lt_min hρ₀ hρ₁, ?_⟩
  intro s hs hst f hf
  have hs₀ := hst.trans_le (min_le_left ρ₀ ρ₁)
  have hs₁ := hst.trans_le (min_le_right ρ₀ ρ₁)
  let gs := approxOp A a s f
  let gt := approxOp A a t f
  let g := fun y => gs y - gt y
  let d := fun y => timeApproxOp A a s f y - timeApproxOp A a t f y
  let R := fun y => errorOp A a s f y - errorOp A a t f y
  have hgs : ContDiff ℝ ∞ gs := ab_approx_smooth hn hΩ A a hs hf
  have hgt : ContDiff ℝ ∞ gt := ab_approx_smooth hn hΩ A a ht hf
  have hg : ContDiff ℝ ∞ g := hgs.sub hgt
  have htj := ab_time_smooth hn hΩ A a hf
  have hds := ab_space_smooth htj hs
  have hdt := ab_space_smooth htj ht
  have hd : ContDiff ℝ ∞ d := hds.sub hdt
  have hlap := ab_lap_smooth hg
  have hR : R = fun y => d y - Δ g y := by
    funext y
    dsimp only [R, d, g, gs, gt, errorOp]
    rw [ab_lap_sub hgs hgt]
    ring
  have hRs : ContDiff ℝ ∞ R := by
    rw [hR]
    exact hd.sub hlap
  have hr : C1Regular Ω R :=
    c1Regular_of_contDiffOn hΩ (contDiff_infty.mp hRs 1).contDiffOn
  have hval := ab_sup_nonneg (ab_bounded hΩ hf)
  have hbF : 0 ≤ b * supNorm Ω f := mul_nonneg hb.le hval
  have hv : supNorm Ω R ≤ b * supNorm Ω f :=
    ab_sup_le hbF (fun x hx => (hlow s hs hs₀ f hf x hx).2.2)
  have hgs₁ : ContDiff ℝ ∞ (fderiv ℝ gs) := hgs.fderiv_right (by simp)
  have hgt₁ : ContDiff ℝ ∞ (fderiv ℝ gt) := hgt.fderiv_right (by simp)
  have hgs₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ gs)) :=
    hgs₁.fderiv_right (by simp)
  have hgt₂ : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ gt)) :=
    hgt₁.fderiv_right (by simp)
  have hg₁ : fderiv ℝ g =
      fun y => fderiv ℝ gs y - fderiv ℝ gt y := by
    funext y
    exact fderiv_fun_sub (hgs.differentiable (by simp) y)
      (hgt.differentiable (by simp) y)
  have hg₂ : fderiv ℝ (fderiv ℝ g) =
      fun y => fderiv ℝ (fderiv ℝ gs) y - fderiv ℝ (fderiv ℝ gt) y := by
    rw [hg₁]
    funext y
    exact fderiv_fun_sub (hgs₁.differentiable (by simp) y)
      (hgt₁.differentiable (by simp) y)
  have hgrad (x : E n) (hx : x ∈ closure Ω) :
      ‖dWithin Ω R x‖ ≤ b * supNorm Ω f := by
    obtain ⟨h3, hT⟩ := hhigh s hs hs₁ f hf x hx
    have hG : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x‖ ≤ δ * supNorm Ω f := by
      rw [hg₂, fderiv_fun_sub (hgs₂.differentiable (by simp) x)
        (hgt₂.differentiable (by simp) x)]
      exact h3
    have hD : ‖fderiv ℝ d x‖ ≤ δ * supNorm Ω f := by
      change ‖fderiv ℝ (fun y => timeApproxOp A a s f y -
        timeApproxOp A a t f y) x‖ ≤ _
      rw [fderiv_fun_sub (hds.differentiable (by simp) x)
        (hdt.differentiable (by simp) x)]
      exact hT
    rw [(ab_within_jets hΩ hRs).1 hx, hR,
      fderiv_fun_sub (hd.differentiable (by simp) x)
        (hlap.differentiable (by simp) x)]
    calc
      _ ≤ ‖fderiv ℝ d x‖ + ‖fderiv ℝ (Δ g) x‖ := norm_sub_le _ _
      _ ≤ δ * supNorm Ω f + K * (δ * supNorm Ω f) :=
        add_le_add hD ((ab_lap_fderiv_bound hg x).trans
          (mul_le_mul_of_nonneg_left hG hK))
      _ = ((K + 1) * δ) * supNorm Ω f := by ring
      _ = _ := by rw [hδeq]
  have hgrad' := ab_sup_le hbF hgrad
  have hC1 : c1Norm Ω R ≤ (2 * b) * supNorm Ω f := by
    unfold c1Norm
    linarith only [hv, hgrad']
  obtain ⟨hh, hi⟩ := hinterp R hr
  have hv0 := ab_sup_nonneg hr.2.1
  have hc0 : 0 ≤ c1Norm Ω R := add_nonneg hv0 (ab_sup_nonneg hr.2.2)
  have hvc := c1_controls_values hr
  refine ⟨hh.2.2, hi.trans ?_⟩
  calc
    _ ≤ I * (c1Norm Ω R) ^ (1 - η) * (c1Norm Ω R) ^ η :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hv0 hvc (sub_nonneg.mpr hη1.le)) hI0.le)
        (Real.rpow_nonneg hc0 _)
    _ = I * c1Norm Ω R := by
      rw [mul_assoc, ← Real.rpow_add_of_nonneg hc0 (sub_nonneg.mpr hη1.le) hη0.le]
      have he : 1 - η + η = 1 := by ring
      rw [he, Real.rpow_one]
    _ ≤ I * ((2 * b) * supNorm Ω f) := mul_le_mul_of_nonneg_left hC1 hI0.le
    _ = _ := by rw [← mul_assoc, hbeq]
/-- Bounded continuous-operator realizations of the three explicitly defined
kernel operators. Their values at nonpositive times are fixed to zero. -/
structure ParametrixOperators (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i)) where
  /-- The approximate heat operators. -/
  Z : ℝ → (KFun Ω →L[ℝ] KFun Ω)
  /-- Their operator time derivatives at positive times. -/
  Zd : ℝ → (KFun Ω →L[ℝ] KFun Ω)
  /-- Their heat-equation residuals. -/
  E : ℝ → (KFun Ω →L[ℝ] KFun Ω)
  /-- A concrete total-time convention outside the constructed time region. -/
  nonpositive : ∀ t : ℝ, t ≤ 0 → Z t = 0 ∧ Zd t = 0 ∧ E t = 0
  /-- Evaluation agrees with the explicit approximate kernel construction. -/
  z_representation :
    ∀ t : ℝ, 0 < t → ∀ f : KFun Ω, ∀ x : ↥(closure Ω),
      Z t f x = approxOp A a t (ambient Ω f) x.1
  /-- Evaluation agrees with the explicit pointwise time derivative. -/
  zd_representation :
    ∀ t : ℝ, 0 < t → ∀ f : KFun Ω, ∀ x : ↥(closure Ω),
      Zd t f x = timeApproxOp A a t (ambient Ω f) x.1
  /-- Evaluation agrees with the explicit heat-equation residual. -/
  e_representation :
    ∀ t : ℝ, 0 < t → ∀ f : KFun Ω, ∀ x : ↥(closure Ω),
      E t f x = errorOp A a t (ambient Ω f) x.1
/-- P05--P10: scalar linearity and the proved bounds construct the continuous
linear operators required by the Volterra argument. -/
theorem parametrixOperators_nonempty (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i)) :
    Nonempty (ParametrixOperators A a) := by
  classical
  have hpos (t : {t : ℝ // 0 < t}) := ab_positive_realizations hn hΩ A a t.1 t.2
  choose Z Zd R hZ hZd hR using hpos
  let Zall (t : ℝ) : KFun Ω →L[ℝ] KFun Ω := if ht : 0 < t then Z ⟨t, ht⟩ else 0
  let Zdall (t : ℝ) : KFun Ω →L[ℝ] KFun Ω := if ht : 0 < t then Zd ⟨t, ht⟩ else 0
  let Rall (t : ℝ) : KFun Ω →L[ℝ] KFun Ω := if ht : 0 < t then R ⟨t, ht⟩ else 0
  refine ⟨{
    Z := Zall
    Zd := Zdall
    E := Rall
    nonpositive := ?_
    z_representation := ?_
    zd_representation := ?_
    e_representation := ?_ }⟩
  · intro t ht
    simp [Zall, Zdall, Rall, not_lt.mpr ht]
  · intro t ht f x
    simpa only [Zall, dif_pos ht] using hZ ⟨t, ht⟩ f x
  · intro t ht f x
    simpa only [Zdall, dif_pos ht] using hZd ⟨t, ht⟩ f x
  · intro t ht f x
    simpa only [Rall, dif_pos ht] using hR ⟨t, ht⟩ f x
/-- Choose the bounded-operator realization whose existence was just proved. -/
def parametrixOperators (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i)) :
    ParametrixOperators A a :=
  Classical.choice (parametrixOperators_nonempty hn hΩ A a)
/-- P05--P06: differentiation of the kernel construction is valid in the
continuous-linear-operator norm at every positive time. -/
theorem parametrixOperators_hasDerivAt (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (O : ParametrixOperators A a) {t : ℝ} (ht : 0 < t) :
    HasDerivAt O.Z (O.Zd t) t := by
  have hrep (s : ℝ) (hs : 0 < s) (f : KFun Ω) :
      EqOn (ambient Ω (O.Zd s f)) (timeApproxOp A a s (ambient Ω f)) (closure Ω) := by
    intro x hx
    rw [ambient_apply _ hx]
    exact O.zd_representation s hs f ⟨x, hx⟩
  apply hasDerivAt_iff_isLittleO.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  obtain ⟨ρ, hρ, hclose⟩ := approxOp_jet_time_continuity hn hΩ A a ht hε
  have hδ : 0 < min ρ (t / 2) := lt_min hρ (half_pos ht)
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  have hdist : |s - t| < min ρ (t / 2) := by
    simpa only [Metric.mem_ball, Real.dist_eq] using hs
  have hs0 : 0 < s := by
    have h := abs_lt.mp (hdist.trans_le (min_le_right _ _))
    linarith only [h.1, ht]
  let B := ε * ‖s - t‖
  have hB : 0 ≤ B := mul_nonneg hε.le (norm_nonneg _)
  change ‖O.Z s - O.Z t - (s - t) • O.Zd t‖ ≤ B
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro f
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hB (norm_nonneg _))).2
  intro x
  let F : ℝ → ℝ := fun r => approxOp A a r (ambient Ω f) x
  let D : ℝ → ℝ := fun r => timeApproxOp A a r (ambient Ω f) x
  let G : ℝ → ℝ := fun r => F r - (r - t) * D t
  have hF : ContDiffOn ℝ ∞ (fun q : ℝ × E n => approxOp A a q.1 (ambient Ω f) q.2)
      (Ioi 0 ×ˢ univ) := approxOp_joint_contDiff hn hΩ A a (ab_ambient_cont f)
  let K := Icc (min s t) (max s t)
  have hK (r : ℝ) (hr : r ∈ K) : 0 < r ∧ |r - t| < ρ := by
    have h0 : 0 < min s t := lt_min hs0 ht
    have hh := abs_lt.mp (hdist.trans_le (min_le_left _ _))
    have hmin : t - ρ < min s t := lt_min (by linarith only [hh.1]) (by linarith)
    have hmax : max s t < t + ρ :=
      max_lt_iff.mpr ⟨by linarith only [hh.2], by linarith⟩
    exact ⟨h0.trans_le hr.1, abs_lt.mpr
      ⟨by linarith only [hmin, hr.1], by linarith only [hmax, hr.2]⟩⟩
  have hder (r : ℝ) (hr : r ∈ K) :
      HasDerivWithinAt G (D r - D t) K r := by
    have h := ab_time_deriv hF (hK r hr).1 (x : E n)
    have h' : HasDerivAt F (D r) r := by
      change HasDerivAt F (deriv F r) r
      exact h.differentiableAt.hasDerivAt
    have hlin : HasDerivAt (fun u : ℝ => (u - t) * D t) (D t) r := by
      have hsimpa := (((hasDerivAt_id r).sub_const t).mul_const (D t))
      first
        | exact hsimpa
        | (have hsimpa := hsimpa; simp only [one_mul] at hsimpa ⊢; exact hsimpa)
    exact (h'.sub hlin).hasDerivWithinAt
  have hd (r : ℝ) (hr : r ∈ K) : ‖D r - D t‖ ≤ ε * ‖f‖ := by
    have hh := hclose r (hK r hr).1 (hK r hr).2 (ambient Ω f) (ab_ambient_cont f)
    rw [(supNorm_ambient Ω f).2] at hh
    have hg : ContDiff ℝ ∞
        (fun y => approxOp A a r (ambient Ω f) y - approxOp A a t (ambient Ω f) y) :=
      (ab_approx_smooth hn hΩ A a (hK r hr).1 (ab_ambient_cont f)).sub
        (ab_approx_smooth hn hΩ A a ht (ab_ambient_cont f))
    have hr0 := ab_c2_nonneg (c2Regular_of_contDiffOn hΩ
      (contDiff_infty.mp hg 2).contDiffOn)
    have hb := (le_add_of_nonneg_left hr0).trans hh
    have he := ab_norm_sub_eq (hrep r (hK r hr).1 f) (hrep t ht f)
    have hp := BoundedContinuousFunction.norm_coe_le_norm (O.Zd r f - O.Zd t f) x
    rw [he] at hp
    change ‖O.Zd r f x - O.Zd t f x‖ ≤ _ at hp
    rw [O.zd_representation r (hK r hr).1 f x, O.zd_representation t ht f x] at hp
    exact hp.trans hb
  have htK : t ∈ K := ⟨min_le_right _ _, le_max_right _ _⟩
  have hsK : s ∈ K := ⟨min_le_left _ _, le_max_left _ _⟩
  have hM := (convex_Icc (min s t) (max s t)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hd htK hsK
  change ‖O.Z s f x - O.Z t f x - (s - t) * O.Zd t f x‖ ≤ B * ‖f‖
  rw [O.z_representation s hs0 f x, O.z_representation t ht f x,
    O.zd_representation t ht f x]
  change ‖F s - F t - (s - t) * D t‖ ≤ B * ‖f‖
  have he : G s - G t = F s - F t - (s - t) * D t := by dsimp [G]; ring
  rw [he] at hM
  exact hM.trans_eq (by dsimp only [B]; ring)
/-- P05--P10: all three operator families are norm-continuous away from zero. -/
theorem parametrixOperators_continuous (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (O : ParametrixOperators A a) :
    ContinuousOn O.Z (Ioi 0) ∧
      ContinuousOn O.Zd (Ioi 0) ∧ ContinuousOn O.E (Ioi 0) := by
  have hz (s : ℝ) (hs : 0 < s) (f : KFun Ω) :
      EqOn (ambient Ω (O.Z s f)) (approxOp A a s (ambient Ω f)) (closure Ω) := by
    intro x hx
    rw [ambient_apply _ hx]
    exact O.z_representation s hs f ⟨x, hx⟩
  have hd (s : ℝ) (hs : 0 < s) (f : KFun Ω) :
      EqOn (ambient Ω (O.Zd s f)) (timeApproxOp A a s (ambient Ω f)) (closure Ω) := by
    intro x hx
    rw [ambient_apply _ hx]
    exact O.zd_representation s hs f ⟨x, hx⟩
  have he (s : ℝ) (hs : 0 < s) (f : KFun Ω) :
      EqOn (ambient Ω (O.E s f)) (errorOp A a s (ambient Ω f)) (closure Ω) := by
    intro x hx
    rw [ambient_apply _ hx]
    exact O.e_representation s hs f ⟨x, hx⟩
  refine ⟨?_, ?_, ?_⟩
  · apply ab_operator_cont
    intro t ht ε hε
    obtain ⟨ρ, hρ, hb⟩ := approxOp_jet_time_continuity hn hΩ A a ht hε
    refine ⟨ρ, hρ, ?_⟩
    intro s hs hst
    apply ContinuousLinearMap.opNorm_le_bound _ hε.le
    intro f
    let g := fun x => approxOp A a s (ambient Ω f) x - approxOp A a t (ambient Ω f) x
    let d := fun x => timeApproxOp A a s (ambient Ω f) x -
      timeApproxOp A a t (ambient Ω f) x
    have hreg : C2Regular Ω g := c2Regular_of_contDiffOn hΩ
      (contDiff_infty.mp
        ((ab_approx_smooth hn hΩ A a hs (ab_ambient_cont f)).sub
          (ab_approx_smooth hn hΩ A a ht (ab_ambient_cont f))) 2).contDiffOn
    have hd0 : 0 ≤ supNorm Ω d := by
      rw [← ab_norm_sub_eq (hd s hs f) (hd t ht f)]
      exact norm_nonneg _
    have hh := hb s hs hst (ambient Ω f) (ab_ambient_cont f)
    rw [(supNorm_ambient Ω f).2] at hh
    change ‖O.Z s f - O.Z t f‖ ≤ ε * ‖f‖
    rw [ab_norm_sub_eq (hz s hs f) (hz t ht f)]
    exact ((c1_controls_values (c2_controls_c1 hΩ hreg).1).trans
      (c2_controls_c1 hΩ hreg).2).trans ((le_add_of_nonneg_right hd0).trans hh)
  · apply ab_operator_cont
    intro t ht ε hε
    obtain ⟨ρ, hρ, hb⟩ := approxOp_jet_time_continuity hn hΩ A a ht hε
    refine ⟨ρ, hρ, ?_⟩
    intro s hs hst
    apply ContinuousLinearMap.opNorm_le_bound _ hε.le
    intro f
    have hreg : C2Regular Ω
        (fun x => approxOp A a s (ambient Ω f) x - approxOp A a t (ambient Ω f) x) :=
      c2Regular_of_contDiffOn hΩ
        (contDiff_infty.mp
          ((ab_approx_smooth hn hΩ A a hs (ab_ambient_cont f)).sub
            (ab_approx_smooth hn hΩ A a ht (ab_ambient_cont f))) 2).contDiffOn
    have hh := hb s hs hst (ambient Ω f) (ab_ambient_cont f)
    rw [(supNorm_ambient Ω f).2] at hh
    change ‖O.Zd s f - O.Zd t f‖ ≤ ε * ‖f‖
    rw [ab_norm_sub_eq (hd s hs f) (hd t ht f)]
    exact (le_add_of_nonneg_left (ab_c2_nonneg hreg)).trans hh
  · apply ab_operator_cont
    intro t ht ε hε
    let K := ∑ i : Fin n, ‖coordBasis n i‖ * ‖coordBasis n i‖
    have hK : 0 ≤ K :=
      Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hK1 : 0 < K + 1 := by linarith
    obtain ⟨ρ, hρ, hb⟩ :=
      approxOp_jet_time_continuity hn hΩ A a ht (div_pos hε hK1)
    refine ⟨ρ, hρ, ?_⟩
    intro s hs hst
    apply ContinuousLinearMap.opNorm_le_bound _ hε.le
    intro f
    let g := fun x => approxOp A a s (ambient Ω f) x - approxOp A a t (ambient Ω f) x
    let d := fun x => timeApproxOp A a s (ambient Ω f) x -
      timeApproxOp A a t (ambient Ω f) x
    let R := fun x => errorOp A a s (ambient Ω f) x - errorOp A a t (ambient Ω f) x
    have hgs := ab_approx_smooth hn hΩ A a hs (ab_ambient_cont f)
    have hgt := ab_approx_smooth hn hΩ A a ht (ab_ambient_cont f)
    have hg : ContDiff ℝ ∞ g := hgs.sub hgt
    have hr := c2Regular_of_contDiffOn hΩ
      (contDiff_infty.mp hg 2).contDiffOn
    have htime := ab_time_smooth hn hΩ A a (ab_ambient_cont f)
    have hdB : ValuesBounded Ω d := ab_bounded hΩ
      (((ab_space_smooth htime hs).continuous.sub
        (ab_space_smooth htime ht).continuous).continuousOn)
    have hd0 := ab_sup_nonneg hdB
    have hC0 := ab_c2_nonneg hr
    have hh := hb s hs hst (ambient Ω f) (ab_ambient_cont f)
    rw [(supNorm_ambient Ω f).2] at hh
    change c2Norm Ω g + supNorm Ω d ≤ ε / (K + 1) * ‖f‖ at hh
    have hD : supNorm Ω (d2Within Ω g) ≤ c2Norm Ω g :=
      le_add_of_nonneg_left (add_nonneg (ab_sup_nonneg hr.2.1)
        (ab_sup_nonneg hr.2.2.1))
    have hL := (ab_lap_bound hΩ hg).trans (mul_le_mul_of_nonneg_left hD hK)
    have hR : supNorm Ω R ≤ supNorm Ω d + K * c2Norm Ω g := by
      apply ab_sup_le (add_nonneg hd0 (mul_nonneg hK hC0))
      intro x hx
      have hx' : R x = d x - Δ g x := by
        dsimp only [R, d, g, errorOp]
        rw [ab_lap_sub hgs hgt]
        ring
      rw [hx']
      have hlB : ValuesBounded Ω (Δ g) := by
        apply ab_bounded hΩ
        have hlap : (Δ g) = (fun x => ∑ i : Fin n,
            fderiv ℝ (fderiv ℝ g) x (coordBasis n i) (coordBasis n i)) :=
          funext (ab_lap_eq g)
        rw [hlap]
        have hg1 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
        have hg2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ g)) := hg1.fderiv_right (by simp)
        exact (ContDiff.sum (fun i _ =>
          (hg2.clm_apply contDiff_const).clm_apply contDiff_const) :
          ContDiff ℝ ∞ (fun x => ∑ i : Fin n,
            fderiv ℝ (fderiv ℝ g) x (coordBasis n i) (coordBasis n i))).continuous.continuousOn
      exact (norm_sub_le _ _).trans
        (add_le_add (ab_point_le hdB hx) ((ab_point_le hlB hx).trans hL))
    change ‖O.E s f - O.E t f‖ ≤ ε * ‖f‖
    rw [ab_norm_sub_eq (he s hs f) (he t ht f)]
    calc
      _ ≤ supNorm Ω d + K * c2Norm Ω g := hR
      _ ≤ (K + 1) * (c2Norm Ω g + supNorm Ω d) := by nlinarith
      _ ≤ (K + 1) * (ε / (K + 1) * ‖f‖) :=
        mul_le_mul_of_nonneg_left hh hK1.le
      _ = _ := by field_simp [hK1.ne']
/-- P05: the operator realization has the required strong initial trace. -/
theorem parametrixOperators_initial (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (O : ParametrixOperators A a) (f : KFun Ω) :
    Tendsto (fun t : ℝ => O.Z t f)
      (nhdsWithin 0 (Ioi 0)) (nhds f) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := approxOp_initial_tendsto hn hΩ A a (ab_ambient_cont f)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he : EqOn (ambient Ω (O.Z t f)) (approxOp A a t (ambient Ω f)) (closure Ω) := by
    intro x hx
    rw [ambient_apply _ hx]
    exact O.z_representation t ht f ⟨x, hx⟩
  exact (ab_norm_sub_eq he (fun _ _ => rfl)).symm
/-- P05: the realization has classical spatial derivatives and Neumann data. -/
theorem parametrixOperators_spatial_regular (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (O : ParametrixOperators A a) {t : ℝ} (ht : 0 < t) (f : KFun Ω) :
    ContDiffOn ℝ 2 (ambient Ω (O.Z t f)) (closure Ω) ∧
      NeumannBC Ω φ (ambient Ω (O.Z t f)) := by
  have he : EqOn (ambient Ω (O.Z t f)) (approxOp A a t (ambient Ω f)) (closure Ω) := by
    intro x hx
    rw [ambient_apply _ hx]
    exact O.z_representation t ht f ⟨x, hx⟩
  have hg := ab_approx_smooth hn hΩ A a ht (ab_ambient_cont f)
  have hreg : ContDiffOn ℝ 2 (ambient Ω (O.Z t f)) (closure Ω) :=
    (contDiff_infty.mp hg 2).contDiffOn.congr he
  refine ⟨hreg, ?_⟩
  have hb := approxOp_neumann hn hΩ A a ht (ab_ambient_cont f)
  intro x hx
  have h₁ := (within_jets_congr hΩ he).1 (frontier_subset_closure hx)
  change dWithin Ω (ambient Ω (O.Z t f)) x (gradient φ x) = 0
  rw [h₁]
  exact hb x hx
/-- P06 and P09: operator-norm and first/second spatial smoothing estimates,
with one common finite constant. -/
theorem parametrixOperators_basic_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (O : ParametrixOperators A a) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
        ‖O.Z t‖ ≤ C ∧
        ‖O.Zd t‖ ≤ C * t ^ (-(1 : ℝ)) ∧
        ‖O.E t‖ ≤ C * t ^ (-(1 : ℝ) / 2) ∧
        ∀ f : KFun Ω,
          c1Norm Ω (ambient Ω (O.Z t f)) ≤
              C * t ^ (-(1 : ℝ) / 2) * ‖f‖ ∧
          c2Norm Ω (ambient Ω (O.Z t f)) + ‖O.Zd t f‖ ≤
              C * t ^ (-(1 : ℝ)) * ‖f‖ := by
  obtain ⟨B, hB, hsp⟩ := approxOp_spatial_bounds hn hΩ A a
  obtain ⟨D, hD, htm⟩ := approxOp_time_bounds hn hΩ A a
  obtain ⟨R, hR, hres⟩ := errorOp_sup_bound hn hΩ A a
  let C := 1 + 3 * B + D + R
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  have hBC : B ≤ C := by dsimp only [C]; linarith
  have hDC : D ≤ C := by dsimp only [C]; linarith
  have hRC : R ≤ C := by dsimp only [C]; linarith
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C, hC, ?_⟩
  intro t ht
  have hdata (f : KFun Ω) :
      ‖O.Z t f‖ ≤ B * ‖f‖ ∧
      ‖O.Zd t f‖ ≤ D * t ^ (-(1 : ℝ)) * ‖f‖ ∧
      ‖O.E t f‖ ≤ R * t ^ (-(1 : ℝ) / 2) * ‖f‖ ∧
      c1Norm Ω (ambient Ω (O.Z t f)) ≤ 2 * B * t ^ (-(1 : ℝ) / 2) * ‖f‖ ∧
      c2Norm Ω (ambient Ω (O.Z t f)) ≤ 3 * B * t ^ (-(1 : ℝ)) * ‖f‖ := by
    let g := approxOp A a t (ambient Ω f)
    have hz : EqOn (ambient Ω (O.Z t f)) g (closure Ω) := by
      intro x hx
      rw [ambient_apply _ hx]
      exact O.z_representation t ht.1 f ⟨x, hx⟩
    have hd : EqOn (ambient Ω (O.Zd t f))
        (timeApproxOp A a t (ambient Ω f)) (closure Ω) := by
      intro x hx
      rw [ambient_apply _ hx]
      exact O.zd_representation t ht.1 f ⟨x, hx⟩
    have he : EqOn (ambient Ω (O.E t f)) (errorOp A a t (ambient Ω f)) (closure Ω) := by
      intro x hx
      rw [ambient_apply _ hx]
      exact O.e_representation t ht.1 f ⟨x, hx⟩
    obtain ⟨h₀, h₁, h₂⟩ := ab_spatial_norms hΩ
      (ab_approx_smooth hn hΩ A a ht.1 (ab_ambient_cont f))
    have hsp' (p : ℕ) (hp : p ≤ 3) :
        supNorm Ω (iteratedFDeriv ℝ p g) ≤ B * t ^ (-(p : ℝ) / 2) * ‖f‖ := by
      simpa only [(supNorm_ambient Ω f).2] using
        hsp t ht (ambient Ω f) (ab_ambient_cont f) p hp
    have b₀ : supNorm Ω g ≤ B * ‖f‖ := by
      rw [h₀]
      simpa using hsp' 0 (by norm_num)
    have b₁ : supNorm Ω (dWithin Ω g) ≤ B * t ^ (-(1 : ℝ) / 2) * ‖f‖ := by
      rw [h₁]
      simpa only [Nat.cast_one] using hsp' 1 (by norm_num)
    have b₂ : supNorm Ω (d2Within Ω g) ≤ B * t ^ (-(1 : ℝ)) * ‖f‖ := by
      rw [h₂]
      have hh := hsp' 2 (by norm_num)
      have he : -((2 : ℕ) : ℝ) / 2 = -(1 : ℝ) := by norm_num
      rw [he] at hh
      exact hh
    have ht₀ : 1 ≤ t ^ (-(1 : ℝ) / 2) := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by norm_num : -(1 : ℝ) / 2 ≤ 0)
    have ht₁ : t ^ (-(1 : ℝ) / 2) ≤ t ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by norm_num)
    have b₀' : supNorm Ω g ≤ B * t ^ (-(1 : ℝ) / 2) * ‖f‖ := b₀.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht₀ hB.le) (norm_nonneg f))
    have hmove : B * t ^ (-(1 : ℝ) / 2) * ‖f‖ ≤ B * t ^ (-(1 : ℝ)) * ‖f‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht₁ hB.le) (norm_nonneg f)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [ab_norm_eq hz]
      exact b₀
    · rw [ab_norm_eq hd]
      simpa only [(supNorm_ambient Ω f).2] using (htm t ht _ (ab_ambient_cont f)).1
    · rw [ab_norm_eq he]
      simpa only [(supNorm_ambient Ω f).2] using hres t ht _ (ab_ambient_cont f)
    · rw [ab_c1_congr hΩ hz]
      unfold c1Norm
      linarith only [b₀', b₁]
    · rw [ab_c2_congr hΩ hz]
      unfold c2Norm c1Norm
      linarith only [b₀'.trans hmove, b₁.trans hmove, b₂]
  have hmul {x y : ℝ} (hxy : x ≤ y) (p : ℝ) (f : KFun Ω) :
      x * t ^ p * ‖f‖ ≤ y * t ^ p * ‖f‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxy
      (Real.rpow_nonneg ht.1.le _)) (norm_nonneg _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (O.Z t).opNorm_le_bound hC0 fun f =>
      (hdata f).1.trans (mul_le_mul_of_nonneg_right hBC (norm_nonneg _))
  · apply (O.Zd t).opNorm_le_bound (mul_nonneg hC0 (Real.rpow_nonneg ht.1.le _))
    intro f
    exact (hdata f).2.1.trans (hmul hDC _ f)
  · apply (O.E t).opNorm_le_bound (mul_nonneg hC0 (Real.rpow_nonneg ht.1.le _))
    intro f
    exact (hdata f).2.2.1.trans (hmul hRC _ f)
  · intro f
    refine ⟨(hdata f).2.2.2.1.trans (hmul (by dsimp only [C]; linarith) _ f), ?_⟩
    calc
      _ ≤ 3 * B * t ^ (-(1 : ℝ)) * ‖f‖ + D * t ^ (-(1 : ℝ)) * ‖f‖ :=
        add_le_add (hdata f).2.2.2.2 (hdata f).2.1
      _ = (3 * B + D) * t ^ (-(1 : ℝ)) * ‖f‖ := by ring
      _ ≤ _ := hmul (by dsimp only [C]; linarith) _ f
/-- P08 and P10: the two Hölder bounds required by the singular convolution
argument. The first assumes Hölder input; the second gains Hölder regularity. -/
theorem parametrixOperators_holder_bounds (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (O : ParametrixOperators A a) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
      ∀ f : KFun Ω,
        (HolderFinite Ω η (ambient Ω f) →
          c2Norm Ω (ambient Ω (O.Z t f)) + ‖O.Zd t f‖ ≤
            C * t ^ (-1 + η / 2) * holderNorm Ω η (ambient Ω f)) ∧
        HolderFinite Ω η (ambient Ω (O.E t f)) ∧
        holderNorm Ω η (ambient Ω (O.E t f)) ≤
          C * t ^ (-(1 + η) / 2) * ‖f‖ := by
  obtain ⟨B, hB, hsecond⟩ := approxOp_holder_second_order_bound hn hΩ A a hη0 hη1
  obtain ⟨D, hD, herr⟩ := errorOp_holder_bound hn hΩ A a hη0 hη1
  let C := max B D
  refine ⟨C, hB.trans_le (le_max_left _ _), ?_⟩
  intro t ht f
  have hz : EqOn (ambient Ω (O.Z t f)) (approxOp A a t (ambient Ω f)) (closure Ω) := by
    intro x hx
    rw [ambient_apply _ hx]
    exact O.z_representation t ht.1 f ⟨x, hx⟩
  have hd : EqOn (ambient Ω (O.Zd t f))
      (timeApproxOp A a t (ambient Ω f)) (closure Ω) := by
    intro x hx
    rw [ambient_apply _ hx]
    exact O.zd_representation t ht.1 f ⟨x, hx⟩
  have he : EqOn (ambient Ω (O.E t f)) (errorOp A a t (ambient Ω f)) (closure Ω) := by
    intro x hx
    rw [ambient_apply _ hx]
    exact O.e_representation t ht.1 f ⟨x, hx⟩
  obtain ⟨hh, hb⟩ := herr t ht (ambient Ω f) (ab_ambient_cont f)
  have hcongr := ab_holder_congr (η := η) he
  refine ⟨?_, hcongr.1.mpr hh, ?_⟩
  · intro hf
    rw [ab_c2_congr hΩ hz, ab_norm_eq hd]
    have hnorm : 0 ≤ holderNorm Ω η (ambient Ω f) :=
      add_nonneg (ab_sup_nonneg (supNorm_ambient Ω f).1)
        (le_csSup hf (Set.mem_insert 0 _))
    exact (hsecond t ht _ (ab_ambient_cont f) hf).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left B D) (Real.rpow_nonneg ht.1.le _)) hnorm)
  · rw [hcongr.2]
    rw [(supNorm_ambient Ω f).2] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right B D) (Real.rpow_nonneg ht.1.le _))
      (norm_nonneg _))
/-- P09: the operator residual identity uses the within Hessian on the closed
domain, so it is independent of the zero-extension representative. -/
theorem parametrixOperators_residual_identity (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (A : NormalAtlas Ω φ k)
    (a : ∀ i : Fin A.count,
      ExtendedPrincipalCoefficients (A.chart i) (A.workRadius i))
    (O : ParametrixOperators A a) {t : ℝ} (ht : 0 < t)
    (f : KFun Ω) {x : E n} (hx : x ∈ closure Ω) :
    ambient Ω (O.E t f) x =
      ambient Ω (O.Zd t f) x -
        ∑ i : Fin n,
          d2Within Ω (ambient Ω (O.Z t f)) x
            (coordBasis n i) (coordBasis n i) := by
  have hz : EqOn (ambient Ω (O.Z t f)) (approxOp A a t (ambient Ω f)) (closure Ω) := by
    intro y hy
    rw [ambient_apply _ hy]
    exact O.z_representation t ht f ⟨y, hy⟩
  have hg := ab_approx_smooth hn hΩ A a ht (ab_ambient_cont f)
  have h₂ := (within_jets_congr hΩ hz).2 hx
  rw [ambient_apply (O.E t f) hx, ambient_apply (O.Zd t f) hx,
    O.e_representation t ht f ⟨x, hx⟩, O.zd_representation t ht f ⟨x, hx⟩,
    errorOp, ab_lap_within hΩ hg hx, h₂]
end
end Chemotaxis.HigherDim.Existence
end


