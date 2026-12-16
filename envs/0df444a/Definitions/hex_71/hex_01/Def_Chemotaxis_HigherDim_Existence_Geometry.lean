-- Prove2me | Definitions.hex_71.hex_01.Def_Chemotaxis_HigherDim_Existence_Geometry
-- name    : Chemotaxis_HigherDim_Existence_Geometry
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:03:42.097569+00:00
-- url     : https://prove2.me/theorems/71018663-efcd-5f87-8fde-3142e584d7f6
-- title:
--   Coordinate geometry and normal derivatives on smooth bounded domains
-- statement:
--   In $\mathbb R^n$, the standard coordinate vectors $e_j$ determine the open and closed boxes about the origin with coordinate bounds $|z_j|<R$ and $|z_j|\le R$, respectively. The orthogonal projection onto $z_k=0$ is $z\mapsto z-z_ke_k$, and the closed model half-space is $\{z\mid z_k\ge 0\}$. For a smooth bounded domain $\Omega$ with global smooth defining function $\phi$, the outward normal is the normalized defining gradient on the set where that gradient is nonzero.
--   $$
--   \partial\Omega=\{x\mid\phi(x)=0\},\qquad \nu(x)=\frac{\nabla\phi(x)}{\|\nabla\phi(x)\|}\quad\text{when }\nabla\phi(x)\ne 0.
--   $$
--   The auxiliary facts are that $\Omega$ is nonempty, $\overline\Omega$ is compact, $\nabla\phi$ is smooth everywhere, and $\nu$ is smooth wherever $\nabla\phi\ne 0$ and has unit length on $\partial\Omega$. Projection preserves the open box for $R>0$. The closed box of radius $r$ lies in the open box of radius $R$ whenever $0\le r<R$.
--
--   These objects supply the coordinate geometry for the boundary analysis. The homogeneous Neumann condition expressed using $\nabla\phi$ is equivalent to $D_{\overline\Omega}f(x)[\nu(x)]=0$ for every $x\in\partial\Omega$, where the derivative is taken within the closure.
-- source:
--   Chemotaxis/HigherDim/Existence/Geometry.lean, lines 21-196, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_7e.hex_8c.Def_Chemotaxis_HigherDim_Divergence
import Definitions.hex_89.hex_de.Def_Chemotaxis_HigherDim_Existence_Base
import Mathlib

set_option maxSynthPendingDepth 3

section
open Set Filter Topology InnerProductSpace
open scoped ContDiff BigOperators
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ}
/-- The standard Euclidean coordinate vector with index `j`. -/
noncomputable def coordBasis (n : ℕ) (j : Fin n) : E n :=
  EuclideanSpace.single j (1 : ℝ)
/-- The open coordinate box of radius `R` about zero. -/
def coordBox (n : ℕ) (R : ℝ) : Set (E n) :=
  {z | ∀ j : Fin n, |z j| < R}
/-- The closed coordinate box of radius `R` about zero. -/
def closedCoordBox (n : ℕ) (R : ℝ) : Set (E n) :=
  {z | ∀ j : Fin n, |z j| ≤ R}
/-- Orthogonal projection onto the coordinate hyperplane with normal index `k`. -/
noncomputable def normalProjection (k : Fin n) (z : E n) : E n :=
  z - z k • coordBasis n k
/-- The closed model half-space with inward normal coordinate `k`. -/
def modelHalfSpace (k : Fin n) : Set (E n) :=
  {z | 0 ≤ z k}
/-- The outward unit normal associated with a defining function. -/
noncomputable def outwardNormal (φ : Scalar n) (x : E n) : E n :=
  ‖gradient φ x‖⁻¹ • gradient φ x
/-- The domain structure supplies a nonempty domain. -/
theorem domain_nonempty {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    Ω.Nonempty := by
  exact hΩ.isConnected.nonempty
/-- The closure of a smooth bounded domain is compact. -/
theorem compact_closure {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    IsCompact (closure Ω) := by
  exact hΩ.isBounded.isCompact_closure
/-- Regularity of the defining function excludes additional zero-level components. -/
theorem criterion_eq_zero_level {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    frontier Ω = {x | φ x = 0} := by
  classical
  rw [frontier, hΩ.isOpen.interior_eq]
  ext x
  change (x ∈ closure Ω ∧ x ∉ Ω) ↔ φ x = 0
  constructor
  · rintro ⟨hx, hx'⟩
    exact phi_eq_zero hΩ hx hx'
  · intro hzero
    have hxnot : x ∉ Ω := by
      rw [hΩ.eq_sublevel]
      change ¬ φ x < 0
      rw [hzero]
      exact lt_irrefl 0
    refine ⟨?_, hxnot⟩
    by_contra hx
    have hnear : (closure Ω)ᶜ ∈ 𝓝 x :=
      isClosed_closure.isOpen_compl.mem_nhds hx
    have hmin : IsLocalMin φ x := by
      change ∀ᶠ y in 𝓝 x, φ x ≤ φ y
      filter_upwards [hnear] with y hy
      rw [hzero]
      apply le_of_not_gt
      intro hyneg
      apply hy
      apply subset_closure
      rw [hΩ.eq_sublevel]
      exact hyneg
    have hsq := fderiv_gradient_self φ x
    rw [hmin.fderiv_eq_zero, _root_.zero_apply] at hsq
    have hpos : 0 < ‖gradient φ x‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (hΩ.gradient_ne_zero x hzero)) 2
    linarith only [hsq, hpos]
/-- The gradient of the global smooth defining function is smooth, by the
Riesz linear isometry applied to the Fréchet derivative. -/
 theorem geo_gradient_smooth {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) : ContDiff ℝ ∞ (gradient φ) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) :=
    (contDiff_infty_iff_fderiv.mp hΩ.smooth).2
  change ContDiff ℝ ∞
    (fun x => (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ φ x))
  exact (InnerProductSpace.toDual ℝ (E n)).symm.contDiff.comp hd
/-- The normalized defining gradient has unit length on the boundary. -/
theorem outwardNormal_norm {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) {x : E n}
    (hx : x ∈ frontier Ω) :
    ‖outwardNormal φ x‖ = 1 := by
  have hx0 : φ x = 0 := by
    rw [criterion_eq_zero_level hΩ] at hx
    exact hx
  have hp : 0 < ‖gradient φ x‖ := norm_pos_iff.mpr (hΩ.gradient_ne_zero x hx0)
  rw [outwardNormal, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    inv_mul_cancel₀ hp.ne']
/-- The outward normal is smooth on the open set where the gradient is nonzero. -/
theorem outwardNormal_smooth {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    ContDiffOn ℝ ∞ (outwardNormal φ) {x | gradient φ x ≠ 0} := by
  intro x hx
  change gradient φ x ≠ 0 at hx
  have hg : ContDiffAt ℝ ∞ (gradient φ) x := (geo_gradient_smooth hΩ).contDiffAt
  have hn : ContDiffAt ℝ ∞ (fun y => ‖gradient φ y‖) x := hg.norm ℝ hx
  have hi : ContDiffAt ℝ ∞ (fun y => ‖gradient φ y‖⁻¹) x :=
    hn.inv (norm_ne_zero_iff.mpr hx)
  exact (hi.smul hg).contDiffWithinAt
/-- Normalization of the defining gradient does not change the Neumann condition. -/
theorem neumann_iff_unit_normal {Ω : Set (E n)} {φ f : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    NeumannBC Ω φ f ↔
      ∀ x ∈ frontier Ω,
        fderivWithin ℝ f (closure Ω) x (outwardNormal φ x) = 0 := by
  unfold NeumannBC
  constructor
  · intro h x hx
    rw [outwardNormal, map_smul, h x hx, smul_zero]
  · intro h x hx
    have hx0 : φ x = 0 := by
      rw [criterion_eq_zero_level hΩ] at hx
      exact hx
    have hg : ‖gradient φ x‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (hΩ.gradient_ne_zero x hx0)
    have he := h x hx
    rw [outwardNormal, map_smul] at he
    change ‖gradient φ x‖⁻¹ *
      fderivWithin ℝ f (closure Ω) x (gradient φ x) = 0 at he
    exact (mul_eq_zero.mp he).resolve_left (inv_ne_zero hg)
/-- Projection onto the normal coordinate hyperplane preserves an open box. -/
theorem normalProjection_mem_box {R : ℝ} (hR : 0 < R)
    (k : Fin n) {z : E n} (hz : z ∈ coordBox n R) :
    normalProjection k z ∈ coordBox n R := by
  classical
  change ∀ j : Fin n, |normalProjection k z j| < R
  intro j
  by_cases hj : j = k
  · subst j
    rw [normalProjection, PiLp.sub_apply, PiLp.smul_apply, coordBasis,
      PiLp.single_apply, if_pos rfl, smul_eq_mul, mul_one, sub_self, abs_zero]
    exact hR
  · rw [normalProjection, PiLp.sub_apply, PiLp.smul_apply, coordBasis,
      PiLp.single_apply, if_neg hj, smul_eq_mul, mul_zero, sub_zero]
    exact hz j
/-- A smaller closed coordinate box lies in a larger open coordinate box. -/
theorem closedCoordBox_subset_coordBox {r R : ℝ}
    (_hr : 0 ≤ r) (hrR : r < R) :
    closedCoordBox n r ⊆ coordBox n R := by
  intro z hz
  change ∀ j : Fin n, |z j| < R
  intro j
  exact (hz j).trans_lt hrR
end
end Chemotaxis.HigherDim.Existence
end


