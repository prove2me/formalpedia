-- Prove2me | Definitions.hex_7e.hex_8c.Def_Chemotaxis_HigherDim_Divergence
-- name    : Chemotaxis_HigherDim_Divergence
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:55:51.864409+00:00
-- url     : https://prove2.me/theorems/7e8c9a78-27fe-5bf5-926c-f8073bc27ecb
-- title:
--   Differentiation on a smooth domain closure and a boundary cutoff
-- statement:
--   Let $\Omega\subset\mathbb R^n$ be a smooth bounded domain with defining function $\phi$, negative inside the domain and with nonvanishing gradient on the boundary. Then $\phi\le0$ on $\overline\Omega$ and $\phi=0$ on $\overline\Omega\setminus\Omega$. The closure has unique relative differentiation at every point, in the sense that its tangent directions determine a differential uniquely whenever one exists. For any scalar $f$ on $\mathbb R^n$ and any $x,y\in\mathbb R^n$, $Df(x)[y]=\langle\nabla f(x),y\rangle$, with both sides taken as zero at points of nondifferentiability. In particular, $D\phi(x)[\nabla\phi(x)]=\|\nabla\phi(x)\|^2$. The boundary cutoff for a real parameter $N$ is defined by
--   $$
--   \rho_N(x)=\theta\bigl(2N(-\phi(x))-1\bigr),
--   $$
--   where $\theta$ is the smooth transition from zero on $(-\infty,0]$ to one on $[1,\infty)$.
--
--   The auxiliary identities relate directional differentiation to the geometry of the closure. For $N>0$, the cutoff localizes by defining-function depth, with its transition between depths $1/(2N)$ and $1/N$.
-- source:
--   Chemotaxis/HigherDim/Divergence.lean, lines 20-309, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8c.hex_45.Def_Chemotaxis_HigherDim_SmoothDomain
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology Laplacian
namespace Chemotaxis.HigherDim
/-- The inner product of a gradient with a vector is the derivative in that direction.  Both
sides are zero where the function is not differentiable. -/
theorem inner_gradient_eq_fderiv {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : inner ℝ (gradient f x) y = fderiv ℝ f x y := by
  exact inner_gradient_left
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology Laplacian
namespace Chemotaxis.HigherDim
open Laplacian InnerProductSpace
open scoped ContDiff
variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
/-- The defining function is nonpositive on the closure of the domain. -/
lemma phi_nonpos (hΩ : IsSmoothBoundedDomain Ω φ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closure Ω) : φ y ≤ 0 := by
  have hcl : IsClosed {x | φ x ≤ 0} := isClosed_le hΩ.smooth.continuous continuous_const
  have hsub : Ω ⊆ {x | φ x ≤ 0} := by
    intro x hx
    rw [hΩ.eq_sublevel] at hx
    exact le_of_lt (show φ x < 0 from hx)
  exact closure_minimal hsub hcl hy
/-- The defining function vanishes on closure points outside the open domain. -/
lemma phi_eq_zero (hΩ : IsSmoothBoundedDomain Ω φ) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ closure Ω) (hx₀' : x₀ ∉ Ω) : φ x₀ = 0 := by
  have h1 := phi_nonpos hΩ hx₀
  have h2 : ¬ φ x₀ < 0 := by
    intro h
    apply hx₀'
    rw [hΩ.eq_sublevel]
    exact h
  linarith [not_lt.1 h2]
/-- The derivative of a scalar function in its gradient direction is the squared norm. -/
lemma fderiv_gradient_self (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ φ x₀ (gradient φ x₀) = ‖gradient φ x₀‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => rw [gradient]
  rw [InnerProductSpace.toDual_symm_apply]
  rfl
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology Laplacian
namespace Chemotaxis.HigherDim
open Laplacian InnerProductSpace
open scoped ContDiff
/-- The closure of a smooth bounded domain is a set of unique differentiability. -/
theorem uniqueDiffOn_closure {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ) :
    UniqueDiffOn ℝ (closure Ω) := by
  intro x hx
  by_cases hin : x ∈ Ω
  · exact uniqueDiffWithinAt_of_mem_nhds
      (mem_of_superset (hΩ.isOpen.mem_nhds hin) subset_closure)
  have hφ0 := phi_eq_zero hΩ hx hin
  have hdiff : DifferentiableAt ℝ φ x := hΩ.smooth.differentiable (by simp) x
  -- every direction that strictly decreases `φ` is tangent
  have hcone : ∀ v, fderiv ℝ φ x v < 0 → v ∈ tangentConeAt ℝ (closure Ω) x := by
    intro v hv
    have hpath : HasDerivAt (fun t : ℝ => φ (x + t • v)) (fderiv ℝ φ x v) 0 := by
      have hp : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hd' : HasFDerivAt φ (fderiv ℝ φ x) ((fun t : ℝ => x + t • v) 0) := by
        simp only [zero_smul, add_zero]
        exact hdiff.hasFDerivAt
      exact hd'.comp_hasDerivAt (0 : ℝ) hp
    have hev := hpath.tendsto_slope_zero_right (Iio_mem_nhds hv)
    refine mem_tangentConeAt_of_add_smul_mem (l := 𝓝[>] (0 : ℝ)) (c := fun t => t)
      (tendsto_id'.mpr (nhdsGT_le_nhdsNE 0)) ?_
    filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
    simp only [Set.mem_preimage, Set.mem_Iio, zero_add, zero_smul, add_zero, hφ0, sub_zero,
      smul_eq_mul] at ht
    have htpos' : (0 : ℝ) < t := htpos
    apply subset_closure
    rw [hΩ.eq_sublevel]
    change φ (x + t • v) < 0
    by_contra h
    push Not at h
    have := mul_nonneg (inv_nonneg.2 htpos'.le) h
    linarith
  set g := gradient φ x with hg
  have hg0 : g ≠ 0 := hΩ.gradient_ne_zero x hφ0
  have hgg : 0 < fderiv ℝ φ x g := by
    rw [hg, fderiv_gradient_self]
    exact pow_pos (norm_pos_iff.2 hg0) 2
  refine ⟨?_, subset_closure hx⟩
  have htop : Submodule.span ℝ (tangentConeAt ℝ (closure Ω) x) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    set k := (|fderiv ℝ φ x w| + 1) / fderiv ℝ φ x g with hk
    have hkg : k * fderiv ℝ φ x g = |fderiv ℝ φ x w| + 1 := by
      rw [hk]; field_simp
    have h1 : w - k • g ∈ tangentConeAt ℝ (closure Ω) x := by
      apply hcone
      rw [map_sub, map_smul, smul_eq_mul, hkg]
      linarith [le_abs_self (fderiv ℝ φ x w)]
    have h2 : -(k • g) ∈ tangentConeAt ℝ (closure Ω) x := by
      apply hcone
      rw [map_neg, map_smul, smul_eq_mul, hkg]
      linarith [abs_nonneg (fderiv ℝ φ x w)]
    have h3 : w = (w - k • g) - -(k • g) := by abel
    rw [h3]
    exact Submodule.sub_mem _ (Submodule.subset_span h1) (Submodule.subset_span h2)
  rw [htop]
  exact dense_univ
/-- The cutoff at depth `1 / N` below the boundary. -/
noncomputable def cutoff {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (N : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.smoothTransition (2 * N * (-φ x) - 1)
end Chemotaxis.HigherDim
end


