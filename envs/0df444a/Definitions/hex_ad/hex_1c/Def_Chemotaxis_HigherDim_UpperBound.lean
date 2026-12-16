-- Prove2me | Definitions.hex_ad.hex_1c.Def_Chemotaxis_HigherDim_UpperBound
-- name    : Chemotaxis_HigherDim_UpperBound
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:09:41.080261+00:00
-- url     : https://prove2.me/theorems/ad1c4212-6b11-5700-be7a-89d547ddc12a
-- title:
--   Strict barrier comparison and spatial perturbations on smooth bounded domains
-- statement:
--   Let $\Omega\subset\mathbb R^n$ be open, bounded and connected. A global defining function is a function $\phi\in C^\infty(\mathbb R^n)$ such that $\Omega=\{x\mid\phi(x)<0\}$ and $\nabla\phi(x)\ne 0$ wherever $\phi(x)=0$. Write $D_{\overline\Omega}v(x)$ for the spatial Fréchet derivative taken within $\overline\Omega$. On $\partial\Omega$, the comparison uses the outward direction $\nabla\phi(x)$ without normalization.
--
--   Let $T\in\mathbb R$ and let $u,w$ be real-valued functions on $\mathbb R\times\mathbb R^n$, jointly continuous on $[0,T]\times\overline\Omega$. For each $t\in(0,T]$, both spatial slices are twice continuously differentiable on $\overline\Omega$, and for each $x\in\Omega$ both time slices are differentiable at $t$. Assume $u(0,x)<w(0,x)$ for every $x\in\overline\Omega$. For every $t\in(0,T]$ and $x\in\partial\Omega$, assume
--   $$
--   D_{\overline\Omega}u(t,\cdot)(x)[\nabla\phi(x)]<D_{\overline\Omega}w(t,\cdot)(x)[\nabla\phi(x)].
--   $$
--   For every $t\in(0,T]$ and $x\in\Omega$, assume that if $u(t,y)\le w(t,y)$ for every $y\in\overline\Omega$ and if $u(t,x)=w(t,x)$, $\nabla u(t,x)=\nabla w(t,x)$ and $\Delta u(t,x)\le\Delta w(t,x)$, then $\partial_tu(t,x)<\partial_tw(t,x)$. The strict comparison conclusion is
--   $$
--   u(t,x)<w(t,x)\quad\text{for every }t\in[0,T]\text{ and every }x\in\overline\Omega.
--   $$
--
--   The auxiliary contact fact applies to any $\tau>0$, compact $K\subset\mathbb R^n$ and real-valued $f$ continuous on $[0,\tau]\times K$. If $f(0,y)>0$ for every $y\in K$ and $f(\tau,x_0)\le0$ at some $x_0\in K$, then there exist $t\in(0,\tau]$ and $x\in K$ with $f(t,x)=0$ and $f(s,y)\ge0$ for every $s\in[0,t]$ and $y\in K$. The auxiliary minimum tests give $f'(t_0)\le0$ for a real function differentiable at $t_0>0$ with $f(t_0)\le f(t)$ for all $t\in[0,t_0]$, and $\Delta f(x)\ge0$ for a spatial function twice continuously differentiable at a local minimum $x$. If $g$ has Fréchet derivative $L$ within $\overline\Omega$ at $x_0\in\overline\Omega\setminus\Omega$ and $g(x_0)\le g(y)$ for all $y\in\overline\Omega$, then $L[\nabla\phi(x_0)]\le0$. At each point of $\overline\Omega$ the tangent cone to the closure spans $\mathbb R^n$, so within derivatives are unique whenever they exist. In particular, if $f$ is differentiable in the ambient space at $x\in\overline\Omega$, its within derivative and ambient derivative agree on $\nabla\phi(x)$.
--
--   The auxiliary perturbation estimates give constants $P,H,J\ge0$ such that $|\phi(x)|\le P$, $\|\nabla\phi(x)\|\le H$ and $|\Delta\phi(x)|\le J$ for every $x\in\overline\Omega$. For real $c,\kappa$ and spatial functions $g,\phi$ twice continuously differentiable at $x$, one has $\Delta(g+c+\kappa\phi)(x)=\Delta g(x)+\kappa\Delta\phi(x)$. For the defining function above, if $x\in\partial\Omega$, $g$ is differentiable at $x$ with $Dg(x)=0$, $c\in\mathbb R$ and $\kappa>0$, then $D_{\overline\Omega}(g+c+\kappa\phi)(x)[\nabla\phi(x)]>0$. For any real $P,C\ge0$ and $\delta,\eta>0$, there exists a single $\kappa>0$ with $\kappa P<\delta$ and $\kappa C<\eta$. For real $p,q$, if $p<q+\delta$ for every real $\delta$ with $0<\delta\le1$, then $p\le q$.
--
--   The comparison principle transfers strict initial ordering to the full closed space-time cylinder under the stated boundary and interior contact conditions. The contact and minimum facts specify the derivative signs at a possible loss of strict ordering. The perturbation estimates quantify how a positive multiple of the defining function supplies strict outward positivity under the stated zero-derivative hypothesis while two nonnegative error terms remain below prescribed tolerances. The scalar limit statement converts strict bounds with arbitrarily small positive errors into a weak upper bound.
-- source:
--   Chemotaxis/HigherDim/UpperBound.lean, lines 24-305, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_22.hex_30.Def_Chemotaxis_HigherDim_DomainGeometry
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.HigherDim
open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped ContDiff
/-- A nonpositive terminal value yields a first zero, possibly at the terminal time. -/
 lemma first_contact {n : ℕ} {τ : ℝ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hτ : 0 < τ)
    (hK : IsCompact K) (hf : ContinuousOn f (Icc 0 τ ×ˢ K))
    (hinit : ∀ y ∈ K, 0 < f (0, y))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ K) (hend : f (τ, x₀) ≤ 0) :
    ∃ t ∈ Ioc 0 τ, ∃ x ∈ K, f (t, x) = 0 ∧
      ∀ s ∈ Icc 0 t, ∀ y ∈ K, 0 ≤ f (s, y) := by
  have hcross (T : ℝ) (hT : T ∈ Icc 0 τ) (y : EuclideanSpace ℝ (Fin n))
      (hy : y ∈ K) (hneg : f (T, y) < 0) :
      ∃ s ∈ Icc 0 T, f (s, y) = 0 ∧ s < T := by
    have hpath : Continuous (fun s : ℝ => (s, y)) :=
      continuous_id.prodMk continuous_const
    have hcont : ContinuousOn (fun s : ℝ => f (s, y)) (Icc 0 T) :=
      hf.comp' hpath.continuousOn
        (fun s hs => ⟨⟨hs.1, hs.2.trans hT.2⟩, hy⟩)
    have hz : (0 : ℝ) ∈ Icc (f (T, y)) (f (0, y)) :=
      ⟨hneg.le, (hinit y hy).le⟩
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hT.1 hcont hz
    refine ⟨s, hs, hs0, lt_of_le_of_ne hs.2 ?_⟩
    intro he
    subst s
    linarith
  have hcont : ContinuousOn (fun s : ℝ => f (s, x₀)) (Icc 0 τ) :=
    hf.comp' (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs, hx₀⟩)
  obtain ⟨s₀, hs₀, hz₀⟩ :=
    intermediate_value_Icc' hτ.le hcont ⟨hend, (hinit x₀ hx₀).le⟩
  let C := (Icc 0 τ ×ˢ K) ∩ f ⁻¹' ({0} : Set ℝ)
  have hclosed : IsClosed C :=
    hf.preimage_isClosed_of_isClosed (isClosed_Icc.prod hK.isClosed) isClosed_singleton
  have hcompact : IsCompact C :=
    (isCompact_Icc.prod hK).of_isClosed_subset hclosed inter_subset_left
  have hC : (s₀, x₀) ∈ C := ⟨⟨hs₀, hx₀⟩, hz₀⟩
  obtain ⟨⟨t, x⟩, htx, hmin⟩ :=
    hcompact.exists_isMinOn ⟨(s₀, x₀), hC⟩ continuous_fst.continuousOn
  have ht : t ∈ Icc 0 τ := htx.1.1
  have hx : x ∈ K := htx.1.2
  have hzero : f (t, x) = 0 := htx.2
  have ht0 : 0 < t := by
    by_contra h
    have ht' : t = 0 := by linarith [ht.1]
    subst t
    linarith [hinit x hx]
  refine ⟨t, ⟨ht0, ht.2⟩, x, hx, hzero, ?_⟩
  intro s hs y hy
  by_contra h
  have hneg : f (s, y) < 0 := lt_of_not_ge h
  obtain ⟨r, hr, hr0, hrs⟩ := hcross s ⟨hs.1, hs.2.trans ht.2⟩ y hy hneg
  have hrC : (r, y) ∈ C := ⟨⟨⟨hr.1, hr.2.trans (hs.2.trans ht.2)⟩, hy⟩, hr0⟩
  have hle : t ≤ r := (isMinOn_iff.1 hmin) _ hrC
  linarith [hs.2]
/-- A strict supersolution with a strict outward derivative stays above the solution. -/
theorem lt_of_strict_barrier {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothBoundedDomain Ω φ) {T : ℝ}
    {u w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (huc : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u q.1 q.2)
      (Icc 0 T ×ˢ closure Ω))
    (hwc : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) => w q.1 q.2)
      (Icc 0 T ×ˢ closure Ω))
    (hus : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 2 (u t) (closure Ω))
    (hws : ∀ t ∈ Ioc 0 T, ContDiffOn ℝ 2 (w t) (closure Ω))
    (hut : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s => u s x) t)
    (hwt : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s => w s x) t)
    (hinit : ∀ x ∈ closure Ω, u 0 x < w 0 x)
    (hbdry : ∀ t ∈ Ioc 0 T, ∀ x ∈ frontier Ω,
      fderivWithin ℝ (u t) (closure Ω) x (gradient φ x)
        < fderivWithin ℝ (w t) (closure Ω) x (gradient φ x))
    (hcontact : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ω, (∀ y ∈ closure Ω, u t y ≤ w t y) →
      u t x = w t x → gradient (u t) x = gradient (w t) x → Δ (u t) x ≤ Δ (w t) x →
      deriv (fun s => u s x) t < deriv (fun s => w s x) t) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, u t x < w t x := by
  intro t ht x hx
  by_contra hbad
  have ht0 : 0 < t := by
    by_contra h
    have heq : t = 0 := by linarith [ht.1]
    subst t
    exact hbad (hinit x hx)
  have hc : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => w q.1 q.2 - u q.1 q.2)
      (Icc 0 t ×ˢ closure Ω) :=
    (hwc.sub huc).mono (fun q hq => ⟨⟨hq.1.1, hq.1.2.trans ht.2⟩, hq.2⟩)
  have hend : w t x - u t x ≤ 0 := by linarith
  obtain ⟨s, hs, z, hz, hzero, hprev⟩ :=
    first_contact ht0 hΩ.isBounded.isCompact_closure hc
      (fun y hy => sub_pos.mpr (hinit y hy)) hx hend
  have hsT : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hnonneg : ∀ y ∈ closure Ω, u s y ≤ w s y := by
    intro y hy
    have := hprev s ⟨hs.1.le, le_rfl⟩ y hy
    linarith
  have heq : u s z = w s z := by linarith
  have hmin : ∀ y ∈ closure Ω, w s z - u s z ≤ w s y - u s y := by
    intro y hy
    linarith [hnonneg y hy]
  by_cases hin : z ∈ Ω
  · have hn : closure Ω ∈ 𝓝 z :=
      mem_of_superset (hΩ.isOpen.mem_nhds hin) subset_closure
    have hu := (hus s hsT).contDiffAt hn
    have hw := (hws s hsT).contDiffAt hn
    have hm : IsLocalMin (w s - u s) z := by
      filter_upwards [hn] with y hy using hmin y hy
    have hd : fderiv ℝ (w s) z - fderiv ℝ (u s) z = 0 :=
      hm.hasFDerivAt_eq_zero
        ((hw.differentiableAt (by norm_num)).hasFDerivAt.sub
          (hu.differentiableAt (by norm_num)).hasFDerivAt)
    have hgrad : gradient (u s) z = gradient (w s) z := by
      unfold gradient
      rw [sub_eq_zero.mp hd]
    have hΔ : Δ (u s) z ≤ Δ (w s) z := by
      have h : 0 ≤ Δ (w s - u s) z := laplacian_nonneg_of_isLocalMin (hw.sub hu) hm
      rw [hw.laplacian_sub hu] at h
      linarith
    have htime : deriv (fun r => w r z) s - deriv (fun r => u r z) s ≤ 0 :=
      deriv_nonpos_of_left_min hs.1
        ((hwt s hsT z hin).hasDerivAt.sub (hut s hsT z hin).hasDerivAt)
        (fun r hr => by
          change w s z - u s z ≤ w r z - u r z
          linarith [hprev r hr z hz])
    linarith [hcontact s hsT z hin hnonneg heq hgrad hΔ]
  · have hdu := ((hus s hsT z hz).differentiableWithinAt
      (by norm_num)).hasFDerivWithinAt
    have hdw := ((hws s hsT z hz).differentiableWithinAt
      (by norm_num)).hasFDerivWithinAt
    have hb := boundary_deriv_nonpos hΩ hz hin (hdw.sub hdu) hmin
    have hfr : z ∈ frontier Ω := by
      rw [hΩ.isOpen.frontier_eq]
      exact ⟨hz, hin⟩
    change fderivWithin ℝ (w s) (closure Ω) z (gradient φ z) -
      fderivWithin ℝ (u s) (closure Ω) z (gradient φ z) ≤ 0 at hb
    linarith [hbdry s hsT z hfr]
/-- The within derivative agrees with the global derivative in the normal direction. -/
lemma normal_fderivWithin_eq {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure Ω) (hf : DifferentiableAt ℝ f x) :
    fderivWithin ℝ f (closure Ω) x (gradient φ x) =
      fderiv ℝ f x (gradient φ x) := by
  rw [hf.fderivWithin (uniqueDiffOn_closure hΩ x hx)]
/-- Compactness gives all three bounds needed for the small spatial perturbation. -/
lemma exists_barrier_geometry {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) :
    ∃ P H J : ℝ, 0 ≤ P ∧ 0 ≤ H ∧ 0 ≤ J ∧
      ∀ x ∈ closure Ω, |φ x| ≤ P ∧ ‖gradient φ x‖ ≤ H ∧ |Δ φ x| ≤ J := by
  have hc := hΩ.isBounded.isCompact_closure
  have hG : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hΩ.smooth.continuous_fderiv (by simp))
  have hΔ : Continuous (Δ φ) := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    have h2 := ContDiff.continuous_iteratedFDeriv (m := 2) le_rfl
      (contDiff_infty.1 hΩ.smooth 2)
    exact continuous_finsetSum _ (fun i _ => h2.eval_const _)
  obtain ⟨P, hP⟩ := hc.exists_bound_of_continuousOn hΩ.smooth.continuous.continuousOn
  obtain ⟨H, hH⟩ := hc.exists_bound_of_continuousOn hG.continuousOn
  obtain ⟨J, hJ⟩ := hc.exists_bound_of_continuousOn hΔ.continuousOn
  refine ⟨|P|, |H|, |J|, abs_nonneg _, abs_nonneg _, abs_nonneg _, ?_⟩
  intro x hx
  exact ⟨(hP x hx).trans (le_abs_self P),
    (hH x hx).trans (le_abs_self H), (hJ x hx).trans (le_abs_self J)⟩
/-- The Laplacian of the spatial barrier is the corresponding linear combination. -/
lemma barrier_laplacian {n : ℕ} {g φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g x)
    (hφ : ContDiffAt ℝ 2 φ x) (c κ : ℝ) :
    Δ (fun y => (g y + c) + κ * φ y) x = (Δ g x) + κ * Δ φ x := by
  have hfun : (fun y => (g y + c) + κ * φ y) =
      (g + fun _ : EuclideanSpace ℝ (Fin n) => c) + κ • φ := by
    funext y
    simp
  rw [hfun]
  have hc : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin n) => c) x := contDiffAt_const
  have hκ : ContDiffAt ℝ 2 (κ • φ) x := hφ.const_smul κ
  have hgc : ContDiffAt ℝ 2 (g + fun _ : EuclideanSpace ℝ (Fin n) => c) x := hg.add hc
  rw [hgc.laplacian_add hκ, hg.laplacian_add hc, laplacian_smul κ hφ]
  simp only [laplacian_const, Pi.zero_apply, add_zero, smul_eq_mul]
/-- A positive defining-function perturbation has strictly positive outward derivative. -/
lemma barrier_normal_pos {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier Ω) (hg : DifferentiableAt ℝ g x) (hgn : fderiv ℝ g x = 0)
    (c : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    0 < fderivWithin ℝ (fun y => (g y + c) + κ * φ y)
      (closure Ω) x (gradient φ x) := by
  have hfr : x ∈ closure Ω \ Ω := by rwa [← hΩ.isOpen.frontier_eq]
  have hφ := (hΩ.smooth.differentiable (by simp)) x
  have hd := (hg.hasFDerivAt.add_const c).add (hφ.hasFDerivAt.const_mul κ)
  have he : fderiv ℝ (fun y => (g y + c) + κ * φ y) x =
      fderiv ℝ g x + κ • fderiv ℝ φ x := hd.fderiv
  have hdiff : DifferentiableAt ℝ (fun y => (g y + c) + κ * φ y) x := hd.differentiableAt
  rw [normal_fderivWithin_eq hΩ hfr.1 hdiff, he, hgn]
  simp only [zero_add, _root_.smul_apply, smul_eq_mul, fderiv_gradient_self]
  exact mul_pos hκ (pow_pos (norm_pos_iff.2
    (hΩ.gradient_ne_zero x (phi_eq_zero hΩ hfr.1 hfr.2))) 2)
/-- One positive coefficient can make two nonnegative errors arbitrarily small. -/
lemma exists_small_positive {P C δ η : ℝ}
    (hP : 0 ≤ P) (hC : 0 ≤ C) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ κ * P < δ ∧ κ * C < η := by
  let κ := min (δ / (P + 1)) (η / (C + 1))
  have hκ : 0 < κ := lt_min (div_pos hδ (by linarith)) (div_pos hη (by linarith))
  have h₁ : κ * (P + 1) ≤ δ :=
    (le_div_iff₀ (by linarith : 0 < P + 1)).mp (min_le_left _ _)
  have h₂ : κ * (C + 1) ≤ η :=
    (le_div_iff₀ (by linarith : 0 < C + 1)).mp (min_le_right _ _)
  exact ⟨κ, hκ, by nlinarith, by nlinarith⟩
/-- Strict upper bounds with all sufficiently small positive errors imply a weak bound. -/
lemma le_of_small_error {p q : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → p < q + δ) : p ≤ q := by
  by_contra hn
  have hp : 0 < p - q := sub_pos.mpr (lt_of_not_ge hn)
  have hδ : 0 < min 1 ((p - q) / 2) := lt_min zero_lt_one (by linarith)
  have h₁ := h _ hδ (min_le_left _ _)
  have h₂ := min_le_right (1 : ℝ) ((p - q) / 2)
  linarith
end Chemotaxis.HigherDim
end


