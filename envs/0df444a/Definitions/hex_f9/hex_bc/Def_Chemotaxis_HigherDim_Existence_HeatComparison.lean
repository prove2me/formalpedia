-- Prove2me | Definitions.hex_f9.hex_bc.Def_Chemotaxis_HigherDim_Existence_HeatComparison
-- name    : Chemotaxis_HigherDim_Existence_HeatComparison
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:21:23.823931+00:00
-- url     : https://prove2.me/theorems/f9bcf319-e803-5e33-b4dd-d1e72fb46ce9
-- title:
--   Comparison and uniqueness for the homogeneous Neumann heat equation
-- statement:
--   The regularity class for a heat path on a smooth bounded domain $\Omega$ requires joint continuity on $[0,T]\times\overline\Omega$, including both temporal endpoints, and two spatial derivative traces for each $t\in(0,T)$. For $T\ge 0$, suppose such a path satisfies $u(0,x)\le M$ for every $x\in\overline\Omega$ and the homogeneous Neumann condition for every $t\in(0,T)$. If $\partial_t u(t,x)-\Delta u(t,x)\le 0$ for every $t\in(0,T)$ and every $x\in\Omega$, then
--   $$
--   u(t,x)\le M\qquad\text{for every }t\in[0,T]\text{ and every }x\in\overline\Omega.
--   $$
--   An auxiliary comparison result treats a slab whose terminal time lies strictly inside the regularity interval.
--
--   The comparison principle preserves the order of two classical homogeneous Neumann heat solutions on the entire closed slab whenever their initial data are ordered on $\overline\Omega$. If their initial data agree there, the two solutions agree throughout the closed slab.
-- source:
--   Chemotaxis/HigherDim/Existence/HeatComparison.lean, lines 23-226, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_89.hex_de.Def_Chemotaxis_HigherDim_Existence_Base
import Definitions.hex_ad.hex_1c.Def_Chemotaxis_HigherDim_UpperBound
import Mathlib

set_option maxSynthPendingDepth 3

section
open Set Filter Topology
open Laplacian
open scoped ContDiff
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ}
/-- Regularity used in the classical comparison theorem on a closed time slab. -/
structure HeatPathRegular (Ω : Set (E n)) (T : ℝ)
    (u : ℝ → Scalar n) : Prop where
  /-- Joint continuity includes both temporal endpoints. -/
  joint_continuous :
    ContinuousOn (fun q : ℝ × E n => u q.1 q.2)
      (Icc 0 T ×ˢ closure Ω)
  /-- Every positive interior time slice has two spatial derivative traces. -/
  spatial :
    ∀ t ∈ Ioo 0 T, ContDiffOn ℝ 2 (u t) (closure Ω)
  /-- Time derivatives exist at positive interior times. -/
  time_differentiable :
    ∀ t ∈ Ioo 0 T, ∀ x ∈ closure Ω,
      DifferentiableAt ℝ (fun s => u s x) t
  /-- The time derivative is jointly continuous away from the initial corner. -/
  time_continuous :
    ContinuousOn
      (fun q : ℝ × E n => deriv (fun s => u s q.2) q.1)
      (Ioo 0 T ×ˢ closure Ω)
/-- Heat comparison on a slab whose terminal time is strictly inside the regularity interval. -/
 theorem heat_comparison_before {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {T M : ℝ} {u : ℝ → Scalar n}
    (hu : HeatPathRegular Ω T u)
    (hinit : ∀ x ∈ closure Ω, u 0 x ≤ M)
    (hbc : ∀ t ∈ Ioo 0 T, NeumannBC Ω φ (u t))
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      deriv (fun s => u s x) t - Δ (u t) x ≤ 0)
    {t : ℝ} (ht : t ∈ Ico 0 T) {x : E n} (hx : x ∈ closure Ω) :
    u t x ≤ M := by
  have hφ2 : ContDiff ℝ 2 φ := contDiff_infty.1 hΩ.smooth 2
  obtain ⟨P, H, J, hP, _, hJ, hgeom⟩ := exists_barrier_geometry hΩ
  apply le_of_small_error
  intro δ hδ _
  have hden : 0 < 1 + t := by linarith [ht.1]
  let L : ℝ := δ / (1 + t)
  have hL : 0 < L := div_pos hδ hden
  have hLsum : L * (1 + t) = δ := div_mul_cancel₀ δ hden.ne'
  obtain ⟨κ, hκ, hκP, hκJ⟩ := exists_small_positive hP hJ hL hL
  let g : Scalar n := fun _ => 0
  have hg : ContDiff ℝ 2 g := contDiff_const
  have hgd := hg.differentiable (by norm_num)
  have hgn (y : E n) : fderiv ℝ g y = 0 := by
    simp [g]
  let w : ℝ → Scalar n := fun s y => (g y + (M + L + L * s)) + κ * φ y
  have hwS (s : ℝ) : ContDiff ℝ 2 (w s) :=
    (hg.add contDiff_const).add (hφ2.const_smul κ)
  have hwT (s : ℝ) (y : E n) : HasDerivAt (fun r => w r y) L s := by
    exact (((((hasDerivAt_id s).const_mul L).const_add (M + L)).const_add
      (g y)).add_const (κ * φ y)).congr_deriv (mul_one L)
  have huC : ContinuousOn (fun q : ℝ × E n => u q.1 q.2)
      (Icc 0 t ×ˢ closure Ω) :=
    hu.joint_continuous.mono (fun q hq => ⟨⟨hq.1.1, hq.1.2.trans ht.2.le⟩, hq.2⟩)
  have hwC : ContinuousOn (fun q : ℝ × E n => w q.1 q.2)
      (Icc 0 t ×ˢ closure Ω) := by
    have hgc : Continuous (fun q : ℝ × E n => g q.2) :=
      hg.continuous.comp continuous_snd
    have hφc : Continuous (fun q : ℝ × E n => φ q.2) :=
      hΩ.smooth.continuous.comp continuous_snd
    have hLc : Continuous (fun _ : ℝ × E n => L) := continuous_const
    have hMc : Continuous (fun _ : ℝ × E n => M + L) := continuous_const
    have hκc : Continuous (fun _ : ℝ × E n => κ) := continuous_const
    have htC : Continuous (fun q : ℝ × E n => M + L + L * q.1) :=
      hMc.add (hLc.mul continuous_fst)
    have hxC : Continuous (fun q : ℝ × E n => κ * φ q.2) :=
      hκc.mul hφc
    change ContinuousOn
      (fun q : ℝ × E n => (g q.2 + (M + L + L * q.1)) + κ * φ q.2)
      (Icc 0 t ×ˢ closure Ω)
    exact ((hgc.add htC).add hxC).continuousOn
  have hstrict : ∀ s ∈ Icc 0 t, ∀ y ∈ closure Ω, u s y < w s y := by
    refine lt_of_strict_barrier hΩ huC hwC
      (fun s hs => hu.spatial s ⟨hs.1, hs.2.trans_lt ht.2⟩)
      (fun s _ => (hwS s).contDiffOn)
      (fun s hs y hy => hu.time_differentiable s ⟨hs.1, hs.2.trans_lt ht.2⟩
        y (subset_closure hy))
      (fun s _ y _ => (hwT s y).differentiableAt) ?_ ?_ ?_
    · intro y hy
      have hlow : -P ≤ φ y := (abs_le.mp (hgeom y hy).1).1
      have hp := mul_le_mul_of_nonneg_left hlow hκ.le
      dsimp [w, g]
      nlinarith only [hinit y hy, hp, hκP]
    · intro s hs y hy
      rw [hbc s ⟨hs.1, hs.2.trans_lt ht.2⟩ y hy]
      exact barrier_normal_pos hΩ hy (hgd y) (hgn y) (M + L + L * s) hκ
    · intro s hs y hy _ _ _ hΔ
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hΔg : Δ g y = 0 := by
        simp [g]
      have hΔw : Δ (w s) y ≤ κ * J := by
        change Δ (fun z => (g z + (M + L + L * s)) + κ * φ z) y ≤ _
        rw [barrier_laplacian hg.contDiffAt hφ2.contDiffAt (M + L + L * s) κ,
          hΔg, zero_add]
        exact mul_le_mul_of_nonneg_left
          ((le_abs_self (Δ φ y)).trans (hgeom y (subset_closure hy)).2.2) hκ.le
      rw [(hwT s y).deriv]
      linarith only [hpde s hsT y hy, hΔ, hΔw, hκJ]
  have hf := hstrict t ⟨ht.1, le_rfl⟩ x hx
  have hp := mul_nonpos_of_nonneg_of_nonpos hκ.le (phi_nonpos hΩ hx)
  dsimp [w, g] at hf
  nlinarith only [hf, hp, hLsum]
/-- The non-strict homogeneous Neumann heat comparison principle. -/
theorem heat_comparison {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {T M : ℝ} (hT : 0 ≤ T) {u : ℝ → Scalar n}
    (hu : HeatPathRegular Ω T u)
    (hinit : ∀ x ∈ closure Ω, u 0 x ≤ M)
    (hbc : ∀ t ∈ Ioo 0 T, NeumannBC Ω φ (u t))
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      deriv (fun s => u s x) t - Δ (u t) x ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, u t x ≤ M := by
  intro t ht x hx
  by_cases hzero : T = 0
  · have ht0 : t = 0 := by
      linarith [ht.1, ht.2]
    subst t
    exact hinit x hx
  · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hzero)
    have hcl : closure (Ico (0 : ℝ) T) = Icc 0 T := closure_Ico hTpos.ne
    have hf : ContinuousOn (fun s : ℝ => u s x) (closure (Ico 0 T)) := by
      rw [hcl]
      exact hu.joint_continuous.comp'
        (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs, hx⟩)
    have htc : t ∈ closure (Ico (0 : ℝ) T) := by
      rw [hcl]
      exact ht
    exact le_on_closure
      (f := fun s : ℝ => u s x) (g := fun _ : ℝ => M) (s := Ico 0 T)
      (fun s hs => heat_comparison_before hΩ hu hinit hbc hpde hs hx)
      hf continuousOn_const htc
/-- Ordered initial data remain ordered for classical Neumann heat solutions. -/
theorem heat_order {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {T : ℝ} (hT : 0 ≤ T) {u v : ℝ → Scalar n}
    (hu : HeatPathRegular Ω T u) (hv : HeatPathRegular Ω T v)
    (hinit : ∀ x ∈ closure Ω, u 0 x ≤ v 0 x)
    (hubc : ∀ t ∈ Ioo 0 T, NeumannBC Ω φ (u t))
    (hvbc : ∀ t ∈ Ioo 0 T, NeumannBC Ω φ (v t))
    (hupde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      deriv (fun s => u s x) t = Δ (u t) x)
    (hvpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      deriv (fun s => v s x) t = Δ (v t) x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, u t x ≤ v t x := by
  let w : ℝ → Scalar n := fun s y => u s y - v s y
  have hdt (s : ℝ) (hs : s ∈ Ioo 0 T) (y : E n) (hy : y ∈ closure Ω) :
      HasDerivAt (fun r => w r y)
        (deriv (fun r => u r y) s - deriv (fun r => v r y) s) s :=
    (hu.time_differentiable s hs y hy).hasDerivAt.sub
      (hv.time_differentiable s hs y hy).hasDerivAt
  have hw : HeatPathRegular Ω T w := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hu.joint_continuous.sub hv.joint_continuous
    · intro s hs
      exact (hu.spatial s hs).sub (hv.spatial s hs)
    · intro s hs y hy
      exact (hdt s hs y hy).differentiableAt
    · refine (hu.time_continuous.sub hv.time_continuous).congr ?_
      intro q hq
      exact (hdt q.1 hq.1 q.2 hq.2).deriv
  have hwbc : ∀ s ∈ Ioo 0 T, NeumannBC Ω φ (w s) := by
    intro s hs y hy
    have hyc : y ∈ closure Ω := frontier_subset_closure hy
    have hdu := (hu.spatial s hs y hyc).differentiableWithinAt (by norm_num)
    have hdv := (hv.spatial s hs y hyc).differentiableWithinAt (by norm_num)
    change fderivWithin ℝ (u s - v s) (closure Ω) y (gradient φ y) = 0
    rw [fderivWithin_sub (uniqueDiffOn_closure hΩ y hyc) hdu hdv]
    simp only [_root_.sub_apply, hubc s hs y hy, hvbc s hs y hy, sub_self]
  have hwpde : ∀ s ∈ Ioo 0 T, ∀ y ∈ Ω,
      deriv (fun r => w r y) s - Δ (w s) y ≤ 0 := by
    intro s hs y hy
    have hn : closure Ω ∈ 𝓝 y := mem_of_superset (hΩ.isOpen.mem_nhds hy) subset_closure
    have huc := (hu.spatial s hs).contDiffAt hn
    have hvc := (hv.spatial s hs).contDiffAt hn
    have hLap : Δ (w s) y = Δ (u s) y - Δ (v s) y := huc.laplacian_sub hvc
    simp only [(hdt s hs y (subset_closure hy)).deriv, hLap,
      hupde s hs y hy, hvpde s hs y hy, sub_self, le_refl]
  have hres := heat_comparison (M := 0) hΩ hT hw
    (fun y hy => sub_nonpos.mpr (hinit y hy)) hwbc hwpde
  intro t ht x hx
  exact sub_nonpos.mp (hres t ht x hx)
/-- Classical Neumann heat evolutions with equal initial data agree on the closure. -/
theorem heat_unique {Ω : Set (E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {T : ℝ} (hT : 0 ≤ T) {u v : ℝ → Scalar n}
    (hu : HeatPathRegular Ω T u) (hv : HeatPathRegular Ω T v)
    (hinit : ∀ x ∈ closure Ω, u 0 x = v 0 x)
    (hubc : ∀ t ∈ Ioo 0 T, NeumannBC Ω φ (u t))
    (hvbc : ∀ t ∈ Ioo 0 T, NeumannBC Ω φ (v t))
    (hupde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      deriv (fun s => u s x) t = Δ (u t) x)
    (hvpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      deriv (fun s => v s x) t = Δ (v t) x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, u t x = v t x := by
  intro t ht x hx
  exact le_antisymm
    (heat_order hΩ hT hu hv (fun y hy => (hinit y hy).le)
      hubc hvbc hupde hvpde t ht x hx)
    (heat_order hΩ hT hv hu (fun y hy => (hinit y hy).symm.le)
      hvbc hubc hvpde hupde t ht x hx)
end
end Chemotaxis.HigherDim.Existence
end


