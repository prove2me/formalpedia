-- Prove2me | solution 1 for FiniteEnergyPlane.exists_bound_iteratedFDeriv_jtilde_family_near_sphere
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T16:33:32.801781+00:00
-- url     : https://prove2.me/submissions/110a018c-8a32-41d5-a51d-5c82726b6a54

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Theorems.hex_45.hex_c0.Thm_FiniteEnergyPlane_tendstoCInftyLocOn_jtilde_of_tendsto
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_fb.hex_92.Thm_FiniteEnergyPlane_isCompl_range_fderiv_map_jtilde
import Theorems.hex_bd.hex_19.Thm_FiniteEnergyPlane_exists_subseq_bound_iteratedFDerivWithin_near_totallyReal_boundary



namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem secF_seq {Λ : Type} [NormedAddCommGroup Λ] (p₀ : Λ) (p : ℕ → Λ)
    (hp : ∀ n : ℕ, ‖p n - p₀‖ < 1 / ((n : ℝ) + 1)) : Tendsto p atTop (𝓝 p₀) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hp n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat)

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem exists_bound_iteratedFDeriv_jtilde_family_near_sphere_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2)) (p₀ : Λ) (hp₀ : ‖p₀‖ < δ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hKc : ∀ z ∈ K, charField e z ≠ 0)
    (r₂ : ℝ) (hr₂ : r₂ < 1) (C : ℝ) (m : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ r₃ < (1 : ℝ), ∃ M : ℝ, ∀ p : Λ, ‖p‖ < δ → ‖p - p₀‖ < κ → ∀ u : ℂ → V 1,
      ContDiffOn ℝ ∞ u {z | r₂ < ‖z‖ ∧ ‖z‖ ≤ 1} →
      JHolomorphic.IsJHolomorphicOn (Jtilde H (J p)) {z | r₂ < ‖z‖ ∧ ‖z‖ < 1} u →
      (∀ z ∈ sphere (0 : ℂ) 1, u z ∈ e '' K) →
      (∀ z : ℂ, r₂ < ‖z‖ → ‖z‖ < 1 → ‖fderiv ℝ u z‖ ≤ C) →
      ∀ k ≤ m, ∀ z : ℂ, r₃ ≤ ‖z‖ → ‖z‖ < 1 → ‖iteratedFDeriv ℝ k u z‖ ≤ M := by
  by_contra hcon
  push Not at hcon
  choose p hpδ hp u hu hhol hbd hC k hk z hz hz1 hlt using fun n : ℕ =>
    hcon (1 / ((n : ℝ) + 1)) (by positivity) (1 - 1 / ((n : ℝ) + 1))
      (sub_lt_self _ (by positivity)) (n : ℝ)
  obtain ⟨z₀, -, φ₁, hφ₁, hzl⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
    (fun n => mem_closedBall_zero_iff.2 (hz1 n).le)
  have hz₀ : z₀ ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have h1 : Tendsto (fun n => ‖z n‖) atTop (𝓝 1) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
      rw [sub_zero] at h2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds hz fun n => (hz1 n).le
    exact tendsto_nhds_unique hzl.norm (h1.comp hφ₁.tendsto_atTop)
  have hsub : ∀ x ∈ ball z₀ (1 - r₂), r₂ < ‖x‖ := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx
    have h1 := norm_sub_norm_le z₀ x
    rw [mem_sphere_zero_iff_norm.1 hz₀, norm_sub_rev] at h1
    linarith
  have hK0 : e '' K ⊆ {y : V 1 | y ≠ 0} := by
    rintro _ ⟨y, hy, rfl⟩
    intro h0
    have h1 := hH.2.2 (e y) (he.2.2.1 (hKρ hy))
    rw [h0] at h1
    simp at h1
  obtain ⟨φ₂, hφ₂, r, hr, hM⟩ := exists_subseq_bound_iteratedFDerivWithin_near_totallyReal_boundary
    (Jtilde H (J p₀)) (fun i => Jtilde H (J (p (φ₁ i)))) _
    (jtilde_isAlmostComplexOn H hH _ (hcomp p₀ hp₀)).1
    (fun i => (jtilde_isAlmostComplexOn H hH _ (hcomp _ (hpδ _))).1)
    (tendstoCInftyLocOn_jtilde_of_tendsto H hH J hsmooth p₀ (hcomp p₀ hp₀) _
      ((secF_seq p₀ p hp).comp hφ₁.tendsto_atTop))
    e (ball 0 ρ) isOpen_ball he.1.contDiffOn he.2.2.2.1 he.2.2.2.2 K hK hKρ
    (fun y hy => isCompl_range_fderiv_map_jtilde H hH _ (hcomp p₀ hp₀) e ρ he y (hKρ hy) (hKc y hy))
    hK0 z₀ hz₀ (1 - r₂) (by linarith) (fun i => u (φ₁ i))
    (fun i => (hu _).mono fun x hx => ⟨hsub x hx.2, mem_closedBall_zero_iff.1 hx.1⟩)
    (fun i x hx => hhol _ x ⟨hsub x hx.2, mem_ball_zero_iff.1 hx.1⟩)
    (fun i x hx => hbd _ x hx.1) C
    (fun i x hx => hC _ x (hsub x hx.2) (mem_ball_zero_iff.1 hx.1))
  choose M hM using hM
  set B : ℝ := ∑ j ∈ Finset.range (m + 1), |M j| with hB
  obtain ⟨N, hN⟩ := exists_nat_ge B
  have hcl : ∀ᶠ i in atTop, ‖z (φ₁ (φ₂ i)) - z₀‖ < min r (1 - r₂) := by
    have h1 := (Metric.tendsto_nhds.1 hzl (min r (1 - r₂)) (lt_min hr (by linarith)))
    filter_upwards [hφ₂.tendsto_atTop.eventually h1] with i hi
    rw [← dist_eq_norm]; exact hi
  obtain ⟨i, hi, hiN⟩ := (hcl.and (eventually_ge_atTop N)).exists
  set ν := φ₁ (φ₂ i) with hν
  have hkm : k ν ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le (hk _))
  have h1 := hM (k ν) i (z ν) (mem_closedBall_zero_iff.2 (hz1 ν).le) (hi.trans_le (min_le_left _ _))
  have h2 : |M (k ν)| ≤ B :=
    Finset.single_le_sum (f := fun j => |M j|) (fun _ _ => abs_nonneg _) hkm
  have h4 := hlt ν
  have h5 : (N : ℝ) ≤ (ν : ℝ) := by
    exact_mod_cast hiN.trans ((hφ₂.id_le i).trans (hφ₁.id_le _))
  have hzr : r₂ < ‖z ν‖ := hsub _ (by
    rw [mem_ball, dist_eq_norm]; exact hi.trans_le (min_le_right _ _))
  have ho : {x : ℂ | r₂ < ‖x‖ ∧ ‖x‖ ≤ 1} ∈ 𝓝 (z ν) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hzr,
      (isOpen_lt continuous_norm continuous_const).mem_nhds (hz1 ν)] with x a b using ⟨a, le_of_lt b⟩
  have huq : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) (by
      rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv huq (((hu ν).contDiffAt ho).of_le (by
    exact_mod_cast (le_top : ((k ν : ℕ) : ℕ∞) ≤ ⊤))) (mem_closedBall_zero_iff.2 (hz1 ν).le)] at h1
  linarith [le_abs_self (M (k ν))]

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2)) (p₀ : Λ) (hp₀ : ‖p₀‖ < δ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hKc : ∀ z ∈ K, charField e z ≠ 0)
    (r₂ : ℝ) (hr₂ : r₂ < 1) (C : ℝ) (m : ℕ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ r₃ < (1 : ℝ), ∃ M : ℝ, ∀ p : Λ, ‖p‖ < δ → ‖p - p₀‖ < κ → ∀ u : ℂ → V 1,
      ContDiffOn ℝ ∞ u {z | r₂ < ‖z‖ ∧ ‖z‖ ≤ 1} →
      JHolomorphic.IsJHolomorphicOn (Jtilde H (J p)) {z | r₂ < ‖z‖ ∧ ‖z‖ < 1} u →
      (∀ z ∈ sphere (0 : ℂ) 1, u z ∈ e '' K) →
      (∀ z : ℂ, r₂ < ‖z‖ → ‖z‖ < 1 → ‖fderiv ℝ u z‖ ≤ C) →
      ∀ k ≤ m, ∀ z : ℂ, r₃ ≤ ‖z‖ → ‖z‖ < 1 → ‖iteratedFDeriv ℝ k u z‖ ≤ M :=
  exists_bound_iteratedFDeriv_jtilde_family_near_sphere_aux H hH e ρ he J δ hcomp hsmooth p₀ hp₀ K hK hKρ hKc r₂ hr₂ C m
