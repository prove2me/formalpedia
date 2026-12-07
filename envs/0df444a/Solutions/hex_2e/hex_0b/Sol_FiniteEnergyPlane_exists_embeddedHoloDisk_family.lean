-- Prove2me | solution 1 for FiniteEnergyPlane.exists_embeddedHoloDisk_family
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T12:51:58.524535+00:00
-- url     : https://prove2.me/submissions/1e3a1356-cdf4-4380-8414-ffd8884140e2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_af.hex_01.Thm_FiniteEnergyPlane_exists_holoDisk_family_of_linearization_onto
import Theorems.hex_a6.hex_08.Thm_FiniteEnergyPlane_exists_transverse_kernel_of_isEmbeddedHoloDisk
import Theorems.hex_d6.hex_41.Thm_FiniteEnergyPlane_isEmbeddedHoloDisk_rescale
import Theorems.hex_63.hex_ce.Thm_FiniteEnergyPlane_exists_injOn_prod_Ioo_of_injective_fderivWithin
import Theorems.hex_86.hex_59.Thm_FiniteEnergyPlane_exists_deriv_dbarJ_eq_of_isEmbeddedHoloDisk
import Theorems.hex_ef.hex_bf.Thm_FiniteEnergyPlane_exists_injOn_of_norm_fderivWithin_sub_le
import Theorems.hex_67.hex_f9.Thm_FiniteEnergyPlane_aCoord_eq_zero_of_mem_energySurface
import Theorems.hex_e7.hex_a0.Thm_FiniteEnergyPlane_energy_le_loopAction_of_aCoord_eq_zero
import Theorems.hex_ce.hex_e8.Thm_FiniteEnergyPlane_hasLoopWind_of_re_conj_mul_pos
import Mathlib.Analysis.Calculus.TangentCone.Real



/-! Sketch of Hofer (1993) Theorem 17 (existence of the local family) over the rescaling of the parameter
disk, the surjectivity of the linearization, a transverse kernel element, the nonlinear family and the
stability of embeddings in a one-parameter family. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem exists_embeddedHoloDisk_family_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (l : ℕ) (hl : 1 ≤ l) :
    ∃ ε > 0, ∃ Φ : ℝ × ℂ → V 1,
      ContDiffOn ℝ l Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (0, z) = u z) ∧
      (∀ τ ∈ Set.Ioo (-ε) ε, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) (fun z => Φ (τ, z))) ∧
      Set.InjOn Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
      (∀ p ∈ Set.Ioo (-ε) ε ×ˢ closedBall (0 : ℂ) 1,
        Function.Injective (fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) p)) := by
  have hu' := hu
  obtain ⟨⟨-, hsm, hne0, -, -, c₀, hc₀⟩, hinj0, hd0⟩ := hu'
  simp only [Finset.coe_empty, Set.diff_empty] at hsm hne0 hinj0 hd0
  have hballρ : ball (0 : ℂ) r ⊆ ball 0 ρ := ball_subset_ball hr.le
  have hper1 : Function.Periodic (ccwLoop 1) 1 := by
    intro t
    simp only [ccwLoop]
    congr 1
    rw [show (((2 * π * (t + 1) : ℝ)) : ℂ) * Complex.I =
        ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  -- rescaling the parameter disk into the unit disk
  set s : ℝ := max r 1 with hsdef
  have h1s : 1 ≤ s := le_max_right _ _
  have hrs : r ≤ s := le_max_left _ _
  have hsρ : s < ρ := max_lt hr he.2.1
  have hs0 : 0 < s := lt_of_lt_of_le one_pos h1s
  obtain ⟨he', hz₀', hu₁, hc₀'⟩ :=
    isEmbeddedHoloDisk_rescale H J e ρ he z₀ hz₀ r u hu c₀ hc₀ s h1s hrs hsρ
  have honto := exists_deriv_dbarJ_eq_of_isEmbeddedHoloDisk H hH _ _ he' _ hz₀' J hJ u hu₁ _ hc₀'
  obtain ⟨ξ, hξ, hξb, hξk, hξt⟩ :=
    exists_transverse_kernel_of_isEmbeddedHoloDisk H hH _ _ he' _ hz₀' J hJ u hu₁ _ hc₀'
  -- constants: `u` avoids `0`, `c₀` avoids `z₀` and stays inside the disk of radius `r`
  obtain ⟨m₀, hm₀, hm₀le⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_forall_le'
    hsm.continuousOn.norm (a := 0) fun z hz => norm_pos_iff.2 (hne0 z hz)
  have hw0 := hc₀.2
  have hc₀c : Continuous c₀ := (hw0.1.add (continuous_const (y := z₀))).congr fun t => by simp
  have hc₀per : Function.Periodic c₀ 1 := by
    intro t
    have := hw0.2.1 t
    simpa using this
  obtain ⟨m₁, hm₁, hm₁le⟩ : ∃ m₁ > 0, ∀ t, m₁ ≤ ‖c₀ t - z₀‖ := by
    obtain ⟨m₁, hm₁, hle⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_forall_le'
      hw0.1.continuousOn.norm (a := 0) fun t _ => norm_pos_iff.2 (hw0.2.2.1 t)
    refine ⟨m₁, hm₁, fun t => ?_⟩
    obtain ⟨y, hy, hty⟩ := hw0.2.1.exists_mem_Ico₀ one_pos t
    have := hle y (Set.Ico_subset_Icc_self hy)
    have hty' : c₀ t - z₀ = c₀ y - z₀ := hty
    rw [hty']; exact this
  obtain ⟨m₂, hm₂, hm₂le⟩ : ∃ m₂ > 0, ∀ t, m₂ ≤ r - ‖c₀ t‖ := by
    obtain ⟨m₂, hm₂, hle⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_forall_le'
      (continuous_const.sub hc₀c.norm).continuousOn (a := 0)
      fun t _ => sub_pos.2 (mem_ball_zero_iff.1 (hc₀.1 t).1)
    refine ⟨m₂, hm₂, fun t => ?_⟩
    obtain ⟨y, hy, hty⟩ := hc₀per.exists_mem_Ico₀ one_pos t
    rw [hty]; exact hle y (Set.Ico_subset_Icc_self hy)
  -- slice embedding stability
  obtain ⟨δS, hδS, hS⟩ := exists_injOn_of_norm_fderivWithin_sub_le (closedBall (0 : ℂ) 1)
    (isCompact_closedBall 0 1) (convex_closedBall 0 1)
    (uniqueDiffOn_convex (convex_closedBall 0 1) (by simp [interior_closedBall]))
    u (hsm.of_le (by norm_cast)) hinj0 hd0
  set δ := min (min (m₀ / 2) δS) (min m₁ m₂ / (2 * s)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ0 : δ < m₀ := by
    have : δ ≤ m₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδS' : δ ≤ δS := (min_le_left _ _).trans (min_le_right _ _)
  have hsδ : s * δ < min m₁ m₂ := by
    have h1 : δ ≤ min m₁ m₂ / (2 * s) := min_le_right _ _
    have h2 : s * δ ≤ min m₁ m₂ / 2 := by
      calc s * δ ≤ s * (min m₁ m₂ / (2 * s)) := mul_le_mul_of_nonneg_left h1 hs0.le
        _ = min m₁ m₂ / 2 := by field_simp
    have : 0 < min m₁ m₂ := lt_min hm₁ hm₂
    linarith
  have hsδ1 : s * δ < m₁ := lt_of_lt_of_le hsδ (min_le_left _ _)
  have hsδ2 : s * δ < m₂ := lt_of_lt_of_le hsδ (min_le_right _ _)
  -- the family
  obtain ⟨εF, hεF, Φ, hΦ, hΦ0, hΦξ, hmem⟩ :=
    exists_holoDisk_family_of_linearization_onto H hH _ _ he' _ hz₀' J hJ u hu₁ _ hc₀' honto ξ hξ hξb
      hξk l δ hδ
  set T := Set.Ioo (-εF) εF ×ˢ closedBall (0 : ℂ) 1 with hTdef
  have hΦ1 : ContDiffOn ℝ 1 Φ T := hΦ.of_le (by exact_mod_cast hl)
  -- the derivative of `Φ` along `{0} × D̄`
  have hDu : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ w : ℂ,
      fderivWithin ℝ Φ T (0, x) (0, w) = fderivWithin ℝ u (closedBall 0 1) x w := by
    intro x hx w
    have hxT : ((0 : ℝ), x) ∈ T := ⟨by simp [hεF], hx⟩
    have hD : HasFDerivWithinAt Φ (fderivWithin ℝ Φ T (0, x)) T (0, x) :=
      ((hΦ1.differentiableOn one_ne_zero) _ hxT).hasFDerivWithinAt
    have hg : HasFDerivWithinAt (fun z : ℂ => ((0 : ℝ), z)) (ContinuousLinearMap.inr ℝ ℝ ℂ)
        (closedBall 0 1) x := (hasFDerivAt_prodMk_right (0 : ℝ) x).hasFDerivWithinAt
    have hmaps : Set.MapsTo (fun z : ℂ => ((0 : ℝ), z)) (closedBall 0 1) T :=
      fun z hz => ⟨by simp [hεF], hz⟩
    have hcomp := hD.comp x hg hmaps
    have hcomp' : HasFDerivWithinAt u ((fderivWithin ℝ Φ T (0, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ ℂ)) (closedBall 0 1) x :=
      hcomp.congr (fun z hz => (hΦ0 z hz).symm) (hΦ0 x hx).symm
    rw [hcomp'.fderivWithin ((uniqueDiffOn_convex (convex_closedBall 0 1)
      (by simp [interior_closedBall])) x hx)]
    rfl
  have hdinj : ∀ x ∈ closedBall (0 : ℂ) 1, Function.Injective (fderivWithin ℝ Φ T (0, x)) := by
    intro x hx
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, w⟩ hv
    have hsplit : ((a, w) : ℝ × ℂ) = a • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), w) := by
      ext <;> simp
    have hv' : a • ξ x + fderivWithin ℝ u (closedBall 0 1) x w = 0 := by
      have := hv
      rw [hsplit, map_add, map_smul, hΦξ x hx, hDu x hx w] at this
      exact this
    by_cases ha : a = 0
    · subst ha
      simp only [zero_smul, zero_add] at hv'
      have hw : w = 0 := hd0 x hx (by rw [hv', map_zero])
      simp [hw]
    · exfalso
      apply hξt x hx
      refine ⟨-(a⁻¹ • w), ?_⟩
      have : a⁻¹ • (a • ξ x + fderivWithin ℝ u (closedBall 0 1) x w) = 0 := by rw [hv', smul_zero]
      rw [smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul] at this
      rw [map_neg, map_smul]
      exact (eq_neg_of_add_eq_zero_left this).symm
  -- stability of the embedding in the family
  obtain ⟨ε, hε, hεε, hinj, hdi⟩ := exists_injOn_prod_Ioo_of_injective_fderivWithin
    (closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1) (convex_closedBall 0 1)
    (uniqueDiffOn_convex (convex_closedBall 0 1) (by simp [interior_closedBall])) εF hεF Φ hΦ1
    (fun x hx y hy hxy => hinj0 hx hy (by simpa [hΦ0 x hx, hΦ0 y hy] using hxy)) hdinj
  have hIoo : Set.Ioo (-ε) ε ⊆ Set.Ioo (-εF) εF := Set.Ioo_subset_Ioo (by linarith) hεε
  refine ⟨ε, hε, Φ, hΦ.mono (Set.prod_mono hIoo le_rfl), hΦ0, ?_, hinj, hdi⟩
  -- every member is an embedded holomorphic disk with boundary in `e(ball 0 r)`
  intro τ hτ
  obtain ⟨c', hsmτ, hholτ, hc'c, hc'b, hclose⟩ := hmem τ (hIoo hτ)
  set v : ℂ → V 1 := fun z => Φ (τ, z) with hvdef
  set c : ℝ → ℂ := fun t => (s : ℂ) * c' t with hcdef
  have hcc₀ : ∀ t, ‖c t - c₀ t‖ ≤ s * δ := by
    intro t
    have h := (hc'b t).2.2
    have : c t - c₀ t = (s : ℂ) * (c' t - c₀ t / s) := by
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      simp only [c]; field_simp
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    exact mul_le_mul_of_nonneg_left h hs0.le
  have hcball : ∀ t, c t ∈ ball (0 : ℂ) r := by
    intro t
    rw [mem_ball_zero_iff]
    have h1 := hcc₀ t
    have h2 := hm₂le t
    have : ‖c t‖ ≤ ‖c₀ t‖ + ‖c t - c₀ t‖ := by
      have := norm_add_le (c₀ t) (c t - c₀ t)
      simpa using this
    linarith
  have hcbd : ∀ t, v (ccwLoop 1 t) = e (c t) := fun t => (hc'b t).2.1
  have hvne : ∀ z ∈ closedBall (0 : ℂ) 1, v z ≠ 0 := by
    intro z hz h0
    have h1 := (hclose z hz).1
    have h2 := hm₀le z hz
    simp only [v] at h0
    rw [h0, zero_sub, norm_neg] at h1
    linarith
  have hcper : Function.Periodic c 1 := by
    intro t
    refine he.2.2.2.1 (hballρ (hcball (t + 1))) (hballρ (hcball t)) ?_
    rw [← hcbd (t + 1), ← hcbd t, hper1 t]
  have hccont : Continuous c := continuous_const.mul hc'c
  have hwind : HasLoopWind (fun t => c t - z₀) 1 := by
    refine hasLoopWind_of_re_conj_mul_pos hw0 (hccont.sub continuous_const)
      (fun t => by simp only [hcper t]) fun t => ?_
    set g := c₀ t - z₀
    set d := c t - c₀ t
    have hfd : c t - z₀ = g + d := by simp only [g, d]; ring
    rw [hfd, mul_add, Complex.add_re, Complex.conj_mul']
    have hre : -(‖g‖ * ‖d‖) ≤ ((starRingEnd ℂ) g * d).re := by
      have := Complex.abs_re_le_norm ((starRingEnd ℂ) g * d)
      rw [norm_mul, Complex.norm_conj] at this
      exact (abs_le.1 this).1
    have hg := hm₁le t
    have hd : ‖d‖ ≤ s * δ := hcc₀ t
    have hsq : ((‖g‖ ^ 2 : ℝ) : ℂ).re = ‖g‖ ^ 2 := Complex.ofReal_re _
    push_cast at hsq
    rw [hsq]
    nlinarith [norm_nonneg d]
  have hbd : HasDiskBoundary e z₀ (ball 0 r) v c := ⟨fun t => ⟨hcball t, hcbd t⟩, hwind⟩
  have hE : energy H (ball 0 1 \ ↑(∅ : Finset ℂ)) v < ⊤ := by
    refine lt_of_le_of_lt (energy_le_loopAction_of_aCoord_eq_zero H hH J hJ ∅ (by simp) v
      (by simpa using hsmτ) (by simpa using hvne) (by simpa using hholτ) ?_ (by simp))
      ENNReal.ofReal_lt_top
    intro z hz
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, ccwLoop 1 t = z := by
      refine ⟨Complex.arg z / (2 * π), ?_⟩
      have hn : ‖z‖ = 1 := by simpa using hz
      unfold ccwLoop
      have : ((2 * π * (Complex.arg z / (2 * π)) : ℝ) : ℂ) = (Complex.arg z : ℂ) := by
        congr 1; field_simp
      rw [this]
      have := Complex.norm_mul_exp_arg_mul_I z
      rw [hn] at this
      push_cast at this ⊢
      simpa using this
    rw [hcbd t]
    exact aCoord_eq_zero_of_mem_energySurface H hH _ (he.2.2.1 (hballρ (hcball t)))
  obtain ⟨hvinj, hvd⟩ := hS v (hsmτ.differentiableOn (by simp))
    fun z hz => ⟨((hclose z hz).1).trans hδS', ((hclose z hz).2).trans hδS'⟩
  exact ⟨⟨by simp, by simpa using hsmτ, by simpa using hvne, by simpa using hholτ, hE, c, hbd⟩,
    by simpa using hvinj, by simpa using hvd⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (l : ℕ) (hl : 1 ≤ l) :
    ∃ ε > 0, ∃ Φ : ℝ × ℂ → V 1,
      ContDiffOn ℝ l Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Φ (0, z) = u z) ∧
      (∀ τ ∈ Set.Ioo (-ε) ε, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) (fun z => Φ (τ, z))) ∧
      Set.InjOn Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) ∧
      (∀ p ∈ Set.Ioo (-ε) ε ×ˢ closedBall (0 : ℂ) 1,
        Function.Injective (fderivWithin ℝ Φ (Set.Ioo (-ε) ε ×ˢ closedBall 0 1) p)) :=
  exists_embeddedHoloDisk_family_aux H hH J hJ e ρ he z₀ r hr hz₀ u hu l hl
