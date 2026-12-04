-- Prove2me | solution 1 for FiniteEnergyPlane.exists_embeddedHoloDisk_of_isXiClose
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T20:54:03.332005+00:00
-- url     : https://prove2.me/submissions/0b5d620b-c824-4857-a19f-aafefc82e66b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_fe.hex_31.Thm_FiniteEnergyPlane_exists_holoDisk_C1_close_of_isXiClose
import Theorems.hex_ef.hex_bf.Thm_FiniteEnergyPlane_exists_injOn_of_norm_fderivWithin_sub_le
import Theorems.hex_67.hex_f9.Thm_FiniteEnergyPlane_aCoord_eq_zero_of_mem_energySurface
import Theorems.hex_e7.hex_a0.Thm_FiniteEnergyPlane_energy_le_loopAction_of_aCoord_eq_zero
import Theorems.hex_ce.hex_e8.Thm_FiniteEnergyPlane_hasLoopWind_of_re_conj_mul_pos
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.TangentCone.Real



/-! Sketch of the openness child B of Hryniewicz (2014) Lemma 3.5 over the `C¹`-close existence child,
embedding stability and the vanishing of the `ℝ`-coordinate on `S`. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem exists_embeddedHoloDisk_of_isXiClose_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (W : Set (V 1)) (hW : IsOpen W)
    (hu₀W : u₀ '' closedBall 0 1 ⊆ W) :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → IsXiClose H k ε J J₀ →
        ∃ u : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) u ∧ u '' closedBall 0 1 ⊆ W := by
  have hu₀' := hu₀
  obtain ⟨⟨-, hsm, hne0, -, -, c₀, hc₀⟩, hinj0, hd0⟩ := hu₀'
  simp only [Finset.coe_empty, Set.diff_empty] at hsm hne0 hinj0 hd0
  have hball : ball (0 : ℂ) 1 ⊆ ball 0 ρ := ball_subset_ball he.2.1.le
  have hper1 : Function.Periodic (ccwLoop 1) 1 := by
    intro t
    simp only [ccwLoop]
    congr 1
    rw [show (((2 * π * (t + 1) : ℝ)) : ℂ) * Complex.I =
        ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  -- the thickening of `u₀(D̄)` inside `W`
  have hK : IsCompact (u₀ '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn hsm.continuousOn
  obtain ⟨r, hr0, hrW⟩ := hK.exists_thickening_subset_open hW hu₀W
  -- `u₀` stays away from `0`
  obtain ⟨m₀, hm₀, hm₀le⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_forall_le'
    hsm.continuousOn.norm (a := 0) fun z hz => norm_pos_iff.2 (hne0 z hz)
  -- the boundary loop `c₀` stays away from `z₀`
  have hw0 := hc₀.2
  obtain ⟨m₁, hm₁, hm₁le⟩ : ∃ m₁ > 0, ∀ t, m₁ ≤ ‖c₀ t - z₀‖ := by
    obtain ⟨m₁, hm₁, hle⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_forall_le'
      hw0.1.continuousOn.norm (a := 0) fun t _ => norm_pos_iff.2 (hw0.2.2.1 t)
    refine ⟨m₁, hm₁, fun t => ?_⟩
    obtain ⟨y, hy, hty⟩ := hw0.2.1.exists_mem_Ico₀ one_pos t
    have := hle y (Set.Ico_subset_Icc_self hy)
    have hty' : c₀ t - z₀ = c₀ y - z₀ := hty
    rw [hty']; exact this
  -- embedding stability
  obtain ⟨δS, hδS, hS⟩ := exists_injOn_of_norm_fderivWithin_sub_le (closedBall (0 : ℂ) 1)
    (isCompact_closedBall 0 1) (convex_closedBall 0 1)
    (uniqueDiffOn_convex (convex_closedBall 0 1) (by simp [interior_closedBall]))
    u₀ (hsm.of_le (by norm_cast)) hinj0 hd0
  set δ := min (min (r / 2) (m₀ / 2)) (min (m₁ / 2) δS) with hδdef
  have hδ : 0 < δ := by positivity
  have hδr : δ < r := by
    have : δ ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hδ0 : δ < m₀ := by
    have : δ ≤ m₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδ1 : δ < m₁ := by
    have : δ ≤ m₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδS' : δ ≤ δS := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨k, ε, hε, hN⟩ := exists_holoDisk_C1_close_of_isXiClose H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀
    c₀ hc₀ δ hδ
  refine ⟨k, ε, hε, fun J hJ hJk => ?_⟩
  obtain ⟨u, c, hu, hhol, hcc, hcb, hclose⟩ := hN J hJ hJk
  have hune : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0 := by
    intro z hz h0
    have h1 := (hclose z hz).1
    have h2 := hm₀le z hz
    rw [h0, zero_sub, norm_neg] at h1
    linarith
  -- the boundary loop
  have hcper : Function.Periodic c 1 := by
    intro t
    refine he.2.2.2.1 (hball (hcb (t + 1)).1) (hball (hcb t).1) ?_
    rw [← (hcb (t + 1)).2.1, ← (hcb t).2.1, hper1 t]
  have hwind : HasLoopWind (fun t => c t - z₀) 1 := by
    refine hasLoopWind_of_re_conj_mul_pos hw0 (hcc.sub continuous_const)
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
    have hd : ‖d‖ ≤ δ := (hcb t).2.2
    have hsq : ((‖g‖ ^ 2 : ℝ) : ℂ).re = ‖g‖ ^ 2 := Complex.ofReal_re _
    push_cast at hsq
    rw [hsq]
    nlinarith [norm_nonneg d]
  have hbd : HasDiskBoundary e z₀ (ball 0 1) u c := ⟨fun t => ⟨(hcb t).1, (hcb t).2.1⟩, hwind⟩
  -- finite energy
  have hE : energy H (ball 0 1 \ ↑(∅ : Finset ℂ)) u < ⊤ := by
    refine lt_of_le_of_lt (energy_le_loopAction_of_aCoord_eq_zero H hH J hJ ∅ (by simp) u
      (by simpa using hu) (by simpa using hune) (by simpa using hhol) ?_ (by simp))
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
    rw [(hcb t).2.1]
    exact aCoord_eq_zero_of_mem_energySurface H hH _ (he.2.2.1 (hball (hcb t).1))
  -- embedding
  obtain ⟨hinj, hd⟩ := hS u (hu.differentiableOn (by simp))
    fun z hz => ⟨((hclose z hz).1).trans hδS', ((hclose z hz).2).trans hδS'⟩
  refine ⟨u, ⟨⟨by simp, by simpa using hu, by simpa using hune, by simpa using hhol, hE, c, hbd⟩,
    by simpa using hinj, by simpa using hd⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine hrW (mem_thickening_iff.2 ⟨u₀ z, ⟨z, hz, rfl⟩, ?_⟩)
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (hclose z hz).1 hδr

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (hz₀ : HasNicelyEllipticPoint e z₀ ρ)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (W : Set (V 1)) (hW : IsOpen W)
    (hu₀W : u₀ '' closedBall 0 1 ⊆ W) :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → IsXiClose H k ε J J₀ →
        ∃ u : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) u ∧ u '' closedBall 0 1 ⊆ W :=
  exists_embeddedHoloDisk_of_isXiClose_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ W hW hu₀W
