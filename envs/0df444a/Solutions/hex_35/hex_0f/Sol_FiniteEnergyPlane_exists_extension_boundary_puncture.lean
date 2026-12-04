-- Prove2me | solution 1 for FiniteEnergyPlane.exists_extension_boundary_puncture
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T11:42:42.382198+00:00
-- url     : https://prove2.me/submissions/e204762e-7da3-4f27-98d4-01a4aaa93b3f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_da.hex_be.Thm_FiniteEnergyPlane_exists_norm_sub_one_mul_gradNorm_le_boundary_puncture
import Theorems.hex_5a.hex_e9.Thm_FiniteEnergyPlane_exists_tendsto_boundary_puncture
import Theorems.hex_65.hex_76.Thm_FiniteEnergyPlane_contDiffOn_closedBall_of_continuousOn_boundary_puncture



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem energyDensity_congr_of_eventuallyEq_aux (H : V 1 → ℝ) (φ : ℝ → ℝ) {u v : ℂ → V 1} {z : ℂ}
    (h : v =ᶠ[𝓝 z] u) : energyDensity H φ v z = energyDensity H φ u z := by
  have ha : (fun z => aCoord H (v z)) =ᶠ[𝓝 z] (fun z => aCoord H (u z)) :=
    h.mono fun w hw => by simp only [hw]
  have hw : (fun z => proj H (v z)) =ᶠ[𝓝 z] (fun z => proj H (u z)) :=
    h.mono fun w hw => by simp only [hw]
  simp only [energyDensity, ds, dt]
  rw [ha.fderiv_eq, hw.fderiv_eq, h.eq_of_nhds]

theorem gradNorm_congr_of_eventuallyEq_aux (H : V 1 → ℝ) {u v : ℂ → V 1} {z : ℂ}
    (h : v =ᶠ[𝓝 z] u) : gradNorm H v z = gradNorm H u z := by
  have ha : (fun z => aCoord H (v z)) =ᶠ[𝓝 z] (fun z => aCoord H (u z)) :=
    h.mono fun w hw => by simp only [hw]
  have hw : (fun z => proj H (v z)) =ᶠ[𝓝 z] (fun z => proj H (u z)) :=
    h.mono fun w hw => by simp only [hw]
  simp only [gradNorm]
  rw [ha.fderiv_eq, hw.fderiv_eq]

/-- Hofer (1993), Theorem 32. -/
theorem exists_extension_boundary_puncture_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (u : ℂ → V 1) (hu : ContDiffOn ℝ ∞ u (closedBall 0 1 \ {1}))
    (hu₀ : ∀ z ∈ closedBall (0 : ℂ) 1 \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (hE : energy H (ball 0 1) u < ⊤) (hb : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 1 → u z ∈ e '' K) :
    ∃ v : ℂ → V 1, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 1 → v z = u z := by
  have hG := exists_norm_sub_one_mul_gradNorm_le_boundary_puncture H hH J hJ e ρ he K hK hKρ hK₀
    u hu hu₀ hhol hE hb
  obtain ⟨x₀, hx₀K, hx₀⟩ := exists_tendsto_boundary_puncture H hH J hJ e ρ he K hK hKρ hK₀
    u hu hu₀ hhol hE hb hG
  classical
  set D : Set ℂ := closedBall 0 1 \ {1} with hD
  set v : ℂ → V 1 := Function.update u 1 x₀ with hv
  have hvD : ∀ z ∈ D, v z = u z := fun z hz => Function.update_of_ne hz.2 _ _
  have hne : ∀ z : ℂ, z ≠ 1 → v =ᶠ[𝓝 z] u := fun z hz =>
    Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hz)
      (fun w hw => Function.update_of_ne hw _ _)
  have hball1 : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 1 := by
    intro z hz h1
    subst h1
    simp at hz
  have hvsm : ContDiffOn ℝ ∞ v D := hu.congr hvD
  have hcont : ContinuousOn v (closedBall 0 1) := by
    intro z hz
    by_cases h1 : z = 1
    · subst h1
      exact continuousWithinAt_update_same.2 hx₀
    · have hzD : z ∈ D := ⟨hz, h1⟩
      have hcw : ContinuousWithinAt v D z := hvsm.continuousOn z hzD
      refine hcw.mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin.2 ⟨{1}ᶜ, isOpen_compl_singleton, h1, fun w hw => ⟨hw.2, hw.1⟩⟩
  have hvhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) v := by
    intro z hz
    obtain ⟨hd, hdb⟩ := hhol z hz
    have hev := hne z (hball1 z hz)
    refine ⟨hd.congr_of_eventuallyEq hev, ?_⟩
    unfold JHolomorphic.dbarJ at hdb ⊢
    rw [hev.fderiv_eq, hev.eq_of_nhds]
    exact hdb
  have hvE : energy H (ball 0 1) v < ⊤ := by
    have : energy H (ball 0 1) v = energy H (ball 0 1) u := by
      unfold energy
      refine iSup_congr fun φ => iSup_congr fun _ => ?_
      refine setLIntegral_congr_fun isOpen_ball.measurableSet (fun z hz => ?_)
      rw [energyDensity_congr_of_eventuallyEq_aux H φ (hne z (hball1 z hz))]
    rw [this]; exact hE
  have hvb : ∀ z ∈ sphere (0 : ℂ) 1, v z ∈ e '' K := by
    intro z hz
    by_cases h1 : z = 1
    · subst h1; simpa [hv] using hx₀K
    · rw [hvD z ⟨sphere_subset_closedBall hz, h1⟩]; exact hb z hz h1
  have hvG : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r →
      ‖z - 1‖ * gradNorm H v z ≤ C := by
    obtain ⟨r, hr, C, hC⟩ := hG
    refine ⟨r, hr, C, fun z hz hzr => ?_⟩
    rw [gradNorm_congr_of_eventuallyEq_aux H (hne z (hball1 z hz))]
    exact hC z hz hzr
  have hv₀ : ∀ z ∈ D, v z ≠ 0 := fun z hz => by rw [hvD z hz]; exact hu₀ z hz
  refine ⟨v, contDiffOn_closedBall_of_continuousOn_boundary_puncture H hH J hJ e ρ he K hK hKρ hK₀
    v hcont hvsm hv₀ hvhol hvE hvb hvG, fun z hz h1 => hvD z ⟨hz, h1⟩⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (u : ℂ → V 1) (hu : ContDiffOn ℝ ∞ u (closedBall 0 1 \ {1}))
    (hu₀ : ∀ z ∈ closedBall (0 : ℂ) 1 \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (hE : energy H (ball 0 1) u < ⊤) (hb : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 1 → u z ∈ e '' K) :
    ∃ v : ℂ → V 1, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 1 → v z = u z :=
  exists_extension_boundary_puncture_aux H hH J hJ e ρ he K hK hKρ hK₀ u hu hu₀ hhol hE hb
