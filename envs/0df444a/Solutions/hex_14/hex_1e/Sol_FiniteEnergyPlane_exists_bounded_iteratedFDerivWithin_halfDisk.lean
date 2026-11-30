-- Prove2me | solution 1 for FiniteEnergyPlane.exists_bounded_iteratedFDerivWithin_halfDisk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T10:31:57.611375+00:00
-- url     : https://prove2.me/submissions/f4b0c787-d501-4f04-ad50-67438691d7ee
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_c9.hex_45.Thm_FiniteEnergyPlane_eventually_isCompl_map_of_tendstoUniformlyOn
import Theorems.hex_b5.hex_a4.Thm_FiniteEnergyPlane_contDiffOn_halfDisk_of_isJHolomorphicOn
import Theorems.hex_69.hex_81.Thm_FiniteEnergyPlane_exists_bounded_iteratedFDerivWithin_halfDisk_of_contDiffOn
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem exists_bounded_iteratedFDerivWithin_halfDisk_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E)
    (O K₀ : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (u : ℕ → ℂ → E) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    (∀ ν, ContDiffOn ℝ 1 (u ν) D) → (∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν, Set.MapsTo (u ν) D K₀) → (∀ ν, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) →
    (∃ C : ℝ, ∀ ν, ∀ z ∈ D₀, ‖fderiv ℝ (u ν) z‖ ≤ C) →
    ∃ N : ℕ, (∀ ν ≥ N, ContDiffOn ℝ ∞ (u ν) D) ∧
      ∀ r < 1, ∀ m : ℕ, ∃ M : ℝ, ∀ ν ≥ N, ∀ z ∈ D, ‖z‖ ≤ r →
        ‖iteratedFDerivWithin ℝ m (u ν) D z‖ ≤ M := by
  intro D D₀ hu hhol hmaps hbdry hC
  have hKLO : K₀ ∩ (L : Set E) ⊆ O := Set.inter_subset_left.trans hK₀O
  have hKL : IsCompact (K₀ ∩ (L : Set E)) := hK₀.inter_right L.closed_of_finiteDimensional
  have hunif : TendstoUniformlyOn Jν J atTop (K₀ ∩ (L : Set E)) := by
    have h0 := hconv _ hKLO hKL 0
    rw [Metric.tendstoUniformlyOn_iff] at h0 ⊢
    intro ε hε
    filter_upwards [h0 ε hε] with ν hν x hx
    have := hν x hx
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp] at this
    simpa only [Function.comp_apply, LinearIsometryEquiv.dist_map] using this
  have hinj : ∀ x ∈ K₀ ∩ (L : Set E), Function.Injective (J x) := by
    intro x hx a b hab
    have h2 := hJ.2.2 x (hKLO hx)
    have ha := congrArg (fun T : E →L[ℝ] E => T a) h2
    have hb := congrArg (fun T : E →L[ℝ] E => T b) h2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.id_apply] at ha hb
    rw [hab] at ha
    exact neg_injective (ha.symm.trans hb)
  have hev := eventually_isCompl_map_of_tendstoUniformlyOn L (K₀ ∩ (L : Set E)) hKL J Jν
    (hJ.2.1.continuousOn.mono hKLO) hinj (fun x hx => hL x (hKLO hx) hx.2) hunif
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  have hsm : ∀ ν ≥ N₀, ContDiffOn ℝ ∞ (u ν) D := fun ν hν =>
    contDiffOn_halfDisk_of_isJHolomorphicOn (Jν ν) O (hJν ν) L (u ν) (hu ν) (hhol ν)
      (fun z hz => hK₀O (hmaps ν hz)) (hbdry ν)
      (fun z hz h0 => hN₀ ν hν _ ⟨hmaps ν hz, hbdry ν z hz h0⟩)
  obtain ⟨N, hN⟩ := exists_bounded_iteratedFDerivWithin_halfDisk_of_contDiffOn J Jν O K₀ hJ hJν
    hconv L hL hK₀ hK₀O u N₀ hu hhol hmaps hbdry hC hsm
  refine ⟨max N₀ N, fun ν hν => hsm ν (le_of_max_le_left hν), fun r hr m => ?_⟩
  obtain ⟨M, hM⟩ := hN r hr m
  exact ⟨M, fun ν hν => hM ν (le_of_max_le_right hν)⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (Jν : ℕ → E → E →L[ℝ] E)
    (O K₀ : Set E) (hJ : JHolomorphic.IsAlmostComplexOn J O)
    (hJν : ∀ ν, JHolomorphic.IsAlmostComplexOn (Jν ν) O)
    (hconv : JHolomorphic.TendstoCInftyLocOn Jν J O) (L : Submodule ℝ E)
    (hL : ∀ x ∈ O, x ∈ L → IsCompl L (L.map (J x : E →ₗ[ℝ] E)))
    (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (u : ℕ → ℂ → E) :
    let D : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im}
    let D₀ : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}
    (∀ ν, ContDiffOn ℝ 1 (u ν) D) → (∀ ν, JHolomorphic.IsJHolomorphicOn (Jν ν) D₀ (u ν)) →
    (∀ ν, Set.MapsTo (u ν) D K₀) → (∀ ν, ∀ z ∈ D, z.im = 0 → u ν z ∈ L) →
    (∃ C : ℝ, ∀ ν, ∀ z ∈ D₀, ‖fderiv ℝ (u ν) z‖ ≤ C) →
    ∃ N : ℕ, (∀ ν ≥ N, ContDiffOn ℝ ∞ (u ν) D) ∧
      ∀ r < 1, ∀ m : ℕ, ∃ M : ℝ, ∀ ν ≥ N, ∀ z ∈ D, ‖z‖ ≤ r →
        ‖iteratedFDerivWithin ℝ m (u ν) D z‖ ≤ M :=
  exists_bounded_iteratedFDerivWithin_halfDisk_aux J Jν O K₀ hJ hJν hconv L hL hK₀ hK₀O u
