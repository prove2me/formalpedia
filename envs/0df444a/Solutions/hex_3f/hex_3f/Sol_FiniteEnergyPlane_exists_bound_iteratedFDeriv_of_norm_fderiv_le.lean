-- Prove2me | solution 1 for FiniteEnergyPlane.exists_bound_iteratedFDeriv_of_norm_fderiv_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-10T09:31:11.339992+00:00
-- url     : https://prove2.me/submissions/4c9ca8cf-8906-4de1-89fa-da4f4c9b5514

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Analysis.Calculus.Deriv.Basic
import Theorems.hex_c9.hex_e6.Thm_JHolomorphic_exists_subseq_tendstoCInftyLocOn



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem exists_bound_iteratedFDeriv_of_norm_fderiv_le_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O K₀ : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (C : ℝ)
    (K : Set ℂ) (hK : IsCompact K) (hKb : K ⊆ ball 0 1) (m : ℕ) :
    ∃ M : ℝ, ∀ u : ℂ → E, ContDiffOn ℝ 1 u (ball 0 1) →
      JHolomorphic.IsJHolomorphicOn J (ball 0 1) u → Set.MapsTo u (ball 0 1) K₀ →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ u z‖ ≤ C) → ∀ z ∈ K, ‖iteratedFDeriv ℝ m u z‖ ≤ M := by
  by_contra hcon
  push Not at hcon
  choose u hu hhol hmaps hC z hz hlt using fun n : ℕ => hcon (n : ℝ)
  obtain ⟨φ, hφ, v, hv, -, -, hlim⟩ := JHolomorphic.exists_subseq_tendstoCInftyLocOn J (fun _ => J)
    O K₀ hJ (fun _ => hJ)
    (fun K _ _ m => by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact Eventually.of_forall fun _ x _ => by rw [dist_self]; exact hε)
    hK₀ hK₀O u hu hhol hmaps C hC
  have hvc : ContinuousOn (iteratedFDeriv ℝ m v) K := by
    have h := hv.continuousOn_iteratedFDerivWithin (m := m)
      (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)) isOpen_ball.uniqueDiffOn
    exact (h.mono hKb).congr fun x hx =>
      (iteratedFDerivWithin_of_isOpen m isOpen_ball (hKb hx)).symm
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hvc
  have h1 := (Metric.tendstoUniformlyOn_iff.1 (hlim K hKb hK m)) 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_ge (B + 1)
  obtain ⟨k, hk, hkn⟩ := (h1.and (eventually_ge_atTop n)).exists
  have h2 := hk (z (φ k)) (hz _)
  have h3 := hB (z (φ k)) (hz _)
  have h4 := hlt (φ k)
  have h5 : (n : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hkn.trans (hφ.id_le k)
  rw [dist_comm, dist_eq_norm] at h2
  have h6 := norm_sub_norm_le (iteratedFDeriv ℝ m (u (φ k)) (z (φ k)))
    (iteratedFDeriv ℝ m v (z (φ k)))
  linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E → E →L[ℝ] E) (O K₀ : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J O) (hK₀ : IsCompact K₀) (hK₀O : K₀ ⊆ O) (C : ℝ)
    (K : Set ℂ) (hK : IsCompact K) (hKb : K ⊆ ball 0 1) (m : ℕ) :
    ∃ M : ℝ, ∀ u : ℂ → E, ContDiffOn ℝ 1 u (ball 0 1) →
      JHolomorphic.IsJHolomorphicOn J (ball 0 1) u → Set.MapsTo u (ball 0 1) K₀ →
      (∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ u z‖ ≤ C) → ∀ z ∈ K, ‖iteratedFDeriv ℝ m u z‖ ≤ M :=
  exists_bound_iteratedFDeriv_of_norm_fderiv_le_aux J O K₀ hJ hK₀ hK₀O C K hK hKb m
