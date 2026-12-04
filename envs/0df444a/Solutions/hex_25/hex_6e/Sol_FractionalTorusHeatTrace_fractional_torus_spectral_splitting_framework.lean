-- Prove2me | solution 1 for FractionalTorusHeatTrace.fractional_torus_spectral_splitting_framework
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-03T18:07:26.6656+00:00
-- url     : https://prove2.me/submissions/e6de639d-0594-4ed4-9957-338765863809

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence
import Theorems.hex_1a.hex_a8.Thm_FractionalTorusHeatTrace_exists_unique_stableSubordinatorMeasure
import Theorems.hex_de.hex_b3.Thm_FractionalTorusHeatTrace_fractionalHeatTrace_subordination
import Theorems.hex_bd.hex_bd.Thm_FractionalTorusHeatTrace_scale_split_dual_trace_identity
import Theorems.hex_6e.hex_64.Thm_FractionalTorusHeatTrace_optimal_scale_split_nonasymptotic_bound
import Theorems.hex_02.hex_08.Thm_FractionalTorusHeatTrace_epstein_zeta_convergent_regimes
import Theorems.hex_46.hex_3d.Thm_FractionalTorusHeatTrace_gevrey_divergence_and_geodesic_remainder
import Theorems.hex_d1.hex_0e.Thm_FractionalTorusHeatTrace_time_fractional_mittag_leffler_scale_split

set_option autoImplicit false

open MeasureTheory

namespace FractionalTorusHeatTrace

theorem fractional_torus_spectral_splitting_framework_proof
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    (∀ α : ℝ, 0 < α → α < 2 →
      ∃! μ : Measure ℝ, IsStableSubordinatorMeasure α μ) ∧
    (∀ (α : ℝ), 0 < α → α < 2 → ∀ (μ : Measure ℝ), IsStableSubordinatorMeasure α μ →
      ∀ (t : ℝ), 0 < t →
        fractionalHeatTrace Λ α t =
          ∫ u in Set.Ioi 0, classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) ∂μ ∧
        (∀ u₀ : ℝ, 0 < u₀ →
          fractionalHeatTrace Λ α t =
            (∫ u in Set.Ioo 0 u₀,
              torusCovolume Λ * (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
                (1 + dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)) ∂μ) +
            (∫ u in Set.Ici u₀,
              classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) ∂μ)) ∧
        (let u₀ := optimalScaleCutoff Λ α t
         let lΛ := shortestNonzeroLength Λ
         let lDual := shortestNonzeroLength (dualLattice Λ)
         |fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t| ≤
           (torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2) *
               spatialPeakFactor d Λ * spatialGaussianFactor Λ +
             spectralGaussianFactor Λ *
               min 1 (2 * (4 * Real.pi * lDual / lΛ) ^ (α / 2) * t)) *
             Real.exp (-Real.pi * lΛ * lDual) +
           (1 + torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2)) *
             min 1 (2 * (4 * Real.pi * lDual / lΛ) ^ (α / 2) * t))) ∧
    (∀ α : ℝ, 0 < α → α < 1 →
      (∀ z : ℝ, Summable (fun m : ℕ => epsteinExpansionCoeff d Λ α (m + 1) * z ^ (m + 1))) ∧
      (∀ t : ℝ, 0 < t →
        HasSum (fun m : ℕ => epsteinExpansionCoeff d Λ α (m + 1) * t ^ (m + 1))
          (fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t))) ∧
    ((∀ t : ℝ, |t| < shortestNonzeroLength Λ →
        Summable (fun m : ℕ => epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1))) ∧
     (∀ t : ℝ, 0 < t → t < shortestNonzeroLength Λ →
        HasSum (fun m : ℕ => epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1))
          (fractionalHeatTrace Λ 1 t - weylLeadingTerm d Λ 1 t)) ∧
     (∀ t : ℝ, shortestNonzeroLength Λ < |t| →
        ¬ Summable (fun m : ℕ => epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1)))) ∧
    (∀ α : ℝ, 1 < α → α < 2 →
      (∀ t : ℝ, t ≠ 0 →
        ¬ Summable (fun m : ℕ => epsteinExpansionCoeff d Λ α (m + 1) * t ^ (m + 1))) ∧
      (∃ C₁ A : ℝ, 0 < C₁ ∧ 0 < A ∧ ∀ (M : ℕ) (t : ℝ), 0 < t →
        |fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t -
          ∑ m ∈ Finset.Icc 1 M, epsteinExpansionCoeff d Λ α m * t ^ m| ≤
          C₁ * A ^ (M + 1) * ((M + 1).factorial : ℝ) ^ (α - 1) *
            (t / shortestNonzeroLength Λ ^ α) ^ (M + 1)) ∧
      (∃ C₂ c_geo t₀ : ℝ, 0 < C₂ ∧ 0 < c_geo ∧ 0 < t₀ ∧ ∀ t ∈ Set.Ioo 0 t₀, ∃ M : ℕ,
        |fractionalHeatTrace Λ α t - weylLeadingTerm d Λ α t -
          ∑ m ∈ Finset.Icc 1 M, epsteinExpansionCoeff d Λ α m * t ^ m| ≤
          C₂ * Real.exp (-c_geo * (shortestNonzeroLength Λ ^ α / t) ^ (1 / (α - 1))))) ∧
    (∀ (α β : ℝ), 0 < α → α ≤ 2 → 0 < β → β < 1 →
      let K := Nat.floor ((d : ℝ) / α)
      (∀ t : ℝ, 0 < t →
        Summable (fun k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
          |mittagLefflerSubtractedTerm β α t K ‖(k : EuclideanSpace ℝ (Fin d))‖|)) ∧
      (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
        (∀ t : ℝ, 0 < t →
          ∑' k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 },
            |mittagLefflerSubtractedTerm β α t K ‖(k : EuclideanSpace ℝ (Fin d))‖| ≤
            C₁ * t ^ (-β * ((K : ℝ) + 1)) * epsteinZeta (dualLattice Λ) (α * ((K : ℝ) + 1))) ∧
        (∀ (t r₀ : ℝ), 0 < t → 0 < r₀ →
          |mittagLefflerSubtractedTrace Λ α β t| ≤
            C₂ * (r₀ ^ (K + 1 : ℕ) + t ^ (-β * ((d : ℝ) / α)) * r₀ ^ ((K : ℝ) + 1 - (d : ℝ) / α)) +
            ∫ r in Set.Ici r₀,
              |mainardiWrightRemainder β K r| * (fractionalHeatTrace Λ α (r * t ^ β) - 1) ∂volume))) := by
  obtain ⟨h7_entire, h7_crit⟩ := epstein_zeta_convergent_regimes d hd Λ
  refine ⟨?_, ?_, h7_entire, h7_crit, ?_, ?_⟩
  · exact fun α hα0 hα2 => exists_unique_stableSubordinatorMeasure α hα0 hα2
  · intro α hα0 hα2 μ hμ t ht
    refine ⟨?_, ?_, ?_⟩
    · exact (fractionalHeatTrace_subordination d hd Λ α hα0 hα2 μ hμ t ht).2.2
    · exact fun u₀ hu₀ =>
        (scale_split_dual_trace_identity d hd Λ α hα0 hα2 μ hμ t ht u₀ hu₀).2.2.2
    · exact (optimal_scale_split_nonasymptotic_bound d hd Λ α hα0 hα2 μ hμ t ht).2.2.2.2.2.2
  · exact fun α hα1 hα2 =>
      (gevrey_divergence_and_geodesic_remainder d hd Λ α hα1 hα2).2.2
  · intro α β hα0 hα2 hβ0 hβ1
    obtain ⟨h9_sum, _, h9_bounds⟩ :=
      time_fractional_mittag_leffler_scale_split d hd Λ α β hα0 hα2 hβ0 hβ1
    exact ⟨h9_sum, h9_bounds⟩

end FractionalTorusHeatTrace

open MeasureTheory

theorem solution
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    (∀ α : ℝ, 0 < α → α < 2 →
      ∃! μ : Measure ℝ, FractionalTorusHeatTrace.IsStableSubordinatorMeasure α μ) ∧
    (∀ (α : ℝ), 0 < α → α < 2 →
      ∀ (μ : Measure ℝ), FractionalTorusHeatTrace.IsStableSubordinatorMeasure α μ →
      ∀ (t : ℝ), 0 < t →
        FractionalTorusHeatTrace.fractionalHeatTrace Λ α t =
          ∫ u in Set.Ioi 0, FractionalTorusHeatTrace.classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) ∂μ ∧
        (∀ u₀ : ℝ, 0 < u₀ →
          FractionalTorusHeatTrace.fractionalHeatTrace Λ α t =
            (∫ u in Set.Ioo 0 u₀,
              FractionalTorusHeatTrace.torusCovolume Λ *
                (4 * Real.pi * t ^ ((2 : ℝ) / α) * u) ^ (-(d : ℝ) / 2) *
                (1 + FractionalTorusHeatTrace.dualSpatialNonzeroSum Λ (t ^ ((2 : ℝ) / α) * u)) ∂μ) +
            (∫ u in Set.Ici u₀,
              FractionalTorusHeatTrace.classicalThetaTrace Λ (t ^ ((2 : ℝ) / α) * u) ∂μ)) ∧
        (let u₀ := FractionalTorusHeatTrace.optimalScaleCutoff Λ α t
         let lΛ := FractionalTorusHeatTrace.shortestNonzeroLength Λ
         let lDual := FractionalTorusHeatTrace.shortestNonzeroLength (FractionalTorusHeatTrace.dualLattice Λ)
         |FractionalTorusHeatTrace.fractionalHeatTrace Λ α t -
            FractionalTorusHeatTrace.weylLeadingTerm d Λ α t| ≤
           (FractionalTorusHeatTrace.torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2) *
               FractionalTorusHeatTrace.spatialPeakFactor d Λ *
               FractionalTorusHeatTrace.spatialGaussianFactor Λ +
             FractionalTorusHeatTrace.spectralGaussianFactor Λ *
               min 1 (2 * (4 * Real.pi * lDual / lΛ) ^ (α / 2) * t)) *
             Real.exp (-Real.pi * lΛ * lDual) +
           (1 + FractionalTorusHeatTrace.torusCovolume Λ * (lDual / lΛ) ^ ((d : ℝ) / 2)) *
             min 1 (2 * (4 * Real.pi * lDual / lΛ) ^ (α / 2) * t))) ∧
    (∀ α : ℝ, 0 < α → α < 1 →
      (∀ z : ℝ, Summable (fun m : ℕ =>
        FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ α (m + 1) * z ^ (m + 1))) ∧
      (∀ t : ℝ, 0 < t →
        HasSum (fun m : ℕ =>
          FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ α (m + 1) * t ^ (m + 1))
          (FractionalTorusHeatTrace.fractionalHeatTrace Λ α t -
            FractionalTorusHeatTrace.weylLeadingTerm d Λ α t))) ∧
    ((∀ t : ℝ, |t| < FractionalTorusHeatTrace.shortestNonzeroLength Λ →
        Summable (fun m : ℕ =>
          FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1))) ∧
     (∀ t : ℝ, 0 < t → t < FractionalTorusHeatTrace.shortestNonzeroLength Λ →
        HasSum (fun m : ℕ =>
          FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1))
          (FractionalTorusHeatTrace.fractionalHeatTrace Λ 1 t -
            FractionalTorusHeatTrace.weylLeadingTerm d Λ 1 t)) ∧
     (∀ t : ℝ, FractionalTorusHeatTrace.shortestNonzeroLength Λ < |t| →
        ¬ Summable (fun m : ℕ =>
          FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1)))) ∧
    (∀ α : ℝ, 1 < α → α < 2 →
      (∀ t : ℝ, t ≠ 0 →
        ¬ Summable (fun m : ℕ =>
          FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ α (m + 1) * t ^ (m + 1))) ∧
      (∃ C₁ A : ℝ, 0 < C₁ ∧ 0 < A ∧ ∀ (M : ℕ) (t : ℝ), 0 < t →
        |FractionalTorusHeatTrace.fractionalHeatTrace Λ α t -
          FractionalTorusHeatTrace.weylLeadingTerm d Λ α t -
          ∑ m ∈ Finset.Icc 1 M, FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ α m * t ^ m| ≤
          C₁ * A ^ (M + 1) * ((M + 1).factorial : ℝ) ^ (α - 1) *
            (t / FractionalTorusHeatTrace.shortestNonzeroLength Λ ^ α) ^ (M + 1)) ∧
      (∃ C₂ c_geo t₀ : ℝ, 0 < C₂ ∧ 0 < c_geo ∧ 0 < t₀ ∧ ∀ t ∈ Set.Ioo 0 t₀, ∃ M : ℕ,
        |FractionalTorusHeatTrace.fractionalHeatTrace Λ α t -
          FractionalTorusHeatTrace.weylLeadingTerm d Λ α t -
          ∑ m ∈ Finset.Icc 1 M, FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ α m * t ^ m| ≤
          C₂ * Real.exp
            (-c_geo * (FractionalTorusHeatTrace.shortestNonzeroLength Λ ^ α / t) ^
              (1 / (α - 1))))) ∧
    (∀ (α β : ℝ), 0 < α → α ≤ 2 → 0 < β → β < 1 →
      let K := Nat.floor ((d : ℝ) / α)
      (∀ t : ℝ, 0 < t →
        Summable (fun k : { k : FractionalTorusHeatTrace.dualLattice Λ //
            (k : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
          |FractionalTorusHeatTrace.mittagLefflerSubtractedTerm β α t K
            ‖(k : EuclideanSpace ℝ (Fin d))‖|)) ∧
      (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
        (∀ t : ℝ, 0 < t →
          ∑' k : { k : FractionalTorusHeatTrace.dualLattice Λ //
              (k : EuclideanSpace ℝ (Fin d)) ≠ 0 },
            |FractionalTorusHeatTrace.mittagLefflerSubtractedTerm β α t K
              ‖(k : EuclideanSpace ℝ (Fin d))‖| ≤
            C₁ * t ^ (-β * ((K : ℝ) + 1)) *
              FractionalTorusHeatTrace.epsteinZeta
                (FractionalTorusHeatTrace.dualLattice Λ) (α * ((K : ℝ) + 1))) ∧
        (∀ (t r₀ : ℝ), 0 < t → 0 < r₀ →
          |FractionalTorusHeatTrace.mittagLefflerSubtractedTrace Λ α β t| ≤
            C₂ * (r₀ ^ (K + 1 : ℕ) +
              t ^ (-β * ((d : ℝ) / α)) * r₀ ^ ((K : ℝ) + 1 - (d : ℝ) / α)) +
            ∫ r in Set.Ici r₀,
              |FractionalTorusHeatTrace.mainardiWrightRemainder β K r| *
                (FractionalTorusHeatTrace.fractionalHeatTrace Λ α (r * t ^ β) - 1) ∂volume))) := by
  exact FractionalTorusHeatTrace.fractional_torus_spectral_splitting_framework_proof d hd Λ