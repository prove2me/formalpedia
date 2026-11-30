-- Prove2me | solution 1 for PolyakJuditsky.Averaging.averaged_sa_asymptotic_normality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:14:46.240292+00:00
-- url     : https://prove2.me/submissions/8a5f41dc-d13f-45ae-a979-d20f8cc1a3d6

import Theorems.hex_6b.hex_3d.Thm_PolyakJuditsky_Averaging_iterate_tendsto_ae
import Theorems.hex_3b.hex_83.Thm_PolyakJuditsky_Averaging_linearized_average_close
import Theorems.hex_e7.hex_91.Thm_PolyakJuditsky_Averaging_linear_sa_asymptotic_normality
import Theorems.hex_cf.hex_08.Thm_PolyakJuditsky_Averaging_noise_linear_assumptions
open MeasureTheory ProbabilityTheory Filter Topology
namespace PJMainAux
open PolyakJuditsky.Averaging
theorem detIterate_measurable {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (x₀ : EuclideanSpace ℝ (Fin N)) (γ : ℕ → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hR : Continuous R)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (hξ : ∀ t, Measurable (ξ t)) :
    ∀ t, Measurable (saIterate x₀ γ R ξ t) := by
  intro t
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have h : saIterate x₀ γ R ξ (t + 1) =
        fun ω => saIterate x₀ γ R ξ t ω - γ (t + 1) • (R (saIterate x₀ γ R ξ t ω) + ξ (t + 1) ω) := by
      funext ω; rfl
    rw [h]
    have h1 : Measurable fun ω => R (saIterate x₀ γ R ξ t ω) + ξ (t + 1) ω :=
      (hR.measurable.comp ih).add (hξ (t + 1))
    exact ih.sub (h1.const_smul (γ (t + 1)))
theorem saAverage_measurable {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (x₀ : EuclideanSpace ℝ (Fin N)) (γ : ℕ → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hR : Continuous R)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (hξ : ∀ t, Measurable (ξ t)) (t : ℕ) :
    Measurable (saAverage x₀ γ R ξ t) := by
  have h : saAverage x₀ γ R ξ t = fun ω => (t : ℝ)⁻¹ • ∑ i ∈ Finset.range t, saIterate x₀ γ R ξ i ω := by
    funext ω; rfl
  rw [h]
  have h1 : Measurable fun ω => ∑ i ∈ Finset.range t, saIterate x₀ γ R ξ i ω :=
    Finset.measurable_fun_sum _ (fun i _ => detIterate_measurable x₀ γ R hR ξ hξ i)
  exact h1.const_smul ((t : ℝ)⁻¹)
theorem saAverage_eq {N : ℕ} {Ω : Type*}
    (x₀ : EuclideanSpace ℝ (Fin N)) (γ : ℕ → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (t : ℕ) (ω : Ω) :
    saAverage x₀ γ R ξ t ω = (t : ℝ)⁻¹ • ∑ i ∈ Finset.range t, saIterate x₀ γ R ξ i ω := rfl
end PJMainAux
open PolyakJuditsky.Averaging PJMainAux in
theorem solution {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (x₀ xstar : EuclideanSpace ℝ (Fin N)) (γ : ℕ → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (ξ ξ0 : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (V : EuclideanSpace ℝ (Fin N) → ℝ)
    (G S : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ)
    (hR : Continuous R) (h31 : LyapunovAssumption R xstar V)
    (h32 : LinearizationAssumption R xstar G lam)
    (h33 : NoiseAssumption P ℱ x₀ γ R ξ ξ0 xstar S) (h34 : StepAssumption γ lam) :
    (∀ᵐ ω ∂P, Tendsto (fun t => saAverage x₀ γ R ξ t ω) atTop (𝓝 xstar)) ∧
    TendstoInDistribution
      (fun (t : ℕ) (ω : Ω) => Real.sqrt t • (saAverage x₀ γ R ξ t ω - xstar))
      atTop id (fun _ => P) (multivariateGaussian 0 (G⁻¹ * S * (G⁻¹).transpose)) := by
  have hconv := iterate_tendsto_ae P ℱ x₀ xstar γ R ξ ξ0 V G S lam hR h31 h32 h33 h34
  have hclose := linearized_average_close P ℱ x₀ xstar γ R ξ ξ0 V G S lam hR h31 h32 h33 h34
  have hlinN : LinearNoiseAssumptions P ℱ ξ S :=
    noise_linear_assumptions P ℱ x₀ xstar γ R ξ ξ0 S h33 hconv
  have hγ4 : StepCondition4 γ := ⟨h34.1, h34.2.2.2.1, h34.2.1⟩
  have hξm : ∀ t, Measurable (ξ t) := fun t => (h33.adapted t).mono (ℱ.le t) le_rfl
  refine ⟨?_, ?_⟩
  · filter_upwards [hconv] with ω hω
    have h := hω.cesaro_smul
    simp only [saAverage_eq]
    exact h
  · have hlin := linear_sa_asymptotic_normality P ℱ G 0 (x₀ - xstar) 0 γ ξ S h32.2.2.2 hγ4 hlinN
      (map_zero _)
    have hfun : (fun x => matApply G x - (0 : EuclideanSpace ℝ (Fin N))) = matApply G := by
      funext x; exact sub_zero _
    rw [hfun] at hlin
    simp only [sub_zero] at hlin
    have hGc : Continuous (matApply G) := by
      unfold matApply; exact (Matrix.toEuclideanLin G).continuous_of_finiteDimensional
    have hYm : ∀ t : ℕ, Measurable (fun ω => Real.sqrt (t : ℝ) • (saAverage x₀ γ R ξ t ω - xstar)) :=
      fun t => ((saAverage_measurable x₀ γ R hR ξ hξm t).sub (measurable_const (a := xstar))).const_smul (Real.sqrt (t : ℝ))
    have hXm : ∀ t : ℕ, Measurable (fun ω => Real.sqrt (t : ℝ) • saAverage (x₀ - xstar) γ (matApply G) ξ t ω) :=
      fun t => (saAverage_measurable (x₀ - xstar) γ _ hGc ξ hξm t).const_smul (Real.sqrt (t : ℝ))
    refine tendstoInDistribution_of_tendstoInMeasure_sub
      (X := fun (t : ℕ) ω => Real.sqrt (t : ℝ) • saAverage (x₀ - xstar) γ (matApply G) ξ t ω)
      (fun (t : ℕ) ω => Real.sqrt (t : ℝ) • (saAverage x₀ γ R ξ t ω - xstar)) id hlin ?_
      (fun t => (hYm t).aemeasurable)
    refine tendstoInMeasure_of_tendsto_ae (fun t => ((hYm t).sub (hXm t)).aestronglyMeasurable) ?_
    filter_upwards [hclose] with ω hω
    have := hω.neg
    rw [neg_zero] at this
    refine this.congr (fun t => ?_)
    simp only [Pi.sub_apply, smul_sub]
    abel
