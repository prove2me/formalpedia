-- Prove2me | solution 1 for CVQKD.Operator.integral_omitted_normalizedSector_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:08.792661+00:00
-- url     : https://prove2.me/submissions/a2ae0a7a-0c4b-4781-86c5-dba634f415fc

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_fa.hex_63.Def_CVQKD_Operator_ColumnRadial
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_87.hex_73.Def_CVQKD_Operator_RadialMass
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_91.hex_a6.Def_CVQKD_Operator_RadialSpectrum
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_0b.hex_6d.Thm_CVQKD_Gaussian_radialOmittedIntegral_eq_radialTail
import Theorems.hex_04.hex_48.Thm_CVQKD_Gaussian_radialSectorDensity_bounds
import Theorems.hex_f8.hex_b9.Thm_CVQKD_Gaussian_radialTail_integrable_nonneg
import Theorems.hex_a0.hex_61.Thm_CVQKD_Operator_degreeProbability_symmetric
import Theorems.hex_06.hex_32.Thm_CVQKD_Operator_lintegral_manuscriptMeasure_singularSquares
import Theorems.hex_b2.hex_db.Thm_CVQKD_Operator_measurableSet_truncatedDomain
import Theorems.hex_95.hex_af.Thm_CVQKD_Operator_truncatedDomain_iff_singularSquares
import Theorems.hex_94.hex_20.Thm_CVQKD_Resolution_normalizedSector_norm_sq

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

private theorem lintegral_omitted_singularSquares (n : ℕ) (η : ℝ)
    (F : ℝ → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F))
    (hsym : ∀ x y, F x y = F y x) :
    (∫⁻ A in (truncatedDomain η)ᶜ,
      F (singularSquareX A) (singularSquareY A) ∂manuscriptMeasure n) =
      ∫⁻ p in Gaussian.omittedRegion η,
        ENNReal.ofReal (Gaussian.radialDensity n p.1 p.2) * F p.1 p.2
          ∂(volume.prod volume) := by
  let t : Set (ℝ × ℝ) := {p | η < p.1 ∨ η < p.2}
  have htm : MeasurableSet t :=
    (measurableSet_lt measurable_const measurable_fst).union
      (measurableSet_lt measurable_const measurable_snd)
  let G := fun x y => t.indicator (Function.uncurry F) (x,y)
  have hm : Measurable (Function.uncurry G) := hF.indicator htm
  have hs : ∀ x y, G x y = G y x := by
    intro x y
    simp only [G, t, indicator, mem_ofPred_eq, Function.uncurry_apply_pair]
    simp only [or_comm, hsym x y]
  rw [← lintegral_indicator (measurableSet_truncatedDomain η).compl]
  calc
    _ = ∫⁻ A, G (singularSquareX A) (singularSquareY A) ∂manuscriptMeasure n := by
      apply lintegral_congr
      intro A
      simp only [G, t, indicator, mem_compl_iff, truncatedDomain_iff_singularSquares,
        not_and_or, not_le, mem_ofPred_eq, Function.uncurry_apply_pair]
    _ = _ := by
      rw [lintegral_manuscriptMeasure_singularSquares n G hm hs]
      calc
        _ = ∫⁻ p in Gaussian.unitSquare, t.indicator
            (fun p => ENNReal.ofReal (Gaussian.radialDensity n p.1 p.2)*F p.1 p.2) p
              ∂(volume.prod volume) := by
          apply lintegral_congr
          intro p
          simp [G, t, indicator]
        _ = _ := by
          rw [lintegral_indicator htm, Measure.restrict_restrict htm]
          have he : t ∩ Gaussian.unitSquare = Gaussian.omittedRegion η := by
            ext p; simp only [t, Gaussian.omittedRegion, mem_inter_iff, mem_ofPred_eq, and_comm]
          rw [he]

/-- The omitted-domain trace-density identity for the actual normalized
physical sector, including all boundary and singular-parameter cases. -/
private theorem lintegral_omitted_normalizedSector_norm_sq {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (η : ℝ) :
    (∫⁻ A in (truncatedDomain η)ᶜ, ENNReal.ofReal (‖normalizedSector n k A‖^2)
      ∂manuscriptMeasure n) = ENNReal.ofReal (Gaussian.radialOmittedIntegral n k η) := by
  let F := fun x y => ENNReal.ofReal (Gaussian.degreeProbability n k x y)
  have hm : Measurable (Function.uncurry F) := by
    unfold F Gaussian.degreeProbability
    fun_prop
  have hs : ∀ x y, F x y = F y x := fun x y =>
    congrArg ENNReal.ofReal (degreeProbability_symmetric n k x y)
  have he : (∫⁻ A in (truncatedDomain η)ᶜ, ENNReal.ofReal (‖normalizedSector n k A‖^2)
      ∂manuscriptMeasure n) =
      ∫⁻ A in (truncatedDomain η)ᶜ, F (singularSquareX A) (singularSquareY A)
        ∂manuscriptMeasure n := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (ae_matrixBall_manuscriptMeasure n)] with A hA
    rw [normalizedSector_norm_sq n (by omega) A hA k]
  rw [he, lintegral_omitted_singularSquares n η F hm hs]
  have hint := (Gaussian.radialTail_integrable_nonneg hn k η).1
  have hnon : 0 ≤ᵐ[(volume.prod volume).restrict (Gaussian.omittedRegion η)]
      Gaussian.radialSectorDensity n k := by
    have hset : MeasurableSet (Gaussian.omittedRegion η) := by
      unfold Gaussian.omittedRegion Gaussian.unitSquare
      measurability
    filter_upwards [ae_restrict_mem hset] with p hp
    exact (Gaussian.radialSectorDensity_bounds hn k hp.1).1
  rw [Gaussian.radialOmittedIntegral_eq_radialTail, Gaussian.radialTail,
    ofReal_integral_eq_lintegral_ofReal hint hnon]
  apply lintegral_congr
  intro p
  dsimp only [F, Gaussian.radialSectorDensity]
  rw [← ENNReal.ofReal_mul (radialDensity_nonneg hn p.1 p.2), mul_comm]

private theorem integrableOn_omitted_normalizedSector_norm_sq {n : ℕ} (hn : 4 ≤ n)
    (k : ℕ) (η : ℝ) :
    IntegrableOn (fun A => ‖normalizedSector n k A‖^2) (truncatedDomain η)ᶜ (manuscriptMeasure n) := by
  refine ⟨(continuous_normalizedSector n k).norm.pow 2 |>.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs, abs_sq]
  rw [lintegral_omitted_normalizedSector_norm_sq hn k η]
  exact ENNReal.ofReal_lt_top
end CVQKD.Operator
end

set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (η : ℝ) :
    (∫ A in (truncatedDomain η)ᶜ, ‖normalizedSector n k A‖^2 ∂manuscriptMeasure n) =
      Gaussian.radialOmittedIntegral n k η := by
  have hi := integrableOn_omitted_normalizedSector_norm_sq hn k η
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun A => sq_nonneg _))
      hi.aestronglyMeasurable, lintegral_omitted_normalizedSector_norm_sq hn k η,
    ENNReal.toReal_ofReal]
  rw [Gaussian.radialOmittedIntegral_eq_radialTail]
  exact (Gaussian.radialTail_integrable_nonneg hn k η).2
