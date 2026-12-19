-- Prove2me | solution 1 for CVQKD.Operator.integral_truncated_sectorMatrixElement_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:30.268486+00:00
-- url     : https://prove2.me/submissions/37c103b0-72b6-44ca-b9f7-78caa29423ce

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_77.hex_92.Thm_CVQKD_Fock_phase_self_mul_conjTranspose
import Theorems.hex_e1.hex_07.Thm_CVQKD_Resolution_matrixBall_phase_iff
import Theorems.hex_f7.hex_85.Thm_CVQKD_Resolution_normalizingDeterminant_phase
import Theorems.hex_db.hex_e0.Thm_CVQKD_Resolution_parameterMatrix_phase_measurePreserving

noncomputable section

section
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

private theorem truncatedDomain_phase_iff (η : ℝ) (z : ℂ) (hz : ‖z‖ = 1)
    (A : ParameterMatrix) : z • A ∈ truncatedDomain η ↔ A ∈ truncatedDomain η := by
  simp only [truncatedDomain, mem_ofPred_eq, phase_self_mul_conjTranspose A z hz]

private theorem manuscriptMeasure_phase_measurePreserving (n : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    MeasurePreserving (fun A : ParameterMatrix => z • A)
      (manuscriptMeasure n) (manuscriptMeasure n) := by
  let e := parameterMatrixPhaseEquiv z hz
  have he : MeasurableEmbedding (fun A : ParameterMatrix => z • A) :=
    e.toHomeomorph.measurableEmbedding
  have hb : MeasurePreserving (fun A : ParameterMatrix => z • A)
      (volume.restrict matrixBall) (volume.restrict matrixBall) := by
    have h := (parameterMatrix_phase_measurePreserving z hz).restrict_preimage_emb he matrixBall
    have hp : (fun A : ParameterMatrix => z • A) ⁻¹' matrixBall = matrixBall := by
      ext A
      exact matrixBall_phase_iff z hz A
    simpa only [hp] using h
  refine ⟨he.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply he.measurable hs]
  change ((volume.restrict matrixBall).withDensity
      (fun A => ENNReal.ofReal (manuscriptDensity n A)))
        ((fun A : ParameterMatrix => z • A) ⁻¹' s) =
    ((volume.restrict matrixBall).withDensity
      (fun A => ENNReal.ofReal (manuscriptDensity n A))) s
  rw [withDensity_apply _ (hs.preimage he.measurable), withDensity_apply _ hs]
  have h := (hb.restrict_preimage_emb he s).lintegral_comp_emb he
    (fun A => ENNReal.ofReal (manuscriptDensity n A))
  simpa only [manuscriptDensity, CVQKD.Resolution.normalizingDeterminant_phase z hz] using h

private theorem truncatedMeasure_phase_measurePreserving (n : ℕ) (η : ℝ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    MeasurePreserving (fun A : ParameterMatrix => z • A)
      (truncatedMeasure n η) (truncatedMeasure n η) := by
  have h := (manuscriptMeasure_phase_measurePreserving n z hz).restrict_preimage_emb
    (parameterMatrixPhaseEquiv z hz).toHomeomorph.measurableEmbedding (truncatedDomain η)
  have hp : (fun A : ParameterMatrix => z • A) ⁻¹' truncatedDomain η = truncatedDomain η := by
    ext A
    exact truncatedDomain_phase_iff η z hz A
  simpa only [hp, truncatedMeasure] using h

private theorem integral_truncatedMeasure_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (η : ℝ) (z : ℂ) (hz : ‖z‖ = 1) (f : ParameterMatrix → E) :
    (∫ A, f (z • A) ∂truncatedMeasure n η) = ∫ A, f A ∂truncatedMeasure n η :=
  (truncatedMeasure_phase_measurePreserving n η z hz).integral_comp
    (parameterMatrixPhaseEquiv z hz).toHomeomorph.measurableEmbedding f

private theorem normalizedSector_phase (n k : ℕ) (A : ParameterMatrix) (z : ℂ) (hz : ‖z‖ = 1) :
    normalizedSector n k (z • A) = z ^ k • normalizedSector n k A := by
  simp only [normalizedSector, CVQKD.Resolution.normalizingDeterminant_phase z hz,
    coherentSector_phase, smul_comm (Real.sqrt (normalizingDeterminant A) ^ n)]

private theorem sectorMatrixElement_phase (n k l : ℕ) (u v : PhysicalSpace n)
    (A : ParameterMatrix) (z : ℂ) (hz : ‖z‖ = 1) :
    sectorMatrixElement n k l u v (z • A) =
      (conj z ^ l * z ^ k) * sectorMatrixElement n k l u v A := by
  simp only [sectorMatrixElement, normalizedSector_phase n k A z hz,
    normalizedSector_phase n l A z hz, inner_smul_left, inner_smul_right, map_pow]
  ring
end CVQKD.Operator
end

open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (n k l : ℕ) (η : ℝ)
    (hkl : k ≠ l) (u v : PhysicalSpace n) :
    (∫ A, sectorMatrixElement n k l u v A ∂truncatedMeasure n η) = 0 := by
  let I : ℂ := ∫ A, sectorMatrixElement n k l u v A ∂truncatedMeasure n η
  have hi (z : ℂ) (hz : ‖z‖ = 1) : (conj z ^ l * z ^ k) * I = I := by
    have h := integral_truncatedMeasure_phase n η z hz (sectorMatrixElement n k l u v)
    simp_rw [sectorMatrixElement_phase n k l u v _ z hz] at h
    simpa only [integral_const_mul, I] using h
  have hav : Real.circleAverage (fun z : ℂ => conj z ^ l * z ^ k * I) 0 1 = I := by
    calc
      _ = Real.circleAverage (fun _ : ℂ => I) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro z hz
        exact hi z (by simpa only [Metric.mem_sphere, dist_zero_right, abs_one] using hz)
      _ = I := Real.circleAverage_const I 0 1
  have hmul : Real.circleAverage (fun z : ℂ => conj z ^ l * z ^ k * I) 0 1 =
      Real.circleAverage (fun z : ℂ => conj z ^ l * z ^ k) 0 1 * I := by
    simp only [Real.circleAverage_def, intervalIntegral.integral_mul_const, smul_mul_assoc]
  rw [circleAverage_conj_pow_mul_pow, if_neg (Ne.symm hkl), zero_mul] at hmul
  exact hav.symm.trans hmul
