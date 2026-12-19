-- Prove2me | solution 1 for CVQKD.Discrete.output_integral
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:04:51.572242+00:00
-- url     : https://prove2.me/submissions/43ad3b30-7852-45d1-9c0d-4f77e023a6c5

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_19.hex_93.Def_CVQKD_Discrete_Protocol_FlagMass
import Definitions.hex_51.hex_12.Def_CVQKD_Discrete_Protocol_Flags
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_fe.hex_99.Thm_CVQKD_Discrete_measurable_output
import Theorems.hex_c5.hex_b0.Thm_CVQKD_Discrete_output_pos
import Theorems.hex_59.hex_34.Thm_CVQKD_Discrete_output_trace

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
open CVQKD.Energy CVQKD.TraceClass.HermitianTC TopologicalSpace
variable {l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype J]
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 160000

theorem solution (D : Instrument H J E) (U : J → ModeUnitary n)
    (ψ : Joint n H) (hi : Integrable (retainedDensity T L D.map U ψ)) :
    Integrable (outputField T L D U ψ) (sampleMeasure n m) ∧
      (∫ z, realTrace (outputField T L D U ψ z) ∂sampleMeasure n m) =
        retainedMass T L D.map U ψ := by
  let f := fun z => realTrace (outputField T L D U ψ z)
  have hn (z) : 0 ≤ f z := (output_pos T L D U ψ z).trace_nonneg
  have hm : StronglyMeasurable f :=
    (traceCLM (H := E)).continuous.comp_stronglyMeasurable (measurable_output T L D U ψ)
  have hp (y : Outcome n) : 0 ≤ retainedDensity T L D.map U ψ y := by
    rw [← output_trace]
    exact Finset.sum_nonneg (fun _ _ => hn _)
  have h : (∫⁻ z, ENNReal.ofReal (f z) ∂sampleMeasure n m) =
      ENNReal.ofReal (retainedMass T L D.map U ψ) := by
    rw [sampleMeasure,lintegral_smul_measure,smul_eq_mul,
      lintegral_prod _ hm.measurable.ennreal_ofReal.aemeasurable, retainedMass,
      ENNReal.ofReal_mul (by positivity),ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall hp)]
    congr 1
    apply lintegral_congr
    intro y
    rw [lintegral_count,tsum_fintype,← output_trace, ENNReal.ofReal_sum_of_nonneg
      (fun r _ => hn (y,r))]
  have hf : Integrable f (sampleMeasure n m) :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall hn)).mpr (h.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall hn)] at h
  exact ⟨hf.mono' (measurable_output T L D U ψ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => (output_pos T L D U ψ z).traceNorm_eq.le),
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hn)
      (mul_nonneg (by positivity) (integral_nonneg hp))).mp h⟩
