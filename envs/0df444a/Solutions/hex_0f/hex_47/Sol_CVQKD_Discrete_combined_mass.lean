-- Prove2me | solution 1 for CVQKD.Discrete.combined_mass
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:26:10.979078+00:00
-- url     : https://prove2.me/submissions/ed20560f-a390-4770-8a1b-670598864c68

import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_a7.hex_bd.Thm_CVQKD_Discrete_sum_lower

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

variable (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m) (U : J → ModeUnitary n)

private theorem sample_lower (f : Sample n m → ℝ≥0∞) (hf : AEMeasurable f (sampleMeasure n m)) :
    (∫⁻ z, f z ∂sampleMeasure n m) =
      ENNReal.ofReal ((Real.pi⁻¹)^n) * ∑ r : Words n m, ∫⁻ y, f (y,r) := by
  have hp : ENNReal.ofReal ((Real.pi⁻¹)^n) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hh : AEMeasurable f ((volume : Measure (Outcome n)).prod Measure.count) :=
    ⟨hf.mk f,hf.measurable_mk,(Measure.ae_ennreal_smul_measure_iff hp).mp hf.ae_eq_mk⟩
  rw [sampleMeasure,lintegral_smul_measure,smul_eq_mul,lintegral_prod_symm f hh,
    lintegral_count,tsum_fintype]
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m) (U : J → ModeUnitary n)
omit [CompleteSpace H]

theorem solution [IsProbabilityMeasure μ] {a b : Sample n m → J → H}
    (ha : ∀ j, AEStronglyMeasurable (fun z => a z j) (sampleMeasure n m))
    (hb : ∀ j, AEStronglyMeasurable (fun z => b z j) (sampleMeasure n m))
    (W : J → H →L[ℂ] H) (p : J → Words n m → X → ℝ≥0∞)
    {c t : ℝ} (hc : 0 ≤ c)
    (hx : ∀ j r, (∫⁻ y : Outcome n, mass (W j (a (y,r) j - b (y,r) j))) ≤
        ENNReal.ofReal c * ∫⁻ x, p j r x ∂μ)
    (hp : ∀ᵐ x ∂μ, ∑ j, ∑ r, p j r x ≤ ENNReal.ofReal (Real.pi^n * t)) :
    (∫⁻ z, ∑ j, mass (W j (a z j - b z j)) ∂sampleMeasure n m) ≤ ENNReal.ofReal (c*t) := by
  let f (j : J) (z : Sample n m) := mass (W j (a z j - b z j))
  have hm (j : J) : AEMeasurable (f j) (sampleMeasure n m) :=
    (((W j).continuous.comp_aestronglyMeasurable
      ((ha j).sub (hb j))).norm.pow 2).aemeasurable.ennreal_ofReal
  rw [lintegral_finsetSum' _ (f := f) (fun j _ => hm j)]
  simp_rw [sample_lower _ (hm _)]
  rw [← Finset.mul_sum]
  refine le_trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ =>
    Finset.sum_le_sum fun r _ => hx j r)) ?_
  simp_rw [← Finset.mul_sum]
  have hi : ∑ j, ∑ r, (∫⁻ x, p j r x ∂μ) ≤ ENNReal.ofReal (Real.pi^n * t) := by
    refine le_trans (Finset.sum_le_sum (fun j _ => sum_lower (p j))) ?_
    refine le_trans (sum_lower (fun j x => ∑ r, p j r x)) ?_
    exact (lintegral_mono_ae hp).trans_eq (by simp)
  refine le_trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hi)) ?_
  rw [← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul (by positivity),
    inv_pow]
  exact le_of_eq (congrArg ENNReal.ofReal (by field_simp))
