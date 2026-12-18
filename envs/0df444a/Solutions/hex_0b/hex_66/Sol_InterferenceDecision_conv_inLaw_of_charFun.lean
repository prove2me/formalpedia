-- Prove2me | solution 1 for InterferenceDecision.conv_inLaw_of_charFun
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:23:01.879631+00:00
-- url     : https://prove2.me/submissions/04ad6de9-17a7-4425-ba1c-813daca830a7

import Mathlib
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal BoundedContinuousFunction

namespace CONVp
open InterferenceDecision

/-- empirical law of a finite weighted statistic -/
noncomputable def emp {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : Measure ℝ :=
  ∑ ω, ENNReal.ofReal (w ω) • Measure.dirac (f ω)

lemma emp_univ {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) : emp w f Set.univ = 1 := by
  simp only [emp, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => hw0 ω), hw1, ENNReal.ofReal_one]

lemma emp_isProb {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) : IsProbabilityMeasure (emp w f) := ⟨emp_univ w f hw0 hw1⟩

lemma emp_integral {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (h : ℝ → E) :
    ∫ x, h x ∂(emp w f) = ∑ ω, w ω • h (f ω) := by
  unfold emp
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun ω _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw0 ω)]
  · intro ω _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact integrable_dirac (by simp)

lemma emp_charFun {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (t : ℝ) :
    charFun (emp w f) t = ∑ ω, (w ω : ℂ) * Complex.exp (((t * f ω : ℝ) : ℂ) * Complex.I) := by
  rw [charFun_apply_real, emp_integral w f hw0]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Complex.real_smul]; push_cast; ring_nf

/-- a probability measure as an element of `ProbabilityMeasure ℝ` -/
noncomputable def muP (μ : Measure ℝ) [IsProbabilityMeasure μ] : ProbabilityMeasure ℝ :=
  ⟨μ, inferInstance⟩

/-- the empirical probability measures -/
noncomputable def empP {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ) (f : ∀ N, Ω N → ℝ)
    (hw0 : ∀ N ω, 0 ≤ w N ω) (hw1 : ∀ N, ∑ ω, w N ω = 1) (N : ℕ) : ProbabilityMeasure ℝ :=
  ⟨emp (w N) (f N), emp_isProb _ _ (hw0 N) (hw1 N)⟩

lemma convInLaw_iff {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ) (f : ∀ N, Ω N → ℝ)
    (hw0 : ∀ N ω, 0 ≤ w N ω) (hw1 : ∀ N, ∑ ω, w N ω = 1) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ConvInLaw w f μ ↔ Tendsto (empP w f hw0 hw1) atTop (𝓝 (muP μ)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  unfold ConvInLaw
  refine forall_congr' fun h => ?_
  have : ∀ N, ∫ x, h x ∂((empP w f hw0 hw1 N : ProbabilityMeasure ℝ) : Measure ℝ) =
      ∑ ω, w N ω * h (f N ω) := by
    intro N
    show ∫ x, h x ∂(emp (w N) (f N)) = _
    rw [emp_integral _ _ (hw0 N)]; simp [smul_eq_mul]
  simp_rw [this]
  rfl

lemma convInLaw_iff_charFun {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ)
    (f : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (hw1 : ∀ N, ∑ ω, w N ω = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ConvInLaw w f μ ↔ ∀ t : ℝ, Tendsto (fun N => ∑ ω, (w N ω : ℂ) *
      Complex.exp (((t * f N ω : ℝ) : ℂ) * Complex.I)) atTop (𝓝 (charFun μ t)) := by
  rw [convInLaw_iff w f hw0 hw1 μ, ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  refine forall_congr' fun t => ?_
  have : ∀ N, charFun ((empP w f hw0 hw1 N : ProbabilityMeasure ℝ) : Measure ℝ) t =
      ∑ ω, (w N ω : ℂ) * Complex.exp (((t * f N ω : ℝ) : ℂ) * Complex.I) := fun N =>
    emp_charFun _ _ (hw0 N) t
  simp_rw [this]
  rfl

end CONVp

open InterferenceDecision

theorem solution {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ)
    (f : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (hw1 : ∀ N, ∑ ω, w N ω = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : ∀ t : ℝ, Tendsto (fun N => ∑ ω, (w N ω : ℂ) * Complex.exp (((t * f N ω : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 (charFun μ t))) :
    ConvInLaw w f μ :=
  (CONVp.convInLaw_iff_charFun w f hw0 hw1 μ).2 h
