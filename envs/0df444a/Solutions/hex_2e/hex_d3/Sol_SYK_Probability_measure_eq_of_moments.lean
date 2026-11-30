-- Prove2me | solution 1 for SYK.Probability.measure_eq_of_moments
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:05:57.486349+00:00
-- url     : https://prove2.me/submissions/2e834b2c-b486-42c7-bd2c-460f20904c2e

module
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.MGFAnalytic
public import Definitions.hex_b3.hex_2f.Def_SYK_Probability_GaussianMomentDetermination
public import Theorems.hex_4d.hex_e6.Thm_SYK_Probability_mgf_eq_of_moments

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.Probability
namespace SYK.Probability
theorem _root_.solution {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ t : ℝ, Integrable (fun x : ℝ => Real.exp (t * x)) μ)
    (hν : ∀ t : ℝ, Integrable (fun x : ℝ => Real.exp (t * x)) ν)
    (hmom : ∀ n : ℕ, ∫ x : ℝ, x ^ n ∂μ = ∫ x : ℝ, x ^ n ∂ν) :
    μ = ν := by
  have hmgf := mgf_eq_of_moments hμ hν hmom
  have hzero : μ = 0 ↔ ν = 0 := by
    constructor
    · intro h
      by_contra hn
      have hpos := mgf_pos' (X := id) (t := 0) hn (hν 0)
      have hval : mgf id ν 0 = 0 := by
        rw [← congrFun hmgf 0, h, mgf_zero_measure]
        rfl
      rw [hval] at hpos
      exact (lt_irrefl 0) hpos
    · intro h
      by_contra hn
      have hpos := mgf_pos' (X := id) (t := 0) hn (hμ 0)
      have hval : mgf id μ 0 = 0 := by
        rw [congrFun hmgf 0, h, mgf_zero_measure]
        rfl
      rw [hval] at hpos
      exact (lt_irrefl 0) hpos
  have hsetμ : integrableExpSet id μ = Set.univ := by
    ext t
    simp [integrableExpSet, hμ t]
  have hcomplex : complexMGF id μ = complexMGF id ν := by
    funext z
    exact (eqOn_complexMGF_of_mgf' hmgf hzero) (by simp [hsetμ])
  exact Measure.ext_of_complexMGF_id_eq hcomplex
end SYK.Probability
