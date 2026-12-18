-- Prove2me | solution 1 for DoubleDiagonal.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:00:00.363491+00:00
-- url     : https://prove2.me/submissions/d7661d2b-046a-4210-b505-930851dc4cbc

import Mathlib
import Definitions.hex_1e.hex_b7.Def_DoubleDiagonal_Market
import Definitions.hex_55.hex_0f.Def_DoubleDiagonal_Experiment
import Definitions.hex_4c.hex_f7.Def_DoubleDiagonal_DDEstimator
import Definitions.hex_5d.hex_35.Def_DoubleDiagonal_GlobalTreatmentEffect


namespace DoubleDiagonal

open scoped BigOperators

namespace MeanFieldMarket

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- with `τ = 1`, the booking rate at a steady state is the occupied mass. -/
lemma bookingRate_of_steady (M : MeanFieldMarket ι κ) (hτ : ∀ j, M.τ j = 1) (s : κ → ℝ)
    (hs : M.IsSteadyState s) : M.bookingRate s = ∑ j, M.ρ j - ∑ j, s j := by
  unfold bookingRate bookingRateOf
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := hs.2 j
  rw [hτ j, mul_one] at this
  rw [← this]

theorem lemma_1_proof (M : MeanFieldMarket ι κ)
    (Ptilde : ι → κ → ℝ) (hM : M.WellFormed) (hτ : ∀ j, M.τ j = 1)
    (sControl sTreatment : κ → ℝ)
    (hC : M.IsSteadyState sControl)
    (hT : (M.withPropensity Ptilde).IsSteadyState sTreatment) :
    M.globalTreatmentEffect Ptilde sControl sTreatment =
      ∑ j, sControl j - ∑ j, sTreatment j := by
  unfold globalTreatmentEffect
  rw [bookingRate_of_steady M hτ sControl hC,
    bookingRate_of_steady (M.withPropensity Ptilde) (fun j => hτ j) sTreatment hT]
  simp only [withPropensity]
  ring

theorem lemma_2_proof (M : MeanFieldMarket ι κ)
    (Ptilde : ι → κ → ℝ) (αC αL : ℝ) (hM : M.WellFormed)
    (hτ : ∀ j, M.τ j = 1) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1)
    (s : κ × Fin 2 → ℝ) (hs : (M.experimentMarket Ptilde αC αL).IsSteadyState s) :
    1 / (1 - αL) * ∑ j, s (j, 0) - 1 / αL * ∑ j, s (j, 1) =
      ddEstimator αL (M.cohortBookingRate Ptilde αC αL s) := by
  set E := M.experimentMarket Ptilde αC αL
  -- cohort rates summed over customer cohorts
  have key : ∀ z : Fin 2, M.cohortBookingRate Ptilde αC αL s 0 z +
      M.cohortBookingRate Ptilde αC αL s 1 z = cohortShare αL z - ∑ j, s (j, z) := by
    intro z
    have hρ : ∑ j, M.ρ j = 1 := hM.2.1
    have hstead : ∀ j, M.ρ j * cohortShare αL z - s (j, z) =
        M.μ * ∑ id : ι × Fin 2, E.φ id * E.choiceProb s id (j, z) := by
      intro j
      have := hs.2 (j, z)
      simp only [E, experimentMarket] at this ⊢
      rw [hτ j, mul_one] at this
      exact this
    have hsum : ∑ j, (M.ρ j * cohortShare αL z - s (j, z)) = cohortShare αL z - ∑ j, s (j, z) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hρ, one_mul]
    rw [← hsum]
    simp_rw [hstead]
    unfold cohortBookingRate
    rw [← mul_add, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm (s := (Finset.univ : Finset κ)), Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Finset.mul_sum, Finset.sum_add_distrib, E]
  have k0 := key 0
  have k1 := key 1
  simp only [cohortShare] at k0 k1
  norm_num at k0 k1
  obtain ⟨hα0, hα1⟩ := hαL
  have h1α : 1 - αL ≠ 0 := by linarith
  unfold ddEstimator
  rw [show M.cohortBookingRate Ptilde αC αL s 1 1 + M.cohortBookingRate Ptilde αC αL s 0 1 =
    αL - ∑ j, s (j, 1) by linarith,
    show M.cohortBookingRate Ptilde αC αL s 1 0 + M.cohortBookingRate Ptilde αC αL s 0 0 =
    1 - αL - ∑ j, s (j, 0) by linarith]
  field_simp
  ring

end MeanFieldMarket

end DoubleDiagonal


open DoubleDiagonal
open scoped BigOperators

theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ] (M : MeanFieldMarket ι κ)
    (Ptilde : ι → κ → ℝ) (αC αL : ℝ) (hM : M.WellFormed) (hPt : ∀ i j, 0 ≤ Ptilde i j)
    (hτ : ∀ j, M.τ j = 1) (hαC : αC ∈ Set.Icc (0 : ℝ) 1) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1)
    (s : κ × Fin 2 → ℝ) (hs : (M.experimentMarket Ptilde αC αL).IsSteadyState s) :
    1 / (1 - αL) * ∑ j, s (j, 0) - 1 / αL * ∑ j, s (j, 1) =
      ddEstimator αL (M.cohortBookingRate Ptilde αC αL s) :=
  MeanFieldMarket.lemma_2_proof M Ptilde αC αL hM hτ hαL s hs
