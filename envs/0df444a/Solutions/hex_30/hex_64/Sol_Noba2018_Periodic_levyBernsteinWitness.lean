-- Prove2me | solution 1 for Noba2018.Periodic.levyBernsteinWitness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:10:45.908337+00:00
-- url     : https://prove2.me/submissions/1ceffe86-bacd-4620-a2f2-6ef15570bbc9

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Theorems.hex_0c.hex_e2.Thm_Noba2018_Periodic_bernsteinDensityIntegrable
import Theorems.hex_e1.hex_8e.Thm_Noba2018_Periodic_bernsteinDensityNoZeroAtom
import Theorems.hex_c5.hex_28.Thm_Noba2018_Periodic_bernsteinDensitySigmaFinite

open Noba2018.Periodic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- Upgrade the existing Chapter 9 Bernstein density witness to the actual
integrable positive-frequency measure required for Tonelli. -/
theorem solution (π : ℝ → ℝ) (hπ : ∀ x > 0, 0 ≤ π x)
    (hπcm : KLP2012.CompletelyMonotone π) (hπtail : IntegrableOn π (Ioi 1))
    (hB : ∃ η : Measure ℝ, η (Iio 0) = 0 ∧
      ∀ j > 0, π j = ∫ t in Ici (0 : ℝ), Real.exp (-j*t) ∂η) :
    ∃ η : Measure ℝ, SigmaFinite η ∧ (∀ᵐ t ∂η, 0 < t) ∧
      (∀ j > 0, Integrable (fun t : ℝ => Real.exp (-j*t)) η) ∧
      ∀ j > 0, π j = ∫ t, Real.exp (-j*t) ∂η := by
  by_cases hpos : ∃ x > 0, 0 < π x
  · obtain ⟨η,hη0,hηR⟩ := hB
    have hanti : AntitoneOn π (Ioi 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hπcm.1.continuousOn ?_ ?_
      · rw [interior_Ioi]
        exact hπcm.1.differentiableOn (by simp)
      · intro x hx
        rw [interior_Ioi] at hx
        have hh := hπcm.2 1 x hx
        simp only [pow_one, iteratedDeriv_one, neg_one_mul, neg_nonneg] at hh
        exact hh
    have hI := bernsteinDensityIntegrable π η hanti hpos hηR
    have hη1 := bernsteinDensityNoZeroAtom π η hπtail hI hηR
    have hη' : η (Iic (0 : ℝ)) = 0 := by
      have he : Iic (0 : ℝ) = Iio 0 ∪ {0} := by
        ext t
        change t ≤ (0:ℝ) ↔ t < 0 ∨ t = 0
        exact le_iff_lt_or_eq
      rw [he]
      exact measure_union_null hη0 hη1
    have hηp : ∀ᵐ t ∂η, 0 < t := by
      rw [ae_iff]
      have he : {t : ℝ | ¬ 0 < t} = Iic 0 := by ext t; simp [not_lt]
      rw [he]
      exact hη'
    have heq : η.restrict (Ici 0) = η := by
      rw [Measure.restrict_congr_set (show Ici (0:ℝ) =ᵐ[η] (univ : Set ℝ) from
        eventuallyEq_univ.mpr (hηp.mono fun t ht => le_of_lt ht)), Measure.restrict_univ]
    have hfin := bernsteinDensitySigmaFinite η hη0 (by simpa only [one_mul,neg_mul] using hI 1 zero_lt_one)
    refine ⟨η,hfin,hηp,?_ ,?_⟩
    · intro j hj
      simpa only [IntegrableOn, heq] using hI j hj
    · intro j hj
      rw [hηR j hj, heq]
  · refine ⟨0,inferInstance,by simp,fun _ _ => integrable_zero_measure,?_⟩
    intro j hj
    simpa [integral_zero_measure] using le_antisymm (le_of_not_gt (fun hp => hpos ⟨j,hj,hp⟩)) (hπ j hj)

