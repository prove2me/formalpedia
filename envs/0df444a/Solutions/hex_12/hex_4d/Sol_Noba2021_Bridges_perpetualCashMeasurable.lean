-- Prove2me | solution 1 for Noba2021.Bridges.perpetualCashMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:42:32.663227+00:00
-- url     : https://prove2.me/submissions/7a7fa16b-f641-474b-a082-930b939cde78

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f4.hex_13.Thm_Noba2021_Bridges_cashHorizonMeasurable
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (A t))
    (hreg : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (q : ℝ) :
    AEMeasurable (fun ω => discountedIntegral q (fun t => A t ω)) P := by
  let f (t : ℝ) := ENNReal.ofReal (Real.exp (-q*t))
  let G (n : ℕ) (ω : Ω) := ∫⁻ t in Iic (n:ℝ), f t ∂(pathMeasure (fun s => A s ω))
  have hs : Monotone (fun n : ℕ => Iic (n:ℝ)) :=
    fun i j h => Iic_subset_Iic.mpr (by exact_mod_cast h)
  have he (ω : Ω) : discountedIntegral q (fun t => A t ω) = ⨆ n, G n ω := by
    have hu : (⋃ n : ℕ, Iic (n:ℝ)) = univ := by
      ext t
      simp only [mem_iUnion,mem_Iic,mem_univ,iff_true]
      exact exists_nat_ge t
    change (∫⁻ t, f t ∂(pathMeasure (fun s => A s ω))) = _
    rw [← Measure.restrict_univ (μ := pathMeasure (fun s => A s ω)),← hu]
    exact setLIntegral_iUnion_of_directed f hs.directed_le
  simp_rw [he]
  exact AEMeasurable.iSup fun n => Noba2021.Bridges.cashHorizonMeasurable A P hm hreg (n:ℝ) q
