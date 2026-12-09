-- Prove2me | solution 1 for Noba2021.Bridges.cashExhaustion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:11:28.001921+00:00
-- url     : https://prove2.me/submissions/417f2b99-f8dd-4a92-bbef-572471f7dac2

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_2e.hex_26.Thm_Noba2021_Bridges_cashHorizonNegativeNull
import Theorems.hex_f4.hex_13.Thm_Noba2021_Bridges_cashHorizonMeasurable
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (A : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hm : ∀ t, Measurable (A t))
    (hreg : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (q : ℝ) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ∫⁻ t in Icc 0 (n:ℝ),
        ENNReal.ofReal (Real.exp (-q*t)) ∂(pathMeasure (fun s => A s ω)) ∂P)
      atTop (𝓝 (∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P)) := by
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
  have hmono : Monotone G := fun _ _ h ω => lintegral_mono' (Measure.restrict_mono (hs h) le_rfl) le_rfl
  have hlim := tendsto_atTop_iSup (show Monotone (fun n => ∫⁻ ω, G n ω ∂P) from
    fun _ _ h => lintegral_mono (hmono h))
  have heq : (∫⁻ ω, discountedIntegral q (fun t => A t ω) ∂P) = ⨆ n, ∫⁻ ω, G n ω ∂P := by
    simp_rw [he]
    exact lintegral_iSup' (fun n => Noba2021.Bridges.cashHorizonMeasurable A P hm hreg (n:ℝ) q) (Eventually.of_forall (fun _ _ _ h => hmono h _))
  rw [← heq] at hlim
  refine hlim.congr (fun n => ?_)
  apply lintegral_congr_ae
  filter_upwards [hreg] with ω ho
  change (∫⁻ t in Iic (n:ℝ), f t ∂(pathMeasure (fun s => A s ω))) = _
  rw [Noba2021.Bridges.cashHorizonNegativeNull _ ho.1 ho.2.1 ho.2.2 (n:ℝ)]
