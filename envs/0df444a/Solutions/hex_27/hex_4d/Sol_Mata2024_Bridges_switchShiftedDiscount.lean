-- Prove2me | solution 1 for Mata2024.Bridges.switchShiftedDiscount
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:57:18.546132+00:00
-- url     : https://prove2.me/submissions/3aa724ad-e12b-417f-b03c-c5505b28c63b

import Theorems.hex_36.hex_33.Thm_Mata2024_Bridges_switchDiscountBound
import Theorems.hex_c1.hex_46.Thm_Mata2024_Bridges_hazardDiscountAtSplit
import Theorems.hex_6a.hex_64.Thm_Mata2024_Bridges_switchDiscountAtSegment
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) :
    ∀ᵐ ω ∂S.Pmap i,
      let T := S.hold 0 ω
      (∀ s : ℝ≥0, s ≤ T → discount S s ω = Real.exp (-(S.q i)*(s:ℝ))) ∧
        ∀ s : ℝ≥0, discount S (T+s) ω =
          Real.exp (-(S.q i)*(T:ℝ)) *
            Real.exp (-(∫ v in (0:ℝ)..(s:ℝ),S.q (S.H (T+v.toNNReal) ω))) := by
  obtain ⟨a,b,ha,hkBound,hDisc⟩ := Mata2024.Bridges.switchDiscountBound S hS
  filter_upwards [hDisc i,hS.2.2.2.2.2.2.1 i,Mata2024.Bridges.switchDiscountAtSegment S hS i]
    with ω hD ho hs
  let T := S.hold 0 ω
  let k (s : ℝ) := S.q (S.H s.toNNReal ω)
  have hk : Measurable k := hD.1
  have hb (s : ℝ) : a ≤ k s ∧ k s ≤ b := hkBound _
  have hloc : LocallyIntegrable k volume := by
    apply locallyIntegrable_iff.mpr
    intro I hI
    haveI : IsFiniteMeasure (volume.restrict I) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hI.measure_lt_top⟩
    exact Integrable.of_bound hk.aestronglyMeasurable b (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (ha.le.trans (hb t).1)]
      exact (hb t).2)
  have hBefore (s : ℝ≥0) (hs' : s ≤ T) : discount S s ω = Real.exp (-S.q i*(s:ℝ)) := by
    have h := hs 0 s hs'
    simpa [epoch,discount,ho.1] using h
  refine ⟨hBefore,fun s => ?_⟩
  have H := Mata2024.Bridges.hazardDiscountAtSplit k hloc (T:ℝ) (s:ℝ)
  have hEq : (∫ v in (0:ℝ)..(s:ℝ),k ((T:ℝ)+v)) =
      ∫ v in (0:ℝ)..(s:ℝ),S.q (S.H (T+v.toNNReal) ω) := by
    rw [intervalIntegral.integral_of_le s.coe_nonneg,intervalIntegral.integral_of_le s.coe_nonneg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v hv
    have e : ((T:ℝ)+v).toNNReal = T + v.toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_add,Real.coe_toNNReal _ (add_nonneg T.coe_nonneg hv.1.le),Real.coe_toNNReal _ hv.1.le]
    change S.q (S.H ((T:ℝ)+v).toNNReal ω) = _
    rw [e]
  rw [hEq] at H
  change discount S (T+s) ω = _
  rw [← hBefore T le_rfl]
  exact H
