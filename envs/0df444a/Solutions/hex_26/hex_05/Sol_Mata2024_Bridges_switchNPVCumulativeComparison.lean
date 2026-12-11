-- Prove2me | solution 1 for Mata2024.Bridges.switchNPVCumulativeComparison
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:44:53.501629+00:00
-- url     : https://prove2.me/submissions/bf73853f-99ec-488c-af36-540378173dae

import Theorems.hex_3a.hex_df.Thm_Mata2024_Bridges_discountStieltjesCashUpper
import Theorems.hex_36.hex_33.Thm_Mata2024_Bridges_switchDiscountBound
import Theorems.hex_b6.hex_e7.Thm_Mata2024_Bridges_regulatorPathDiscountClip
import Theorems.hex_8e.hex_36.Thm_Mata2024_Bridges_discountStieltjes
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (x : ℝ) (hx : 0 ≤ x) (A B : ℝ≥0 → Ω → ℝ)
    (hA : ∀ᵐ ω ∂S.Pmap i, Monotone (fun t => A t ω) ∧
      0 ≤ A 0 ω ∧ ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (hB : ∀ᵐ ω ∂S.Pmap i, Monotone (fun t => B t ω) ∧
      0 ≤ B 0 ω ∧ ∀ t, ContinuousWithinAt (fun s => B s ω) (Ici t) t)
    (h : ∀ᵐ ω ∂S.Pmap i, ∀ t, A t ω ≤ x+B t ω) :
    switchNPV S i A ≤ ENNReal.ofReal x + switchNPV S i B := by
  letI : IsProbabilityMeasure (S.Pmap i) := (hS.2.2.1 i).2.1
  obtain ⟨a,b,ha,hb,hD⟩ := Mata2024.Bridges.switchDiscountBound S hS
  have H : ∀ᵐ ω ∂S.Pmap i,
      (∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => A u ω)) ≤
        ENNReal.ofReal x +
        (∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => B u ω)) := by
    filter_upwards [hA,hB,h,hD i] with ω ha' hb' hω hd
    let k (t : ℝ) := S.q (S.H t.toNNReal ω)
    let D (t : ℝ) := Real.exp (-(∫ u in (0:ℝ)..t,k u))
    have hk : Measurable k := hd.1
    have hkb (t : ℝ) : a ≤ k t ∧ k t ≤ b := hb _
    have hloc : LocallyIntegrable k volume := by
      apply locallyIntegrable_iff.mpr
      intro K hK
      haveI : IsFiniteMeasure (volume.restrict K) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact hK.measure_lt_top⟩
      exact Integrable.of_bound hk.aestronglyMeasurable b (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs,abs_of_nonneg (ha.le.trans (hkb t).1)]
        exact (hkb t).2)
    have hZero : (∫⁻ t, ENNReal.ofReal (D t) ∂pathMeasure (fun _ => 0)) = 0 := by
      have H := Mata2024.Bridges.discountStieltjes k hk hloc a b ha hkb (fun _ => 0)
        (monotone_const) le_rfl (fun _ => continuousWithinAt_const)
      simpa [D] using H
    have hz := Mata2024.Bridges.discountStieltjesCashUpper k hk hloc a b x ha hkb hx
      (fun t => A t ω) (fun _ => 0) (fun t => B t ω)
      ha'.1 ha'.2.1 ha'.2.2 monotone_const le_rfl (fun _ => continuousWithinAt_const)
      hb'.1 hb'.2.1 hb'.2.2 (fun t => by simpa only [add_zero] using hω t)
    change (∫⁻ t,ENNReal.ofReal (D t) ∂pathMeasure (fun u => A u ω)) ≤
      ENNReal.ofReal x+(∫⁻ t,ENNReal.ofReal (D t) ∂pathMeasure (fun _ => 0))+
        (∫⁻ t,ENNReal.ofReal (D t) ∂pathMeasure (fun u => B u ω)) at hz
    rw [hZero,add_zero] at hz
    have hca := Mata2024.Bridges.regulatorPathDiscountClip (fun t => A t ω) ha'.1 ha'.2.1 ha'.2.2
      (ENNReal.ofReal ∘ D)
    have hcb := Mata2024.Bridges.regulatorPathDiscountClip (fun t => B t ω) hb'.1 hb'.2.1 hb'.2.2
      (ENNReal.ofReal ∘ D)
    change (∫⁻ t, ENNReal.ofReal (D (t.toNNReal:ℝ)) ∂pathMeasure (fun u => A u ω)) ≤
        ENNReal.ofReal x+(∫⁻ t,ENNReal.ofReal (D (t.toNNReal:ℝ)) ∂pathMeasure (fun u => B u ω))
    simp only [Function.comp_def] at hca hcb
    rw [hca,hcb]
    exact hz
  unfold switchNPV
  refine (lintegral_mono_ae H).trans_eq ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one]
