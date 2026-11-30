-- Prove2me | solution 1 for Kyprianou.Ch05.levyRegularCountableHitLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:24:02.715624+00:00
-- url     : https://prove2.me/submissions/19a880c5-40b4-4940-828e-4c8902273acc

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_39.hex_39.Thm_Kyprianou_Ch05_levyRegularCountableHitStopsV1
import Theorems.hex_60.hex_ee.Thm_Kyprianou_Ch05_levyStoppedTimeStateMeasurableV1
import Theorems.hex_f8.hex_df.Thm_Kyprianou_Ch05_levyDiscountedHitPathRepresentationV1
import Theorems.hex_e0.hex_62.Thm_Kyprianou_Ch05_discountedHitMeanMeasurableV1
import Theorems.hex_e9.hex_1e.Thm_Kyprianou_Ch02_aemeasurableWholePathOfIsLevyProcessV1
import Theorems.hex_cb.hex_0c.Thm_Kyprianou_Ch05_levyFiniteStopTailPayoffAEMeasurableV1
import Theorems.hex_c4.hex_f6.Thm_Kyprianou_Ch05_levyDiscountedHitAfterStopIntegralV1
import Theorems.hex_64.hex_9d.Thm_Kyprianou_Ch05_discountedTailMeanTendstoV1
import Theorems.hex_d1.hex_13.Thm_Kyprianou_Ch05_discountedFiniteStopMeanLimitV1
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The regular countable-set limit follows by strong Markov at shrinking
finite tail-hitting stops and bounded dominated convergence. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (H : ℝ → ℝ≥0∞)
    (hH : ∀ z, H z = ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = z then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P)
    (y : ℕ → ℝ) (hy : ∀ n, y n ≠ 0)
    (hy0 : Tendsto y atTop (nhds 0))
    (hreg : P {w | (⨅ n : ℕ, Kyprianou.Ch03.firstHittingTime X {y n} w) = 0} = 1)
    (b : ℝ) (hb : Tendsto (fun n => (H (-y n)).toReal) atTop (nhds b)) :
    b = (H 0).toReal := by
  obtain ⟨τ, hτ, hbound, hval⟩ :=
    Kyprianou.Ch05.levyRegularCountableHitStopsV1 P F X hX hF y hy hreg
  let s (n : ℕ) (w : Ω) := (τ n w).untopD 0
  let d (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
  have hf (n : ℕ) (w : Ω) : τ n w ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (hbound n w)
  have hsd (n : ℕ) (w : Ω) : s n w ≤ d n := by
    have hh := hbound n w
    have he : τ n w = ((s n w : ℝ≥0) : WithTop ℝ≥0) := by
      unfold s
      cases hv : τ n w with
      | top => exact (hf n w hv).elim
      | coe t => rfl
    rw [he] at hh
    exact WithTop.coe_le_coe.mp hh
  have hd : Tendsto d atTop (nhds 0) := by
    apply NNReal.tendsto_coe.mp
    have hh : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [d, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_zero] using hh
  have hs : ∀ᵐ w ∂P, Tendsto (fun n => s n w) atTop (nhds 0) :=
    Eventually.of_forall (fun w => tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hd (fun _ => zero_le) (fun n => hsd n w))
  obtain ⟨g, hg, he⟩ := Kyprianou.Ch05.levyDiscountedHitPathRepresentationV1 P X hX F hF
  have hHm : Measurable H := by
    rw [funext hH]
    exact Kyprianou.Ch05.discountedHitMeanMeasurableV1 P X
      (Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 P X hX) g hg he
  have hHb (x : ℝ) : H x ≤ 1 := by
    rw [hH]
    calc
      _ ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := by
        apply lintegral_mono
        intro w
        apply iSup_le
        intro t
        split_ifs
        · rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.1.2))
        · exact zero_le
      _ = 1 := by simp
  have hm (n : ℕ) : Measurable (fun w => (s n w, X (s n w) w)) := by
    have h := (Kyprianou.Ch05.levyStoppedTimeStateMeasurableV1 P F X hX hF
      (τ n) (hτ n)).mono (hτ n).measurableSpace_le le_rfl
    simpa only [s, hf n, if_false] using h
  have hgm (n : ℕ) : AEMeasurable (fun w => H (-X (s n w) w)) P :=
    (hHm.comp (hm n).snd.neg).aemeasurable
  have htail (n : ℕ) := Kyprianou.Ch05.levyFiniteStopTailPayoffAEMeasurableV1
    P F X hX hF (τ n) (hτ n) (hf n) 0
  have hconv := Kyprianou.Ch05.discountedTailMeanTendstoV1 P X s 0 hs htail
  have hfactor (n : ℕ) :
      (∫⁻ w, ⨆ t : Ioi (s n w), if X t w = 0 then
        ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P) =
      ∫⁻ w, ENNReal.ofReal (Real.exp (-(s n w : ℝ))) * H (-X (s n w) w) ∂P := by
    have h := Kyprianou.Ch05.levyDiscountedHitAfterStopIntegralV1
      P F X hX hF (τ n) (hτ n) 0
    dsimp only at h
    rw [show {w : Ω | τ n w ≠ ⊤} = univ from eq_univ_of_forall (hf n),
      Measure.restrict_univ] at h
    simpa only [s, zero_sub, ← hH] using h
  simp only [hfactor, ← hH 0] at hconv
  have hmean := Kyprianou.Ch05.discountedFiniteStopMeanLimitV1 P s
    (fun n w => H (-X (s n w) w)) (fun n => (hm n).fst.aemeasurable) hgm
    hs (fun _ _ => hHb _) (H 0) hconv
  have hh (z : ℝ) : ENNReal.ofReal (H z).toReal = H z :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hHb z))
  have hl : Tendsto (fun j => H (-y j)) atTop (nhds (ENNReal.ofReal b)) := by
    simpa only [Function.comp_def, hh] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hb)
  have hpoint : ∀ᵐ w ∂P, Tendsto (fun n => H (-X (s n w) w)) atTop
      (nhds (ENNReal.ofReal b)) := by
    filter_upwards [hval] with w hw
    rw [Filter.tendsto_def] at hl ⊢
    intro U hU
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hl U hU)
    filter_upwards [hw, eventually_ge_atTop N] with n hn hNn
    obtain ⟨j, hj, hx⟩ := hn
    change H (-X (s n w) w) ∈ U
    rw [show X (s n w) w = y j from hx]
    exact hN j (hNn.trans hj)
  have hmean' := tendsto_lintegral_of_dominated_convergence' (μ := P)
    (F := fun n w => H (-X (s n w) w)) (f := fun _ => ENNReal.ofReal b)
    (fun _ => 1) hgm (fun _ => Eventually.of_forall fun _ => hHb _)
    (by simp) hpoint
  have hmean'' : Tendsto (fun n => ∫⁻ w, H (-X (s n w) w) ∂P)
      atTop (nhds (ENNReal.ofReal b)) := by simpa using hmean'
  have hb0 : 0 ≤ b := ge_of_tendsto' hb (fun _ => ENNReal.toReal_nonneg)
  have hEq := tendsto_nhds_unique hmean'' hmean
  rw [← hEq, ENNReal.toReal_ofReal hb0]
