-- Prove2me | solution 1 for Kyprianou.Ch05.levyDiscountedNearZeroMeanV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:08:08.575059+00:00
-- url     : https://prove2.me/submissions/d491e7fd-c095-4598-8a03-b6b753961cc5

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Theorems.hex_e9.hex_1e.Thm_Kyprianou_Ch02_aemeasurableWholePathOfIsLevyProcessV1
import Theorems.hex_f8.hex_df.Thm_Kyprianou_Ch05_levyDiscountedHitPathRepresentationV1
import Theorems.hex_e0.hex_62.Thm_Kyprianou_Ch05_discountedHitMeanMeasurableV1
import Theorems.hex_cb.hex_0c.Thm_Kyprianou_Ch05_levyFiniteStopTailPayoffAEMeasurableV1
import Theorems.hex_c4.hex_f6.Thm_Kyprianou_Ch05_levyDiscountedHitAfterStopIntegralV1
import Theorems.hex_64.hex_9d.Thm_Kyprianou_Ch05_discountedTailMeanTendstoV1
import Theorems.hex_d1.hex_13.Thm_Kyprianou_Ch05_discountedFiniteStopMeanLimitV1
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Deterministic restarts tending to zero preserve the limiting mean
of the strictly positive zero-hitting payoff. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (H : ℝ → ℝ≥0∞)
    (hH : ∀ z, H z = ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = z then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P)
    (s : ℕ → ℝ≥0) (hs : Tendsto s atTop (nhds 0)) :
    Tendsto (fun n => ∫⁻ w, H (-X (s n) w) ∂P) atTop (nhds (H 0)) := by
  obtain ⟨g, hg, he⟩ := Kyprianou.Ch05.levyDiscountedHitPathRepresentationV1
    P X hX F hF
  have hXm := Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 P X hX
  have hHm : Measurable H := by
    have hEq := funext hH
    rw [hEq]
    exact
      Kyprianou.Ch05.discountedHitMeanMeasurableV1 P X hXm g hg he
  have hXmeas (t : ℝ≥0) : Measurable (X t) :=
    (Kyprianou.Ch03.completedNaturalCoordinateAdaptedV1 P X F hF t).mono
      (F.le t) le_rfl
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
  have htail (n : ℕ) := Kyprianou.Ch05.levyFiniteStopTailPayoffAEMeasurableV1
    P F X hX hF (fun _ => (s n : WithTop ℝ≥0))
    (isStoppingTime_const F (s n)) (fun _ => WithTop.coe_ne_top) 0
  have hconv := Kyprianou.Ch05.discountedTailMeanTendstoV1
    P X (fun n _ => s n) 0 (Eventually.of_forall fun _ => hs)
    (fun n => by
      have ht := htail n
      exact ht)
  have hfactor (n : ℕ) :
      (∫⁻ w, ⨆ t : Ioi (s n), if X t w = 0 then
        ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P) =
      ∫⁻ w, ENNReal.ofReal (Real.exp (-(s n : ℝ))) * H (-X (s n) w) ∂P := by
    have hm := Kyprianou.Ch05.levyDiscountedHitAfterStopIntegralV1
      P F X hX hF (fun _ => (s n : WithTop ℝ≥0))
      (isStoppingTime_const F (s n)) 0
    have hset : {w : Ω | (s n : WithTop ℝ≥0) ≠ ⊤} = Set.univ :=
      Set.eq_univ_of_forall (fun _ => WithTop.coe_ne_top)
    dsimp only at hm
    rw [hset, Measure.restrict_univ] at hm
    simpa only [WithTop.untopD_coe, zero_sub, ← hH] using hm
  simp only [hfactor, ← hH 0] at hconv
  exact Kyprianou.Ch05.discountedFiniteStopMeanLimitV1 P (fun n _ => s n)
    (fun n w => H (-X (s n) w)) (fun _ => aemeasurable_const)
    (fun n => (hHm.comp (hXmeas (s n)).neg).aemeasurable)
    (Eventually.of_forall fun _ => hs) (fun _ w => hHb _) (H 0) hconv
