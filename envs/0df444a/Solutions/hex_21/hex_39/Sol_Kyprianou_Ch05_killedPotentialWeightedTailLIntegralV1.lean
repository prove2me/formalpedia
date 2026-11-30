-- Prove2me | solution 1 for Kyprianou.Ch05.killedPotentialWeightedTailLIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:53:36.656485+00:00
-- url     : https://prove2.me/submissions/49cdab98-058f-4a21-8908-7584f6ae97d6

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Theorems.hex_ff.hex_fb.Thm_Kyprianou_Ch05_killedPotential_lintegral_formula
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : ℝ), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) =
        Real.exp (-(t : ℝ) * (Phi theta - eta)))
    (U : ℝ → Measure ℝ) (hPotential : IsKilledPotentialFamily P Y death U)
    (alpha beta x : ℝ) (ha : 0 ≤ alpha) :
    (∫⁻ z in Ioi x, ENNReal.ofReal (Real.exp (-beta*z)) ∂(U alpha)) =
    ∫⁻ t in Ici (0 : ℝ), ∫⁻ w, if x < Y t.toNNReal w ∧
      (t.toNNReal : WithTop NNReal) < death w
      then ENNReal.ofReal (Real.exp (-alpha*t-beta*Y t.toNNReal w)) else 0 ∂P ∂volume  := by
  classical
  let f : ℝ → ENNReal := (Ioi x).indicator (fun z => ENNReal.ofReal (Real.exp (-beta*z)))
  have hf : Measurable f := Measurable.indicator (by fun_prop) measurableSet_Ioi
  rw [← lintegral_indicator measurableSet_Ioi]
  change (∫⁻ z, f z ∂(U alpha)) = _
  rw [killedPotential_lintegral_formula P Y death eta d Pi Phi hKilled hTriplet
    hLaplaceLaw U hPotential alpha ha f hf]
  apply lintegral_congr
  intro t
  have hA : MeasurableSet {w : Omega | (t.toNNReal : WithTop NNReal) < death w} :=
    measurableSet_lt measurable_const hKilled.2.2.1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hA]
  apply lintegral_congr
  intro w
  by_cases hd : (t.toNNReal : WithTop NNReal) < death w
  · rw [Set.indicator_of_mem (show w ∈ {w : Omega |
      (t.toNNReal : WithTop NNReal) < death w} from hd)]
    by_cases hy : x < Y t.toNNReal w
    · have hxy : x < Y t.toNNReal w ∧
          (t.toNNReal : WithTop NNReal) < death w := ⟨hy,hd⟩
      rw [if_pos hxy]
      have hmem : Y t.toNNReal w ∈ Ioi x := hy
      rw [show f (Y t.toNNReal w) = ENNReal.ofReal
        (Real.exp (-beta*Y t.toNNReal w)) from Set.indicator_of_mem hmem _]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      simp only [sub_eq_add_neg, neg_mul]
    · have hxy : ¬ (x < Y t.toNNReal w ∧
          (t.toNNReal : WithTop NNReal) < death w) := fun h => hy h.1
      rw [if_neg hxy]
      have hmem : Y t.toNNReal w ∉ Ioi x := hy
      rw [show f (Y t.toNNReal w) = 0 from Set.indicator_of_notMem hmem _,
        mul_zero]
  · have hxy : ¬ (x < Y t.toNNReal w ∧
        (t.toNNReal : WithTop NNReal) < death w) := fun h => hd h.2
    rw [Set.indicator_of_notMem (show w ∉ {w : Omega |
      (t.toNNReal : WithTop NNReal) < death w} from hd), if_neg hxy]
