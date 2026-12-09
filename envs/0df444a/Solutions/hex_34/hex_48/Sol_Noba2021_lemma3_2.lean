-- Prove2me | solution 1 for Noba2021.lemma3_2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:53:13.007522+00:00
-- url     : https://prove2.me/submissions/158cdfc1-54e5-4eaf-ad68-155f9da54d4b

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_1b.hex_8f.Thm_Noba2021_Bridges_levyPositiveBarrierCumulativeBound
import Theorems.hex_6f.hex_84.Thm_Noba2021_Bridges_cashFiniteFromLinearExpectation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Base M) (q : ℝ) (hq : 0 < q) (a x : ℝ) (ha : 0 < a) :
    Admissible M q x (barrier M a x) ∧ dividendNPV P q (barrier M a x) < ⊤ ∧
      injectionNPV P q (barrier M a x) < ⊤ := by
  let π := barrier M a x
  have hp := (Noba2021.reflection_exists P F M a x (Or.inl ha)).1
  obtain ⟨B,hB,h⟩ := Noba2021.Bridges.levyPositiveBarrierCumulativeBound M hM a x ha
  let K := |x|+a/4+B
  have hb (n : ℕ) : ENNReal.ofReal (|x|+a/4+B*((n+1:ℕ):ℝ)) ≤
      ENNReal.ofReal (K*((n:ℝ)+1)) := by
    apply ENNReal.ofReal_le_ofReal
    dsimp [K]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (abs_nonneg x),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha.le]
  have hL : dividendNPV P q π < ⊤ := by
    refine Noba2021.Bridges.cashFiniteFromLinearExpectation P π.L
      (fun t => (hp.1.1 t).mono (F.le t) le_rfl) ?_ q K hq ?_
    · filter_upwards [hp.1.2.2] with ω ho
      exact ⟨ho.1,ho.2.2.1,ho.2.2.2.2.1⟩
    · intro n
      simpa only [π,Nat.cast_succ] using ((h (n+1)).1.trans (hb n))
  have hR : injectionNPV P q π < ⊤ := by
    refine Noba2021.Bridges.cashFiniteFromLinearExpectation P π.R
      (fun t => (hp.1.2.1 t).mono (F.le t) le_rfl) ?_ q K hq ?_
    · filter_upwards [hp.1.2.2] with ω ho
      exact ⟨ho.2.1,ho.2.2.2.1,ho.2.2.2.2.2⟩
    · intro n
      simpa only [π,Nat.cast_succ] using ((h (n+1)).2.trans (hb n))
  refine ⟨⟨hp.1,?_,hR⟩,hL,hR⟩
  filter_upwards [hp.2] with ω ho
  exact fun t => (ho.1 t).1
