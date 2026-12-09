-- Prove2me | solution 1 for Noba2021.Bridges.cashCumulativeDominatedLimitGeneral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:47:00.709946+00:00
-- url     : https://prove2.me/submissions/16643938-ce6b-4725-9d62-0d844c96a434

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b3.hex_8b.Thm_Noba2021_Bridges_cashCumulativeLaplace
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (A D : ℝ≥0 → ℝ) (An : ℕ → ℝ≥0 → ℝ)
    (hA : Monotone A) (hA0 : 0 ≤ A 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (hAn : ∀ n, Monotone (An n) ∧ 0 ≤ An n 0 ∧
      ∀ t, ContinuousWithinAt (An n) (Ici t) t)
    (hDm : Monotone D) (hD0 : 0 ≤ D 0)
    (hDr : ∀ t, ContinuousWithinAt D (Ici t) t)
    (hD : ∀ n t, An n t ≤ D t)
    (hT : ∀ t, Tendsto (fun n => An n t) atTop (𝓝 (A t)))
    (q : ℝ) (hq : 0 < q) (hF : discountedIntegral q D < ⊤) :
    Tendsto (fun n => discountedIntegral q (An n)) atTop (𝓝 (discountedIntegral q A)) := by
  let w (u : ℝ) := ENNReal.ofReal (q*Real.exp (-q*u))
  let J (u : ℝ) := w u*ENNReal.ofReal (A u.toNNReal)
  let JD (u : ℝ) := w u*ENNReal.ofReal (D u.toNNReal)
  let Jn (n : ℕ) (u : ℝ) := w u*ENNReal.ofReal (An n u.toNNReal)
  have he : discountedIntegral q A = ∫⁻ u in Ici (0:ℝ), J u ∂volume :=
    Noba2021.Bridges.cashCumulativeLaplace A hA hA0 hAr q hq
  have hd : discountedIntegral q D = ∫⁻ u in Ici (0:ℝ), JD u ∂volume :=
    Noba2021.Bridges.cashCumulativeLaplace D hDm hD0 hDr q hq
  have hen (n : ℕ) : discountedIntegral q (An n) = ∫⁻ u in Ici (0:ℝ), Jn n u ∂volume :=
    Noba2021.Bridges.cashCumulativeLaplace (An n) (hAn n).1 (hAn n).2.1 (hAn n).2.2 q hq
  simp_rw [hen,he]
  have hw : Measurable w := by unfold w; fun_prop
  refine tendsto_lintegral_of_dominated_convergence JD (fun n => ?_) (fun n => ?_) (hd ▸ hF).ne ?_
  · exact hw.mul (((hAn n).1.measurable.comp measurable_real_toNNReal).ennreal_ofReal)
  · exact Eventually.of_forall (fun u => by change w u * ENNReal.ofReal (An n u.toNNReal) ≤ w u * ENNReal.ofReal (D u.toNNReal); gcongr; exact hD n _)
  · refine Eventually.of_forall (fun u => ?_)
    exact (ENNReal.continuous_const_mul (a := w u) ENNReal.ofReal_ne_top).tendsto _ |>.comp
      ((ENNReal.continuous_ofReal.tendsto _).comp (hT u.toNNReal))
