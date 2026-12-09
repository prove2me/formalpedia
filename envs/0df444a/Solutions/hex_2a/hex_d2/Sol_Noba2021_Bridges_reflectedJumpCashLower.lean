-- Prove2me | solution 1 for Noba2021.Bridges.reflectedJumpCashLower
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:12:09.650476+00:00
-- url     : https://prove2.me/submissions/98715473-0ef0-44ae-b2d5-59409767a941

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ → ℝ) (L R : StieltjesFunction ℝ) (a t ym : ℝ)
    (hY : Tendsto Y (𝓝[<] t) (𝓝 ym))
    (hB : ∀ s, Y s-L s+R s ∈ Icc 0 a) :
    ENNReal.ofReal (Y t-ym-a) ≤ L.measure {t} ∧
      ENNReal.ofReal (ym-Y t-a) ≤ R.measure {t} := by
  have ht := (hY.sub (L.mono.tendsto_leftLim t)).add (R.mono.tendsto_leftLim t)
  have hl : ym - leftLim L t + leftLim R t ∈ Icc 0 a :=
    isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall hB)
  have ht := hB t
  rw [L.measure_singleton,R.measure_singleton]
  constructor <;> apply ENNReal.ofReal_le_ofReal
  · have hR : leftLim R t ≤ R t := R.mono.leftLim_le le_rfl
    linarith [hl.1,ht.2]
  · have hL : leftLim L t ≤ L t := L.mono.leftLim_le le_rfl
    linarith [hl.2,ht.1]
