-- Prove2me | solution 1 for Noba2021.Bridges.inactiveCashEpisodeCapacity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:45:47.288742+00:00
-- url     : https://prove2.me/submissions/2f3a4bde-b243-4674-8c25-aee498cf090b

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (L R : StieltjesFunction ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (hG : ∀ t, L t-R t ∈ Icc 0 ε) (s t : ℝ) (hst : s ≤ t) :
    (R.measure (Ico s t)=0 → L.measure (Ico s t) ≤ ENNReal.ofReal ε) ∧
    (L.measure (Ico s t)=0 → R.measure (Ico s t) ≤ ENNReal.ofReal ε) := by
  have H (u : ℝ) : leftLim L u-leftLim R u ∈ Icc 0 ε :=
    isClosed_Icc.mem_of_tendsto ((L.mono.tendsto_leftLim u).sub (R.mono.tendsto_leftLim u))
      (Eventually.of_forall hG)
  rw [L.measure_Ico,R.measure_Ico]
  refine ⟨?_,?_⟩
  · intro hn
    have H' := ENNReal.ofReal_eq_zero.mp hn
    have h := R.mono.leftLim hst
    exact ENNReal.ofReal_le_ofReal (by linarith [(H s).1,(H t).2])
  · intro hn
    have H' := ENNReal.ofReal_eq_zero.mp hn
    have h := L.mono.leftLim hst
    exact ENNReal.ofReal_le_ofReal (by linarith [(H s).2,(H t).1])
