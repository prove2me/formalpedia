-- Prove2me | solution 1 for MindUploadingTheory.binary_causal_effect_bounds
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:34:17.464697+00:00
-- url     : https://prove2.me/submissions/ea3ba3b3-a2f6-4464-a429-2b911c06ee33

import Definitions.hex_60.hex_0d.Def_MUT_BinaryCausalModels
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

open MindUploadingTheory

theorem solution (p : (Bool × Bool) → ℝ)
    (q : (Bool × Bool × Bool) → ℝ)
    (_hp : IsFiniteLaw p) (hq : IsFiniteLaw q)
    (hobs : ∀ a y, causalObserved q a y = p (a,y)) :
    -(p (false,true) + p (true,false)) ≤ causalATE q ∧
    causalATE q ≤ p (false,false) + p (true,true) := by
  rw [← hobs false true, ← hobs true false, ← hobs false false, ← hobs true true]
  simp [causalObserved, causalATE, causalBit, Fintype.sum_prod_type]
  constructor
  · linarith only [hq.1 (false, false, true), hq.1 (false, true, true),
      hq.1 (true, false, false), hq.1 (true, false, true)]
  · linarith only [hq.1 (false, false, false), hq.1 (false, true, false),
      hq.1 (true, true, false), hq.1 (true, true, true)]
