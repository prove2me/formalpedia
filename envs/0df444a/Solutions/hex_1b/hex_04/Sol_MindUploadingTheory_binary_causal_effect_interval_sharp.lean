-- Prove2me | solution 1 for MindUploadingTheory.binary_causal_effect_interval_sharp
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:35:43.933243+00:00
-- url     : https://prove2.me/submissions/9c0b83e4-e398-440c-8ee5-e544efe16bb5

import Definitions.hex_60.hex_0d.Def_MUT_BinaryCausalModels
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MindUploadingTheory

theorem solution (p : (Bool × Bool) → ℝ)
    (hp : IsFiniteLaw p) (r : ℝ) :
    (∃ q : (Bool × Bool × Bool) → ℝ,
      IsFiniteLaw q ∧ (∀ a y, causalObserved q a y = p (a,y)) ∧ causalATE q = r)
    ↔ -(p (false,true) + p (true,false)) ≤ r ∧
      r ≤ p (false,false) + p (true,true) := by
  constructor
  · rintro ⟨q, hq, hobs, rfl⟩
    rw [← hobs false true, ← hobs true false, ← hobs false false, ← hobs true true]
    simp [causalObserved, causalATE, causalBit, Fintype.sum_prod_type]
    constructor
    · linarith only [hq.1 (false, false, true), hq.1 (false, true, true),
        hq.1 (true, false, false), hq.1 (true, false, true)]
    · linarith only [hq.1 (false, false, false), hq.1 (false, true, false),
        hq.1 (true, true, false), hq.1 (true, true, true)]
  · rintro ⟨hl, hu⟩
    have hs := hp.2
    simp [Fintype.sum_prod_type] at hs
    let c := r + (p (false, true) + p (true, false))
    have hc : 0 ≤ c := by unfold c; linarith
    have hd : 0 ≤ 1 - c := by unfold c; linarith
    let q : Bool × Bool × Bool → ℝ := fun z =>
      if z.1 then p (true, z.2.2) * (if z.2.1 then 1 - c else c)
      else p (false, z.2.1) * (if z.2.2 then c else 1 - c)
    refine ⟨q, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro z
      dsimp [q]
      split <;> apply mul_nonneg (hp.1 _) <;> split <;> assumption
    · simp [Fintype.sum_prod_type, q]
      linarith only [hs]
    · intro a y
      cases a <;> cases y <;> simp [causalObserved, Fintype.sum_prod_type, q] <;> ring
    · simp [causalATE, causalBit, Fintype.sum_prod_type, q]
      have hmass := congrArg (fun z : ℝ => z * c) hs
      have heq : c = r + (p (false, true) + p (true, false)) := rfl
      linarith only [hmass, heq]
