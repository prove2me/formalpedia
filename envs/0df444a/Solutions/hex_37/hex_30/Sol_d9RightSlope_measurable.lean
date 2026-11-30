-- Prove2me | solution 1 for d9RightSlope_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-08T13:01:54.28127+00:00
-- url     : https://prove2.me/submissions/8558641f-2852-436d-bb16-66c215153900

import Mathlib
import Definitions.hex_3a.hex_ee.Def_NestedSeatAlloc_IntPolicy_Model
import Definitions.hex_60.hex_db.Def_d9RightSlope
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open NestedSeatAlloc.IntPolicy
theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    (f p : ℕ → ℝ) (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) :
    ∀ k (s : Ω → ℝ), Measurable s →
      Measurable (fun ω => d9RightSlope f p (fun i => X i ω) k (s ω)) := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
      intro s hs
      simp [d9RightSlope]
  | one =>
      intro s hs
      simp only [d9RightSlope]
      exact Measurable.ite (measurableSet_lt hs (hX 1))
        measurable_const measurable_const
  | more n ih0 ih1 =>
      intro s hs
      have hbelow : Measurable (fun ω =>
          d9RightSlope f p (fun i => X i ω) (n + 1) (s ω)) := ih1 s hs
      have habove : Measurable (fun ω =>
          d9RightSlope f p (fun i => X i ω) (n + 1)
            (s ω - X (n + 2) ω)) :=
        ih1 (fun ω => s ω - X (n + 2) ω) (hs.sub (hX (n + 2)))
      simp only [d9RightSlope]
      have hbelowSet : MeasurableSet {ω | s ω < p (n + 1)} :=
        measurableSet_lt hs measurable_const
      have haboveSet : MeasurableSet
          {ω | s ω < p (n + 1) + X (n + 2) ω} :=
        measurableSet_lt hs (measurable_const.add (hX (n + 2)))
      exact Measurable.ite hbelowSet hbelow
        (Measurable.ite haboveSet measurable_const habove)
