-- Prove2me | solution 1 for BSUMConv.SUM.eq_10_11
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:08:42.761413+00:00
-- url     : https://prove2.me/submissions/6e8cd1fc-0cef-4979-adf6-fb6f2587e449

import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Definitions.hex_0d.hex_57.Def_TsengBCD_Stationary_Setting
import Definitions.hex_a5.hex_2b.Def_BSUMConv_SUM_Setting

set_option autoImplicit false

open BSUMConv.SUM

theorem solution {m : ℕ} (Xset : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hA1 : AssumptionA1 Xset f u) (hA2 : AssumptionA2 Xset f u)
    (x : ℕ → EuclideanSpace ℝ (Fin m)) (hx : IsSUMRun Xset u x) :
    (∀ r : ℕ, f (x (r + 1)) ≤ u (x (r + 1)) (x r) ∧
      u (x (r + 1)) (x r) ≤ u (x r) (x r) ∧ u (x r) (x r) = f (x r)) ∧
    Antitone (fun r => f (x r)) := by
  have feasible : ∀ r, x r ∈ Xset := by
    intro r
    cases r with
    | zero => exact hx.1
    | succ r => exact (hx.2 r).1
  have descent : ∀ r : ℕ,
      f (x (r + 1)) ≤ u (x (r + 1)) (x r) ∧
      u (x (r + 1)) (x r) ≤ u (x r) (x r) ∧
      u (x r) (x r) = f (x r) := by
    intro r
    exact ⟨hA2 _ (feasible _) _ (feasible _),
      (hx.2 r).2 _ (feasible r), hA1 _ (feasible r)⟩
  refine ⟨descent, antitone_nat_of_succ_le ?_⟩
  intro r
  exact (descent r).1.trans ((descent r).2.1.trans_eq (descent r).2.2)
