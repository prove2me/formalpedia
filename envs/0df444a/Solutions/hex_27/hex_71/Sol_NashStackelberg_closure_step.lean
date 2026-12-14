-- Prove2me | solution 1 for NashStackelberg.closure_step
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:49.406373+00:00
-- url     : https://prove2.me/submissions/ec625cea-a373-43ef-8429-71d15b4c2533

import Mathlib
import Definitions.hex_df.hex_39.Def_NashStackelberg_NASP_Ftilde
import Definitions.hex_34.hex_db.Def_NashStackelberg_NASP_cost

open NashStackelberg

theorem solution {n : ℕ} (N : NASP n) (i : Fin n) (x : (j : Fin n) → N.Var j → ℝ)
    (h : ∀ x' ∈ convexHull ℝ (N.F i), N.cost i x ≤ N.cost i (Function.update x i x')) :
    ∀ x' ∈ N.Ftilde i, N.cost i x ≤ N.cost i (Function.update x i x') := by
  have hc : Continuous (N.cost i) := by
    unfold NASP.cost
    fun_prop
  have hu : Continuous (fun y => Function.update x i y) :=
    continuous_const.update i continuous_id
  have hs : IsClosed {y | N.cost i x ≤ N.cost i (Function.update x i y)} :=
    isClosed_le continuous_const (hc.comp hu)
  intro x' hx'
  exact closure_minimal (s := convexHull ℝ (N.F i)) (fun y hy => h y hy) hs hx'
