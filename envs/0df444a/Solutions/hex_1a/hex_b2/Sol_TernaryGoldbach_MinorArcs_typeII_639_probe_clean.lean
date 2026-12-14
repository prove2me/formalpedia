-- Prove2me | solution 1 for TernaryGoldbach.MinorArcs.typeII_639_probe_clean
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-14T03:59:44.765851+00:00
-- url     : https://prove2.me/submissions/e4a78d7f-085d-4e53-9565-b2481d8935e0

import Mathlib
import Definitions.hex_5e.hex_b6.Def_TG27C3Pub
open MeasureTheory
open scoped BigOperators Classical
open Real

open TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]

theorem solution {α x Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hqQ : (q : ℝ) ≤ Q) (hx : 0 < x)
    {U V : ℕ} (hU : 1 ≤ U) (hV : (2000000 : ℝ) ≤ V) (hVU : (V : ℝ) ≤ x / U) :
    ‖typeII α x U V‖ ≤
      4 * (√(kap1 x U V) * (√(x ^ 2 / (8 * q) + q * x) * (2 / 3 *
        (Real.log (x / U) * √(Real.log (x / U)) - Real.log V * √(Real.log V))) +
        √2 * x * (√(Real.log V) + 1 / √(Real.log V)) / √V +
        √x * √(Real.log (x / U)) * √(x / U))) +
      8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hmax : max 1 (2 * (1 : ℝ)) = 2 := by norm_num
  have e : (2 : ℝ) * x ^ 2 / (16 * q) = x ^ 2 / (8 * q) := by field_simp; ring
  have h := typeII_top (α := α) hq hx hU hV hVU (r := 2) (M := x ^ 2 / (8 * q) + q * x)
    (by positivity) (by norm_num) (fun W hW => by
      have := S2_le_53 hq hcop hα one_pos le_rfl (by linarith) hx (U := U) (by linarith) hW.1
      rwa [hmax, e] at this)
  exact h
