-- Prove2me | Definitions.hex_5d.hex_a3.Def_Helfgott_SmallPsi700
-- name    : Helfgott_SmallPsi700
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T03:12:27.82453+00:00
-- url     : https://prove2.me/theorems/5da37206-a457-5e47-9aa1-d444f331d41c
-- title:
--   Kernel-checked psi bound for n up to 700
-- statement:
--   Mechanical import of an external Lean 4 formalization; see source.
-- source:
--   calr3/ternary-goldbach Prelim/SmallPsi700.lean

import Definitions.hex_60.hex_8e.Def_V2T4_SmallPsi

/-! `ψ(n) < 1.03883 n` for `1 ≤ n ≤ 700`, kernel-checked (extends `Small.psi_lt_small`). -/

open Finset

namespace TernaryGoldbach.Prelim.Small

theorem loop_700 : loop 103883 100000 700 0 1 = true := by decide +kernel

/-- `ψ(n) < 1.03883 n` for `1 ≤ n ≤ 700` (kernel-checked). -/
theorem psi_lt_small_700 {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 700) :
    ∑ m ∈ Icc 1 n, (ArithmeticFunction.vonMangoldt m : ℝ) < 1.03883 * n := by
  have hchk := loop_spec 103883 100000 700 0 (by rw [lcmUpto_zero]; exact loop_700) n
    (by omega) (by omega)
  have hlog := log_lt_of_chk (by norm_num) (Nat.lcmUpto_pos n) hchk
  have hψ := Chebyshev.psi_eq_log_lcmUpto n
  have e : Chebyshev.psi n = ∑ m ∈ Icc 1 n, (ArithmeticFunction.vonMangoldt m : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast]; rfl
  rw [← e, hψ]
  norm_num at hlog ⊢
  linarith

end TernaryGoldbach.Prelim.Small


