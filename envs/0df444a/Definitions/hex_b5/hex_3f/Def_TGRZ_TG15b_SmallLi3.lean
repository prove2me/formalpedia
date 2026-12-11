-- Prove2me | Definitions.hex_b5.hex_3f.Def_TGRZ_TG15b_SmallLi3
-- name    : TGRZ_TG15b_SmallLi3
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T09:23:44.034978+00:00
-- url     : https://prove2.me/theorems/b53f49ba-c2aa-5c62-bdc1-6684b1fbdc3b
-- title:
--   SmallLiouville chunk 70-77
-- statement:
--   SmallLiouville chunk: kernel-certified boundaries 70..77 and c_70..c_77.

import Definitions.hex_02.hex_4a.Def_TGRZ_TG15b_SmallLi2
import Mathlib

/-!
# `|∑_{n ≤ k} λ(n)/n| log(k + 1) ≤ 0.99` for `1 ≤ k ≤ 10⁵`, checked by the kernel

`λ(n) = (−1)^{Ω(n)}`, with `Ω(n)` computed by trial division (`omTD`, proved correct). The kernel walks
`n = 1, …, 10⁵` keeping `P(k) = ∑_{n ≤ k, λ(n) = 1} ⌊10¹²/n⌋` and `Q(k)` (the same for `λ(n) = −1`),
so that `|10¹² ∑_{n ≤ k} λ(n)/n − (P(k) − Q(k))| ≤ k`, and checks
`100 (|P(k) − Q(k)| + k) u ≤ 99·10¹⁸` at every `k`, where `log(k + 1) < u/10⁶` on the chunk (`chkStep`).
The state `(P, Q)` is certified at the 105 chunk boundaries.
-/

open Finset ArithmeticFunction

namespace TernaryGoldbach.Prelim.SmallLiou

open TernaryGoldbach.Prelim (lam)
open TernaryGoldbach.Prelim.Small (chkStep log_lt_of_chk)

/-! ### `Ω` by trial division -/

/-- `Ω(m)` by trial division from `d` (`d = 2` or odd), or `none` when out of fuel. -/

theorem w_70 : walk 11113568 66074 5839050880724 5836702923974 1000 = some (5846968462380, 5843806390460) := by decide +kernel

theorem u_70 : chkStep 11113568 (10 ^ 6) 1 67075 = true := by decide +kernel

theorem w_71 : walk 11128366 67074 5846968462380 5843806390460 1000 = some (5853983479599, 5851590124485) := by decide +kernel

theorem u_71 : chkStep 11128366 (10 ^ 6) 1 68075 = true := by decide +kernel

theorem w_72 : walk 11142949 68074 5853983479599 5851590124485 1000 = some (5861682598316, 5858473943857) := by decide +kernel

theorem u_72 : chkStep 11142949 (10 ^ 6) 1 69075 = true := by decide +kernel

theorem w_73 : walk 11157322 69074 5861682598316 5858473943857 1000 = some (5868769148942, 5865760722274) := by decide +kernel

theorem u_73 : chkStep 11157322 (10 ^ 6) 1 70075 = true := by decide +kernel

theorem w_74 : walk 11171492 70074 5868769148942 5865760722274 1000 = some (5875896313568, 5872803218018) := by decide +kernel

theorem u_74 : chkStep 11171492 (10 ^ 6) 1 71075 = true := by decide +kernel

theorem w_75 : walk 11185464 71074 5875896313568 5872803218018 1000 = some (5882727623294, 5879943591401) := by decide +kernel

theorem u_75 : chkStep 11185464 (10 ^ 6) 1 72075 = true := by decide +kernel

theorem w_76 : walk 11199243 72074 5882727623294 5879943591401 1000 = some (5889329542111, 5887120834489) := by decide +kernel

theorem u_76 : chkStep 11199243 (10 ^ 6) 1 73075 = true := by decide +kernel

theorem w_77 : walk 11212834 73074 5889329542111 5887120834489 1000 = some (5896615747444, 5893426503484) := by decide +kernel

theorem u_77 : chkStep 11212834 (10 ^ 6) 1 74075 = true := by decide +kernel

theorem c_70 : (Pt 67074 = 5846968462380 ∧ Qt 67074 = 5843806390460) ∧ ∀ k, 66074 < k → k ≤ 67074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_70 u_70 (by norm_num) c_69.1

theorem c_71 : (Pt 68074 = 5853983479599 ∧ Qt 68074 = 5851590124485) ∧ ∀ k, 67074 < k → k ≤ 68074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_71 u_71 (by norm_num) c_70.1

theorem c_72 : (Pt 69074 = 5861682598316 ∧ Qt 69074 = 5858473943857) ∧ ∀ k, 68074 < k → k ≤ 69074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_72 u_72 (by norm_num) c_71.1

theorem c_73 : (Pt 70074 = 5868769148942 ∧ Qt 70074 = 5865760722274) ∧ ∀ k, 69074 < k → k ≤ 70074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_73 u_73 (by norm_num) c_72.1

theorem c_74 : (Pt 71074 = 5875896313568 ∧ Qt 71074 = 5872803218018) ∧ ∀ k, 70074 < k → k ≤ 71074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_74 u_74 (by norm_num) c_73.1

theorem c_75 : (Pt 72074 = 5882727623294 ∧ Qt 72074 = 5879943591401) ∧ ∀ k, 71074 < k → k ≤ 72074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_75 u_75 (by norm_num) c_74.1

theorem c_76 : (Pt 73074 = 5889329542111 ∧ Qt 73074 = 5887120834489) ∧ ∀ k, 72074 < k → k ≤ 73074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_76 u_76 (by norm_num) c_75.1

theorem c_77 : (Pt 74074 = 5896615747444 ∧ Qt 74074 = 5893426503484) ∧ ∀ k, 73074 < k → k ≤ 74074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_77 u_77 (by norm_num) c_76.1


