-- Prove2me | Definitions.hex_0f.hex_fa.Def_Helfgott_RamareWalkCorePub8
-- name    : Helfgott_RamareWalkCorePub8
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-10T03:39:02.525111+00:00
-- url     : https://prove2.me/theorems/0ffa40b9-fe9d-5fd3-a757-8430f44e1a85
-- title:
--   Ramaré numerical walk core
-- statement:
--   Mechanical import of an external Lean 4 formalization; see source.
-- source:
--   walk core

import Mathlib
import Definitions.hex_1a.hex_79.Def_TG_TernaryGoldbach_Prelim_RamareHarm
import Definitions.hex_38.hex_6e.Def_Helfgott_LogWalkPub9
set_option maxHeartbeats 1000000

/-!
# Kernel walk for `log n`, `H_n`, `∑_{k ≤ 2000} (−1)^{k+1} log k/k²` and `∑_{p ≤ n} log p/(p³ − p)`

With `D = 10³⁰`, the state at `n` bounds `D log n`, `D H_n`, `D² ∑_{k ≤ min(n, 2000)} log k/k²` over
odd and over even `k`, and `D² ∑_{p ≤ n} log p/(p³ − p)`. Each step adds the artanh bounds for
`log(1 + 1/n)` (12 terms, `Real.hasSum_log_one_add_inv`) and the rounded `D/(n+1)`, `D/(n+1)²`,
`D/(n(n+1)(n+2))`; primality of `n + 1 < 147²` is decided by trial division (`isPr_iff`). The kernel
checks the states at 24 points up to `n = 20001`.
-/

open Finset Real

namespace TernaryGoldbach.Prelim.RamPf

open TernaryGoldbach.Prelim.LogWalk

/-! ### The walk -/

structure WS where
  Llo : ℕ
  Lhi : ℕ
  Hlo : ℕ
  Hhi : ℕ
  Aplo : ℕ
  Aphi : ℕ
  Anlo : ℕ
  Anhi : ℕ
  Tlo : ℕ
  Thi : ℕ
deriving DecidableEq

def wstep (n : ℕ) (s : WS) : WS :=
  let Llo := s.Llo + incrLo n
  let Lhi := s.Lhi + incrHi n
  let w := 10 ^ 30 / ((n + 1) ^ 2)
  { Llo := Llo, Lhi := Lhi,
    Hlo := s.Hlo + 10 ^ 30 / (n + 1), Hhi := s.Hhi + 10 ^ 30 / (n + 1) + 1,
    Aplo := if n + 1 ≤ 2000 ∧ (n + 1) % 2 = 1 then s.Aplo + Llo * w else s.Aplo,
    Aphi := if n + 1 ≤ 2000 ∧ (n + 1) % 2 = 1 then s.Aphi + Lhi * (w + 1) else s.Aphi,
    Anlo := if n + 1 ≤ 2000 ∧ (n + 1) % 2 = 0 then s.Anlo + Llo * w else s.Anlo,
    Anhi := if n + 1 ≤ 2000 ∧ (n + 1) % 2 = 0 then s.Anhi + Lhi * (w + 1) else s.Anhi,
    Tlo := if isPr (n + 1) then s.Tlo + Llo * (10 ^ 30 / (n * (n + 1) * (n + 2))) else s.Tlo,
    Thi := if isPr (n + 1) then s.Thi + Lhi * (10 ^ 30 / (n * (n + 1) * (n + 2)) + 1) else s.Thi }

/-- The walk, forcing the state at each step. -/
def walkW : ℕ → ℕ → WS → Option WS
  | _, 0, s => some s
  | n, len + 1, s =>
    if s.Llo + s.Lhi + s.Hlo + s.Hhi + s.Aplo + s.Aphi + s.Anlo + s.Anhi + s.Tlo + s.Thi < 10 ^ 200 then
      walkW (n + 1) len (wstep n s) else none

/-- `∑_{k ≤ min(n, 2000), k odd} log k/k²`. -/
noncomputable def AP (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, if k ≤ 2000 ∧ k % 2 = 1 then Real.log k / (k : ℝ) ^ 2 else 0

/-- `∑_{k ≤ min(n, 2000), k even} log k/k²`. -/
noncomputable def AN (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, if k ≤ 2000 ∧ k % 2 = 0 then Real.log k / (k : ℝ) ^ 2 else 0

/-- `∑_{p ≤ n} log p/(p³ − p)`. -/
noncomputable def TP (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, if k.Prime then Real.log k / ((k : ℝ) ^ 3 - k) else 0

/-- `H_n = ∑_{k ≤ n} 1/k`. -/
noncomputable def Hn (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, 1 / (k : ℝ)

/-- The invariant. -/
def Inv (n : ℕ) (s : WS) : Prop :=
  (s.Llo : ℝ) ≤ 10 ^ 30 * Real.log n ∧ 10 ^ 30 * Real.log n ≤ s.Lhi ∧
  (s.Hlo : ℝ) ≤ 10 ^ 30 * Hn n ∧ 10 ^ 30 * Hn n ≤ s.Hhi ∧
  (s.Aplo : ℝ) ≤ 10 ^ 60 * AP n ∧ 10 ^ 60 * AP n ≤ s.Aphi ∧
  (s.Anlo : ℝ) ≤ 10 ^ 60 * AN n ∧ 10 ^ 60 * AN n ≤ s.Anhi ∧
  (s.Tlo : ℝ) ≤ 10 ^ 60 * TP n ∧ 10 ^ 60 * TP n ≤ s.Thi

theorem Inv_step {n : ℕ} (hn : 1 ≤ n) (hn' : n + 1 < 21609) {s : WS} (h : Inv n s) :
    Inv (n + 1) (wstep n s) := by
  obtain ⟨l1, l2, h1, h2, p1, p2, q1, q2, t1, t2⟩ := h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨i1, i2⟩ := incr_bounds hn
  have hlog : Real.log ((n + 1 : ℕ) : ℝ) = Real.log n + Real.log (1 + (n : ℝ)⁻¹) := by
    rw [← Real.log_mul hn0.ne' (by positivity)]; congr 1; push_cast; field_simp
  have hL1 : ((s.Llo + incrLo n : ℕ) : ℝ) ≤ 10 ^ 30 * Real.log ((n + 1 : ℕ) : ℝ) := by
    rw [hlog]; push_cast; linarith
  have hL2 : 10 ^ 30 * Real.log ((n + 1 : ℕ) : ℝ) ≤ ((s.Lhi + incrHi n : ℕ) : ℝ) := by
    rw [hlog]; push_cast; linarith
  have hlog0 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  obtain ⟨f1, f2⟩ := floor_div_bounds (10 ^ 30) (n + 1) (by omega)
  obtain ⟨g1, g2⟩ := floor_div_bounds (10 ^ 30) ((n + 1) ^ 2) (by positivity)
  have hH : Hn (n + 1) = Hn n + 1 / ((n + 1 : ℕ) : ℝ) := by
    rw [Hn, Hn, sum_Icc_succ_top (by omega)]
  have hAP : AP (n + 1) = AP n + if n + 1 ≤ 2000 ∧ (n + 1) % 2 = 1 then
      Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 else 0 := by
    rw [AP, AP, sum_Icc_succ_top (by omega)]
  have hAN : AN (n + 1) = AN n + if n + 1 ≤ 2000 ∧ (n + 1) % 2 = 0 then
      Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 else 0 := by
    rw [AN, AN, sum_Icc_succ_top (by omega)]
  have hTP : TP (n + 1) = TP n + if (n + 1).Prime then
      Real.log ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 3 - ((n + 1 : ℕ) : ℝ)) else 0 := by
    rw [TP, TP, sum_Icc_succ_top (by omega)]
  have hpr : isPr (n + 1) = true ↔ (n + 1).Prime := isPr_iff hn'
  -- the term `D² log(n+1)/(n+1)²` between `Llo' w` and `Lhi' (w+1)`
  set Lo := s.Llo + incrLo n
  set Hi := s.Lhi + incrHi n
  set w := 10 ^ 30 / ((n + 1) ^ 2)
  have hw : ((10 ^ 30 : ℕ) : ℝ) / (((n + 1) ^ 2 : ℕ) : ℝ) = 10 ^ 30 / ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
  rw [hw] at g1 g2
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hLo0 : (0 : ℝ) ≤ Lo := Nat.cast_nonneg _
  have hT1 : ((Lo * w : ℕ) : ℝ) ≤ 10 ^ 60 * (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    rw [Nat.cast_mul]
    have e : (10 : ℝ) ^ 60 * (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) =
        (10 ^ 30 * Real.log ((n + 1 : ℕ) : ℝ)) * (10 ^ 30 / ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
    rw [e]
    exact mul_le_mul hL1 g1 hw0 (by positivity)
  have hT2 : 10 ^ 60 * (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) ≤ ((Hi * (w + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, show ((w + 1 : ℕ) : ℝ) = (w : ℝ) + 1 by push_cast; ring]
    have e : (10 : ℝ) ^ 60 * (Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) =
        (10 ^ 30 * Real.log ((n + 1 : ℕ) : ℝ)) * (10 ^ 30 / ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
    rw [e]
    exact mul_le_mul hL2 g2 (by positivity) (by positivity)
  -- the term `D² log(n+1)/((n+1)³ − (n+1))`
  set w3 := 10 ^ 30 / (n * (n + 1) * (n + 2))
  obtain ⟨k1, k2⟩ := floor_div_bounds (10 ^ 30) (n * (n + 1) * (n + 2)) (by positivity)
  have hw3 : ((10 ^ 30 : ℕ) : ℝ) / ((n * (n + 1) * (n + 2) : ℕ) : ℝ) =
      10 ^ 30 / (((n + 1 : ℕ) : ℝ) ^ 3 - ((n + 1 : ℕ) : ℝ)) := by push_cast; ring_nf
  rw [hw3] at k1 k2
  have hw30 : (0 : ℝ) ≤ w3 := Nat.cast_nonneg _
  have hden : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 3 - ((n + 1 : ℕ) : ℝ) := by
    push_cast
    have : (0 : ℝ) < (n : ℝ) * (n + 1) * (n + 2) := by positivity
    nlinarith
  have hU1 : ((Lo * w3 : ℕ) : ℝ) ≤
      10 ^ 60 * (Real.log ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 3 - ((n + 1 : ℕ) : ℝ))) := by
    rw [Nat.cast_mul]
    have e : (10 : ℝ) ^ 60 * (Real.log ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 3 - ((n + 1 : ℕ) : ℝ))) =
        (10 ^ 30 * Real.log ((n + 1 : ℕ) : ℝ)) * (10 ^ 30 / (((n + 1 : ℕ) : ℝ) ^ 3 - ((n + 1 : ℕ) : ℝ))) := by
      ring
    rw [e]
    exact mul_le_mul hL1 k1 hw30 (by positivity)
  have hU2 : 10 ^ 60 * (Real.log ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 3 - ((n + 1 : ℕ) : ℝ))) ≤
      ((Hi * (w3 + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, show ((w3 + 1 : ℕ) : ℝ) = (w3 : ℝ) + 1 by push_cast; ring]
    have e : (10 : ℝ) ^ 60 * (Real.log ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 3 - ((n + 1 : ℕ) : ℝ))) =
        (10 ^ 30 * Real.log ((n + 1 : ℕ) : ℝ)) * (10 ^ 30 / (((n + 1 : ℕ) : ℝ) ^ 3 - ((n + 1 : ℕ) : ℝ))) := by
      ring
    rw [e]
    exact mul_le_mul hL2 k2 (by positivity) (by positivity)
  refine ⟨hL1, hL2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((s.Hlo + 10 ^ 30 / (n + 1) : ℕ) : ℝ) ≤ _
    have e : (10 : ℝ) ^ 30 * (Hn n + 1 / ((n + 1 : ℕ) : ℝ)) =
        10 ^ 30 * Hn n + ((10 ^ 30 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hH, e, Nat.cast_add s.Hlo]; linarith
  · show _ ≤ ((s.Hhi + 10 ^ 30 / (n + 1) + 1 : ℕ) : ℝ)
    have e : (10 : ℝ) ^ 30 * (Hn n + 1 / ((n + 1 : ℕ) : ℝ)) =
        10 ^ 30 * Hn n + ((10 ^ 30 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hH, e, Nat.cast_add (s.Hhi + 10 ^ 30 / (n + 1)) 1, Nat.cast_add s.Hhi, Nat.cast_one]; linarith
  · show ((if n + 1 ≤ 2000 ∧ (n + 1) % 2 = 1 then s.Aplo + Lo * w else s.Aplo : ℕ) : ℝ) ≤ _
    rw [hAP]; split_ifs
    · push_cast at hT1 ⊢; linarith
    · linarith
  · show _ ≤ ((if n + 1 ≤ 2000 ∧ (n + 1) % 2 = 1 then s.Aphi + Hi * (w + 1) else s.Aphi : ℕ) : ℝ)
    rw [hAP]; split_ifs
    · push_cast at hT2 ⊢; linarith
    · linarith
  · show ((if n + 1 ≤ 2000 ∧ (n + 1) % 2 = 0 then s.Anlo + Lo * w else s.Anlo : ℕ) : ℝ) ≤ _
    rw [hAN]; split_ifs
    · push_cast at hT1 ⊢; linarith
    · linarith
  · show _ ≤ ((if n + 1 ≤ 2000 ∧ (n + 1) % 2 = 0 then s.Anhi + Hi * (w + 1) else s.Anhi : ℕ) : ℝ)
    rw [hAN]; split_ifs
    · push_cast at hT2 ⊢; linarith
    · linarith
  · show ((if isPr (n + 1) then s.Tlo + Lo * w3 else s.Tlo : ℕ) : ℝ) ≤ _
    rw [hTP]
    by_cases hp : (n + 1).Prime
    · rw [if_pos (hpr.2 hp), if_pos hp, Nat.cast_add s.Tlo]; linarith
    · rw [if_neg (fun h' => hp (hpr.1 h')), if_neg hp]; linarith
  · show _ ≤ ((if isPr (n + 1) then s.Thi + Hi * (w3 + 1) else s.Thi : ℕ) : ℝ)
    rw [hTP]
    by_cases hp : (n + 1).Prime
    · rw [if_pos (hpr.2 hp), if_pos hp, Nat.cast_add s.Thi]; linarith
    · rw [if_neg (fun h' => hp (hpr.1 h')), if_neg hp]; linarith

theorem walkW_spec : ∀ (len n : ℕ) (s s' : WS), 1 ≤ n → n + len < 21609 → Inv n s →
    walkW n len s = some s' → Inv (n + len) s' := by
  intro len
  induction len with
  | zero => intro n s s' _ _ h hw; simp only [walkW, Option.some.injEq] at hw; subst hw; simpa using h
  | succ len ih =>
    intro n s s' hn hl h hw
    rw [walkW] at hw
    split_ifs at hw
    rw [show n + (len + 1) = n + 1 + len by ring]
    exact ih (n + 1) _ _ (by omega) (by omega) (Inv_step hn (by omega) h) hw

theorem Inv_one : Inv 1 ⟨0, 0, 10 ^ 30, 10 ^ 30, 0, 0, 0, 0, 0, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Hn, AP, AN, TP] <;> norm_num


