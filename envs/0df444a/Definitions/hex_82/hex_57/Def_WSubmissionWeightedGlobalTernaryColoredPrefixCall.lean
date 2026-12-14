-- Prove2me | Definitions.hex_82.hex_57.Def_WSubmissionWeightedGlobalTernaryColoredPrefixCall
-- name    : WSubmissionWeightedGlobalTernaryColoredPrefixCall
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:47:23.075796+00:00
-- url     : https://prove2.me/theorems/8257b451-7bba-5348-8d41-6f1e2d8c860c
-- title:
--   W module Submission.Weighted.Global.TernaryColoredPrefixCall
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_b1.hex_c9.Def_WSubmissionWeightedGlobalLightTernaryColoredSolver
import Definitions.hex_52.hex_8d.Def_WSubmissionWeightedGlobalLightTernaryPrefixInit
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ae.hex_c2.Def_WSubmissionThreeSumApspLangLibSqrt
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalColoredPrefixCall
open Light LightWeightedGlobalColoredSolver
set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

/-- The actual prefix initializer182 is procedure237 in the fixed per-color
executable, with every controller, replay and commit procedure relocated. -/
theorem lift {lim : Limits} {radix D E K bDigit a b scaleBase p R F m alpha2 alphaRank localQ L : ℕ}
    (raws : List ℤ) (words maps : List ℕ) (xl yl zl xr yr zr : List ℤ)
    (post : Program) (postMain : ℕ) {entry depth T : ℕ} {args : List ℤ}
    {μ : ℕ→ℤ} {Q : ℤ→(ℕ→ℤ)→Prop}
    (h : Meets lim (LightWeightedGlobalPrefixLoop.program p R F K raws words maps xl yl zl xr yr zr)
      entry depth args μ T Q) :
    Meets lim (program radix D E K bDigit a b scaleBase p R F m alpha2 alphaRank localQ L
      raws words maps xl yl zl xr yr zr post postMain) (55+entry) depth args μ T Q := by
  have hh:=(ReportingHostRelocation.meets h (budgetLibrary radix D E K bDigit a b scaleBase)).append
    (post.map (ReportingHostRelocation.relocate 252)++
      [body (252+postMain) m F p alpha2 alphaRank localQ R a b scaleBase L])
  convert hh using 1
  · unfold program libraries ReportingHostRelocation.program
    simp only [List.length_append,List.length_map,budgetLibrary_length,
      LightWeightedGlobalPrefixLoop.program_length,List.append_assoc]
  · simp only [budgetLibrary_length]

theorem main_lookup (radix D E K bDigit a b scaleBase p R F m alpha2 alphaRank localQ L : ℕ)
    (raws : List ℤ) (words maps : List ℕ) (xl yl zl xr yr zr : List ℤ)
    (post : Program) (postMain : ℕ) :
    (program radix D E K bDigit a b scaleBase p R F m alpha2 alphaRank localQ L
      raws words maps xl yl zl xr yr zr post postMain)[252+post.length]?=
      some (body (252+postMain) m F p alpha2 alphaRank localQ R a b scaleBase L) := by
  let pre:=libraries radix D E K bDigit a b scaleBase p R F raws words maps xl yl zl xr yr zr
  have hpre : pre.length=252 := libraries_length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hlen : (ReportingHostRelocation.program pre post).length=252+post.length := by
    simp only [ReportingHostRelocation.program,List.length_append,List.length_map,hpre]
  change (ReportingHostRelocation.program pre post++
    [body (pre.length+postMain) m F p alpha2 alphaRank localQ R a b scaleBase L])[252+post.length]?=_
  rw [List.getElem?_append_right (by rw [hlen]),hlen,Nat.sub_self]
  simp only [List.getElem?_cons_zero,hpre]

end ThreeSum.WeightedGlobalColoredPrefixCall
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


