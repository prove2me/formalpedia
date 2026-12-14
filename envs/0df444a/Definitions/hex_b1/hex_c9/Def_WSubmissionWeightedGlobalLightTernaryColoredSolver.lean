-- Prove2me | Definitions.hex_b1.hex_c9.Def_WSubmissionWeightedGlobalLightTernaryColoredSolver
-- name    : WSubmissionWeightedGlobalLightTernaryColoredSolver
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:32:18.331471+00:00
-- url     : https://prove2.me/theorems/b1c92451-c5e2-5b10-b51f-4aee2e7c49ef
-- title:
--   W module Submission.Weighted.Global.LightTernaryColoredSolver
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_97.hex_cb.Def_WSubmissionWeightedGlobalLightTernaryColorPreparation
import Definitions.hex_02.hex_bb.Def_WSubmissionWeightedGlobalLightTernaryArenaTemplate
import Definitions.hex_b2.hex_fa.Def_WSubmissionThreeSumLightTernaryInitialBudgets
import Definitions.hex_dd.hex_cc.Def_WSubmissionWeightedGlobalLightTernaryPrefixLoop
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! The actual per-color driver: original matrices, deterministic arena,
initial integer budgets, every selected prefix, then the prepared reporter. -/
noncomputable section
namespace ThreeSum.LightWeightedGlobalColoredSolver
open Light
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000

def arenaLibrary (D E : ℕ) : Program := ReportingHostRelocation.program
  (LightWeightedGlobalColorPreparation.program 2) (LightWeightedGlobalArenaTemplate.program D E)

/-- The first library's radix is replaced by the fixed signed radix. -/
def prepArena (radix D E : ℕ) : Program := ReportingHostRelocation.program
  (LightWeightedGlobalColorPreparation.program radix) (LightWeightedGlobalArenaTemplate.program D E)
def budgetLibrary (radix D E K bDigit a b scaleBase : ℕ) : Program :=
  ReportingHostRelocation.program (prepArena radix D E) (LightTernaryInitialBudgets.program K bDigit a b scaleBase)
def libraries (radix D E K bDigit a b scaleBase p R F : ℕ)
    (raws : List ℤ) (words maps : List ℕ) (xl yl zl xr yr zr : List ℤ) : Program :=
  ReportingHostRelocation.program (budgetLibrary radix D E K bDigit a b scaleBase)
    (LightWeightedGlobalPrefixLoop.program p R F K raws words maps xl yl zl xr yr zr)

/-- After preparation reg5 is its nineteen-cell runtime header. -/
def H (i : ℕ) : Expr :=M (v 5 +' k i)
def A (slot : ℕ) : Expr :=v 6 +' k slot *' v 7

def arenaArgs (p R F : ℕ) : List Expr :=
  [v 1 +' H 14,v 6,H 6,H 3,H 7,H 5,H 8,H 9,H 10,H 6,H 7,H 18,H 16,
    k p,k R,k F,H 17,k 0,k 0,k 0,k 0,k 0,k 0]

def loopArgs (m F p alpha2 alphaRank localQ R a b scaleBase : ℕ) : List Expr :=
  [H 15,k m,k F,k p,v 9,v 6,v 10,v 11,k alpha2,k alphaRank,k localQ,k R,H 16,
    k a,k b,k scaleBase,v 8]

def cleanupArgs : List Expr :=
  [H 0,H 1,H 2,H 3,H 4,H 5,A 4,A 5,A 7,A 8,v 12,A 6,v 14,
    A 9,A 10,A 16,A 16 +' H 3,
    A 16 +' H 3 +' k 1,A 16 +' H 3 +' k 1 +' k 2 *' H 5,A 17,A 17 +' H 5]

def hostArgs : List Expr := (List.range 106).map fun i =>
  if i=11 ∨ i=34 then k 0 else M (v 10 +' k i)

def postArgs : List Expr :=cleanupArgs++
  [A 10,A 16,A 16 +' H 3,A 16 +' H 3 +' k 1 +' k 2 *' H 5,A 17,A 17 +' H 5]++
  [H 0,H 1,A 26,A 19,A 25,M (v 10 +' k 104)]++
  [A 10,k 0,A 16 +' H 3 +' k 1 +' k 2 *' H 5,k 0,A 28,A 29,A 25,
    M (v 10 +' k 104),A 53]++hostArgs

@[simp] theorem arenaArgs_length (p R F : ℕ) : (arenaArgs p R F).length=23 := rfl
@[simp] theorem loopArgs_length (m F p alpha2 alphaRank localQ R a b scaleBase : ℕ) :
    (loopArgs m F p alpha2 alphaRank localQ R a b scaleBase).length=17 := rfl
@[simp] theorem postArgs_length : postArgs.length=148 := rfl

def body (pPost m F p alpha2 alphaRank localQ R a b scaleBase L : ℕ) : Stmt :=
  .call 50 [v 0,v 1,v 2,v 3,v 4] 5 ;;
  .ite (v 5 =' k 0) (.set 0 (k 0)) (
    .set 6 (H 13) ;;
    .call 52 (arenaArgs p R F) 15 ;;
    .set 7 (M (v 6 +' k 1) -' M (v 6)) ;;
    .set 8 (A 2) ;; .set 9 (A 3) ;; .set 10 (A 1) ;; .set 11 (A 13) ;;
    .call 54 [v 1,H 16,H 9,v 8,v 8 +' k 48] 15 ;;
    .call 249 (loopArgs m F p alpha2 alphaRank localQ R a b scaleBase) 12 ;;
    .set 13 (k L *' H 15) ;;
    .set 14 (k 2 *' v 13) ;;
    .call pPost postArgs 0)

def program (radix D E K bDigit a b scaleBase p R F m alpha2 alphaRank localQ L : ℕ)
    (raws : List ℤ) (words maps : List ℕ) (xl yl zl xr yr zr : List ℤ)
    (post : Program) (postMain : ℕ) : Program :=
  let pre:=libraries radix D E K bDigit a b scaleBase p R F raws words maps xl yl zl xr yr zr
  ReportingHostRelocation.program pre post++
    [body (pre.length+postMain) m F p alpha2 alphaRank localQ R a b scaleBase L]

@[simp] theorem prepArena_length (radix D E : ℕ) : (prepArena radix D E).length=53 := rfl
@[simp] theorem budgetLibrary_length (radix D E K bDigit a b scaleBase : ℕ) :
    (budgetLibrary radix D E K bDigit a b scaleBase).length=55 := rfl
@[simp] theorem libraries_length (radix D E K bDigit a b scaleBase p R F : ℕ)
    (raws : List ℤ) (words maps : List ℕ) (xl yl zl xr yr zr : List ℤ) :
    (libraries radix D E K bDigit a b scaleBase p R F raws words maps xl yl zl xr yr zr).length=252 := by
  simp [libraries,ReportingHostRelocation.program]

end ThreeSum.LightWeightedGlobalColoredSolver
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


