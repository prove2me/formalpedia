-- Prove2me | Definitions.hex_9b.hex_e5.Def_WSubmissionWeightedGlobalLightTernaryGlobalPrelude
-- name    : WSubmissionWeightedGlobalLightTernaryGlobalPrelude
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:27:57.342487+00:00
-- url     : https://prove2.me/theorems/9be59aaf-21ad-5c14-a9d2-4e284212bb6e
-- title:
--   W module Submission.Weighted.Global.LightTernaryGlobalPrelude
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_20.hex_bb.Def_WSubmissionWeightedGlobalLightTernaryDimensions
import Definitions.hex_4a.hex_3a.Def_WSubmissionWeightedGlobalLightExtensionBackendSetup
import Definitions.hex_e8.hex_90.Def_WSubmissionThreeSumLightScales
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! Actual global dimensions and extension backend, prepared once before the
coloring loop. The input magnitude n^κ and all returned pointers are computed. -/
noncomputable section
namespace ThreeSum.LightWeightedGlobalGlobalPrelude
open Light

def dimensionsLibrary (M b p K : ℕ) : Program :=
  ReportingHostRelocation.program LightScales.program (LightWeightedGlobalDimensions.program M b p K)
def backendLibrary (M b p K : ℕ) : Program :=
  ReportingHostRelocation.program (dimensionsLibrary M b p K) LightWeightedGlobalExtensionBackendSetup.program
def libraries (M b p K : ℕ) : Program :=
  ReportingHostRelocation.program (backendLibrary M b p K) LightNatPower.program

/-- Arguments n,free. Output is a real ten-cell header at free. -/
def body (baseM b p K κ : ℕ) : Stmt :=
  .call 48 [v 0,k κ] 2 ;;
  .set 3 (v 1 +' k 10) ;;
  .set 4 (v 3 +' k 19) ;;
  .set 9 (v 4 +' k 4) ;;
  .call 0 [v 0,v 3] 18 ;;
  .call 5 [v 0,v 2,v 4] 18 ;;
  .set 5 (M (v 4)) ;;
  .set 6 (M (v 4 +' k 1)) ;;
  .set 7 (M (v 4 +' k 2)) ;;
  .set 8 (M (v 4 +' k 3)) ;;
  .call 47 [k p,v 7,v 8,v 6,v 9] 10 ;;
  .set 11 (v 8 *' v 8) ;;
  .set 12 (v 6 +' k 2) ;;
  .set 13 (v 9 +' k 4 *' v 7 +' k 11 +' v 11 +' v 11 *' v 12) ;;
  .set 14 (v 7 +' k p +' v 8 +' v 6 +' k 2) ;;
  .call 48 [v 14,k 6] 15 ;;
  .set 16 (v 9 +' k 100000000 *' v 15) ;;
  .store (v 1) (v 0) ;;
  .store (v 1 +' k 1) (v 2) ;;
  .store (v 1 +' k 2) (v 5) ;;
  .store (v 1 +' k 3) (v 6) ;;
  .store (v 1 +' k 4) (v 7) ;;
  .store (v 1 +' k 5) (v 8) ;;
  .store (v 1 +' k 6) (v 3) ;;
  .store (v 1 +' k 7) (v 13) ;;
  .store (v 1 +' k 8) (v 16) ;;
  .store (v 1 +' k 9) (v 10) ;;
  .set 0 (v 1)

def program (M b p K κ : ℕ) : Program := libraries M b p K++[body M b p K κ]

@[simp] theorem dimensionsLibrary_length (M b p K : ℕ) :
    (dimensionsLibrary M b p K).length=9 := rfl
@[simp] theorem backendLibrary_length (M b p K : ℕ) :
    (backendLibrary M b p K).length=48 := rfl
@[simp] theorem libraries_length (M b p K : ℕ) : (libraries M b p K).length=49 := rfl
@[simp] theorem program_length (M b p K κ : ℕ) : (program M b p K κ).length=50 := rfl

 def params (free : ℕ) :=free+10
 def dimensions (free : ℕ) :=free+29
 def backend (free : ℕ) :=free+33
 def finish (free d p q J : ℕ) :=backend free+LightExtensionBackendLayout.reserve d p q J

def header (n U r J d p q free c : ℕ) : List ℤ :=
  [n,U,r,J,d,q,params free,LightExtensionBackendLayout.physical (backend free) d q J,
    finish free d p q J,c+1]

end ThreeSum.LightWeightedGlobalGlobalPrelude
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


