-- Prove2me | Definitions.hex_97.hex_cb.Def_WSubmissionWeightedGlobalLightTernaryColorPreparation
-- name    : WSubmissionWeightedGlobalLightTernaryColorPreparation
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:29:13.609965+00:00
-- url     : https://prove2.me/theorems/97cb3cbf-f196-57a9-99c3-f622501923e4
-- title:
--   W module Submission.Weighted.Global.LightTernaryColorPreparation
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_f0.hex_76.Def_WSubmissionThreeSumLightTernaryColorPrelude
import Definitions.hex_5c.hex_24.Def_WSubmissionThreeSumLightTernarySignedMatrix
import Definitions.hex_16.hex_7e.Def_WSubmissionThreeSumLightTernaryCarryCodes
import Definitions.hex_08.hex_b3.Def_WSubmissionThreeSumLightTernaryRequesterMatrix
import Definitions.hex_9b.hex_e5.Def_WSubmissionWeightedGlobalLightTernaryGlobalPrelude
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! Actual per-color normalization, original signed rows and all carry
requesters. Every matrix and runtime pointer is allocated by this program. -/
namespace ThreeSum.LightWeightedGlobalColorPreparation
open Light
set_option maxRecDepth 20000

def leftLibrary : Program := ReportingHostRelocation.program
  LightTernaryColorPrelude.program (LightTernarySignedMatrix.program false)
def rightLibrary : Program := ReportingHostRelocation.program leftLibrary
  (LightTernarySignedMatrix.program true)
def carryLibrary : Program := ReportingHostRelocation.program rightLibrary LightTernaryCarryCodes.program
def libraries : Program := ReportingHostRelocation.program carryLibrary LightTernaryRequesterMatrix.program

def fields : List ℕ := [6,7,8,9,10,11,19,20,21,23,24,25,26,27,12,13,14,15,16]
def stores : ℕ→List ℕ→Stmt
  | _,[]=>.skip
  | offset,reg::rest=>.store (v 18 +' k offset) (v reg) ;; stores (offset+1) rest

def buildBody (radix : ℕ) : Stmt :=
  .set 12 (M (v 2 -' k 9)) ;;
  .set 13 (M (v 2 -' k 8)) ;;
  .set 14 (M (v 2 -' k 7)) ;;
  .set 15 (M (v 2 -' k 5)) ;;
  .set 16 (M (v 2 -' k 3)) ;;
  .set 17 (M (v 2) +' k 1) ;;
  .set 18 (v 4 +' k 100 *' (v 1 +' v 17 +' k 1)) ;;
  .set 19 (v 18 +' k 19) ;;
  .set 20 (v 19 +' v 9 *' (v 14 +' k 2)) ;;
  .call 37 [k 2,v 14] 22 ;;
  .set 23 (v 7 *' v 22) ;;
  .set 25 (v 20 +' v 11 *' (v 14 +' k 2)) ;;
  .set 24 (v 25 +' v 22 *' (v 14 +' k 1)) ;;
  .set 21 (v 24 +' v 23) ;;
  .set 26 (v 21 +' v 23 *' (v 14 +' k 2)) ;;
  .set 27 (v 26 +' k 100 *' (v 12 +' v 22 +' v 14 +' k 1)) ;;
  .call 28 [v 8,v 9,v 12,v 14,k radix,v 19,v 26] 28 ;;
  .call 32 [v 10,v 11,v 12,v 14,k radix,v 20,v 26] 28 ;;
  .call 36 [v 14,v 25,v 26] 28 ;;
  .call 49 [v 6,v 7,v 12,v 14,k radix,v 25,v 22,v 24,v 21,v 26] 28 ;;
  stores 0 fields ;;
  .set 0 (v 18)

/-- Same five arguments as the actual coloring loop. Zero denotes an empty
class; otherwise the result points to the actual nineteen-field header. -/
def body (radix : ℕ) : Stmt :=
  .call 27 [v 0,v 1,v 2,v 3,v 4] 5 ;;
  .set 6 (M (v 5)) ;; .set 7 (M (v 5 +' k 1)) ;;
  .set 8 (M (v 5 +' k 2)) ;; .set 9 (M (v 5 +' k 3)) ;;
  .set 10 (M (v 5 +' k 4)) ;; .set 11 (M (v 5 +' k 5)) ;;
  .ite (v 7 =' k 0) (.set 0 (k 0))
    (.ite (v 9 =' k 0) (.set 0 (k 0))
      (.ite (v 11 =' k 0) (.set 0 (k 0)) (buildBody radix)))

def program (radix : ℕ) : Program :=libraries++[body radix]
@[simp] theorem leftLibrary_length : leftLibrary.length=32 := rfl
@[simp] theorem rightLibrary_length : rightLibrary.length=36 := rfl
@[simp] theorem carryLibrary_length : carryLibrary.length=42 := rfl
@[simp] theorem libraries_length : libraries.length=50 := rfl
@[simp] theorem program_length (radix : ℕ) : (program radix).length=51 := rfl

def headerAt (free n W : ℕ) :=free+100*(n+W+1)
def bMatrix (free n W : ℕ) :=headerAt free n W+19
def cMatrix (free n W nB J : ℕ) :=bMatrix free n W+nB*(J+2)
def carry (free n W nA nB nC J : ℕ) :=cMatrix free n W nB J+nC*(J+2)
def positions (free n W nA nB nC J : ℕ) :=carry free n W nA nB nC J+2^J*(J+1)
def oMatrix (free n W nA nB nC J : ℕ) :=positions free n W nA nB nC J+nA*2^J
def work (free n W nA nB nC J : ℕ) :=oMatrix free n W nA nB nC J+nA*2^J*(J+2)
def arenaFree (free n W nA nB nC J U : ℕ) :=work free n W nA nB nC J+100*(U+2^J+J+1)

end ThreeSum.LightWeightedGlobalColorPreparation
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


