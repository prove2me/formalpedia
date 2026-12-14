-- Prove2me | Definitions.hex_3a.hex_b3.Def_WSubmissionWeightedGlobalTernaryExecutable
-- name    : WSubmissionWeightedGlobalTernaryExecutable
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:43:49.974931+00:00
-- url     : https://prove2.me/theorems/3ab3086a-20ed-5af4-a8b3-89a6ac438f7a
-- title:
--   W module Submission.Weighted.Global.TernaryExecutable
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_12.hex_69.Def_WSubmissionWeightedGlobalLightTernaryFastProgram
import Definitions.hex_b0.hex_d0.Def_WSubmissionWeightedGlobalLightTernaryPreparedPostSelection
import Definitions.hex_08.hex_45.Def_WSubmissionThreeSumTernaryCanonicalDictionaries
import Definitions.hex_04.hex_fa.Def_WSubmissionWeightedGlobalTernaryArenaSourceSetup
import Definitions.hex_06.hex_07.Def_WSubmissionWeightedGlobalTernaryGoodOutputCatalog
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! A single fixed finite executable built only from the actual canonical
local catalogs and the verified component libraries. All input-dependent
counts, pointers, fields, rows and selected prefixes are runtime data. -/
noncomputable section
namespace ThreeSum.WeightedGlobalExecutable
open Light WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps TernaryCanonicalDictionaries
variable {p m F : ℕ} [Fact p.Prime]

def leftRecords (maps : Fin F→Weight m p) (cap : ℕ) :=records (α := fixedAlpha m) false maps cap
def rightRecords (maps : Fin F→Weight m p) (cap : ℕ) :=records (α := fixedAlpha m) true maps cap

def reporting (maps : Fin F→Weight m p) (cap K : ℕ) : Program :=
  LightWeightedGlobalPreparedPostSelection.closedProgram
    ((leftRecords maps cap).map (native false maps)) ((leftRecords maps cap).map wordCode)
    ((leftRecords maps cap).map mapCode) ((rightRecords maps cap).map (native true maps))
    ((rightRecords maps cap).map wordCode) ((rightRecords maps cap).map mapCode) (2*p^K)

def reportingMain (K : ℕ) :=139*(TernaryMomentSchedule.channels (2*(2*p^K)+1)).length+24

def color (maps : Fin F→Weight m p) (τ cap M radix K D E : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) : Program :=
  LightWeightedGlobalColoredSolver.program radix D E K radix
    (p^(2*K)) (9*F*M*(WeightedGlobalGoodOutputCatalog.Rbar m)^K)
    (2^((fixedPi m 2)*K)) p (4^(fixedLength m)) F m (fixedAlpha m 2)
    (WeightedGlobalArenaSourceSetup.alphaRank m) (TernaryCodeSemantics.address Q.val) (fixedLength m)
    (WeightedGlobalGoodOutputCatalog.raws maps τ) (WeightedGlobalGoodOutputCatalog.wordCodes maps τ)
    (WeightedGlobalGoodOutputCatalog.mapCodes maps τ)
    ((leftRecords maps cap).map (native false maps)) ((leftRecords maps cap).map wordCode)
    ((leftRecords maps cap).map mapCode) ((rightRecords maps cap).map (native true maps))
    ((rightRecords maps cap).map wordCode) ((rightRecords maps cap).map mapCode)
    (reporting maps cap K) (reportingMain (p := p) K)

def colorMain (K : ℕ) :=252+(reportingMain (p := p) K+1)

def program (maps : Fin F→Weight m p) (τ cap M radix K D E κ : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) : Program :=
  LightWeightedGlobalFastProgram.program M radix p K κ (color maps τ cap M radix K D E Q)
    (colorMain (p := p) K)

def main (K : ℕ) :=54+(colorMain (p := p) K+1)

@[simp] theorem reporting_length (maps : Fin F→Weight m p) (cap K : ℕ) :
    (reporting maps cap K).length=reportingMain (p := p) K+1 := by
  simp only [reporting,LightWeightedGlobalPreparedPostSelection.closedProgram_length,reportingMain] <;> omega

@[simp] theorem color_length (maps : Fin F→Weight m p) (τ cap M radix K D E : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) :
    (color maps τ cap M radix K D E Q).length=colorMain (p := p) K+1 := by
  unfold color LightWeightedGlobalColoredSolver.program
  simp only [List.length_append,ReportingHostRelocation.program,List.length_map,
    LightWeightedGlobalColoredSolver.libraries_length,reporting_length,List.length_cons,List.length_nil,colorMain] <;> omega

@[simp] theorem program_length (maps : Fin F→Weight m p) (τ cap M radix K D E κ : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) :
    (program maps τ cap M radix K D E κ Q).length=main (p := p) K+1 := by
  simp only [program,LightWeightedGlobalFastProgram.program_length,color_length,main] <;> omega

theorem main_lookup (maps : Fin F→Weight m p) (τ cap M radix K D E κ : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) :
    (program maps τ cap M radix K D E κ Q)[main (p := p) K]?=
      some (LightWeightedGlobalFastProgram.body
        (LightWeightedGlobalFastProgram.hostEntry (color maps τ cap M radix K D E Q))) := by
  have hh := LightWeightedGlobalFastProgram.main_lookup M radix p K κ
    (color maps τ cap M radix K D E Q) (colorMain (p := p) K)
  simpa only [program,LightWeightedGlobalFastProgram.mainEntry,color_length,main] using hh

end ThreeSum.WeightedGlobalExecutable
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


