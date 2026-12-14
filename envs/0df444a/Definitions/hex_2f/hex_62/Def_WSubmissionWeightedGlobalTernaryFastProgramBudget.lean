-- Prove2me | Definitions.hex_2f.hex_62.Def_WSubmissionWeightedGlobalTernaryFastProgramBudget
-- name    : WSubmissionWeightedGlobalTernaryFastProgramBudget
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:18:22.298911+00:00
-- url     : https://prove2.me/theorems/2f62c2c0-a6e6-57a4-bbc2-b9800901fc77
-- title:
--   W module Submission.Weighted.Global.TernaryFastProgramBudget
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_44.hex_98.Def_WSubmissionWeightedGlobalTernaryFastProgramResources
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
namespace ThreeSum.WeightedGlobalFastProgramBudget
open Light StageBounds ArithmeticStageBounds LightColorParametersCosts
open Filter
open scoped Topology

theorem color_count : PowerBound (fun n=>ColorParameters.count (width n)) 0 := by
  have hp := width_powerBound.pow 2
  have hh := (PowerBound.const 81).mul hp
  simpa only [ColorParameters.count,zero_mul,mul_zero,zero_add] using hh

/-- The actual finite coloring enumeration adds only a subpolynomial
factor to the running time of the included per-color program. -/
theorem scan {T : ℕ→ℕ} {a : ℝ} (hT : PowerBound T a) (ha : 0≤a) :
    PowerBound (fun n=>LightColorScanHost.time (T n) n) a := by
  have hc := color_count
  have h100 := ((PowerBound.const 100).mul hc).mono_exponent (by simpa only [zero_add] using ha)
  have hinner := (h100.add_same hT).add_same ((PowerBound.const 3000).mono_exponent ha)
  have hmain : PowerBound
      (fun n=>ColorParameters.count (width n)*(100*ColorParameters.count (width n)+T n+3000)) a := by
    simpa only [zero_add] using hc.mul hinner
  have hh := (hmain.add_same ((PowerBound.const 100).mono_exponent ha)).add_same
    ((PowerBound.const 100).mono_exponent ha)
  simpa only [LightColorScanHost.time,LightColorScan.time] using hh

/-- All actual once-per-input setup and the complete coloring scan retain
the child's proved exponent. No caller address enters the time bound. -/
theorem full {m b p K κ : ℕ} [Fact p.Prime] (hm : 0<m) (hb : 1<b)
    {T : ℕ→ℕ} {a : ℝ} (hT : PowerBound T a) (ha : 0≤a) :
    PowerBound (fun n=>LightWeightedGlobalFastProgramProof.time (WeightedGlobalCoverScale.outputSize m) b p K κ (T n) n) a := by
  have hg : PowerBound (WeightedGlobalGlobalPreludeTime.uniformTime (WeightedGlobalCoverScale.outputSize m) b p K κ) 0 := by
    intro δ hδ
    simpa only [zero_add] using
      WeightedGlobalGlobalPreludeTime.uniform_eventually (p:=p) (K:=K) (κ:=κ) hm hb hδ
  exact ((hg.mono_exponent ha).add_same (scan hT ha)).add_same
    ((PowerBound.const 1000).mono_exponent ha)

end ThreeSum.WeightedGlobalFastProgramBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


