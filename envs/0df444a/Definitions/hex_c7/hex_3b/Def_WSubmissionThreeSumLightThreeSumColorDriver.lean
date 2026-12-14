-- Prove2me | Definitions.hex_c7.hex_3b.Def_WSubmissionThreeSumLightThreeSumColorDriver
-- name    : WSubmissionThreeSumLightThreeSumColorDriver
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:00:03.822117+00:00
-- url     : https://prove2.me/theorems/c73ba586-723c-568d-bcd0-88c7bff314d9
-- title:
--   W module Submission.ThreeSum.LightThreeSumColorDriver
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_26.hex_4b.Def_WSubmissionThreeSumLightColorScanHost
import Definitions.hex_2d.hex_86.Def_WSubmissionThreeSumReportingHostRelocation
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Close the actual color decoder and scan around a concrete color program

The supplied program stays at its original indices. Four actual procedures
are appended: the six-cell decoder, scalar division, recursive short-circuit
scan, and parameter-header reader. The resulting program can then be
relocated by the already verified general relocation theorem.
-/

namespace ThreeSum.LightThreeSumColorDriver

open Light ColorParameters LightColorParametersCosts

set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

def extra (colorProgram : Program) (pColor : ℕ) : Program :=
  [LightColorParameters.body (colorProgram.length+1),LightSmallDivide.body,
    LightColorScan.body (colorProgram.length+2) colorProgram.length pColor,
    LightColorScanHost.body (colorProgram.length+2)]

def program (colorProgram : Program) (pColor : ℕ) : Program := colorProgram++extra colorProgram pColor

theorem program_length (colorProgram : Program) (pColor : ℕ) :
    (program colorProgram pColor).length=colorProgram.length+4 := by simp [program,extra]

def procs (colorProgram : Program) (pColor : ℕ) :
    LightColorScanHost.Procs (program colorProgram pColor) (colorProgram.length+3) where
  pScan := colorProgram.length+2
  scan := {
    pParameters := colorProgram.length
    pDivide := colorProgram.length+1
    pColor := pColor
    main := by apply getElem?_append_length_add; rfl
    parameters := by
      change (colorProgram++extra colorProgram pColor)[colorProgram.length+0]?=_
      apply getElem?_append_length_add
      rfl
    divide := by apply getElem?_append_length_add; rfl }
  main := by apply getElem?_append_length_add; rfl

theorem program_meets {lim : Limits} {colorProgram : Program} {pColor : ℕ}
    {src n params row colorTime colorDepth d : ℕ} (x : Fin n→ℤ) (μ : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word) (hspace : row+6≤lim.space)
    (hsrc : src≤row) (hparams : params<row)
    (hword : (LightColorScanHost.word n : ℤ)≤lim.word)
    (hd : d+count (width n)+colorDepth+4≤lim.depth)
    (hread : μ params=(Scales.inputBits n : ℤ))
    (hcolor : ∀ (i : ℕ) (hi : i<count (width n)) (ν : ℕ→ℤ),
      Kept μ ν row → Seg ν row (fields (parameter hi)) →
      ∀ dd : ℕ, dd+colorDepth≤lim.depth →
      Meets lim colorProgram pColor dd [src,n,params,row,row+6] ν colorTime
        (fun r ξ => (r=0 ∨ r=1) ∧
          (r=1 ↔ ColorClassLists.witness (parameter hi) x) ∧ Kept ν ξ row)) :
    Meets lim (program colorProgram pColor) (colorProgram.length+3) d
      [src,n,params,row] μ (LightColorScanHost.time colorTime n)
      (fun r ξ => (r=0 ∨ r=1) ∧ (r=1 ↔ Coloring.DistinctZeroSum x) ∧ Kept μ ξ row) := by
  apply (procs colorProgram pColor).meets x μ hw hspace hsrc hparams hword hd hread
  intro i hi ν hkeep hrow dd hdepth
  exact (hcolor i hi ν hkeep hrow dd hdepth).append (extra colorProgram pColor)

end ThreeSum.LightThreeSumColorDriver
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


