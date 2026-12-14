-- Prove2me | Definitions.hex_a3.hex_43.Def_WSubmissionWeightedGlobalTernaryArenaSourceLayout
-- name    : WSubmissionWeightedGlobalTernaryArenaSourceLayout
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T19:40:04.14919+00:00
-- url     : https://prove2.me/theorems/a3432940-1d58-54a3-a8f2-f89581b8df06
-- title:
--   W module Submission.Weighted.Global.TernaryArenaSourceLayout
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_01.hex_1f.Def_WSubmissionWeightedGlobalTernaryArenaLayout
import Definitions.hex_29.hex_8b.Def_WSubmissionThreeSumTernarySourceExecutionFactory
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

namespace ThreeSum.WeightedGlobalArenaSourceLayout
open WeightedGlobalArenaLayout TernarySourceExecutionFactory LightTernarySourceHost

def setup (S : Setup) (free C start : ℕ) : Setup :=
  { S with
    base0 := addr free C start
    dst0 := addr free C (start+1)
    base1 := addr free C (start+2)
    dst1 := addr free C (start+3)
    base2 := addr free C (start+4)
    dst2 := addr free C (start+5)
    free := addr free C (start+6)
    keyBase := addr free C (start+7)
    valueBase := addr free C (start+8) }


theorem radix_space_translate (dst m j : ℕ) :
    LightRadixKeys.space dst m j=dst+LightRadixKeys.space 0 m j := by
  unfold LightRadixKeys.space
  omega

theorem join_space_translate (free M NL NR U : ℕ) (input dictionary : ℕ→ℤ) :
    LightWantedSetup.space free M input dictionary NL NR U 0 0=
      free+LightWantedSetup.space 0 M input dictionary NL NR U 0 0 := by
  have hp : LightWantedSetup.pairBase free NL NR M=
      free+LightWantedSetup.pairBase 0 NL NR M := by
    unfold LightWantedSetup.pairBase LightWantedSetup.bucketBase LightWantedSetup.rightCodes
      LightWantedSetup.leftCodes LightSourceBucketSetup.next
    omega
  unfold LightWantedSetup.space LightSourceResidues.space
  rw [hp]
  omega

structure Geometry (S : Setup) (space : ℕ) : Prop where
  base0 : S.base0+S.xs.length≤S.dst0
  next0 : LightRadixKeys.space S.dst0 S.xs.length S.J≤S.base1
  base1 : S.base1+S.xs.length≤S.dst1
  next1 : LightRadixKeys.space S.dst1 S.xs.length S.J≤S.base2
  base2 : S.base2+S.xs.length≤S.dst2
  initEnd : LightRadixKeys.space S.dst2 S.xs.length S.J≤S.free
  keyBase : LightWantedSetup.space S.free S.M S.input (dictionary S.xs S.p0 S.J)
    S.NL (size S.xs S.J) S.U 0 0≤S.keyBase
  keyEnd : S.keyBase+count S.xs S.p0 S.J S.M S.NL S.input≤S.valueBase
  values : S.valueBase+S.groups*S.bank≤space

/-- All three actual Cartesian dictionaries, the actual residue join and
the grouped weighted histogram fit distinct literal arena slots. -/
theorem geometry {free C start space : ℕ} (S : Setup)
    (hs : start=30 ∨ start=39) (hend : finish free C≤space)
    (hlocal : S.xs.length≤C) (hradix : LightRadixKeys.space 0 S.xs.length S.J≤C)
    (hjoin : LightWantedSetup.space 0 S.M S.input (dictionary S.xs S.p0 S.J)
      S.NL (size S.xs S.J) S.U 0 0≤C)
    (hhits : count S.xs S.p0 S.J S.M S.NL S.input≤C)
    (hvalues : S.groups*S.bank≤C) : Geometry (setup S free C start) space := by
  have hlast : start+8<slots := by rcases hs with rfl|rfl <;> decide
  constructor
  · exact before (by omega) hlocal
  · dsimp [setup]
    rw [radix_space_translate]
    exact before (by omega) hradix
  · exact before (by omega) hlocal
  · dsimp [setup]
    rw [radix_space_translate]
    exact before (by omega) hradix
  · exact before (by omega) hlocal
  · dsimp [setup]
    rw [radix_space_translate]
    exact before (by omega) hradix
  · dsimp [setup]
    rw [join_space_translate]
    exact before (by omega) hjoin
  · exact before (by omega) hhits
  · exact region_space hlast hvalues hend

end ThreeSum.WeightedGlobalArenaSourceLayout
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


