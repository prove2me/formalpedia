-- Prove2me | Definitions.hex_01.hex_1f.Def_WSubmissionWeightedGlobalTernaryArenaLayout
-- name    : WSubmissionWeightedGlobalTernaryArenaLayout
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:48:14.531459+00:00
-- url     : https://prove2.me/theorems/011f9ac4-737f-55b6-ac90-3f6db9644fd2
-- title:
--   W module Submission.Weighted.Global.TernaryArenaLayout
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_3d.hex_e0.Def_WSubmissionWeightedSourceCountHost
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

namespace ThreeSum.WeightedGlobalArenaLayout

/-- Every named region has one fixed polynomial capacity. The current
prefix uses only the proved part of its region. -/
def addr (free capacity slot : ℕ) : ℕ :=free+slot*capacity
def slots : ℕ :=67
def finish (free capacity : ℕ) : ℕ :=addr free capacity slots
def capacity (D E U : ℕ) : ℕ :=256*(D+1)*(U+1)^E

namespace Slot
abbrev hostTemplate : ℕ :=0
abbrev host : ℕ :=1
abbrev seedTemplate : ℕ :=2
abbrev seed : ℕ :=3
abbrev oldB : ℕ :=4
abbrev oldC : ℕ :=5
abbrev oldO : ℕ :=6
abbrev oldSpan : ℕ :=7
abbrev newSpan : ℕ :=8
abbrev flags : ℕ :=9
abbrev scoreB : ℕ :=10
abbrev scoreC : ℕ :=11
abbrev scorePaired : ℕ :=12
abbrev bank : ℕ :=13
abbrev oldPowers : ℕ :=14
abbrev prefixHeader : ℕ :=15
abbrev newB : ℕ :=16
abbrev newC : ℕ :=17
abbrev newO : ℕ :=18
abbrev wanted : ℕ :=19
abbrev wantedWork : ℕ :=20
abbrev hashWork : ℕ :=21
abbrev histogram : ℕ :=22
abbrev tensor : ℕ :=23
abbrev quadScratch : ℕ :=24
abbrev quadPowers : ℕ :=25
abbrev potentialColumns : ℕ :=26
abbrev potentialPowers : ℕ :=27
abbrev leftWeights : ℕ :=28
abbrev rightWeights : ℕ :=29
abbrev leftNative : ℕ :=30
abbrev leftNativeRadix : ℕ :=31
abbrev leftWord : ℕ :=32
abbrev leftWordRadix : ℕ :=33
abbrev leftMap : ℕ :=34
abbrev leftMapRadix : ℕ :=35
abbrev leftJoin : ℕ :=36
abbrev leftKeys : ℕ :=37
abbrev leftHistogram : ℕ :=38
abbrev rightNative : ℕ :=39
abbrev rightNativeRadix : ℕ :=40
abbrev rightWord : ℕ :=41
abbrev rightWordRadix : ℕ :=42
abbrev rightMap : ℕ :=43
abbrev rightMapRadix : ℕ :=44
abbrev rightJoin : ℕ :=45
abbrev rightKeys : ℕ :=46
abbrev rightHistogram : ℕ :=47
abbrev metadata : ℕ :=48
abbrev bankPowers : ℕ :=49
abbrev fbank : ℕ :=50
abbrev gbank : ℕ :=51
abbrev hbank : ℕ :=52
abbrev countOutput : ℕ :=53
abbrev near : ℕ :=54
abbrev caps : ℕ :=55
abbrev active : ℕ :=56
abbrev nearPowers : ℕ :=57
abbrev fws : ℕ :=58
abbrev frank : ℕ :=59
abbrev fvals : ℕ :=60
abbrev fdivision : ℕ :=61
abbrev gws : ℕ :=62
abbrev grank : ℕ :=63
abbrev gvals : ℕ :=64
abbrev gdivision : ℕ :=65
abbrev out : ℕ :=66
end Slot

theorem capacity_pos (D E U : ℕ) : 256≤capacity D E U := by
  have hp : 1≤(U+1)^E := Nat.one_le_pow _ _ (by omega)
  unfold capacity
  nlinarith

theorem before {free C i j len : ℕ} (hij : i<j) (hlen : len≤C) :
    addr free C i+len≤addr free C j := by
  have hm := Nat.mul_le_mul_right C (show i+1≤j by omega)
  rw [Nat.add_mul,Nat.one_mul] at hm
  unfold addr
  omega

theorem region_space {free C slot len space : ℕ} (hslot : slot<slots)
    (hlen : len≤C) (hend : finish free C≤space) : addr free C slot+len≤space :=
  (before hslot hlen).trans hend

theorem offset_lt {free C slot len offset : ℕ} (hoff : offset<len) (hlen : len≤C) :
    addr free C slot+offset<addr free C (slot+1) := by
  have hh := before (free := free) (show slot<slot+1 by omega) hlen
  omega

end ThreeSum.WeightedGlobalArenaLayout
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


