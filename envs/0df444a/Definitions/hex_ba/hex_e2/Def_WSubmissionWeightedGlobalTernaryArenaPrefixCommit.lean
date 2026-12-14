-- Prove2me | Definitions.hex_ba.hex_e2.Def_WSubmissionWeightedGlobalTernaryArenaPrefixCommit
-- name    : WSubmissionWeightedGlobalTernaryArenaPrefixCommit
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:49:27.08969+00:00
-- url     : https://prove2.me/theorems/bae24561-ab47-5768-966a-7f2e3fc20b02
-- title:
--   W module Submission.Weighted.Global.TernaryArenaPrefixCommit
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_ba.hex_96.Def_WSubmissionWeightedGlobalLightTernaryPrefixFinish
import Definitions.hex_51.hex_37.Def_WSubmissionWeightedGlobalTernaryArenaSeedCandidate
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalArenaPrefixCommit
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate
open LightWeightedGlobalSeedScoreFactory LightWeightedGlobalControllerFactory LightWeightedGlobalPrefixFinish

/-- Fixed slots discharge every actual key/span commit separation. -/
theorem layout (p r rows : ℕ) (I : Input) (A : Inputs) {lim : Limits}
    (h48 : 48≤I.capacity) (hB : I.nB≤I.capacity) (hC : I.nC≤I.capacity)
    (hO : I.requesterCount≤I.capacity) (hSpan : rows*A.J≤I.capacity)
    (hspace : finish I.free I.capacity≤lim.space) :
    Layout (config p r I A 0) lim (addr I.free I.capacity 3) rows (addr I.free I.capacity 8) :=by
  constructor
  · exact before (by decide : 3<4) h48
  · exact before (by decide : 4<5) hB
  · exact before (by decide : 5<6) hC
  · exact before (by decide : 6<16) hO
  · exact before (by decide : 6<17) hO
  · exact before (by decide : 6<18) hO
  · exact region_space (by decide : 16<slots) hB hspace
  · exact region_space (by decide : 17<slots) hC hspace
  · exact region_space (by decide : 18<slots) hO hspace
  · exact before (by decide : 6<7) hO
  · exact before (by decide : 7<8) hSpan
  · exact region_space (by decide : 8<slots) hSpan hspace

/-- The retained keys are the exact append results of the selected replay. -/
theorem keys {C : Config} {D : Data C} {R S rows newSpan : ℕ}
    {raws : List ℤ} {words maps : List ℕ} {ξ ν : ℕ→ℤ}
    (H : Committed C rows newSpan ξ ν)
    (O : LightWeightedGlobalSeedScoreFull.Outputs C D R S raws words maps ξ) :
    Reads ν C.Bold C.nB D.newB ∧ Reads ν C.Cold C.nC D.newC ∧ Reads ν C.Oold C.nO D.newO :=by
  refine ⟨?_,?_,?_⟩
  · intro i hi; exact (H.2.1 i hi).trans (O.B i hi)
  · intro i hi; exact (H.2.2.1 i hi).trans (O.Cvalues i hi)
  · intro i hi; exact (H.2.2.2.1 i hi).trans (O.O i hi)

/-- Committing only the retained key/span regions leaves actual banks,
headers, menus and original digit matrices unchanged. -/
theorem outside {C : Config} {rows newSpan : ℕ} {ξ ν : ℕ→ℤ}
    (H : Committed C rows newSpan ξ ν) (x : ℕ)
    (hk : x<C.Bold ∨ C.Oold+C.nO≤x) (hs : x<C.catalog ∨ C.catalog+rows*C.J≤x) :
    ν x=ξ x :=H.2.2.2.2.2 x hk hs

end ThreeSum.WeightedGlobalArenaPrefixCommit
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


