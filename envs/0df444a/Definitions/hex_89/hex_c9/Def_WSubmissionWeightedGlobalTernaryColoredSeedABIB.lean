-- Prove2me | Definitions.hex_89.hex_c9.Def_WSubmissionWeightedGlobalTernaryColoredSeedABIB
-- name    : WSubmissionWeightedGlobalTernaryColoredSeedABIB
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T22:25:14.379428+00:00
-- url     : https://prove2.me/theorems/89c913d2-d1f0-5bbf-b21b-fc9dfba1ef38
-- title:
--   W module Submission.Weighted.Global.TernaryColoredSeedABIB
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_80.hex_b4.Def_WSubmissionWeightedGlobalLightTernaryColoredInitializationProof
import Definitions.hex_cd.hex_d4.Def_WSubmissionWeightedGlobalTernaryArenaInitialSeedHeader
import Definitions.hex_a9.hex_fc.Def_WSubmissionWeightedGlobalTernaryPreparedOriginals
import Definitions.hex_f1.hex_e5.Def_WSubmissionWeightedGlobalTernaryColoredSeedABI
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalColoredSeedABI
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate

open LightWeightedGlobalSeedScoreFactory LightWeightedGlobalControllerFactory LightWeightedGlobalPrefixFinish

open LightWeightedGlobalColoredInitializationProof

set_option maxHeartbeats 800000

set_option maxRecDepth 6000
/-- This is the exact forty-eight-cell seed list produced by the literal
colored initialization chunk and consumed by entry237. -/
theorem budgeted_template (I : Input) (A : Inputs) (p n U R F q K bDigit : ℕ)
    (hleft : A.leftTagged=A.Bmatrix) (hright : A.rightTagged=A.Cmatrix) :
    budgetedValues (LightWeightedGlobalArenaTemplate.seedValues
      (frame (values n U I.free A.Bmatrix I.nB A.Cmatrix I.nC A.Omatrix I.requesterCount A.positions A.menu A.J p R F q))
      I.free I.capacity) K bDigit n A.J I.requesterCount=
      header (config p 0 I A 0) (q*q) 1 1 1 (n^2) (n^2)
        (LightTernaryInitialBudgets.initial K bDigit n A.J I.requesterCount) (addr I.free I.capacity 8) :=by
  rw [template I A p n U R F q hleft hright]
  exact budgeted_header _ _ _ _ _ _ _

end ThreeSum.WeightedGlobalColoredSeedABI
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


