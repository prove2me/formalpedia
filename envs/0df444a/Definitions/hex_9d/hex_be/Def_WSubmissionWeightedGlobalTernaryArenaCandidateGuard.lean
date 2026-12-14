-- Prove2me | Definitions.hex_9d.hex_be.Def_WSubmissionWeightedGlobalTernaryArenaCandidateGuard
-- name    : WSubmissionWeightedGlobalTernaryArenaCandidateGuard
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T19:45:03.090476+00:00
-- url     : https://prove2.me/theorems/9dbe989c-40b5-5992-ba01-ca61e4774d36
-- title:
--   W module Submission.Weighted.Global.TernaryArenaCandidateGuard
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_55.hex_3c.Def_WSubmissionWeightedGlobalTernaryArenaSeedPrimitiveGuards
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
namespace ThreeSum.WeightedGlobalArenaCandidateGuard
open Light TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalNativeCompleteFrontend WeightedGlobalArenaLayout
open LightWeightedGlobalSeedScoreFactory WeightedGlobalArenaSeedCandidate
variable {p m F r : ℕ} [Fact p.Prime]
set_option maxHeartbeats 6000000

/-- Remaining literal scalar capacities for the three appends, span test,
wanted enumerator and original-key collision histograms. -/
structure Resources {lim : Limits} {depth seed positionCap : ℕ}
    (maps : Fin F→Weight m p) (τ : ℕ) (I : Input) (A : Inputs)
    (D : Data (config p r I A seed)) : Prop where
  requester : I.requesterCount≤I.capacity
  coordinates : A.J+2≤I.capacity
  catalog : A.J*p^(r-1)≤I.capacity
  histogram : p^(r-1)*p≤I.capacity
  wanted : 3*I.requesterCount*(F*WeightedGlobalGoodOutputCatalog.cap m p τ)^r≤I.capacity
  divide : Nat.log 2 (2*WeightedGlobalArenaSeedPrimitiveGuards.rawCap m p r+1)+2≤I.capacity
  word : (WeightedGlobalArenaSeedPrimitiveGuards.word maps τ I A seed positionCap D : ℤ)≤lim.word
  depth : depth+r+6<lim.depth
  seed : seed<I.capacity

def actual (maps : Fin F→Weight m p) (τ cap U : ℕ) (Q : WeightedGlobalGoodOutputCatalog.Output m)
    (I : Input) (A : Inputs) (seed : ℕ) (D : Data (config p r I A seed))
    (L R : ℕ→ℕ→ℤ) : LightWeightedGlobalControllerFactory.Candidate (config p r I A seed) :=
  candidate maps τ cap U (WeightedGlobalArenaSeedPrimitiveGuards.rawCap m p r)
    (WeightedGlobalNativeMomentBounds.scoreBound (setup (r := r) maps τ cap Q I)) Q I A seed D L R

/-- A complete actual candidate guard from canonical data/read invariants
and finite scalar bounds. Every algorithmic component is executed by the
included closed program; no component receipt is an input. -/
theorem guard {lim : Limits} {depth K U seed positionCap : ℕ}
    (maps : Fin F→Weight m p) (τ cap : ℕ) (Q : WeightedGlobalGoodOutputCatalog.Output m)
    (I : Input) (A : Inputs) (D : Data (config p r I A seed))
    (μ : ℕ→ℤ) (L R : ℕ→ℕ→ℤ)
    (M : WeightedGlobalArenaSeedPrimitiveGuards.Reads I A seed D μ positionCap)
    (G : WeightedGlobalArenaSeedScoreReady.TensorGuard (lim := lim) (depth := depth) (K := K) (U := U)
      maps τ cap Q I A D μ L R)
    (B : Resources (lim := lim) (depth := depth) (positionCap := positionCap) maps τ I A D)
    (hτ : 0<τ) (hraw : 1≤(WeightedGlobalGoodOutputCatalog.raws maps τ).length)
    (hpaired : |(actual maps τ cap U Q I A seed D L R).score K|≤lim.word) :
    (actual maps τ cap U Q I A seed D L R).Guard lim depth K (4^fixedLength m) F
      (WeightedGlobalGoodOutputCatalog.raws maps τ) (WeightedGlobalGoodOutputCatalog.wordCodes maps τ)
      (WeightedGlobalGoodOutputCatalog.mapCodes maps τ) μ := by
  obtain ⟨ga,gs,gw,gc⟩ := WeightedGlobalArenaSeedPrimitiveGuards.guards maps τ I A D μ M
    G.wordSpace G.capacity.endSpace G.nB G.nC B.requester B.coordinates B.catalog B.histogram
    B.wanted B.divide B.word B.depth G.family hτ hraw
  exact ⟨WeightedGlobalArenaSeedScoreReady.ready maps τ cap Q I A D μ L R ga gs gw gc G B.seed,hpaired⟩

end ThreeSum.WeightedGlobalArenaCandidateGuard
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


