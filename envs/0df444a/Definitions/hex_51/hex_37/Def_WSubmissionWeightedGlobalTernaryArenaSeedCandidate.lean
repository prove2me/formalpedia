-- Prove2me | Definitions.hex_51.hex_37.Def_WSubmissionWeightedGlobalTernaryArenaSeedCandidate
-- name    : WSubmissionWeightedGlobalTernaryArenaSeedCandidate
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:59:32.630354+00:00
-- url     : https://prove2.me/theorems/51379cdf-adef-5faf-b46c-c03a380d9005
-- title:
--   W module Submission.Weighted.Global.TernaryArenaSeedCandidate
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_58.hex_26.Def_WSubmissionWeightedGlobalLightTernaryControllerFactory
import Definitions.hex_10.hex_8c.Def_WSubmissionWeightedGlobalTernaryArenaSourceCertificate
import Definitions.hex_e3.hex_91.Def_WSubmissionWeightedGlobalTernaryArenaQueryModel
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
namespace ThreeSum.WeightedGlobalArenaSeedCandidate
open Light TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalNativeCompleteFrontend WeightedGlobalArenaLayout
open LightWeightedGlobalSeedScoreFactory LightWeightedGlobalControllerFactory
variable {p m F r : ℕ} [Fact p.Prime]

/-- The physical arrays preceding the mutable prefix arena. -/
structure Inputs where
  menu : ℕ
  J : ℕ
  Bmatrix : ℕ
  Cmatrix : ℕ
  Omatrix : ℕ
  positions : ℕ
  leftTagged : ℕ
  rightTagged : ℕ

def config (p r : ℕ) (I : Input) (A : Inputs) (seed : ℕ) : Config where
  menu:=A.menu
  seed:=seed
  J:=A.J
  catalog:=addr I.free I.capacity 7
  catalogRows:=p^(r-1)
  p:=p
  power:=p^(r-1)
  Bmatrix:=A.Bmatrix
  Bold:=addr I.free I.capacity 4
  Bnew:=addr I.free I.capacity 16
  nB:=I.nB
  Cmatrix:=A.Cmatrix
  Cold:=addr I.free I.capacity 5
  Cnew:=addr I.free I.capacity 17
  nC:=I.nC
  Omatrix:=A.Omatrix
  Oold:=addr I.free I.capacity 6
  Onew:=addr I.free I.capacity 18
  nO:=I.requesterCount
  positions:=A.positions
  wanted:=addr I.free I.capacity 19
  work:=addr I.free I.capacity 20
  hashWork:=addr I.free I.capacity 21
  hist:=addr I.free I.capacity 22
  header:=addr I.free I.capacity 1
  leftTagged:=A.leftTagged
  rightTagged:=A.rightTagged
  leftWeights:=addr I.free I.capacity 28
  rightWeights:=addr I.free I.capacity 29
  tensor:=addr I.free I.capacity 23
  countOutput:=addr I.free I.capacity 53
  quadScratch:=addr I.free I.capacity 24
  quadPowers:=addr I.free I.capacity 25
  potentialColumns:=addr I.free I.capacity 26
  potentialPowers:=addr I.free I.capacity 27
  flags:=addr I.free I.capacity 9
  scoreB:=addr I.free I.capacity 10
  scoreC:=addr I.free I.capacity 11
  scorePaired:=addr I.free I.capacity 12
  prefixLength:=r

instance (I : Input) (A : Inputs) (seed : ℕ) : Fact (config p r I A seed).p.Prime :=
  inferInstanceAs (Fact p.Prime)

/-- Actual append outputs, rather than ideal row hashes, determine every
source join and literal wanted record of this candidate. -/
def sourceInput (I : Input) (A : Inputs) (seed : ℕ) (D : Data (config p r I A seed)) : Input :=
  {I with
    leftInput:=fun i => D.newB i
    rightInput:=fun i => D.newC i
    targets:=D.targets
    positions:=D.position}

def candidate (maps : Fin F→Weight m p) (τ cap U V scoreBound : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) (I : Input) (A : Inputs)
    (seed : ℕ) (D : Data (config p r I A seed)) (L R : ℕ→ℕ→ℤ) :
    Candidate (config p r I A seed) where
  N:=N m r
  data:=D
  host:=setup (r := r) maps τ cap Q (sourceInput I A seed D)
  L:=L
  Rvalues:=R
  cap:=F*WeightedGlobalGoodOutputCatalog.cap m p τ
  V:=V
  U:=U
  scoreBound:=scoreBound
  leftRank:=r*alphaRank m
  rightRank:=r*alphaRank m
  twos:=r*fixedPi m 2
  leftHom:=by
    intro x hx
    exact WeightedGlobalArenaSourceCertificate.source_rank maps cap (sourceInput I A seed D) false x.2
      ((TernarySourceHostModel.mem_records _ _ _ _ _ _).mp hx).2.1
  rightHom:=by
    intro x hx
    exact WeightedGlobalArenaSourceCertificate.source_rank maps cap (sourceInput I A seed D) true x.2
      ((TernarySourceHostModel.mem_records _ _ _ _ _ _).mp hx).2.1
  queryRank:=by
    intro j hj
    exact WeightedGlobalArenaQueryModel.setup_rank hj
  queryTwos:=by
    intro j hj
    exact WeightedGlobalArenaQueryModel.setup_countTwo hj

/-- Every candidate executes the same six fixed local dictionaries. Only
runtime source keys, wanted rows, and the literal menu ordinal change. -/
def family (maps : Fin F→Weight m p) (τ cap U V scoreBound : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) (I : Input) (A : Inputs)
    (D : (seed : ℕ)→Data (config p r I A seed)) (L R : ℕ→ℕ→ℤ) :
    Family (config p r I A 0) where
  candidate:=fun seed => candidate maps τ cap U V scoreBound Q I A seed (D seed) L R
  xl:=(localRecords maps cap false).map (TernaryCanonicalDictionaries.native false maps)
  yl:=(localRecords maps cap false).map TernaryCanonicalDictionaries.wordCode
  zl:=(localRecords maps cap false).map TernaryCanonicalDictionaries.mapCode
  xr:=(localRecords maps cap true).map (TernaryCanonicalDictionaries.native true maps)
  yr:=(localRecords maps cap true).map TernaryCanonicalDictionaries.wordCode
  zr:=(localRecords maps cap true).map TernaryCanonicalDictionaries.mapCode
  leftX:=fun _ => rfl
  leftY:=fun _ => rfl
  leftZ:=fun _ => rfl
  rightX:=fun _ => rfl
  rightY:=fun _ => rfl
  rightZ:=fun _ => rfl

end ThreeSum.WeightedGlobalArenaSeedCandidate
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


