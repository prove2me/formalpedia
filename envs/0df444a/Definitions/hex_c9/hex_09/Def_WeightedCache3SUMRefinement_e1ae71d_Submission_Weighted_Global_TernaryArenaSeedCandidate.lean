-- Prove2me | Definitions.hex_c9.hex_09.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaSeedCandidate
-- name    : WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaSeedCandidate
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T15:11:53.993458+00:00
-- url     : https://prove2.me/theorems/c909f058-2c62-4dab-9fe8-e8185c143ca3
-- title:
--   TernaryArenaSeedCandidate
-- statement:
--   Definitions and structural lemmas for TernaryArenaSeedCandidate, from the weighted-cache deterministic 3SUM development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/TernaryArenaSeedCandidate.lean

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_7c.hex_1f.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernaryControllerFactory
import Definitions.hex_3d.hex_45.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaSourceCertificate
import Definitions.hex_7e.hex_e4.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryArenaQueryModel
import Theorems.hex_66.hex_98.Thm_ThreeSum_TernarySourceHostModel_mem_records
import Theorems.hex_bc.hex_ed.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaQueryModel_setup_countTwo
import Theorems.hex_12.hex_52.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaQueryModel_setup_rank
import Theorems.hex_04.hex_c0.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalArenaSourceCertificate_source_rank
import Theorems.hex_e1.hex_cf.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalGoodOutputCatalog_mem_records
import Theorems.hex_fc.hex_35.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedSchedule_source_rank
attribute [local simp] ThreeSum.TernarySourceHostModel.mem_records
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalGoodOutputCatalog.mem_records


set_option autoImplicit false
namespace WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
namespace ThreeSum.WeightedGlobalArenaSeedCandidate
open Light TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalNativeCompleteFrontend WeightedGlobalArenaLayout
open LightWeightedGlobalSeedScoreFactory LightWeightedGlobalControllerFactory
variable {p m F r : ℕ} [Fact p.Prime]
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
end
end WeightedCache3SUMRefinement_e1ae71d


