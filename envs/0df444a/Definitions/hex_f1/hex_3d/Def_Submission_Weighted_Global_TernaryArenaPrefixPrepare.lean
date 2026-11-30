-- Prove2me | Definitions.hex_f1.hex_3d.Def_Submission_Weighted_Global_TernaryArenaPrefixPrepare
-- name    : Submission_Weighted_Global_TernaryArenaPrefixPrepare
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-03T23:09:04.795026+00:00
-- url     : https://prove2.me/theorems/f13d40e2-f9de-433b-bfd9-fdc661efb028
-- title:
--   Ternary Arena Prefix Prepare
-- statement:
--   Definitions and structural lemmas for Ternary Arena Prefix Prepare, from the weighted-cache deterministic 3SUM development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaPrefixPrepare.lean

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_c5.hex_68.Def_Submission_Weighted_Global_TernaryPrefixSeedHeader
import Definitions.hex_62.hex_0d.Def_Submission_Weighted_Global_TernaryArenaSourceSetup
import Definitions.hex_c6.hex_1c.Def_Submission_Weighted_Global_TernaryArenaSeedCandidate
set_option autoImplicit false
noncomputable section
namespace ThreeSum.WeightedGlobalArenaPrefixPrepare
open Light WeightedGlobalLocalParameters TernaryJointType WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup
open LightWeightedGlobalPrefixStep
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000
def inputs (p m F j J n U0 a b scale : ℕ) (I : Input)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) : Inputs where
  m:=m
  F:=F
  p:=p
  seed:=addr I.free I.capacity 3
  template:=addr I.free I.capacity 0
  liveHeader:=addr I.free I.capacity 1
  prefixFree:=addr I.free I.capacity 13
  alpha2:=fixedAlpha m 2
  alphaRank:=alphaRank m
  localQ:=TernaryCodeSemantics.address Q.val
  radix:=4^(fixedLength m)
  J:=J
  a:=a
  b:=b
  scale:=scale
  j:=j
  power:=p^j
  Fbase:=addr I.free I.capacity 50
  Gbase:=addr I.free I.capacity 51
  xB:=p^j
  xC:=p^j
  xP:=a^j
  tB:=9^j*(n*n)
  tC:=9^j*(n*n)
  tP:=U0*(b*scale)^j
def scalars (X : Inputs) : List ℕ :=
  [X.j+1,X.m,X.p,X.power,X.alpha2,X.alphaRank,X.localQ,X.radix,X.J,
   LightWeightedGlobalPrefixSetup.N X.m (X.j+1),LightWeightedGlobalPrefixSetup.T X.m (X.j+1),
   2*LightWeightedGlobalPrefixSetup.N X.m (X.j+1),X.F^(X.j+1),LightWeightedGlobalPrefixSetup.nb X.m (X.j+1),
   X.power*X.p,X.alpha2*(X.j+1),2^(X.alpha2*(X.j+1)),X.alphaRank*(X.j+1),
   (LightWeightedGlobalPrefixSetup.N X.m (X.j+1)+1)*LightWeightedGlobalPrefixSetup.nb X.m (X.j+1),
   LightWeightedGlobalPrefixSetup.N X.m (X.j+1)*LightWeightedGlobalPrefixSetup.nb X.m (X.j+1),
   (1024*(X.alphaRank*(X.j+1))+3*(X.alpha2*(X.j+1))),(1024*(X.alphaRank*(X.j+1))+3*(X.alpha2*(X.j+1)))-LightWeightedGlobalPrefixSetup.T X.m (X.j+1)-1,
   LightTernaryRepeatWord.value X.localQ X.radix (X.j+1),
   X.xB*X.p,X.xC*X.p,X.xP*X.a,X.tB*9,X.tC*9,X.tP*X.b*X.scale,X.tP*X.b,9]
def footprint (X : Inputs) : ℕ :=4^(LightWeightedGlobalPrefixSetup.N X.m (X.j+1))+2*LightWeightedGlobalPrefixSetup.N X.m (X.j+1)+9
def envelope (X : Inputs) : ℕ :=
  106+LightWeightedGlobalPrefixSetup.word X.m (X.j+1) X.F+footprint X+(scalars X).sum
end ThreeSum.WeightedGlobalArenaPrefixPrepare


