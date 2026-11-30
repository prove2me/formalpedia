-- Prove2me | Definitions.hex_21.hex_e9.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernaryTensorFactoryReady
-- name    : WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernaryTensorFactoryReady
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T11:52:33.058126+00:00
-- url     : https://prove2.me/theorems/21e93180-27ad-4e09-9267-a34223731f25
-- title:
--   LightTernaryTensorFactoryReady
-- statement:
--   Definitions and structural lemmas for LightTernaryTensorFactoryReady, from the weighted-cache deterministic 3SUM development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/LightTernaryTensorFactoryReady.lean

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_55.hex_6d.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernaryTensorFactory
import Theorems.hex_f4.hex_41.Thm_ThreeSum_LightKaratsuba_ProductAt_bound

set_option autoImplicit false
namespace WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
namespace ThreeSum.LightWeightedGlobalTensorFactory
open Light TernaryJointType
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
structure Ready {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N)
    (lim : Limits) (d K J config ls rs tensor quad powers cols potPowers : ℕ)
    (μ : ℕ→ℤ) (L R : ℕ→ℕ→ℤ) (U : ℕ) (V : ℤ) : Prop where
  immutable : WeightedSourceCountExecutionFactory.Immutable S tensor
  seed : ∀ q<(J+2)^4, WeightedSourceCountExecutionFactory.Seed S lim (d+2)
    S.left.weightBase μ (leftWeights J q L) (rightWeights J q R)
  wordSpace : (lim.space : ℤ)≤lim.word
  depth : d+4<lim.depth
  tensorEnd : tensor+S.front.count*(J+2)^4≤quad
  quadEnd : quad+4≤powers
  powersEnd : powers+5≤S.left.weightBase
  leftEnd : S.left.weightBase+S.left.NL≤S.right.weightBase
  rightSpace : S.right.weightBase+S.right.NL≤lim.space
  countAfter : S.left.weightBase≤S.front.dst
  countSpace : S.front.dst+S.front.count≤lim.space
  configEnd : config+106≤tensor
  leftInputEnd : ls+S.left.NL*(J+2)≤tensor
  rightInputEnd : rs+S.right.NL*(J+2)≤tensor
  configRead : ∀ i<106, μ (config+i)=S.argv.getD i 0
  leftRead : ∀ i<S.left.NL, ∀ j<J+2,
    μ (ls+i*(J+2)+TernarySignedLayout.offset J j)=L i j
  rightRead : ∀ i<S.right.NL, ∀ j<J+2,
    μ (rs+i*(J+2)+TernarySignedLayout.offset J j)=R i j
  leftBound : ∀ i<S.left.NL, ∀ j<J+2, |L i j|≤(U : ℤ)
  rightBound : ∀ i<S.right.NL, ∀ j<J+2, |R i j|≤(U : ℤ)
  channelWord : ((U : ℤ)+1)^2≤lim.word
  indexWord : ((J+3 : ℕ) : ℤ)≤lim.word
  countWord : (S.front.count : ℤ)≤lim.word
  radixWord : (((J+2)^4 : ℕ) : ℤ)≤lim.word
  rowWord : (LightWeightRow.word 4 (J+2) ((J+2)^4) 0 1 : ℤ)≤lim.word
  potentialCols : cols+TernaryPairedColumnEnumeration.width K≤lim.space
  potentialPowers : potPowers+(TernaryPairedColumnEnumeration.width K+1)≤lim.space
  colsAfter : quad≤cols
  potentialPowersAfter : quad≤potPowers
  potentialApart : Apart potPowers (TernaryPairedColumnEnumeration.width K+1)
    cols (TernaryPairedColumnEnumeration.width K)
  scoreNonneg : 0≤V
  scoreBound : ∀ w<S.front.count, ∀ q<(J+2)^4, |score S J L R w q|≤V
  kernelWord : LightTernaryPairedPotential.word K (J+2) V≤lim.word
  polyWord : (LightTernaryPairedPolynomial.polynomial K).coefficient*
    (V+1)^(LightTernaryPairedPolynomial.polynomial K).degree≤lim.word
  sumWord : (S.front.count : ℤ)*((J+2)^TernaryPairedColumnEnumeration.width K : ℕ)*
    (LightTernaryPairedPolynomial.polynomial K).bound V≤lim.word
end ThreeSum.LightWeightedGlobalTensorFactory
end
end WeightedCache3SUMRefinement_e1ae71d


