-- Prove2me | Definitions.hex_b5.hex_a9.Def_WSubmissionWeightedNearSourceWords
-- name    : WSubmissionWeightedNearSourceWords
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:30:59.190954+00:00
-- url     : https://prove2.me/theorems/b5a9cd39-94f3-5044-8bf4-e4a625182be3
-- title:
--   W module Submission.Weighted.NearSourceWords
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_7d.hex_57.Def_WSubmissionWeightedNearSource
import Definitions.hex_bb.hex_a9.Def_WSubmissionThreeSumLightTernaryProduct
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_51.hex_53.Def_WSubmissionThreeSumTernaryBank
import Definitions.hex_e0.hex_b9.Def_WSubmissionThreeSumTernaryCodeSemantics
import Definitions.hex_c4.hex_f5.Def_WSubmissionThreeSumTernaryEuler
import Definitions.hex_48.hex_86.Def_WSubmissionThreeSumTernaryJointType
import Definitions.hex_43.hex_a7.Def_WSubmissionWeightedBankEnumeration
import Definitions.hex_fa.hex_4c.Def_WSubmissionWeightedPhysicalEuler
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from c0ldzy17/Joshua Wharton, proof-factory/3sum-bound,
commit 8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Local change: cache digit costs (0,1705524319087108937388754,3413539902549447179746664); ordinary algebraic rank unchanged.
-/

/-! Complete near-source correctness from compact canonical word dictionaries. -/
noncomputable section
namespace ThreeSum.LightWeightedNearSourceWords

open Light ThreeSum.LightSubsetAddress
open ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryEuler
open ThreeSum.WeightedBankEnumeration (cacheCost)
open ThreeSum.TernaryCodeSemantics ThreeSum.WeightedPhysicalEuler

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

variable {lim : Limits} {P : Program}

theorem meets {pMain pRanks pMetadata pMemo pColumn pCell pDigit pZero pErase pRank pCost pSearch
    pScan pFill pRow pSum pDivide pNaturalDivide N a rows powers bank nb bv L T activeBase ws rankBase
    vals h pcount fr U V d : ℕ}
    (hmain : P[pMain]?=some (LightWeightedNearSource.body pRanks pMetadata pMemo))
    (hranks : P[pRanks]?=some (LightTernaryRankTable.body pRank))
    (hmetadata : P[pMetadata]?=some (LightWeightedEulerMetadata.body pColumn))
    (hmemo : P[pMemo]?=some (LightTernaryEulerMemo.body pScan))
    (hcolumn : P[pColumn]?=some (LightWeightedPredecessorTable.body pCell pDigit))
    (hcell : P[pCell]?=some (LightWeightedPredecessor.body pDigit pZero pErase pCost pSearch))
    (hdigit : P[pDigit]?=some (LightTernaryCodes.digitBody pErase))
    (hzero : P[pZero]?=some (LightTernaryCodes.zeroBody pErase))
    (herase : P[pErase]?=some (LightMaskErase.body pErase))
    (hrank : P[pRank]?=some (LightTernaryRank.body pDigit))
    (hcostProg : P[pCost]?=some (LightWeightedCost.body pDigit))
    (hsearch : P[pSearch]?=some (LightBandLookup.searchBody pSearch))
    (hscan : P[pScan]?=some (LightTernaryEulerScan.body pFill))
    (hfill : P[pFill]?=some (LightTernaryEulerRow.fillBody pRow))
    (hrow : P[pRow]?=some (LightTernaryEulerRow.body pSum pDivide))
    (hsum : P[pSum]?=some LightTernaryWeightedSum.body)
    (hdivide : P[pDivide]?=some (LightTernaryDivide.body pNaturalDivide))
    (hnatural : P[pNaturalDivide]?=some LightOutputDecodeDivide.body)
    (μ : ℕ → ℤ) (Q : TritWord N) (bankWords nearWords : ℕ → TritWord N)
    (source : TritWord N → ℤ) (homogeneous : ∀ A, source A≠0 → rank A=h)
    (F : ∀ current, h<current → current≤2*N → Light.Emod.Pre lim (current-h) V fr)
    (hw : (lim.space : ℤ)≤lim.word)
    (ha : a+rows≤ws) (hb : bank+nb≤ws) (hp : powers+(2*N+1)≤ws)
    (hactiveSpace : activeBase+N≤ws) (hbankVals : bv+nb≤ws)
    (hmetadataRanks : ws+2*N*rows+N≤rankBase)
    (hrankVals : rankBase+rows≤vals) (hvals : vals+rows≤fr) (hfr : fr≤lim.space)
    (hcount : vals+rows≤pcount) (hspace : pcount≤lim.space)
    (hword : ((nb+rows+2^(2*N+1)+3413539902549447179746664*N+3413539902549447179746924 : ℕ) : ℤ)≤lim.word)
    (hcontrols : ((T+N+32 : ℕ) : ℤ)≤lim.word)
    (hmemoWord : ((N+rows+2*N+h+20 : ℕ) : ℤ)≤lim.word)
    (hread : ∀ j<rows, μ (a+j)=(address (nearWords j) : ℤ))
    (hbankRead : ∀ j<nb, μ (bank+j)=(address (bankWords j) : ℤ))
    (hactiveRead : ∀ i<N, μ (activeBase+i)=1)
    (hbankSorted : ∀ j k, j<k → k<nb → address (bankWords j)<address (bankWords k))
    (hnearSorted : ∀ j k, j<k → k<rows → address (nearWords j)<address (nearWords k))
    (hpowers : Powers μ powers (2*N))
    (hL : L≤2*N) (hnb : nb<2^L) (hnn : rows<2^L) (hnbpos : 0<nb)
    (hbankPresent : ∀ W, cacheCost W≤T → ∃ j<nb, bankWords j=W)
    (hnearPresent : ∀ W, Below W Q → T<cacheCost W → ∃ j<rows, nearWords j=W)
    (hnearRows : ∀ j<rows, Below (nearWords j) Q ∧ T<cacheCost (nearWords j))
    (hT : h≤2*N) (hh : 3413539902549447179746664*h≤2*T)
    (hbankValues : ∀ j<nb, μ (bv+j)=binomialZeta source (bankWords j))
    (hvalue : ∀ R, |binomialZeta source R|≤U)
    (hV : 2*(N+1)*U≤V) (hd : d+2*N+7≤lim.depth) :
    Meets lim P pMain d [N,a,rows,powers,bank,nb,bv,L,T,activeBase,ws,rankBase,vals,h,2*N,pcount,fr]
      μ (LightWeightedNearSource.time N L rows (2*N-h) V)
      (fun r ν => r=0 ∧ Kept μ ν ws ∧ ∀ j<rows, ν (vals+j)=binomialZeta source (nearWords j)) := by
  have hbaseR (R : TritWord N) (hout : T<cacheCost R) : h<rank R := by
    have hc := WeightedCache.concrete_base_bound R
    change 2*cacheCost R≤3413539902549447179746664*rank R at hc
    nlinarith
  let codes := fun j => address (nearWords j)
  let bi := fun i j => predecessorOrdinal bankWords nb (nearWords j) i
  let ni := fun i j => predecessorOrdinal nearWords rows (nearWords j) i
  let g := physicalValue (binomialZeta source) bankWords nearWords bv vals
  have hsep : bv+nb≤vals := by omega
  have rankEq (j : ℕ) : LightWeightedNearSource.ranks N codes j=rank (nearWords j) :=
    LightTernaryRank.partialRank_address _
  have hkey (j i : ℕ) : LightWeightedNearSource.keys N rows T bv vals codes (fun _ => 1) bi ni j i=
      rowKey (nearWords j) bankWords nearWords nb rows T bv vals i := rfl
  have hweight (j i : ℕ) : LightWeightedNearSource.weights N codes (fun _ => 1) j i=
      rowWeight (nearWords j) i := rfl
  apply LightWeightedNearSource.meets hmain hranks hmetadata hmemo hcolumn hcell hdigit hzero herase hrank hcostProg hsearch
    hscan hfill hrow hsum hdivide hnatural μ codes (fun j => address (bankWords j)) (fun _ => 1) bi ni
    g (fun j => binomialZeta source (nearWords j)) F hw ha hb hp hactiveSpace hbankVals hmetadataRanks
    hrankVals hvals hfr hspace hword hcontrols hmemoWord hread hbankRead hactiveRead hbankSorted hnearSorted
    hpowers (fun j _ => address_lt_pow_two _) hL hnb hnn hnbpos (fun _ _ => by decide)
  · intro i hi j hj _ hdigit hpred
    exact bank_index_correct bankWords hbankPresent (nearWords j) i hi hdigit hpred
  · intro i hi j hj _ hdigit hpred
    exact near_index_correct Q (nearWords j) nearWords hnearPresent (hnearRows j hj).1 i hi hdigit hpred
  · exact hT
  · intro j hj
    rw [rankEq]
    refine ⟨hbaseR _ (hnearRows j hj).2,?_⟩
    calc
      rank (nearWords j)≤∑ _i : Fin N, 2 := Finset.sum_le_sum (fun i _ => by have := (nearWords j i).isLt; omega)
      _=2*N := by simp; omega
  · intro j hj i hi
    rw [hkey]
    have hk := rowKey_bound Q (nearWords j) bankWords nearWords hsep hnbpos hbankPresent hnearPresent
      (hnearRows j hj).1 ⟨i,hi⟩
    dsimp only at hk
    exact ⟨by omega,by omega⟩
  · intro j hj i hi hk
    rw [hkey] at hk ⊢
    obtain ⟨k,hk,he,hread⟩ := rowKey_bank_read Q (nearWords j) bankWords nearWords (binomialZeta source) μ
      hsep hnbpos hbankPresent hnearPresent (hnearRows j hj).1 hbankValues ⟨i,hi⟩ hk
    dsimp only at he hread
    exact ⟨by omega,hread⟩
  · intro j hj
    exact congrArg (binomialZeta source) (physical_near bankWords nearWords)
  · intro j hj i hi
    rw [hweight,rowWeight_eq (nearWords j) ⟨i,hi⟩]
    exact Nat.le_of_lt_succ (nearWords j ⟨i,hi⟩).isLt
  · intro j hj i hi
    exact hvalue _
  · intro j hj i hi
    rw [hkey]
    rcases rowKey_precedes Q (nearWords j) bankWords nearWords hsep hnbpos hbankPresent hnearPresent
      (hnearRows j hj).1 ⟨i,hi⟩ with hb | ⟨k,hk,he,hr⟩
    · exact Or.inl hb
    · exact Or.inr ⟨k,hk,he,by simpa only [rankEq] using hr⟩
  · intro j hj
    simp only [hweight,hkey,rankEq]
    exact numerator (nearWords j) bankWords nearWords source homogeneous (Nat.le_of_lt (hbaseR _ (hnearRows j hj).2))
      hsep hbankPresent (near_predecessor_present Q (nearWords j) nearWords hnearPresent (hnearRows j hj).1)
  · exact hV
  · exact hd

end ThreeSum.LightWeightedNearSourceWords
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


