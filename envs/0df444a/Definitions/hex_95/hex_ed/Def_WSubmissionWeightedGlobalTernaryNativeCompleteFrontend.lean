-- Prove2me | Definitions.hex_95.hex_ed.Def_WSubmissionWeightedGlobalTernaryNativeCompleteFrontend
-- name    : WSubmissionWeightedGlobalTernaryNativeCompleteFrontend
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:47:52.252914+00:00
-- url     : https://prove2.me/theorems/95edf56d-a66b-5a75-89a7-8bc22f3fc92f
-- title:
--   W module Submission.Weighted.Global.TernaryNativeCompleteFrontend
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_c7.hex_cf.Def_WSubmissionWeightedGlobalTernaryNativeRequesterCoverage
import Definitions.hex_c3.hex_0a.Def_WSubmissionThreeSumTernaryWantedBatchIndex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalNativeCompleteFrontend
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps TernaryCanonicalDictionaries
open TernaryExtensionEncoding WeightedGlobalNativeRequesterCoverage
open WeightedGlobalCanonicalNativeCompleteness LightTernarySourceHost
set_option maxHeartbeats 4000000
variable {p m F r : ℕ} [Fact p.Prime]

def localRecords (maps : Fin F→Weight m p) (cap : ℕ) (right : Bool) :=
  records (α := fixedAlpha m) right maps cap

def nativeDictionary (maps : Fin F→Weight m p) (cap : ℕ) (right : Bool) (i : ℕ) : ℤ :=
  dictionary ((localRecords maps cap right).map (native right maps)) p r i

def wordDictionary (maps : Fin F→Weight m p) (cap : ℕ) (right : Bool) (i : ℕ) : ℤ :=
  dictionary ((localRecords maps cap right).map wordCode) (4^(fixedLength m)) r i

def groupDictionary (maps : Fin F→Weight m p) (cap : ℕ) (right : Bool) (i : ℕ) : ℤ :=
  dictionary ((localRecords maps cap right).map mapCode) F r i

/-- Exact representation facts for the three aligned, literal tuple arrays.
These are equalities of concrete finite dictionaries and lookup results. -/
structure Sources (S : WeightedSourceCountExecutionFactory.Setup (r*fixedLength m))
    (maps : Fin F→Weight m p) (cap : ℕ) : Prop where
  leftSize : size S.left.xs S.left.J=(localRecords maps cap false).length^r
  rightSize : size S.right.xs S.right.J=(localRecords maps cap true).length^r
  leftNative : ∀j<(localRecords maps cap false).length^r,
    dictionary S.left.xs S.left.p0 S.left.J j=nativeDictionary (r := r) maps cap false j
  rightNative : ∀j<(localRecords maps cap true).length^r,
    dictionary S.right.xs S.right.p0 S.right.J j=nativeDictionary (r := r) maps cap true j
  leftWord : ∀j<(localRecords maps cap false).length^r,
    (TernaryCodeSemantics.address (S.front.E.word (S.left.key j)) : ℤ)=wordDictionary (r := r) maps cap false j
  rightWord : ∀j<(localRecords maps cap true).length^r,
    (TernaryCodeSemantics.address (S.front.E.word (S.right.key j)) : ℤ)=wordDictionary (r := r) maps cap true j
  leftGroup : ∀j<(localRecords maps cap false).length^r,
    (S.left.group j : ℤ)=groupDictionary (r := r) maps cap false j
  rightGroup : ∀j<(localRecords maps cap true).length^r,
    (S.right.group j : ℤ)=groupDictionary (r := r) maps cap true j

def queries {J : ℕ} (maps : Fin F→Weight m p) (τ U radix : ℕ)
    (H : (TernarySignedReduction.Coordinate J→ZMod p)→ₗ[ZMod p] (Fin r→ZMod p))
    (A : ℕ→ℤ) (nA : ℕ) : List TernaryWantedBatchIndex.Entry :=
  TernaryWantedBatchIndex.entries p (4^(fixedLength m)) F r
    (WeightedGlobalGoodOutputCatalog.raws maps τ) (WeightedGlobalGoodOutputCatalog.wordCodes maps τ)
    (WeightedGlobalGoodOutputCatalog.mapCodes maps τ) (target H U radix A) (position J) (nA*2^J)

structure Queries {J : ℕ} (S : WeightedSourceCountExecutionFactory.Setup (r*fixedLength m))
    (maps : Fin F→Weight m p) (τ U radix : ℕ)
    (H : (TernarySignedReduction.Coordinate J→ZMod p)→ₗ[ZMod p] (Fin r→ZMod p))
    (A : ℕ→ℤ) (nA : ℕ) (pos : ℕ→ℕ) : Prop where
  count : S.front.count=(queries maps τ U radix H A nA).length
  group : ∀i<S.front.count, S.front.group i=(TernaryWantedBatchIndex.get (queries maps τ U radix H A nA) i).2.2
  word : ∀i<S.front.count, TernaryCodeSemantics.address (S.front.Q i)=
    (TernaryWantedBatchIndex.get (queries maps τ U radix H A nA) i).2.1
  position : ∀i<S.front.count, pos i=(TernaryWantedBatchIndex.get (queries maps τ U radix H A nA) i).1

theorem complete {J U radix nA : ℕ}
    (S : WeightedSourceCountExecutionFactory.Setup (r*fixedLength m))
    (maps : Fin F→Weight m p) (cap τ : ℕ)
    (hcover : ∀ a b : ZMod p, ∃ i, WeightedGlobalCoverFrequency.Covers m p cap τ (maps i) (a,b))
    (H : (TernarySignedReduction.Coordinate J→ZMod p)→ₗ[ZMod p] (Fin r→ZMod p))
    (A B C : ℕ→ℤ) (pos : ℕ→ℕ)
    (hsources : Sources S maps cap) (hqueries : Queries S maps τ U radix H A nA pos)
    (hleft : ∀j<S.left.NL, S.left.input j=(coefficientCode (sourceLeft H U radix (B j)) : ℤ))
    (hright : ∀j<S.right.NL, S.right.input j=(coefficientCode (sourceRight H U radix (C j)) : ℤ))
    (hA : ∀i<nA, |A i|≤(U : ℤ)) (hB : ∀j<S.left.NL, |B j|≤(U : ℤ))
    (hC : ∀k<S.right.NL, |C k|≤(U : ℤ)) (hcap : 4*U<radix^J) :
    (∃ i<S.front.count, ∃ pair : WeightedGlobalNativePairMoments.Pair S i,
      WeightedGlobalNativePairMoments.mode B C pair=A (pos i)) ↔
      (∃ i<nA, ∃j<S.left.NL, ∃k<S.right.NL, C k=A i+B j) := by
  classical
  have hpos : ∀i<S.front.count, pos i<nA := by
    intro i hi
    have hm := TernaryWantedBatchIndex.get_mem (xs := queries maps τ U radix H A nA)
      (i := i) (by simpa only [← hqueries.count] using hi)
    have hh := (TernaryWantedBatchIndex.mem_entries _ _ _ _ _ _ _ _ _ _ _).mp hm
    obtain ⟨t,ht,hp,_⟩ := hh
    rw [hqueries.position i hi,hp]
    exact position_lt ht
  constructor
  · exact WeightedGlobalNativePairAccess.sound S A B C pos nA hpos
  · rintro ⟨i,hi,j,hj,k,hk,hrel⟩
    obtain ⟨t,ht,hpt,htt⟩ := WeightedGlobalNativeRequesterCoverage.complete H A (B j) (C k)
      hi (hA i hi) (hB j hj) (hC k hk) hcap hrel
    obtain ⟨occ,e,jL,jR,hjL,hjR,hnL,hnR,hwL,hwR,hgL,hgR,hwant,hadds⟩ :=
      WeightedGlobalCanonicalNativeCompleteness.complete maps cap τ hcover
        (sourceLeft H U radix (B j)) (sourceRight H U radix (C k))
    let entry : TernaryWantedBatchIndex.Entry :=
      (i,TernaryCodeSemantics.address (WeightedGlobalRepeatedWords.canonical (fun x => TernaryCoverLocal.output (e x))),bankId occ)
    have he : entry∈queries maps τ U radix H A nA := by
      apply (TernaryWantedBatchIndex.mem_entries _ _ _ _ _ _ _ _ _ _ _).mpr
      refine ⟨t,ht,hpt.symm,?_⟩
      simpa only [htt] using hwant
    obtain ⟨q,hq⟩ := List.mem_iff_get.mp he
    have hqi : q.val<S.front.count := by simpa only [hqueries.count] using q.isLt
    have hget : TernaryWantedBatchIndex.get (queries maps τ U radix H A nA) q.val=entry := by
      unfold TernaryWantedBatchIndex.get
      rw [List.getD_eq_getElem _ _ q.isLt]
      simpa only [List.get_eq_getElem] using hq
    have hQ : S.front.Q q.val=WeightedGlobalRepeatedWords.canonical (fun x => TernaryCoverLocal.output (e x)) := by
      apply TernaryCodeSemantics.address_injective
      rw [hqueries.word q.val hqi,hget]
    have hgroup : S.front.group q.val=bankId occ := by rw [hqueries.group q.val hqi,hget]
    obtain ⟨pair,hpairL,hpairR⟩ := WeightedGlobalNativePairAccess.exists_pair S q.val j k jL jR
      (WeightedGlobalRepeatedWords.canonical (fun x => TernaryCoverLocal.left (e x)))
      (WeightedGlobalRepeatedWords.canonical (fun x => TernaryCoverLocal.right (e x))) hj hk
      (by rw [hsources.leftSize]; exact hjL) (by rw [hsources.rightSize]; exact hjR)
      (by rw [hleft j hj,hsources.leftNative jL hjL]; exact hnL.symm)
      (by rw [hright k hk,hsources.rightNative jR hjR]; exact hnR.symm)
      (by apply Int.ofNat_inj.mp; rw [hsources.leftGroup jL hjL,hgroup]; exact hgL)
      (by apply Int.ofNat_inj.mp; rw [hsources.rightGroup jR hjR,hgroup]; exact hgR)
      (by apply Int.ofNat_inj.mp; exact (hsources.leftWord jL hjL).trans hwL)
      (by apply Int.ofNat_inj.mp; exact (hsources.rightWord jR hjR).trans hwR)
      (by rw [hQ]; exact hadds)
    refine ⟨q.val,hqi,pair,?_⟩
    unfold WeightedGlobalNativePairMoments.mode
    rw [hpairL,hpairR,hqueries.position q.val hqi,hget]
    dsimp only [entry]
    omega

end ThreeSum.WeightedGlobalNativeCompleteFrontend
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


