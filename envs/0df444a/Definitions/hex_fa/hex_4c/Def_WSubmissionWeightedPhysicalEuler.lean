-- Prove2me | Definitions.hex_fa.hex_4c.Def_WSubmissionWeightedPhysicalEuler
-- name    : WSubmissionWeightedPhysicalEuler
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:29:36.370475+00:00
-- url     : https://prove2.me/theorems/fa4c62e2-98be-56be-9058-25dcf88cdfc7
-- title:
--   W module Submission.Weighted.PhysicalEuler
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_b4.hex_28.Def_WSubmissionWeightedEulerMetadata
import Definitions.hex_21.hex_6e.Def_WSubmissionThreeSumLightTernaryEulerMemo
import Definitions.hex_9a.hex_d5.Def_WSubmissionThreeSumTernaryPartialEuler
import Definitions.hex_51.hex_53.Def_WSubmissionThreeSumTernaryBank
import Definitions.hex_e0.hex_b9.Def_WSubmissionThreeSumTernaryCodeSemantics
import Definitions.hex_c4.hex_f5.Def_WSubmissionThreeSumTernaryEuler
import Definitions.hex_48.hex_86.Def_WSubmissionThreeSumTernaryJointType
import Definitions.hex_43.hex_a7.Def_WSubmissionWeightedBankEnumeration
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from c0ldzy17/Joshua Wharton, proof-factory/3sum-bound,
commit 8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Local change: cache digit costs (0,1705524319087108937388754,3413539902549447179746664); ordinary algebraic rank unchanged.
-/

/-! Exact meaning of physical Euler predecessor rows. -/
noncomputable section
namespace ThreeSum.WeightedPhysicalEuler

open Finset ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryEuler
open ThreeSum.TernaryCodeSemantics
open ThreeSum.WeightedBankEnumeration (cacheCost)

set_option maxHeartbeats 3000000

/-- Logical ordinal of a word in a compact dictionary. Runtime code obtains this
ordinal by the proved binary search, rather than evaluating this definition. -/
def ordinal {N : ℕ} (words : ℕ → TritWord N) (n : ℕ) (w : TritWord N) : ℕ :=
  if h : ∃ j<n, words j=w then h.choose else 0

theorem ordinal_spec {N : ℕ} {words : ℕ → TritWord N} {n : ℕ} {w : TritWord N}
    (h : ∃ j<n, words j=w) : ordinal words n w<n ∧ words (ordinal words n w)=w := by
  unfold ordinal
  rw [dif_pos h]
  exact h.choose_spec

/-- The value function used by the actual indirect loads. Bank cells precede
near cells; the zero-weight dummy is the first initialized bank cell. -/
def physicalWord {N : ℕ} (bankWords nearWords : ℕ → TritWord N) (bv nv x : ℕ) : TritWord N :=
  if x<nv then bankWords (x-bv) else nearWords (x-nv)

def physicalValue {N : ℕ} (F : TritWord N → ℤ) (bankWords nearWords : ℕ → TritWord N)
    (bv nv x : ℕ) : ℤ := F (physicalWord bankWords nearWords bv nv x)

theorem physical_bank {N bv nv nb j : ℕ} (bankWords nearWords : ℕ → TritWord N)
    (hsep : bv+nb≤nv) (hj : j<nb) :
    physicalWord bankWords nearWords bv nv (bv+j)=bankWords j := by
  simp [physicalWord,show bv+j<nv by omega]

theorem physical_near {N bv nv j : ℕ} (bankWords nearWords : ℕ → TritWord N) :
    physicalWord bankWords nearWords bv nv (nv+j)=nearWords j := by
  simp [physicalWord]

theorem digit_canonical {N : ℕ} (R : TritWord N) (i : Fin N) :
    LightWeightedPredecessor.digit N (LightWeightedEulerMetadata.lowAt N i.val)
      (LightWeightedEulerMetadata.highAt N i.val) (address R)=(R i).val := by
  exact digit_eq R i

theorem predCost_canonical {N : ℕ} (R : TritWord N) (i : Fin N) (hi : 0<(R i).val) :
    LightWeightedPredecessor.predCost N (LightWeightedEulerMetadata.lowAt N i.val)
      (LightWeightedEulerMetadata.highAt N i.val) (address R)=cacheCost (predecessor R i) := by
  unfold LightWeightedPredecessor.predCost
  change LightWeightedCost.partialCost N
    (LightWeightedPredecessor.code N (low i) (high i) (address R)) N=cacheCost (predecessor R i)
  rw [LightWeightedPredecessor.code_canonical R i hi,LightWeightedCost.partialCost_address]

def rowWeight {N : ℕ} (R : TritWord N) (i : ℕ) : ℕ :=
  LightWeightedPredecessor.weight N (LightWeightedEulerMetadata.lowAt N i)
    (LightWeightedEulerMetadata.highAt N i) (address R) 1

def rowKey {N : ℕ} (R : TritWord N) (bankWords nearWords : ℕ → TritWord N)
    (nb nn T bv nv i : ℕ) : ℕ :=
  let low := LightWeightedEulerMetadata.lowAt N i
  let high := LightWeightedEulerMetadata.highAt N i
  let pred := if hi : i<N then predecessor R ⟨i,hi⟩ else R
  LightWeightedPredecessor.key N low high (address R) T 1 bv nv
    (ordinal bankWords nb pred) (ordinal nearWords nn pred)

theorem rowWeight_eq {N : ℕ} (R : TritWord N) (i : Fin N) : rowWeight R i.val=(R i).val := by
  simp [rowWeight,LightWeightedPredecessor.weight,digit_canonical]

theorem rowKey_zero {N nb nn T bv nv : ℕ} (R : TritWord N)
    (bankWords nearWords : ℕ → TritWord N) (i : Fin N) (hi : (R i).val=0) :
    rowKey R bankWords nearWords nb nn T bv nv i.val=bv := by
  simp [rowKey,LightWeightedPredecessor.key,digit_canonical,hi]

theorem rowKey_bank {N nb nn T bv nv : ℕ} (R : TritWord N)
    (bankWords nearWords : ℕ → TritWord N) (i : Fin N) (hi : 0<(R i).val)
    (hr : cacheCost (predecessor R i)≤T) :
    rowKey R bankWords nearWords nb nn T bv nv i.val=
      bv+ordinal bankWords nb (predecessor R i) := by
  simp [rowKey,LightWeightedPredecessor.key,digit_canonical,predCost_canonical R i hi,
    show (R i).val≠0 by omega,hr]

theorem rowKey_near {N nb nn T bv nv : ℕ} (R : TritWord N)
    (bankWords nearWords : ℕ → TritWord N) (i : Fin N) (hi : 0<(R i).val)
    (hr : T<cacheCost (predecessor R i)) :
    rowKey R bankWords nearWords nb nn T bv nv i.val=
      nv+ordinal nearWords nn (predecessor R i) := by
  simp [rowKey,LightWeightedPredecessor.key,digit_canonical,predCost_canonical R i hi,
    show (R i).val≠0 by omega,show ¬cacheCost (predecessor R i)≤T by omega]

/-- Every positive read is exactly the canonical predecessor. -/
theorem positive_read {N nb nn T bv nv : ℕ} (R : TritWord N)
    (bankWords nearWords : ℕ → TritWord N) (hsep : bv+nb≤nv)
    (hbank : ∀ W, cacheCost W≤T → ∃ j<nb, bankWords j=W)
    (hnear : ∀ i : Fin N, T<cacheCost (predecessor R i) → ∃ j<nn, nearWords j=predecessor R i)
    (i : Fin N) (hi : 0<(R i).val) :
    physicalWord bankWords nearWords bv nv (rowKey R bankWords nearWords nb nn T bv nv i.val)=
      predecessor R i := by
  by_cases hr : cacheCost (predecessor R i)≤T
  · rw [rowKey_bank R bankWords nearWords i hi hr]
    obtain ⟨hj,he⟩ := ordinal_spec (hbank _ hr)
    rw [physical_bank bankWords nearWords hsep hj,he]
  · rw [rowKey_near R bankWords nearWords i hi (by omega)]
    rw [physical_near]
    exact (ordinal_spec (hnear i (by omega))).2

/-- The physical signed numerator is the homogeneous Euler numerator, including
zero coordinates whose actual reads use the safe dummy bank cell. -/
theorem numerator {N nb nn T bv nv h : ℕ} (R : TritWord N)
    (bankWords nearWords : ℕ → TritWord N) (f : TritWord N → ℤ)
    (hf : ∀ A, f A≠0 → rank A=h) (hcut : h≤rank R)
    (hsep : bv+nb≤nv)
    (hbank : ∀ W, cacheCost W≤T → ∃ j<nb, bankWords j=W)
    (hnear : ∀ i : Fin N, T<cacheCost (predecessor R i) → ∃ j<nn, nearWords j=predecessor R i) :
    LightTernaryWeightedSum.sum (rowWeight R) (rowKey R bankWords nearWords nb nn T bv nv)
      (physicalValue (binomialZeta f) bankWords nearWords bv nv) N=
      (rank R-h : ℕ)*binomialZeta f R := by
  unfold LightTernaryWeightedSum.sum
  rw [←Fin.sum_univ_eq_sum_range]
  have he : (∑ i : Fin N, (rowWeight R i.val : ℤ)*
      physicalValue (binomialZeta f) bankWords nearWords bv nv
        (rowKey R bankWords nearWords nb nn T bv nv i.val))=
      ∑ i : Fin N, (R i).val*binomialZeta f (predecessor R i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [rowWeight_eq]
    by_cases hi : (R i).val=0
    · simp [hi]
    · have hh := positive_read R bankWords nearWords hsep hbank hnear i (by omega)
      simp only [physicalValue,hh]
  rw [he,binomialZeta_euler f h hf,Nat.cast_sub hcut]

/-- A predecessor reached outside the bank is present in the same near segment. -/
theorem near_predecessor_present {N nn T : ℕ} (Q R : TritWord N)
    (nearWords : ℕ → TritWord N)
    (hnear : ∀ W, Below W Q → T<cacheCost W → ∃ j<nn, nearWords j=W)
    (hRQ : Below R Q) (i : Fin N) (hr : T<cacheCost (predecessor R i)) :
    ∃ j<nn, nearWords j=predecessor R i := by
  exact hnear _ (fun k => (predecessor_below R i k).trans (hRQ k)) hr

/-- Every metadata address is inside an initialized bank or a strictly earlier
near rank. In particular a zero-weight read is still a real initialized read. -/
theorem rowKey_precedes {N nb nn T bv nv : ℕ} (Q R : TritWord N)
    (bankWords nearWords : ℕ → TritWord N) (hsep : bv+nb≤nv) (hnb : 0<nb)
    (hbank : ∀ W, cacheCost W≤T → ∃ j<nb, bankWords j=W)
    (hnear : ∀ W, Below W Q → T<cacheCost W → ∃ j<nn, nearWords j=W)
    (hRQ : Below R Q) (i : Fin N) :
    rowKey R bankWords nearWords nb nn T bv nv i.val<nv ∨
      ∃ j<nn, rowKey R bankWords nearWords nb nn T bv nv i.val=nv+j ∧
        rank (nearWords j)<rank R := by
  by_cases hz : (R i).val=0
  · rw [rowKey_zero R bankWords nearWords i hz]
    exact Or.inl (by omega)
  · have hp : 0<(R i).val := by omega
    by_cases hr : cacheCost (predecessor R i)≤T
    · rw [rowKey_bank R bankWords nearWords i hp hr]
      have hh := (ordinal_spec (hbank _ hr)).1
      exact Or.inl (by omega)
    · have hh := ordinal_spec (near_predecessor_present Q R nearWords hnear hRQ i (by omega))
      refine Or.inr ⟨_,hh.1,rowKey_near R bankWords nearWords i hp (by omega),?_⟩
      rw [hh.2]
      exact predecessor_rank_lt R i hp

theorem rowKey_lower_bound {N nb nn T bv nv : ℕ} (R : TritWord N)
    (bankWords nearWords : ℕ → TritWord N) (hsep : bv≤nv) (i : Fin N) :
    bv≤rowKey R bankWords nearWords nb nn T bv nv i.val := by
  unfold rowKey
  dsimp only
  unfold LightWeightedPredecessor.key
  split_ifs <;> omega

theorem rowKey_bound {N nb nn T bv nv : ℕ} (Q R : TritWord N)
    (bankWords nearWords : ℕ → TritWord N) (hsep : bv+nb≤nv) (hnb : 0<nb)
    (hbank : ∀ W, cacheCost W≤T → ∃ j<nb, bankWords j=W)
    (hnear : ∀ W, Below W Q → T<cacheCost W → ∃ j<nn, nearWords j=W)
    (hRQ : Below R Q) (i : Fin N) :
    rowKey R bankWords nearWords nb nn T bv nv i.val<nv+nn := by
  rcases rowKey_precedes Q R bankWords nearWords hsep hnb hbank hnear hRQ i with hb | ⟨j,hj,he,_⟩
  · omega
  · omega

/-- Exact original bank reads, including the dummy read, suffice for all
predecessor reads that lie before the near destination. -/
theorem rowKey_bank_read {N nb nn T bv nv : ℕ} (Q R : TritWord N)
    (bankWords nearWords : ℕ → TritWord N) (F : TritWord N → ℤ) (μ : ℕ → ℤ)
    (hsep : bv+nb≤nv) (hnb : 0<nb)
    (hbank : ∀ W, cacheCost W≤T → ∃ j<nb, bankWords j=W)
    (hnear : ∀ W, Below W Q → T<cacheCost W → ∃ j<nn, nearWords j=W)
    (hRQ : Below R Q)
    (hread : ∀ j<nb, μ (bv+j)=F (bankWords j)) (i : Fin N)
    (hk : rowKey R bankWords nearWords nb nn T bv nv i.val<nv) :
    ∃ j<nb, rowKey R bankWords nearWords nb nn T bv nv i.val=bv+j ∧
      μ (rowKey R bankWords nearWords nb nn T bv nv i.val)=
        physicalValue F bankWords nearWords bv nv (rowKey R bankWords nearWords nb nn T bv nv i.val) := by
  by_cases hz : (R i).val=0
  · rw [rowKey_zero R bankWords nearWords i hz]
    refine ⟨0,hnb,by omega,?_⟩
    simpa [physicalValue,physicalWord,show bv<nv by omega] using hread 0 hnb
  · have hp : 0<(R i).val := by omega
    by_cases hr : cacheCost (predecessor R i)≤T
    · have hj := ordinal_spec (hbank _ hr)
      rw [rowKey_bank R bankWords nearWords i hp hr]
      refine ⟨_,hj.1,rfl,?_⟩
      unfold physicalValue
      rw [physical_bank bankWords nearWords hsep hj.1,hread _ hj.1]
    · rw [rowKey_near R bankWords nearWords i hp (by omega)] at hk
      omega

/-- Logical predecessor indices for each physical metadata column. -/
def predecessorOrdinal {N : ℕ} (words : ℕ → TritWord N) (n : ℕ)
    (R : TritWord N) (i : ℕ) : ℕ :=
  ordinal words n (if hi : i<N then predecessor R ⟨i,hi⟩ else R)

theorem bank_index_correct {N nb T : ℕ} (bankWords : ℕ → TritWord N)
    (hbank : ∀ W, cacheCost W≤T → ∃ j<nb, bankWords j=W)
    (R : TritWord N) (i : ℕ) (hi : i<N)
    (hdigit : LightWeightedPredecessor.digit N (LightWeightedEulerMetadata.lowAt N i)
      (LightWeightedEulerMetadata.highAt N i) (address R)≠0)
    (hrank : LightWeightedPredecessor.predCost N (LightWeightedEulerMetadata.lowAt N i)
      (LightWeightedEulerMetadata.highAt N i) (address R)≤T) :
    predecessorOrdinal bankWords nb R i<nb ∧
      address (bankWords (predecessorOrdinal bankWords nb R i))=
        LightWeightedPredecessor.code N (LightWeightedEulerMetadata.lowAt N i)
          (LightWeightedEulerMetadata.highAt N i) (address R) := by
  let fi : Fin N := ⟨i,hi⟩
  have hd : 0<(R fi).val := by rw [digit_canonical R fi] at hdigit; omega
  have hr : cacheCost (predecessor R fi)≤T := by
    rwa [predCost_canonical R fi hd] at hrank
  have ho := ordinal_spec (hbank _ hr)
  have he : predecessorOrdinal bankWords nb R i=ordinal bankWords nb (predecessor R fi) := by
    simp [predecessorOrdinal,hi,fi]
  rw [he]
  refine ⟨ho.1,?_⟩
  rw [ho.2]
  exact (LightWeightedPredecessor.code_canonical R fi hd).symm

theorem near_index_correct {N nn T : ℕ} (Q R : TritWord N)
    (nearWords : ℕ → TritWord N)
    (hnear : ∀ W, Below W Q → T<cacheCost W → ∃ j<nn, nearWords j=W)
    (hRQ : Below R Q) (i : ℕ) (hi : i<N)
    (hdigit : LightWeightedPredecessor.digit N (LightWeightedEulerMetadata.lowAt N i)
      (LightWeightedEulerMetadata.highAt N i) (address R)≠0)
    (hrank : T<LightWeightedPredecessor.predCost N (LightWeightedEulerMetadata.lowAt N i)
      (LightWeightedEulerMetadata.highAt N i) (address R)) :
    predecessorOrdinal nearWords nn R i<nn ∧
      address (nearWords (predecessorOrdinal nearWords nn R i))=
        LightWeightedPredecessor.code N (LightWeightedEulerMetadata.lowAt N i)
          (LightWeightedEulerMetadata.highAt N i) (address R) := by
  let fi : Fin N := ⟨i,hi⟩
  have hd : 0<(R fi).val := by rw [digit_canonical R fi] at hdigit; omega
  have hr : T<cacheCost (predecessor R fi) := by
    rwa [predCost_canonical R fi hd] at hrank
  have ho := ordinal_spec (near_predecessor_present Q R nearWords hnear hRQ fi hr)
  have he : predecessorOrdinal nearWords nn R i=ordinal nearWords nn (predecessor R fi) := by
    simp [predecessorOrdinal,hi,fi]
  rw [he]
  refine ⟨ho.1,?_⟩
  rw [ho.2]
  exact (LightWeightedPredecessor.code_canonical R fi hd).symm

end ThreeSum.WeightedPhysicalEuler
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


