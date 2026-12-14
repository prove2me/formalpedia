-- Prove2me | Definitions.hex_7c.hex_45.Def_WSubmissionThreeSumTernaryWantedLittleEndian
-- name    : WSubmissionThreeSumTernaryWantedLittleEndian
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:23:50.335131+00:00
-- url     : https://prove2.me/theorems/7c4583de-a536-5f30-82c4-3ad08478aa62
-- title:
--   W module Submission.ThreeSum.TernaryWantedLittleEndian
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_8c.hex_87.Def_WSubmissionThreeSumTernaryWantedCanonicalPairs
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
namespace ThreeSum.TernaryWantedLittleEndian
open TernaryWantedRadix

def encode (digits : List ℕ) (R code scale : ℕ) : List ℕ → ℕ
  | [] => code
  | i::is => encode digits R (code+scale*digits.getD i 0) (scale*R) is

def wantedCodes (p : ℤ) (raws : List ℤ) (words maps : List ℕ) (j : ℕ)
    (x : ℤ) (R S code scale mapCode mapScale : ℕ) : List (ℕ × ℕ) :=
  (wantedOutputs p raws j x).map fun is =>
    (encode words R code scale is,encode maps S mapCode mapScale is)

@[simp] theorem wantedCodes_length (p : ℤ) (raws : List ℤ) (words maps : List ℕ) (j : ℕ)
    (x : ℤ) (R S code scale mapCode mapScale : ℕ) :
    (wantedCodes p raws words maps j x R S code scale mapCode mapScale).length=
      (wantedOutputs p raws j x).length := by simp [wantedCodes]

theorem wantedCodes_succ (p : ℤ) (raws : List ℤ) (words maps : List ℕ) (j : ℕ)
    (x : ℤ) (R S code scale mapCode mapScale : ℕ) :
    wantedCodes p raws words maps (j+1) x R S code scale mapCode mapScale =
      (localBucket p raws x).flatMap fun i => wantedCodes p raws words maps j
        ((x-raws.getD i 0)/p) R S (code+scale*words.getD i 0) (scale*R)
          (mapCode+mapScale*maps.getD i 0) (mapScale*S) := by
  simp [wantedCodes,wantedOutputs,List.map_flatMap,List.map_map,Function.comp_def,encode]

/-- The runtime accumulates least-native-position first. Canonical addresses
are high-first, so the corresponding word reverses block order, not digits. -/
theorem encode_reverse_address (L : ℕ) (localWords : ℕ → List ℕ) (digits : List ℕ)
    (hblocks : ∀ i, (localWords i).length=L)
    (hdigits : ∀ i, digits.getD i 0=TernaryAddresses.code (localWords i)) :
    ∀ (is : List ℕ) (code scale : ℕ),
      encode digits (4^L) code scale is = code+scale*
        TernaryAddresses.code (is.reverse.flatMap localWords) := by
  intro is
  induction is with
  | nil => intro code scale; simp [encode,TernaryAddresses.code]
  | cons i is ih =>
    intro code scale
    rw [encode,ih,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,
      TernaryWantedCanonicalPairs.address_append,hblocks,hdigits]
    ring

theorem mem_wantedCodes {p : ℤ} (hp : p ≠ 0) (raws : List ℤ) (words maps : List ℕ)
    (j : ℕ) (x : ℤ) (R S code scale mapCode mapScale w f : ℕ) :
    (w,f) ∈ wantedCodes p raws words maps j x R S code scale mapCode mapScale ↔
      ∃ is : List ℕ, is.length=j ∧ (∀ i ∈ is, i<raws.length) ∧
        p^j ∣ x-Radix.positionalHash p (fun i => raws.getD i 0) is ∧
        encode words R code scale is=w ∧ encode maps S mapCode mapScale is=f := by
  simp only [wantedCodes,List.mem_map,Prod.mk.injEq,mem_wantedOutputs p hp raws]
  aesop

/-- Integer target hashes use least-significant block first; canonical words
use the corresponding reversed sequence of blocks, with each block unchanged. -/
theorem wanted_word_address {p : ℤ} (raws : List ℤ) (localWords : ℕ → List ℕ)
    (digits maps : List ℕ) (L J S : ℕ) (x : ℤ) (w f : ℕ)
    (hp : p ≠ 0) (hblocks : ∀ i, (localWords i).length=L)
    (hdigits : ∀ i, digits.getD i 0=TernaryAddresses.code (localWords i))
    (h : (w,f) ∈ wantedCodes p raws digits maps J x (4^L) S 0 1 0 1) :
    ∃ is : List ℕ, is.length=J ∧ (∀ i ∈ is, i<raws.length) ∧
      p^J ∣ x-Radix.positionalHash p (fun i => raws.getD i 0) is ∧
      w=TernaryAddresses.code (is.reverse.flatMap localWords) ∧
      f=encode maps S 0 1 is := by
  obtain ⟨is,hlen,hvalid,hdiv,hw,hf⟩ := (mem_wantedCodes hp raws digits maps J x (4^L) S 0 1 0 1 w f).mp h
  refine ⟨is,hlen,hvalid,hdiv,?_,hf.symm⟩
  rw [← hw,encode_reverse_address L localWords digits hblocks hdigits]
  simp

end ThreeSum.TernaryWantedLittleEndian
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


