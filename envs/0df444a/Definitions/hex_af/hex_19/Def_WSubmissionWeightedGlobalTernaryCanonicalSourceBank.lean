-- Prove2me | Definitions.hex_af.hex_19.Def_WSubmissionWeightedGlobalTernaryCanonicalSourceBank
-- name    : WSubmissionWeightedGlobalTernaryCanonicalSourceBank
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:52:42.633027+00:00
-- url     : https://prove2.me/theorems/af19e9d9-d455-5e4b-a099-8d87300fde27
-- title:
--   W module Submission.Weighted.Global.TernaryCanonicalSourceBank
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_f9.hex_33.Def_WSubmissionWeightedGlobalTernaryCanonicalTupleCodes
import Definitions.hex_6c.hex_1f.Def_WSubmissionWeightedGlobalTernaryNativeBlockPairs
import Definitions.hex_14.hex_7c.Def_WSubmissionWeightedGlobalTernaryTupleDictionaryDecode
import Definitions.hex_96.hex_c2.Def_WSubmissionWeightedGlobalDimensionBounds
import Definitions.hex_13.hex_6b.Def_WSubmissionWeightedGlobalLightTernaryPrefixSetup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalCanonicalSourceBank
open TernaryJointType TernaryCanonicalDictionaries WeightedGlobalRepeatedWords
open WeightedGlobalTupleDictionaryDecode TernaryCodeSemantics WeightedAddresses
open TernaryCoverLocal TernaryFixedDictionaries WeightedGlobalLocalParameters
attribute [local instance] Classical.propDecidable
variable {p m F r : ℕ} [Fact p.Prime]

def block (right : Bool) (maps : Fin F→TernaryCoverHashes.Coordinate (Fin (fixedLength m))→ZMod p)
    (B : ℕ) (j : Fin ((records (α := fixedAlpha m) right maps B).length^r)) :
    Fin r→SourceRecord (fixedLength m) (fixedAlpha m) (Fin F) := fun i =>
  (decode (records (α := fixedAlpha m) right maps B) r j)[i.val]'(by rw [decode_length]; exact i.isLt)

theorem ofFn_block (right : Bool)
    (maps : Fin F→TernaryCoverHashes.Coordinate (Fin (fixedLength m))→ZMod p)
    (B : ℕ) (j : Fin ((records (α := fixedAlpha m) right maps B).length^r)) :
    List.ofFn (block right maps B j)=decode (records (α := fixedAlpha m) right maps B) r j := by
  apply List.ext_getElem (by simp [decode_length])
  intro i hi hj
  simp only [List.getElem_ofFn,block]

def word (right : Bool) (maps : Fin F→TernaryCoverHashes.Coordinate (Fin (fixedLength m))→ZMod p)
    (B : ℕ) (j : Fin ((records (α := fixedAlpha m) right maps B).length^r)) :
    TritWord (r*fixedLength m) := canonical (fun i => (block right maps B j i).2.val)

theorem dictionary_word (right : Bool)
    (maps : Fin F→TernaryCoverHashes.Coordinate (Fin (fixedLength m))→ZMod p)
    (B : ℕ) (j : Fin ((records (α := fixedAlpha m) right maps B).length^r)) :
    LightTernarySourceHost.dictionary ((records (α := fixedAlpha m) right maps B).map wordCode) (4^fixedLength m) r j.val=
      (address (word right maps B j) : ℤ) := by
  rw [dictionary_decode,←ofFn_block]
  exact WeightedGlobalCanonicalTupleCodes.canonical_code (fun x : SourceRecord (fixedLength m) (fixedAlpha m) (Fin F) => x.2.val) _

theorem typed (right : Bool)
    (maps : Fin F→TernaryCoverHashes.Coordinate (Fin (fixedLength m))→ZMod p)
    (B : ℕ) (j : Fin ((records (α := fixedAlpha m) right maps B).length^r)) :
    HasType (word right maps B j) (fun d => r*fixedAlpha m d) := by
  apply canonical_typed
  intro i
  exact (Finset.mem_filter.mp (block right maps B j i).2.property).2

theorem rank_le (right : Bool)
    (maps : Fin F→TernaryCoverHashes.Coordinate (Fin (fixedLength m))→ZMod p)
    (B : ℕ) (j : Fin ((records (α := fixedAlpha m) right maps B).length^r)) :
    WeightedGlobalBank.cacheCost (word right maps B j)≤LightWeightedGlobalPrefixSetup.T m r := by
  rw [WeightedGlobalDimensionBounds.cost_eq_counts,(typed right maps B j) 1,(typed right maps B j) 2]
  simp [fixedAlpha,LightWeightedGlobalPrefixSetup.T]
  ring_nf
  omega

theorem address_mem {N T : ℕ} (w : TritWord N) (hw : WeightedGlobalBank.cacheCost w≤T) :
    address w∈codes N T := by
  rw [codes_eq_map]
  refine List.mem_map.mpr ⟨WeightedBankEnumeration.wordList w,
    (WeightedBankEnumeration.wordList_mem_words w).mpr (WeightedGlobalBank.mem_bank.mpr hw),?_⟩
  rw [WeightedAddresses.code_eq_original]
  rfl

theorem index_spec {N T : ℕ} (w : TritWord N) (hw : WeightedGlobalBank.cacheCost w≤T) :
    (codes N T).idxOf (address w)<(codes N T).length ∧
      (codes N T).getD ((codes N T).idxOf (address w)) 0=address w := by
  have hm := address_mem w hw
  refine ⟨List.idxOf_lt_length_iff.mpr hm,?_⟩
  simp [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.mpr hm),hm]

theorem source_index_spec (right : Bool)
    (maps : Fin F→TernaryCoverHashes.Coordinate (Fin (fixedLength m))→ZMod p)
    (B : ℕ) (j : Fin ((records (α := fixedAlpha m) right maps B).length^r)) :
    let code := (LightTernarySourceHost.dictionary ((records (α := fixedAlpha m) right maps B).map wordCode)
      (4^fixedLength m) r j.val).toNat
    (codes (r*fixedLength m) (LightWeightedGlobalPrefixSetup.T m r)).idxOf code<
      (codes (r*fixedLength m) (LightWeightedGlobalPrefixSetup.T m r)).length ∧
      (codes (r*fixedLength m) (LightWeightedGlobalPrefixSetup.T m r)).getD
        ((codes (r*fixedLength m) (LightWeightedGlobalPrefixSetup.T m r)).idxOf code) 0=code := by
  rw [dictionary_word]
  simp only [Int.toNat_natCast]
  exact index_spec _ (rank_le right maps B j)


theorem enumeration_word {N T : ℕ} (Eword : ℕ→TritWord N)
    (hE : ∀ k<(codes N T).length, address (Eword k)=(codes N T).getD k 0)
    (w : TritWord N) (hw : WeightedGlobalBank.cacheCost w≤T) :
    Eword ((codes N T).idxOf (address w))=w := by
  apply address_injective N
  rw [hE _ (index_spec w hw).1,(index_spec w hw).2]


def nativeRow (right : Bool)
    (maps : Fin F→TernaryCoverHashes.Coordinate (Fin (fixedLength m))→ZMod p)
    (B : ℕ) (j : Fin ((records (α := fixedAlpha m) right maps B).length^r)) : Fin r→ZMod p :=
  fun i => if right then rightNative maps (block right maps B j i)
    else leftNative maps (block right maps B j i)

theorem dictionary_native (right : Bool)
    (maps : Fin F→TernaryCoverHashes.Coordinate (Fin (fixedLength m))→ZMod p)
    (B : ℕ) (j : Fin ((records (α := fixedAlpha m) right maps B).length^r)) :
    LightTernarySourceHost.dictionary ((records (α := fixedAlpha m) right maps B).map (native right maps)) p r j.val=
      (TernaryExtensionEncoding.coefficientCode (nativeRow right maps B j) : ℤ) := by
  rw [dictionary_decode,←ofFn_block]
  apply WeightedGlobalNativeTupleWitness.positional_ofFn
  intro i
  rfl

theorem dictionary_group (right : Bool)
    (maps : Fin F→TernaryCoverHashes.Coordinate (Fin (fixedLength m))→ZMod p)
    (B : ℕ) (j : Fin ((records (α := fixedAlpha m) right maps B).length^r)) :
    LightTernarySourceHost.dictionary ((records (α := fixedAlpha m) right maps B).map mapCode) F r j.val=
      (WeightedGlobalNativeBlockPairs.occurrenceCode (fun i => (block right maps B j i).1) : ℤ) := by
  rw [dictionary_decode,←ofFn_block]
  unfold mapCode
  rw [WeightedGlobalCanonicalTupleCodes.digit_cast]
  simp only [List.map_ofFn,WeightedGlobalNativeBlockPairs.occurrenceCode]
  rfl

/-- The actual residue join forces every selected ORIGINAL hash row. -/
theorem source_rows (right : Bool)
    (maps : Fin F→TernaryCoverHashes.Coordinate (Fin (fixedLength m))→ZMod p)
    (B : ℕ) (j : Fin ((records (α := fixedAlpha m) right maps B).length^r))
    (original : Fin r→ZMod p)
    (hjoin : ((p^r : ℕ) : ℤ)∣(TernaryExtensionEncoding.coefficientCode original : ℤ)-
      LightTernarySourceHost.dictionary ((records (α := fixedAlpha m) right maps B).map (native right maps)) p r j.val) :
    original=nativeRow right maps B j := by
  rw [dictionary_native] at hjoin
  have he := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hjoin)
  change TernaryExtensionEncoding.coefficientCode (nativeRow right maps B j)%(p^r)=
    TernaryExtensionEncoding.coefficientCode original%(p^r) at he
  rw [Nat.mod_eq_of_lt (TernaryExtensionEncoding.coefficientCode_lt _),
    Nat.mod_eq_of_lt (TernaryExtensionEncoding.coefficientCode_lt _)] at he
  exact (TernaryExtensionEncoding.coefficientCode_injective r he).symm


theorem block_mem (right : Bool)
    (maps : Fin F→TernaryCoverHashes.Coordinate (Fin (fixedLength m))→ZMod p)
    (B : ℕ) (j : Fin ((records (α := fixedAlpha m) right maps B).length^r)) (i : Fin r) :
    block right maps B j i∈records (α := fixedAlpha m) right maps B := by
  exact ((RadixKeyLists.mem_tuples _ _ _).mp (decode_mem _ _ j)).2 _ (List.getElem_mem _)

theorem records_nodup (right : Bool)
    (maps : Fin F→TernaryCoverHashes.Coordinate (Fin (fixedLength m))→ZMod p) (B : ℕ) :
    (records (α := fixedAlpha m) right maps B).Nodup := by
  cases right <;> simp only [records,Bool.false_eq_true,↓reduceIte,TernaryFixedDictionaries.trimmedLeftRecords,
    TernaryFixedDictionaries.trimmedRightRecords] <;> exact Finset.nodup_toList _

theorem block_injective (right : Bool)
    (maps : Fin F→TernaryCoverHashes.Coordinate (Fin (fixedLength m))→ZMod p) (B : ℕ) :
    Function.Injective (block (r := r) right maps B) := by
  intro i j he
  apply decode_injective _ (records_nodup right maps B) r
  rw [←ofFn_block right maps B i,←ofFn_block right maps B j,he]


def encodeBlock (right : Bool)
    (maps : Fin F→TernaryCoverHashes.Coordinate (Fin (fixedLength m))→ZMod p) (B : ℕ)
    (xs : Fin r→TernaryFixedDictionaries.SourceRecord (fixedLength m) (fixedAlpha m) (Fin F))
    (hx : ∀ i, xs i∈records (α := fixedAlpha m) right maps B) :
    Fin ((records (α := fixedAlpha m) right maps B).length^r) :=
  (WeightedGlobalTupleDictionaryDecode.equiv _ (records_nodup right maps B) r).symm
    ⟨List.ofFn xs,(RadixKeyLists.mem_tuples _ _ _).mpr ⟨by simp,by
      intro x hh
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hh
      exact hx i⟩⟩

theorem block_encodeBlock (right : Bool)
    (maps : Fin F→TernaryCoverHashes.Coordinate (Fin (fixedLength m))→ZMod p) (B : ℕ)
    (xs : Fin r→TernaryFixedDictionaries.SourceRecord (fixedLength m) (fixedAlpha m) (Fin F))
    (hx : ∀ i, xs i∈records (α := fixedAlpha m) right maps B) :
    block right maps B (encodeBlock right maps B xs hx)=xs := by
  apply List.ofFn_inj.mp
  rw [ofFn_block]
  have hh := congrArg Subtype.val
    ((WeightedGlobalTupleDictionaryDecode.equiv _ (records_nodup right maps B) r).apply_symm_apply
      (⟨List.ofFn xs,(RadixKeyLists.mem_tuples _ _ _).mpr ⟨by simp,by
        intro x hh
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hh
        exact hx i⟩⟩))
  exact hh

end ThreeSum.WeightedGlobalCanonicalSourceBank
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


