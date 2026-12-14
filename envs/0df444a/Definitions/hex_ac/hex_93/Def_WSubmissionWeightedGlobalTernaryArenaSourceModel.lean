-- Prove2me | Definitions.hex_ac.hex_93.Def_WSubmissionWeightedGlobalTernaryArenaSourceModel
-- name    : WSubmissionWeightedGlobalTernaryArenaSourceModel
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:54:22.948068+00:00
-- url     : https://prove2.me/theorems/ac930f6d-ff85-56fd-9caa-75e91a0d9743
-- title:
--   W module Submission.Weighted.Global.TernaryArenaSourceModel
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_04.hex_fa.Def_WSubmissionWeightedGlobalTernaryArenaSourceSetup
import Definitions.hex_af.hex_19.Def_WSubmissionWeightedGlobalTernaryCanonicalSourceBank
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalArenaSourceModel
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps WeightedGlobalArenaSourceSetup
open TernaryCanonicalDictionaries WeightedGlobalNativeCompleteFrontend
attribute [local instance] Classical.propDecidable
variable {p m F r : ℕ} [Fact p.Prime]

abbrev Index (maps : Fin F→Weight m p) (cap : ℕ) (right : Bool) :=
  Fin ((localRecords maps cap right).length^r)

theorem word_spec (maps : Fin F→Weight m p) (cap : ℕ) (I : Input) (right : Bool)
    (j : Index (r := r) maps cap right) :
    (WeightedBankCanonical.enumeration (N m r) (cut m r)).word
      ((source (r := r) maps cap I right).key j.val)=
      WeightedGlobalCanonicalSourceBank.word right maps cap j := by
  change (WeightedBankCanonical.enumeration (N m r) (cut m r)).word
    ((bankCodes m r).idxOf (LightTernarySourceHost.dictionary
      ((localRecords maps cap right).map wordCode) (4^fixedLength m) r j.val).toNat)=_
  simp only [localRecords] at *
  rw [WeightedGlobalCanonicalSourceBank.dictionary_word right maps cap j]
  simp only [Int.toNat_natCast]
  apply WeightedGlobalCanonicalSourceBank.enumeration_word
  · intro k hk
    change TernaryCodeSemantics.address (WeightedBankCanonical.word _ _ k)=_
    rw [WeightedBankCanonical.address_word hk,List.getD_eq_getElem _ _ hk]
  · exact WeightedGlobalCanonicalSourceBank.rank_le right maps cap j

theorem group_spec (maps : Fin F→Weight m p) (cap : ℕ) (I : Input) (right : Bool)
    (j : Index (r := r) maps cap right) :
    (source (r := r) maps cap I right).group j.val=
      WeightedGlobalNativeBlockPairs.occurrenceCode
        (fun i => (WeightedGlobalCanonicalSourceBank.block right maps cap j i).1) := by
  change (LightTernarySourceHost.dictionary ((localRecords maps cap right).map mapCode) F r j.val).toNat=_
  simp only [localRecords] at *
  rw [WeightedGlobalCanonicalSourceBank.dictionary_group right maps cap j,Int.toNat_natCast]

theorem key_lt (maps : Fin F→Weight m p) (cap : ℕ) (I : Input) (right : Bool)
    (j : Index (r := r) maps cap right) :
    (source (r := r) maps cap I right).key j.val<(source (r := r) maps cap I right).bank :=
  (WeightedGlobalCanonicalSourceBank.source_index_spec right maps cap j).1

theorem word_code (maps : Fin F→Weight m p) (cap : ℕ) (I : Input) (right : Bool)
    (j : Index (r := r) maps cap right) :
    LightTernarySourceHost.dictionary (source (r := r) maps cap I right).ys
      (source (r := r) maps cap I right).p1 r j.val=
      ((source (r := r) maps cap I right).codes ((source (r := r) maps cap I right).key j.val) : ℤ) := by
  change LightTernarySourceHost.dictionary ((localRecords maps cap right).map wordCode)
    (4^fixedLength m) r j.val=(((bankCodes m r).getD _ 0 : ℕ) : ℤ)
  change LightTernarySourceHost.dictionary ((TernaryCanonicalDictionaries.records (α := fixedAlpha m) right maps cap).map wordCode)
    (4^fixedLength m) r j.val=(((WeightedAddresses.codes (r*fixedLength m) (cut m r)).getD
      ((WeightedAddresses.codes (r*fixedLength m) (cut m r)).idxOf
        (LightTernarySourceHost.dictionary ((TernaryCanonicalDictionaries.records (α := fixedAlpha m) right maps cap).map wordCode)
          (4^fixedLength m) r j.val).toNat) 0 : ℕ) : ℤ)
  simp only [cut]
  rw [(WeightedGlobalCanonicalSourceBank.source_index_spec right maps cap j).2,
    WeightedGlobalCanonicalSourceBank.dictionary_word right maps cap j]
  rfl

theorem original_rows (maps : Fin F→Weight m p) (cap : ℕ) (I : Input) (right : Bool)
    (original : ℕ→Fin r→ZMod p)
    (hin : ∀ i<(source (r := r) maps cap I right).NL,
      (source (r := r) maps cap I right).input i=(TernaryExtensionEncoding.coefficientCode (original i) : ℤ))
    (x : ℕ×ℕ) (hx : x∈(source (r := r) maps cap I right).records) :
    ∃ j : Index (r := r) maps cap right, j.val=x.2 ∧
      original x.1=WeightedGlobalCanonicalSourceBank.nativeRow right maps cap j := by
  have hv := (TernarySourceHostModel.mem_records _ _ _ _ _ _).mp hx
  let j : Index (r := r) maps cap right := ⟨x.2,by simpa [source,LightTernarySourceHost.size] using hv.2.1⟩
  refine ⟨j,rfl,?_⟩
  apply WeightedGlobalCanonicalSourceBank.source_rows
  have hh := hv.2.2
  rw [hin x.1 hv.1] at hh
  exact hh

end ThreeSum.WeightedGlobalArenaSourceModel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


