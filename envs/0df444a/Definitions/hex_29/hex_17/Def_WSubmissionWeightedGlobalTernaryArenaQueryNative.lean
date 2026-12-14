-- Prove2me | Definitions.hex_29.hex_17.Def_WSubmissionWeightedGlobalTernaryArenaQueryNative
-- name    : WSubmissionWeightedGlobalTernaryArenaQueryNative
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:59:55.730829+00:00
-- url     : https://prove2.me/theorems/29170c14-8330-5873-bc07-3394dfbe8dea
-- title:
--   W module Submission.Weighted.Global.TernaryArenaQueryNative
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_e3.hex_91.Def_WSubmissionWeightedGlobalTernaryArenaQueryModel
import Definitions.hex_d4.hex_d2.Def_WSubmissionThreeSumTernaryCoefficientCodes
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

/-! Exact native hash row of the catalog tuple decoded from an actual query. -/
noncomputable section
namespace ThreeSum.WeightedGlobalArenaQueryModel
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps TernaryCoverHashes
open TernaryWantedBatchIndex TernaryExtensionEncoding
variable {m p F r : ℕ} [Fact p.Prime]
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

def nativeRow (maps : Fin F → Weight m p) (τ : ℕ) (targets : ℕ → ℤ) (positions : ℕ → ℕ) (n : ℕ)
    (j : Fin (queries (r := r) maps τ targets positions n).length) : Fin r → ZMod p :=
  fun i => WeightedGlobalGoodOutputCatalog.native (maps (block maps τ targets positions n j i).1)
    (block maps τ targets positions n j i).2

theorem native_code (maps : Fin F → Weight m p) (τ : ℕ) (targets : ℕ → ℤ)
    (positions : ℕ → ℕ) (n : ℕ) (j : Fin (queries (r := r) maps τ targets positions n).length) :
    Radix.positionalHash (p : ℤ) (WeightedGlobalGoodOutputCatalog.key maps)
      (List.ofFn (block maps τ targets positions n j)) =
      (coefficientCode (nativeRow maps τ targets positions n j) : ℤ) := by
  unfold WeightedGlobalGoodOutputCatalog.key
  rw [WeightedGlobalCanonicalTupleCodes.digit_cast p
    (fun e : WeightedGlobalGoodOutputCatalog.Record m (Fin F) => (WeightedGlobalGoodOutputCatalog.native (maps e.1) e.2).val)]
  simp only [coefficientCode,List.map_ofFn,Function.comp_def,nativeRow]

theorem target_row (maps : Fin F → Weight m p) (τ : ℕ) (targets : ℕ → ℤ)
    (positions : ℕ → ℕ) (n : ℕ) (j : Fin (queries (r := r) maps τ targets positions n).length)
    (row : Fin r → ZMod p)
    (htarget : targets (descriptor maps τ targets positions n j).1 = (coefficientCode row : ℤ)) :
    nativeRow maps τ targets positions n j = row := by
  have hd := target_congruent maps τ targets positions n j
  rw [htarget,native_code] at hd
  have hm : (coefficientCode row : ℤ) % (p : ℤ)^r =
      (coefficientCode (nativeRow maps τ targets positions n j) : ℤ) % (p : ℤ)^r :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hd)
  have hl : (coefficientCode row : ℤ) < (p : ℤ)^r := by exact_mod_cast coefficientCode_lt row
  have hr : (coefficientCode (nativeRow maps τ targets positions n j) : ℤ) < (p : ℤ)^r := by
    exact_mod_cast coefficientCode_lt (nativeRow maps τ targets positions n j)
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hl,Int.emod_eq_of_lt (Int.natCast_nonneg _) hr] at hm
  exact coefficientCode_injective r (Int.ofNat_inj.mp hm.symm)

end ThreeSum.WeightedGlobalArenaQueryModel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


