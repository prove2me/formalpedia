-- Prove2me | Definitions.hex_10.hex_8c.Def_WSubmissionWeightedGlobalTernaryArenaSourceCertificate
-- name    : WSubmissionWeightedGlobalTernaryArenaSourceCertificate
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:55:16.350069+00:00
-- url     : https://prove2.me/theorems/108ce763-0d8b-5fae-b0e0-37268f9029e7
-- title:
--   W module Submission.Weighted.Global.TernaryArenaSourceCertificate
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_ac.hex_93.Def_WSubmissionWeightedGlobalTernaryArenaSourceModel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalArenaSourceCertificate
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup TernaryCanonicalDictionaries WeightedGlobalNativeCompleteFrontend
open LightTernarySourceHost TernaryCodeSemantics
variable {p m F r : ℕ} [Fact p.Prime]
set_option maxHeartbeats 3000000

theorem sources (maps : Fin F→Weight m p) (τ cap : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) (I : Input) :
    Sources (setup (r := r) maps τ cap Q I) maps cap := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [setup,source,size]
  · simp [setup,source,size]
  · intro j hj; rfl
  · intro j hj; rfl
  · intro j hj
    exact (congrArg (fun W => (address W : ℤ))
      (WeightedGlobalArenaSourceModel.word_spec maps cap I false ⟨j,hj⟩)).trans
      (WeightedGlobalCanonicalSourceBank.dictionary_word false maps cap ⟨j,hj⟩).symm
  · intro j hj
    exact (congrArg (fun W => (address W : ℤ))
      (WeightedGlobalArenaSourceModel.word_spec maps cap I true ⟨j,hj⟩)).trans
      (WeightedGlobalCanonicalSourceBank.dictionary_word true maps cap ⟨j,hj⟩).symm
  · intro j hj
    exact (congrArg (fun n : ℕ => (n : ℤ))
      (WeightedGlobalArenaSourceModel.group_spec maps cap I false ⟨j,hj⟩)).trans
      (WeightedGlobalCanonicalSourceBank.dictionary_group false maps cap ⟨j,hj⟩).symm
  · intro j hj
    exact (congrArg (fun n : ℕ => (n : ℤ))
      (WeightedGlobalArenaSourceModel.group_spec maps cap I true ⟨j,hj⟩)).trans
      (WeightedGlobalCanonicalSourceBank.dictionary_group true maps cap ⟨j,hj⟩).symm

theorem source_typed (maps : Fin F→Weight m p) (cap : ℕ) (I : Input) (right : Bool)
    (j : ℕ) (hj : j<LightTernarySourceHost.size (source (r := r) maps cap I right).xs r) :
    HasType ((WeightedBankCanonical.enumeration (N m r) (cut m r)).word
      ((source (r := r) maps cap I right).key j)) (fun d => r*fixedAlpha m d) := by
  have hbound : j<(localRecords maps cap right).length^r := by
    simpa only [source,LightTernarySourceHost.size,List.length_map] using hj
  have hword := WeightedGlobalArenaSourceModel.word_spec maps cap I right ⟨j,hbound⟩
  exact hword ▸ WeightedGlobalCanonicalSourceBank.typed right maps cap ⟨j,hbound⟩

theorem source_factorial (maps : Fin F→Weight m p) (cap : ℕ) (I : Input) (right : Bool)
    (j : ℕ) (hj : j<LightTernarySourceHost.size (source (r := r) maps cap I right).xs r) :
    ((source (r := r) maps cap I right).factor : ℤ)=
      TernaryConvolution.factorial ((WeightedBankCanonical.enumeration (N m r) (cut m r)).word
        ((source (r := r) maps cap I right).key j)) := by
  rw [TernaryConvolution.factorial_eq_power_two,source_typed maps cap I right j hj 2]
  rfl

theorem source_rank (maps : Fin F→Weight m p) (cap : ℕ) (I : Input) (right : Bool)
    (j : ℕ) (hj : j<LightTernarySourceHost.size (source (r := r) maps cap I right).xs r) :
    WeightedGlobalBank.rank ((WeightedBankCanonical.enumeration (N m r) (cut m r)).word
      ((source (r := r) maps cap I right).key j))=r*alphaRank m := by
  rw [WeightedGlobalDimensionBounds.rank_eq_counts,source_typed maps cap I right j hj 1,
    source_typed maps cap I right j hj 2]
  unfold alphaRank
  ring

end ThreeSum.WeightedGlobalArenaSourceCertificate
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


