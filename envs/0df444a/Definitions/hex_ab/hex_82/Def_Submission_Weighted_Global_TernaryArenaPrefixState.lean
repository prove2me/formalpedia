-- Prove2me | Definitions.hex_ab.hex_82.Def_Submission_Weighted_Global_TernaryArenaPrefixState
-- name    : Submission_Weighted_Global_TernaryArenaPrefixState
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-03T23:30:11.630578+00:00
-- url     : https://prove2.me/theorems/ab82ae6a-4193-420f-b2c1-d85dca6b2f50
-- title:
--   Ternary Arena Prefix State
-- statement:
--   Definitions and structural lemmas for Ternary Arena Prefix State, from the weighted-cache deterministic 3SUM development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaPrefixState.lean

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_ee.hex_05.Def_Submission_Weighted_Global_TernaryArenaControllerPlan
import Definitions.hex_88.hex_56.Def_Submission_Weighted_Global_TernaryArenaPrefixCommit
import Definitions.hex_d6.hex_1a.Def_Submission_Weighted_Global_LightTernaryPrefixStep
import Definitions.hex_b9.hex_9f.Def_Submission_Weighted_Global_TernaryArenaSelectedBudgets
import Definitions.hex_6f.hex_78.Def_Submission_Weighted_Global_LightTernaryPrefixInit
import Definitions.hex_c5.hex_68.Def_Submission_Weighted_Global_TernaryPrefixSeedHeader
import Theorems.hex_49.hex_5f.Thm_Light_Ends_next
import Theorems.hex_c5.hex_33.Thm_Light_LocalsBut_update
import Theorems.hex_df.hex_ff.Thm_Light_SegN_read
import Theorems.hex_08.hex_0f.Thm_ThreeSum_LightTernaryCountFrontend_row
import Theorems.hex_b6.hex_7d.Thm_ThreeSum_LightTernaryCountFrontend_rows
import Theorems.hex_5a.hex_2a.Thm_ThreeSum_LightTernaryEulerMemo_Ready_next
import Theorems.hex_7d.hex_6e.Thm_ThreeSum_LightTernaryEulerScan_Stored_next
import Theorems.hex_00.hex_0d.Thm_ThreeSum_LightTernarySourceCountHost_Reads_update
import Theorems.hex_32.hex_39.Thm_ThreeSum_LightWeightedCountFrontend_row
import Theorems.hex_3a.hex_dc.Thm_ThreeSum_LightWeightedCountFrontend_rows
import Theorems.hex_0f.hex_a9.Thm_ThreeSum_LightWeightedSourceCountHost_Reads_update
import Theorems.hex_1f.hex_0d.Thm_ThreeSum_SourceBucketView_read
import Theorems.hex_47.hex_42.Thm_ThreeSum_WeightedGlobalArenaScoreScan_initial
import Theorems.hex_37.hex_7d.Thm_ThreeSum_WeightedGlobalArenaScoreScan_next
import Theorems.hex_66.hex_35.Thm_ThreeSum_WeightedGlobalArenaSourceCountSeed_seed
import Theorems.hex_f1.hex_4a.Thm_ThreeSum_WeightedGlobalArenaSourceSeed_seed
attribute [local simp] ThreeSum.LightTernaryCountFrontend.row
attribute [local simp] ThreeSum.LightTernaryCountFrontend.rows
attribute [local simp] ThreeSum.LightWeightedCountFrontend.row
attribute [local simp] ThreeSum.LightWeightedCountFrontend.rows


set_option autoImplicit false
noncomputable section
namespace ThreeSum.WeightedGlobalArenaPrefixState
open Light WeightedGlobalArenaLayout WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate
open WeightedGlobalArenaSeedData WeightedGlobalArenaSelectedBudgets WeightedGlobalArenaBudgetExistence WeightedGlobalArenaFamilyBudget
open LightWeightedGlobalSeedScoreFactory LightWeightedGlobalControllerFactory
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
variable {p m F N : ℕ} [Fact p.Prime]
variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
structure Memory (I : Input) (A : Inputs) (L R O : ℕ→Fin (A.J+2)→ℤ)
    (j : ℕ) (s : State (p := p) A) (catalog : ℕ→ℕ→ℕ) (initial μ : ℕ→ℤ) : Prop where
  immutable : Kept initial μ I.free
  B : Reads μ (addr I.free I.capacity 4) I.nB
    (fun i => TernaryExtensionEncoding.coefficientCode (hash s.row j L i))
  Cvalues : Reads μ (addr I.free I.capacity 5) I.nC
    (fun i => TernaryExtensionEncoding.coefficientCode (hash s.row j R i))
  Ovalues : Reads μ (addr I.free I.capacity 6) I.requesterCount
    (fun i => TernaryExtensionEncoding.coefficientCode (hash s.row j O i))
  represents : TernaryStoredSpan.Represents catalog (p^j)
    (s.rows.map (TernaryPhysicalDigitSpan.reversal A.J))
  bounded : ∀k<p^j,∀i<A.J,catalog k i<p
  read : ∀k<p^j,∀i<A.J,μ (addr I.free I.capacity 7+A.J*k+i)=(catalog k i:ℤ)
def extend (A : Inputs) (ℓ : E→ₗ[ZMod p] ZMod p) (j : ℕ)
    (s : State (p := p) A) (seed : E×E) : State (p := p) A :=
  ⟨Function.update s.row j (TernaryOriginalRowMenu.row (A.J+2) ℓ seed),
    TernaryPhysicalDigitSpan.digitProjection A.J (TernaryOriginalRowMenu.seedRow (A.J+2) ℓ seed)::s.rows⟩
def nextCatalog (A : Inputs) (ℓ : E→ₗ[ZMod p] ZMod p) (j : ℕ)
    (catalog : ℕ→ℕ→ℕ) (seed : E×E) : ℕ→ℕ→ℕ :=
  TernaryStoredSpan.next catalog (LightStoredSpan.rowValues
    (TernaryPhysicalDigitSpan.physicalDigits (TernaryOriginalRowMenu.seedRow (A.J+2) ℓ seed))) p (p^j)
end ThreeSum.WeightedGlobalArenaPrefixState


