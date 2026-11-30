-- Prove2me | solution 1 for ThreeSum.WeightedGlobalArenaPrefixInputs.reads
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T00:04:37.600185+00:00
-- url     : https://prove2.me/submissions/87965e95-1532-4694-8197-77539e4fd168

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_34.hex_40.Def_Submission_Weighted_Global_TernaryArenaOriginalInputs
import Definitions.hex_ab.hex_82.Def_Submission_Weighted_Global_TernaryArenaPrefixState
import Definitions.hex_e2.hex_f3.Def_Submission_Weighted_Global_TernaryArenaPreparedMemory
import Definitions.hex_d2.hex_f8.Def_Submission_Weighted_Global_TernaryArenaSeedDataReads
import Definitions.hex_56.hex_66.Def_Submission_Weighted_Global_TernaryArenaTensorGuardAllocation
import Definitions.hex_72.hex_f2.Def_Submission_Weighted_Global_TernaryArenaCandidateGuardAllocation
import Definitions.hex_53.hex_3f.Def_Submission_Weighted_Global_TernaryArenaCandidateScoreBounds
import Definitions.hex_0f.hex_ba.Def_Submission_Weighted_Global_TernaryArenaPrefixInputs
import Theorems.hex_df.hex_ff.Thm_Light_SegN_read
import Theorems.hex_08.hex_0f.Thm_ThreeSum_LightTernaryCountFrontend_row
import Theorems.hex_b6.hex_7d.Thm_ThreeSum_LightTernaryCountFrontend_rows
import Theorems.hex_32.hex_39.Thm_ThreeSum_LightWeightedCountFrontend_row
import Theorems.hex_3a.hex_dc.Thm_ThreeSum_LightWeightedCountFrontend_rows
import Theorems.hex_1f.hex_0d.Thm_ThreeSum_SourceBucketView_read
import Theorems.hex_0c.hex_10.Thm_ThreeSum_WeightedGlobalArenaScoreScan_KeepInputs_trans
import Theorems.hex_b6.hex_75.Thm_ThreeSum_WeightedGlobalArenaScoreScan_cell_lt
import Theorems.hex_47.hex_42.Thm_ThreeSum_WeightedGlobalArenaScoreScan_initial
import Theorems.hex_fd.hex_fe.Thm_ThreeSum_WeightedGlobalArenaScoreScan_reads
import Theorems.hex_25.hex_55.Thm_ThreeSum_WeightedGlobalArenaSeedDataReads_reads
attribute [local simp] ThreeSum.LightTernaryCountFrontend.row
attribute [local simp] ThreeSum.LightTernaryCountFrontend.rows
attribute [local simp] ThreeSum.LightWeightedCountFrontend.row
attribute [local simp] ThreeSum.LightWeightedCountFrontend.rows


noncomputable section
namespace ThreeSum.WeightedGlobalArenaPrefixInputs
open Light TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps WeightedGlobalArenaLayout
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalArenaSeedData
open WeightedGlobalArenaSelectedBudgets WeightedGlobalArenaAllocation
open TernaryOriginalRowMenu WeightedGlobalNativeCompleteFrontend
open TernaryExtensionEncoding
open LightWeightedGlobalSeedScoreFactory
variable {p m F : ℕ} [Fact p.Prime]
variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
private theorem cell_lt {base count width i k stop : ℕ}
    (hend : base+count*width≤stop) (hi : i<count) (hk : k<width) :
    base+i*width+k<stop := by nlinarith
end ThreeSum.WeightedGlobalArenaPrefixInputs
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaPrefixInputs
open Light TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps WeightedGlobalArenaLayout
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalArenaSeedData
open WeightedGlobalArenaSelectedBudgets WeightedGlobalArenaAllocation
open TernaryOriginalRowMenu WeightedGlobalNativeCompleteFrontend
open TernaryExtensionEncoding
open LightWeightedGlobalSeedScoreFactory
variable {p m F : ℕ} [Fact p.Prime]
variable {E : Type*} [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
namespace ThreeSum.WeightedGlobalArenaPrefixInputs
theorem _root_.solution (I : Input) (A : Inputs) (j featureBound tagBound positionCap seedCount ordinal : ℕ)
    (ℓ : E→ₗ[ZMod p] ZMod p) (seeds : ℕ→E×E)
    (L R O : ℕ→ℕ→ℤ) (s : State (p := p) A) (catalog : ℕ→ℕ→ℕ) (initial μ : ℕ→ℤ)
    (h : Originals I A seedCount featureBound tagBound positionCap ℓ seeds L R O initial)
    (H : WeightedGlobalArenaPrefixState.Memory I A (fun i t => L i t.val) (fun i t => R i t.val)
      (fun i t => O i t.val) j s catalog initial μ)
    (hi : ordinal<seedCount) :
    WeightedGlobalArenaSeedPrimitiveGuards.Reads I A ordinal
      (data I A j featureBound ordinal ℓ (seeds ordinal) s.row
        (fun i t => L i t.val) (fun i t => R i t.val) (fun i t => O i t.val) s.rows catalog) μ positionCap := by
  apply WeightedGlobalArenaSeedDataReads.reads I A j featureBound ordinal positionCap ℓ (seeds ordinal)
    s.row _ _ _ s.rows catalog μ h.BEnd h.CEnd h.OEnd ?_ h.positionEnd h.feature
    (fun i hi t => h.BBound i hi t.val t.isLt)
    (fun i hi t => h.CBound i hi t.val t.isLt)
    (fun i hi t => h.OBound i hi t.val t.isLt)
    ?_ ?_ ?_ ?_ H.B H.Cvalues H.Ovalues H.represents H.bounded H.read ?_ h.positionBound
  · have hh:=Nat.mul_le_mul_right (A.J+2) (show ordinal+1≤seedCount by omega)
    nlinarith [h.menuEnd]
  · intro i hi k hk
    exact (H.immutable _ (cell_lt h.BEnd hi hk)).trans (h.BRead i hi k hk)
  · intro i hi k hk
    exact (H.immutable _ (cell_lt h.CEnd hi hk)).trans (h.CRead i hi k hk)
  · intro i hi k hk
    exact (H.immutable _ (cell_lt h.OEnd hi hk)).trans (h.ORead i hi k hk)
  · intro k hk
    exact (H.immutable _ (cell_lt h.menuEnd hi hk)).trans (h.menuRead ordinal hi k hk)
  · intro i hi
    have hp:=h.positionEnd
    exact (H.immutable _ (by omega)).trans (h.positionRead i hi)
end ThreeSum.WeightedGlobalArenaPrefixInputs
