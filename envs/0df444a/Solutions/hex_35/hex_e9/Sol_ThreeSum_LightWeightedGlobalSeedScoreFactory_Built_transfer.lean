-- Prove2me | solution 1 for ThreeSum.LightWeightedGlobalSeedScoreFactory.Built.transfer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T15:47:24.143199+00:00
-- url     : https://prove2.me/submissions/7fecd9fa-1fdc-4190-ba0c-748886f6ea67

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_8a.hex_48.Def_Submission_Weighted_Global_LightTernarySeedScore
import Definitions.hex_ef.hex_f3.Def_Submission_ThreeSum_TernaryPhysicalDigitSpan
import Definitions.hex_75.hex_88.Def_Submission_ThreeSum_TernaryWantedBatchCount
import Definitions.hex_d1.hex_8f.Def_Submission_Weighted_Global_LightTernaryTensorFactoryScaled
import Definitions.hex_74.hex_4a.Def_Submission_Weighted_Global_TernaryNativeTensorScore
import Definitions.hex_5e.hex_3f.Def_Submission_Weighted_Global_LightTernarySeedScoreFactory
import Theorems.hex_a6.hex_1c.Thm_ThreeSum_LightWeightedGlobalSeedScoreFactory_BuiltO_transfer
import Theorems.hex_1d.hex_2c.Thm_Light_Seg_of_kept
import Theorems.hex_b4.hex_5a.Thm_ThreeSum_LightTernaryPreparedState_Snapshot_transfer
import Theorems.hex_92.hex_45.Thm_ThreeSum_LightWeightedPreparedState_Snapshot_transfer


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightWeightedGlobalSeedScoreFactory
open Light
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
variable {lim : Limits}
namespace ThreeSum.LightWeightedGlobalSeedScoreFactory
namespace Built
theorem _root_.solution {C : Config} {D : Data C} {depth R S cap V cutoff : ℕ}
    {raws : List ℤ} {words maps : List ℕ} {μ ν ξ : ℕ → ℤ}
    (G : AppendGuard C D lim depth μ) (W : WantedGuard C D lim depth R S cap V raws words maps μ)
    (H : Built C D R S raws words maps μ ν) (K : Kept ν ξ cutoff)
    (hcut : C.wanted+(D.wantedRows R S raws words maps).length≤cutoff) :
    Built C D R S raws words maps μ ξ := by
  exact ⟨H.1.transfer G K (by have := W.targetEnd; omega),H.2.of_kept K hcut⟩
end Built
end ThreeSum.LightWeightedGlobalSeedScoreFactory
