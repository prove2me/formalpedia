-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerResume.isCompact_lpNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:44:06.728149+00:00
-- url     : https://prove2.me/submissions/2b3876af-8fe7-4a0f-8b31-60b5346aa4fc

import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
import Theorems.hex_26.hex_61.Thm_V7_Stage5AboveTwoLowerResume_continuous_lpNorm
import Theorems.hex_47.hex_b2.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_norm_le_lpNorm


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLowerResume
theorem _root_.solution {p chi : ℝ} (hp : 1 ≤ p) {d : ℕ} :
    IsCompact {v : Point d | lpNorm p v ≤ chi} := by
  have hclosed : IsClosed {v : Point d | lpNorm p v ≤ chi} :=
    isClosed_Iic.preimage (continuous_lpNorm hp)
  have hsubset : {v : Point d | lpNorm p v ≤ chi} ⊆
      Metric.closedBall 0 chi := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_lpNorm hp v).trans hv
  exact (isCompact_closedBall (0 : Point d) chi).of_isClosed_subset
    hclosed hsubset
end V7.Stage5AboveTwoLowerResume
