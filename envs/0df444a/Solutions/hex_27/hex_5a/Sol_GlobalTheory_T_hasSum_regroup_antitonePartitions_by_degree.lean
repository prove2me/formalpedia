-- Prove2me | solution 1 for GlobalTheory.T.hasSum_regroup_antitonePartitions_by_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:42:29.777577+00:00
-- url     : https://prove2.me/submissions/3e4bf9ad-6fbb-4962-bea6-f7dde4ffa4b4

import Mathlib
import Definitions.hex_f6.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSumRegroupAntitonePartitionsByDegree
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSumRegroupAntitonePartitionsByDegreeStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {m : ℕ} (G : (Fin m → ℕ) → ℂ),
    (Summable fun l : {l : Fin m → ℕ // Antitone l} => ‖G l.1‖) →
    Summable (fun d => ‖∑ l ∈ GlobalTheory.JSW.antiParts m d, G l‖) ∧
    ∀ s, HasSum (fun d => ∑ l ∈ GlobalTheory.JSW.antiParts m d, G l) s →
      HasSum (fun l : {l : Fin m → ℕ // Antitone l} => G l.1) s := by
  first | exact @GlobalTheory.JSW.regroup_antiParts | exact GlobalTheory.JSW.regroup_antiParts | (intros; apply GlobalTheory.JSW.regroup_antiParts <;> assumption)
end _root_.GlobalTheory.T
