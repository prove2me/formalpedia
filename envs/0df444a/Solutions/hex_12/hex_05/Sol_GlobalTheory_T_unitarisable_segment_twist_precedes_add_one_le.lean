-- Prove2me | solution 1 for GlobalTheory.T.unitarisable_segment_twist_precedes_add_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:57:35.813259+00:00
-- url     : https://prove2.me/submissions/414600e8-1f15-4270-8eaa-69620e79ea76

import Mathlib
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
import Mathlib
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_d5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLeStatement
import Theorems.hex_61.hex_d0.Thm_GlobalTheory_LocGL_UnitaryOrder_add_one_le_of_precedes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (δ δ' : IrrGL k) (Δ Δ' : Segment k), IsLSeg Δ δ.rep → IsUnitarisable δ.rep → IsLSeg Δ' δ'.rep →
    IsUnitarisable δ'.rep → ∀ x y : ℝ, (Δ.nu x).Precedes (Δ'.nu y) → x + 1 ≤ y := by
  first | exact @GlobalTheory.LocGL.UnitaryOrder.add_one_le_of_precedes | exact GlobalTheory.LocGL.UnitaryOrder.add_one_le_of_precedes | (intros; apply GlobalTheory.LocGL.UnitaryOrder.add_one_le_of_precedes <;> assumption)
end _root_.GlobalTheory.T
