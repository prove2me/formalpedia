-- Prove2me | solution 1 for GlobalTheory.PrinTwo.TransStable.val_lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:12:02.228879+00:00
-- url     : https://prove2.me/submissions/325a2386-2027-49d2-a477-81a9e92ff778

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RadialElementDifferenceExists
import Theorems.hex_1b.hex_2c.Thm_GlobalTheory_PrinTwo_TransStable_exp_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.TransStable
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo.TransStable
theorem _root_.solution {x y : k} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation k x < valuation k y ↔ ex x < ex y := by
  rw [← map_lt_map_iff (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt k), ← exp_ex hx, ← exp_ex hy,
    WithZero.exp_lt_exp]
end GlobalTheory.PrinTwo.TransStable
