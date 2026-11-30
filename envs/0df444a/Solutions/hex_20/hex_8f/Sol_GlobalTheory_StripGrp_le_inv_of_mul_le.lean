-- Prove2me | solution 1 for GlobalTheory.StripGrp.le_inv_of_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:29.454418+00:00
-- url     : https://prove2.me/submissions/c8e01ff2-6262-4ce0-a8e8-87b297494af0

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_3d.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactModStabilizer
import Definitions.hex_76.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactSubgroupSmoothCharacterDatumMonotone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
noncomputable section
open GlobalTheory GlobalTheory.StripGrp
variable {k : Type} [Field k] [ValuativeRel k]
namespace GlobalTheory.StripGrp
theorem _root_.solution {a b : ValueGroupWithZero k} (ha : a ≠ 0) (h : a * b ≤ 1) : b ≤ a⁻¹ :=
  calc b = a⁻¹ * (a * b) := (inv_mul_cancel_left₀ ha b).symm
    _ ≤ a⁻¹ * 1 := by gcongr
    _ = a⁻¹ := mul_one _
end GlobalTheory.StripGrp
