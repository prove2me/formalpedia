-- Prove2me | solution 1 for GlobalTheory.PrinTwo.Dilation.smul_ball_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:30:37.831921+00:00
-- url     : https://prove2.me/submissions/3c78a4cd-c226-4c04-a85f-87a86f889d87

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_f2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpan
import Theorems.hex_09.hex_51.Thm_GlobalTheory_PrinTwo_Dilation_val_unit_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Dilation
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo.Dilation
theorem _root_.solution (b t : kˣ) : b • ball (0 : k) t = ball (0 : k) (b * t) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  show valuation k (((b⁻¹ : kˣ) : k) * x - 0) ≤ valuation k (t : k) ↔
    valuation k (x - 0) ≤ valuation k (((b * t : kˣ)) : k)
  rw [sub_zero, sub_zero, map_mul, Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀]
  exact inv_mul_le_iff₀ (zero_lt_iff.2 (val_unit_ne_zero b))
end GlobalTheory.PrinTwo.Dilation
