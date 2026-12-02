-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.cab_Hf_IR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:28:57.561045+00:00
-- url     : https://prove2.me/submissions/ae4f0ff5-b702-4ae1-b4ec-ce8ba2e42efd

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_a7.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActEMemSpanOmega
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Definitions.hex_45.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelC
import Theorems.hex_b2.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_add_r
import Theorems.hex_d3.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_rsmul_r
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E}
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution {I : Submodule ℤ (Vsp X.dim)} {ξ : Vsp X.dim} (hξ : ∀ a ∈ I, Hf ξ a = 0) :
    ∀ a ∈ IR I, Hf ξ a = 0 := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x hx => exact hξ x hx
  | zero => simp [Hf]
  | add x y _ _ hx hy => rw [Col.Hf_add_r, hx, hy, add_zero]
  | smul r x _ hx => rw [Col.Hf_rsmul_r, hx, mul_zero]
end ReciprocityTheory.ChartRestriction.G.I2
