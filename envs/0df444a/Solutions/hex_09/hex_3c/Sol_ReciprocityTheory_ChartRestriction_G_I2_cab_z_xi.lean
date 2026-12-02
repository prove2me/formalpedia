-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.cab_z_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:35:21.987804+00:00
-- url     : https://prove2.me/submissions/c1071083-4fb2-442d-93de-c38b1e79b1af

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_a7.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActEMemSpanOmega
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Definitions.hex_45.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelC
import Theorems.hex_37.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_I2_cab_Hf_IR
import Theorems.hex_6a.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_e_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E}
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution {I : Submodule ℤ (Vsp X.dim)} {ξ : Vsp X.dim} (hξ : ∀ a ∈ I, Hf ξ a = 0)
    (k : Fin (Col.dK (IR I))) : Col.z (IR I) k ξ = 0 :=
  cab_Hf_IR hξ _ (Col.e_mem _ k)
end ReciprocityTheory.ChartRestriction.G.I2
