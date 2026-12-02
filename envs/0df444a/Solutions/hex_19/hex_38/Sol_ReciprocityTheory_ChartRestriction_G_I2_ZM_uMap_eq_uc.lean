-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.uMap_eq_uc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:14:45.827485+00:00
-- url     : https://prove2.me/submissions/a39dd81e-317a-4403-9be1-823c1606b825

import Definitions.hex_b9.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealDirection
import Definitions.hex_c9.hex_96.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThetaSectionPointwiseNormSqEq
import Theorems.hex_cf.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_isU_uc
import Theorems.hex_e5.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_I2_IsU_unique
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_7f.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_I2_isU_uMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2.ZM
theorem _root_.solution (x : Vsp X.dim) : uMap I x = uc (IR I) x :=
  (isU_uMap I x).unique (isU_uc x)
end ReciprocityTheory.ChartRestriction.G.I2.ZM
