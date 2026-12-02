-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.lat_BB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:27:35.569154+00:00
-- url     : https://prove2.me/submissions/65024b3b-52c7-4967-aaa7-2ec0c83ba279

import Definitions.hex_cf.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_FibreParseval
import Definitions.hex_de.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TopLeSpanBf
import Theorems.hex_8d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_BB_apply
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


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
theorem _root_.solution (hI : IsSplit P I) (hP : Ext.PackingCount) :
    Submodule.span ℤ (Set.range (BB hI hP)) = X.L := by
  have h : ⇑(BB hI hP) = Bf hI hP := funext (BB_apply hI hP)
  rw [h]
  exact span_Bf hI hP
end ReciprocityTheory.ChartRestriction.G.I2.ZM
