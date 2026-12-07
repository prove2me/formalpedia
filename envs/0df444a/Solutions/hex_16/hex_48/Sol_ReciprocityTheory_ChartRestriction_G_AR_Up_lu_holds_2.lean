-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.AR.Up.lu_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T20:47:07.696061+00:00
-- url     : https://prove2.me/submissions/4e7c0e8d-f45f-40ef-b7ee-489444102621

import Definitions.hex_7b.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPfC
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Theorems.hex_12.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_dense_delta
import Theorems.hex_0b.hex_9e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_Delta_diff
import Theorems.hex_e7.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_bF_diffOn
import Theorems.hex_b5.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_bF_mem
import Theorems.hex_05.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_split_eq
import Theorems.hex_46.hex_c3.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_uniq_all
import Theorems.hex_82.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_zF_diffOn
import Theorems.hex_f8.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_zF_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.AR.Up.LUPf ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
theorem _root_.solution : LUStatement (E := E) := by
  intro r X x0 hx0
  refine ⟨DeltaF X x0, zF X x0, bF X x0, Delta_diff (X := X) (x0 := x0),
    fun x _ ε hε => dense_delta (X := X) (x0 := x0) hx0 x ε hε,
    zF_diffOn (X := X) (x0 := x0), bF_diffOn (X := X) (x0 := x0),
    fun x hx hΔ => ⟨zF_mem (X := X) (x0 := x0) hx0 hx hΔ, bF_mem (X := X) (x0 := x0) hx hΔ,
      split_eq (X := X) (x0 := x0) hx0 x⟩,
    fun z _ b hb => uniq_all (X := X) (x0 := x0) hx0 hb⟩
end ReciprocityTheory.ChartRestriction.G.AR.Up
