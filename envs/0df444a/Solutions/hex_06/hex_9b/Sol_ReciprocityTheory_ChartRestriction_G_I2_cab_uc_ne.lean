-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.cab_uc_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T11:58:12.19033+00:00
-- url     : https://prove2.me/submissions/fbf7f025-f350-48ae-8d03-3648a51fed46

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SupRatioLeOfPhaseZero
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Definitions.hex_9c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelD
import Theorems.hex_ce.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_I2_cabOut_mk
import Theorems.hex_f2.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_I2_cab_mem_NIp
import Theorems.hex_e7.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uc_add
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.ChartRestriction.G.I2
section
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E}
private theorem uc_sub' {I : Submodule ℤ (Vsp X.dim)} (x y : Vsp X.dim) :
    Col.uc (IR I) (x - y) = Col.uc (IR I) x - Col.uc (IR I) y := by
  have h2 : Col.uc (IR I) (x - y + y) = Col.uc (IR I) (x - y) + Col.uc (IR I) y := Col.uc_add _ _
  rw [sub_add_cancel] at h2
  exact eq_sub_of_add_eq h2.symm
end
end
section
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E} {DF : ℕ} {P : Par X DF}
  {I : Submodule ℤ (Vsp X.dim)}
end
end
section
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E} {DF : ℕ} {P : Par X DF}
  {I : Submodule ℤ (Vsp X.dim)}
end
end
end ReciprocityTheory.ChartRestriction.G.I2
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E}
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution {I : Submodule ℤ (Vsp X.dim)} {c c' : Col.Qc X I} (hne : c ≠ c') :
    Col.uc (IR I) (cabOut c : Vsp X.dim) ≠ Col.uc (IR I) (cabOut c' : Vsp X.dim) := by
  intro heq
  apply hne
  have h1 : Col.uc (IR I) ((cabOut c - cabOut c' : X.L) : Vsp X.dim) = 0 := by
    rw [Submodule.coe_sub, uc_sub', heq, sub_self]
  have h3 := (Submodule.Quotient.mk_eq_zero _).mpr (cab_mem_NIp h1)
  rw [Submodule.Quotient.mk_sub, sub_eq_zero, cabOut_mk, cabOut_mk] at h3
  exact h3
end ReciprocityTheory.ChartRestriction.G.I2
