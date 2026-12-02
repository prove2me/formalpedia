-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.uc_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:34:02.283998+00:00
-- url     : https://prove2.me/submissions/c923a03f-e2e4-4d17-b1b4-d26931a05111

import Definitions.hex_2a.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CubeSplit
import Definitions.hex_42.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_WhatContinuous
import Theorems.hex_e7.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uc_add
import Theorems.hex_fc.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_uc_rsmul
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
theorem _root_.solution : Continuous (uc (IR I) : Vsp X.dim → Vsp X.dim) := by
  let L : Vsp X.dim →ₗ[ℝ] Vsp X.dim :=
    { toFun := uc (IR I)
      map_add' := fun x y => uc_add x y
      map_smul' := fun c v => by simpa using uc_rsmul (I := I) c v }
  exact L.continuous_of_finiteDimensional
end ReciprocityTheory.ChartRestriction.G.I2.ZM
