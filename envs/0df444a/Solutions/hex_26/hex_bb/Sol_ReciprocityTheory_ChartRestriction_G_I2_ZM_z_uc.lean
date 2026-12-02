-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.z_uc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:14:47.304247+00:00
-- url     : https://prove2.me/submissions/8085083d-1a54-4466-8df9-d17520b7be3e

import Definitions.hex_b9.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealDirection
import Definitions.hex_c9.hex_96.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThetaSectionPointwiseNormSqEq
import Theorems.hex_95.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_hK_of
import Theorems.hex_e9.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_z_e
import Theorems.hex_32.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_z_rsmul
import Theorems.hex_85.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_z_sum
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
theorem _root_.solution (hI : IsSplit P I) (k : Fin (dK (IR I))) (v : Vsp X.dim) :
    z (IR I) k (uc (IR I) v) = ((z (IR I) k v).im : ℂ) := by
  have hK := hK_of hI
  rw [uc, z_sum]
  simp only [z_rsmul, z_e hK, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
end ReciprocityTheory.ChartRestriction.G.I2.ZM
