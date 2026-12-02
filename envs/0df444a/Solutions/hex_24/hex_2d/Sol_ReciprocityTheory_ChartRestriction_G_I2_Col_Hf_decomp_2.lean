-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.Col.Hf_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:09:04.261495+00:00
-- url     : https://prove2.me/submissions/7e88fe51-a116-49c6-84fe-20c64f69d00e

import Definitions.hex_e6.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitA
import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Theorems.hex_6e.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_add_l
import Theorems.hex_b2.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_add_r
import Theorems.hex_7f.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_herm_proj_two_one
import Theorems.hex_0e.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_herm_proj_one_two
import Theorems.hex_2a.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_herm_proj_one_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {ι : Type} [Fintype ι]
variable (K : Submodule ℝ (EuclideanSpace ℂ ι))
variable {K}
variable (hK : ∀ a ∈ K, ∀ b ∈ K, (Hf a b).im = 0)
include hK
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution (v w : EuclideanSpace ℂ ι) :
    Hf v w = ∑ k, z K k v * (starRingEnd ℂ) (z K k w) + Hf (p2 K v) (p2 K w) := by
  have hv : v = p1 K v + p2 K v := by
    rw [p2]
    abel
  have hw : w = p1 K w + p2 K w := by
    rw [p2]
    abel
  conv_lhs => rw [hv, hw]
  rw [Hf_add_l, Hf_add_r, Hf_add_r, herm_proj_one_one hK, herm_proj_one_two hK, herm_proj_two_one hK]
  ring
end ReciprocityTheory.ChartRestriction.G.I2.Col
