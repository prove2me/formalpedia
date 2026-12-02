-- Prove2me | solution 2 for P2M_ReciprocityTheory_ChartRestriction_G_I2_Col_jj_wmap__b94ff5905b0f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:22:24.051614+00:00
-- url     : https://prove2.me/submissions/b9ea308d-061b-4bb1-b3a0-e41944124c92

import Definitions.hex_e6.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitA
import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Theorems.hex_99.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_jj_wmap
import Theorems.hex_c5.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_starProj_eq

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
theorem _root_.solution (v : EuclideanSpace ℂ ι) : jj K (wmap K v) = p2 K v := by
  rw [jj_wmap, starProj_eq hK]
end ReciprocityTheory.ChartRestriction.G.I2.Col
