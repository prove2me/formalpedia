-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.herm_proj_one_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:09:40.349051+00:00
-- url     : https://prove2.me/submissions/f510d9d4-c283-4e65-9fa8-e77c7383c619

import Definitions.hex_e6.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitA
import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Theorems.hex_6d.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_smul_r
import Theorems.hex_04.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_sum_r
import Theorems.hex_59.hex_5f.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_coord_proj_one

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
    Hf (p1 K v) (p1 K w) = ∑ k, z K k v * (starRingEnd ℂ) (z K k w) := by
  rw [show p1 K w = ∑ k, z K k w • e K k from rfl, Hf_sum_r]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Hf_smul_r, show Hf (p1 K v) (e K k) = z K k (p1 K v) from rfl, coord_proj_one hK, mul_comm]
end ReciprocityTheory.ChartRestriction.G.I2.Col
