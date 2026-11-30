-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.Hf_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:30:42.490128+00:00
-- url     : https://prove2.me/submissions/9240994d-479c-4618-b45e-7ee9ff31b8a8

import Definitions.hex_e6.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitA
import Definitions.hex_0b.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SecondProjectionOrthogonalComplement
import Theorems.hex_6a.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_e_mem
import Theorems.hex_a6.hex_4b.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_inner_e
import Theorems.hex_98.hex_cc.Thm_ReciprocityTheory_ChartRestriction_G_I2_real_inner_eq_Hf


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
theorem _root_.solution (k l : Fin (dK K)) : Hf (e K k) (e K l) = if k = l then 1 else 0 := by
  apply Complex.ext
  · rw [← real_inner_eq_Hf, inner_e]
    by_cases h : k = l
    · subst h
      simp
    · simp [h, Ne.symm h]
  · rw [hK _ (e_mem K k) _ (e_mem K l)]
    by_cases h : k = l <;> simp [h]
end ReciprocityTheory.ChartRestriction.G.I2.Col
