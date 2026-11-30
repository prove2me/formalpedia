-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.RB.phi_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:29:57.70843+00:00
-- url     : https://prove2.me/submissions/7c917f6f-fe72-4ac0-8900-11c587dc8fc0

import Definitions.hex_13.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ReducedBasisStatement
import Definitions.hex_27.hex_48.Def_ReciprocityTheory_ReducedBases_LatticeReduction
import Definitions.hex_90.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_IndepOfFlag
import Theorems.hex_e8.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_mem_V_of_lt
import Theorems.hex_a9.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_phi_V
import Theorems.hex_78.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_phi_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.H1.RB
open Finset InnerProductSpace Submodule Module ReciprocityTheory.ReducedBases.T2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℕ} (u : Fin d → E) (k : Fin d)
namespace ReciprocityTheory.ChartRestriction.G.H1.RB
theorem _root_.solution (hu : LinearIndependent ℝ u) (a : Fin d → ℝ) (ha : ∀ l, k < l → a l = 0) :
    phi u k (∑ l, a l • u l) = a k := by
  have h : phi u k (∑ l, a l • u l) = ∑ l, a l * phi u k (u l) := by
    simp only [phi, inner_sum, real_inner_smul_right, Finset.sum_div, mul_div_assoc]
  rw [h, Finset.sum_eq_single k]
  · rw [phi_self u k hu, mul_one]
  · intro l _ hlk
    rcases lt_or_gt_of_ne hlk with h1 | h1
    · rw [phi_V u k (mem_V_of_lt u (Fin.lt_iff_val_lt_val.1 h1)), mul_zero]
    · rw [ha l h1, zero_mul]
  · simp
end ReciprocityTheory.ChartRestriction.G.H1.RB
