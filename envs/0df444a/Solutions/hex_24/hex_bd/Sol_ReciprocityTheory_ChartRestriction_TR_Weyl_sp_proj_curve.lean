-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.TR.Weyl.sp_proj_curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:21:14.387965+00:00
-- url     : https://prove2.me/submissions/2cccf158-4f70-4efb-9d50-cc33e184f360

import Definitions.hex_f3.hex_2c.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_BlockCombStatement
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_21.hex_c1.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitA
import Theorems.hex_58.hex_ff.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_sub_smul
import Theorems.hex_41.hex_07.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_sub_exp
import Theorems.hex_af.hex_64.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_toMK_proj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.TR.Weyl
theorem _root_.solution {ε : Fin n → Bool} (c : Bool) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inK ε X)
    {γ : ℝ → KG ε} (hγ : ∀ t : ℝ, toMK (γ t) = NormedSpace.exp ((t : ℂ) • X)) (t : ℝ) :
    toMK (sp_proj ε c (γ t)) = NormedSpace.exp ((t : ℂ) • sp_sub ε c X) := by
  rw [sp_toMK_proj, hγ, sp_sub_exp c (by rw [Matrix.smul_mul, hX.2, Matrix.mul_smul]),
    sp_sub_smul]
end ReciprocityTheory.ChartRestriction.TR.Weyl
