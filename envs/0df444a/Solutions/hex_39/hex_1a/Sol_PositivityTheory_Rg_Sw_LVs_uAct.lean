-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LVs.uAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T11:56:32.800019+00:00
-- url     : https://prove2.me/submissions/df6b58b8-271a-41c6-a7d5-5fe32c256f17

import Definitions.hex_a4.hex_ad.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_SingToDiffAlt
import Definitions.hex_31.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_SecondCayleyBlockMulInverseCayley
import Theorems.hex_01.hex_a7.Thm_PositivityTheory_Rg_Sw_LVs_cm_inv
import Theorems.hex_8f.hex_cb.Thm_P2M_PositivityTheory_Rg_Sw_LVs_toBlocks___mul_03bb7bc462ab
import Theorems.hex_72.hex_32.Thm_P2M_PositivityTheory_Rg_Sw_LVs_toBlocks___mul_b314fdf1b50d
import Theorems.hex_96.hex_ee.Thm_P2M_PositivityTheory_Rg_Sw_LVs_mul_cm___89a26790be15
import Theorems.hex_5c.hex_55.Thm_P2M_PositivityTheory_Rg_Sw_LVs_mul_cm___127afe6e25e5
import Theorems.hex_3d.hex_15.Thm_PositivityTheory_Rg_Sw_LVs_first_cayley_block_mul_inverse_cayley
import Theorems.hex_b3.hex_bb.Thm_PositivityTheory_Rg_Sw_LVs_second_cayley_block_mul_inverse_cayley

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs
open PositivityTheory.Rg.Sw
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.LVs
theorem _root_.solution : UAct := by
  intro n x P Q R S
  simp only [mX, cm_inv, ← Matrix.mul_assoc]
  rw [first_cayley_block_mul_inverse_cayley, second_cayley_block_mul_inverse_cayley, toBlocks₂₁_mul (x * Cm n) (fromBlocks P Q R S),
    toBlocks₂₂_mul (x * Cm n) (fromBlocks P Q R S), mul_cm₂₁, mul_cm₂₂]
  simp
end PositivityTheory.Rg.Sw.LVs
