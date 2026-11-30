-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.inverse_first_block_mul_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:11:08.339288+00:00
-- url     : https://prove2.me/submissions/c1bc05cd-9c88-4750-9330-d2b3ff30d129

import Mathlib
import Definitions.hex_be.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CapelliDeterminantRisingFactorial
import Definitions.hex_2e.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_AnalyticAtInverseFirstBlock
import Definitions.hex_31.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_SecondCayleyBlockMulInverseCayley
import Definitions.hex_b2.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_ContDiffOnSecondCayleyBlockEntries
import Definitions.hex_32.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_MultiplicityOneTestOperatorsAlt
import Definitions.hex_d3.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_InverseFirstBlockMulUnipotentDomain
import Theorems.hex_48.hex_7f.Thm_P2M_RH_P2M_PositivityTheory_Rg_Sw_HSt_toBlocks___mul__6dc5bb55ee71_8adaf02033aba62b
import Theorems.hex_94.hex_2d.Thm_PositivityTheory_Rg_Sw_HSt_inverse_first_block_eq_cayley
import Theorems.hex_05.hex_f7.Thm_PositivityTheory_Rg_Sw_HSt_inverse_second_block_eq_cayley
import Theorems.hex_26.hex_8d.Thm_PositivityTheory_Rg_Sw_HSt_mX_mul_mX_neg
import Theorems.hex_2f.hex_5c.Thm_PositivityTheory_Rg_Sw_HSt_mX_inv
import Theorems.hex_d4.hex_e5.Thm_PositivityTheory_Rg_Sw_HSt_cmi_mX_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology Set
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.HSt
theorem _root_.solution (x : M2 n) (hx : IsUnit x.det) (Q R : Matrix (Fin n) (Fin n) ℂ) (hQR : Q * R = 0) (hRQ : R * Q = 0) :
    ub1 (x * mX 1 Q R 1) = ub1 x - Q * ub2 x := by
  have hM : IsUnit (mX 1 Q R 1).det := by
    have h := mX_mul_mX_neg Q R hQR hRQ
    exact Matrix.isUnit_det_of_right_inverse h
  rw [inverse_first_block_eq_cayley, inverse_first_block_eq_cayley, inverse_second_block_eq_cayley, Matrix.mul_inv_rev, mX_inv Q R hQR hRQ, ← Matrix.mul_assoc, cmi_mX_neg,
    Matrix.mul_assoc, toBlocks₁₁_mul', toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, Matrix.one_mul]
  rw [Matrix.mul_smul, smul_add, neg_mul, smul_neg, sub_eq_add_neg]
end PositivityTheory.Rg.Sw.HSt
