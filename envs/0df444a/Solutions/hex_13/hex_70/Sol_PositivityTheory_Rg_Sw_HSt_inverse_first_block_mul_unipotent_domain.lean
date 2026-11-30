-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.inverse_first_block_mul_unipotent_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:21:02.7687+00:00
-- url     : https://prove2.me/submissions/040f8fc4-4f28-400c-bd73-aeb332811f8b

import Mathlib
import Definitions.hex_be.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CapelliDeterminantRisingFactorial
import Definitions.hex_2e.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_AnalyticAtInverseFirstBlock
import Definitions.hex_31.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_SecondCayleyBlockMulInverseCayley
import Definitions.hex_b2.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_ContDiffOnSecondCayleyBlockEntries
import Definitions.hex_32.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_MultiplicityOneTestOperatorsAlt
import Definitions.hex_d3.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_InverseFirstBlockMulUnipotentDomain
import Theorems.hex_09.hex_04.Thm_PositivityTheory_Rg_Sw_HSt_inverse_first_block_mul_unipotent
import Theorems.hex_74.hex_c8.Thm_PositivityTheory_Rg_Sw_HSt_u_ub_rel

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
theorem _root_.solution (x : M2 n) (hx : x ∈ Dom n) (Q R : Matrix (Fin n) (Fin n) ℂ) (hQR : Q * R = 0)
    (hRQ : R * Q = 0) : ub1 (x * mX 1 Q R 1) = (1 + Q * wM x) * ub1 x := by
  rw [inverse_first_block_mul_unipotent x hx.1 Q R hQR hRQ]
  have h2 : IsUnit (u2 x).det := isUnit_iff_ne_zero.2 hx.2.2.1
  have hrel := u_ub_rel x hx.1
  have e : ub2 x = -(wM x * ub1 x) := by
    have : u2 x * ub2 x = -(u1 x * ub1 x) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hrel
    calc ub2 x = (u2 x)⁻¹ * (u2 x * ub2 x) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h2, Matrix.one_mul]
      _ = -(wM x * ub1 x) := by rw [this, Matrix.mul_neg, wM, Matrix.mul_assoc]
  rw [e, Matrix.mul_neg, sub_neg_eq_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
end PositivityTheory.Rg.Sw.HSt
