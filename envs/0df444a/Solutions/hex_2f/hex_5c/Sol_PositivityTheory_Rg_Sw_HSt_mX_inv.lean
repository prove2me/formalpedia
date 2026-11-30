-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.mX_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:58:40.674621+00:00
-- url     : https://prove2.me/submissions/f92e3fe2-80b4-4742-9b66-9dc4e3a4cfd1

import Mathlib
import Definitions.hex_be.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CapelliDeterminantRisingFactorial
import Definitions.hex_2e.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_AnalyticAtInverseFirstBlock
import Definitions.hex_31.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_SecondCayleyBlockMulInverseCayley
import Definitions.hex_b2.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_ContDiffOnSecondCayleyBlockEntries
import Definitions.hex_32.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_MultiplicityOneTestOperatorsAlt
import Definitions.hex_d3.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_InverseFirstBlockMulUnipotentDomain
import Theorems.hex_26.hex_8d.Thm_PositivityTheory_Rg_Sw_HSt_mX_mul_mX_neg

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
theorem _root_.solution (Q R : Matrix (Fin n) (Fin n) ℂ) (hQR : Q * R = 0) (hRQ : R * Q = 0) :
    (mX 1 Q R 1)⁻¹ = mX 1 (-Q) (-R) 1 := Matrix.inv_eq_right_inv (mX_mul_mX_neg Q R hQR hRQ)
end PositivityTheory.Rg.Sw.HSt
