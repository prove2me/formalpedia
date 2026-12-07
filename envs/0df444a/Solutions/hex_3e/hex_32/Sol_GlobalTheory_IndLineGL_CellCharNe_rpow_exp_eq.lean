-- Prove2me | solution 1 for GlobalTheory.IndLineGL.CellCharNe.rpow_exp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:51:56.724769+00:00
-- url     : https://prove2.me/submissions/b7714b97-44d0-4b4a-8f65-9f20dea3bffd

import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_23.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellCharacterDistinct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL GlobalTheory.IndLineGL.CellCharNe
open GlobalTheory.SplitWeil
namespace GlobalTheory.IndLineGL.CellCharNe
theorem _root_.solution {x p q : ℝ} (h0 : 0 < x) (h1 : x < 1) (h : x ^ p = x ^ q) : p = q := by
  have := congrArg Real.log h
  rw [Real.log_rpow h0, Real.log_rpow h0] at this
  exact mul_right_cancel₀ (Real.log_ne_zero_of_pos_of_ne_one h0 h1.ne) this
end GlobalTheory.IndLineGL.CellCharNe
