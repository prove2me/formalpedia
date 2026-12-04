-- Prove2me | solution 1 for Formalism.L2.AlgTh.XiTorsion.norm_intCast_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:48:47.316317+00:00
-- url     : https://prove2.me/submissions/073c45a4-14db-4e84-8c9c-50ec7f3cf61c

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Definitions.hex_7c.hex_9b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensorFourthPowerScaling
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_e1.hex_29.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_DvdOfNormIntCastLt
import Theorems.hex_96.hex_d1.Thm_Formalism_L2_AlgTh_XiTorsion_norm_intCast_eq
import Theorems.hex_b9.hex_27.Thm_ReciprocityTheory_ChartRestriction_L1_KE_norm_int_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps imgLat Th alphaQ opU taylorMv qOf
  dualLat)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.AlgTh.XiTorsion
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.AlgTh.XiTorsion
theorem _root_.solution (T : ℤ) : ‖(T : ℂ_[p])‖ ≤ 1 := by
  rw [norm_intCast_eq]
  exact Padic.norm_int_le_one T
end Formalism.L2.AlgTh.XiTorsion
