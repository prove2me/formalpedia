-- Prove2me | solution 1 for Formalism.L2.AlgTh.XiTorsion.norm_exp_piI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:49:00.830504+00:00
-- url     : https://prove2.me/submissions/9b8b8493-595b-465f-beed-2d88988f931a

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Definitions.hex_7c.hex_9b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensorFourthPowerScaling
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_e1.hex_29.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_DvdOfNormIntCastLt
import Theorems.hex_17.hex_93.Thm_Formalism_L2_AlgTh_XiTorsion_norm_root
import Theorems.hex_3d.hex_e5.Thm_Formalism_L2_Th1_E_TransW_norm_root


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
theorem _root_.solution (ι : ℂ ≃+* ℂ_[p]) (y : ℝ) (m : ℕ) (hm : 0 < m) (k : ℤ) (hy : (m : ℝ) * y = k) :
    ‖ι (Complex.exp ((Real.pi : ℂ) * Complex.I * (y : ℂ)))‖ = 1 := by
  apply norm_root ι _ (2 * m) (by omega)
  rw [← Complex.exp_nat_mul]
  have hy' : (m : ℂ) * (y : ℂ) = (k : ℂ) := by
    have h0 := congrArg Complex.ofReal hy
    push_cast at h0
    exact h0
  have e : ((2 * m : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I * (y : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hy'
  rw [e, Complex.exp_int_mul_two_pi_mul_I]
end Formalism.L2.AlgTh.XiTorsion
