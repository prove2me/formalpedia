-- Prove2me | solution 1 for Formalism.L2.AlgTh.XiTorsion.dvd_of_norm_intCast_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:48:46.573544+00:00
-- url     : https://prove2.me/submissions/4bbd3279-834b-4dc3-a6e2-20e3c0461b07

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Definitions.hex_7c.hex_9b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensorFourthPowerScaling
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_e1.hex_29.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_DvdOfNormIntCastLt
import Theorems.hex_96.hex_d1.Thm_Formalism_L2_AlgTh_XiTorsion_norm_intCast_eq
import Theorems.hex_11.hex_4a.Thm_Formalism_InvariantFactorPaths_G7_WModel_norm_def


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
theorem _root_.solution (T : ℤ) (h : ‖(T : ℂ_[p])‖ < 1) : (p : ℤ) ∣ T := by
  rw [norm_intCast_eq] at h
  have h' : ‖(T : ℤ_[p])‖ < 1 := by rwa [PadicInt.norm_def, PadicInt.coe_intCast]
  exact (PadicInt.norm_int_lt_one_iff_dvd T).mp h'
end Formalism.L2.AlgTh.XiTorsion
