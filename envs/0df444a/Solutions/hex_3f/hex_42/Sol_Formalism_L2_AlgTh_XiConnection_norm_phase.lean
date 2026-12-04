-- Prove2me | solution 1 for Formalism.L2.AlgTh.XiConnection.norm_phase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:44:48.08869+00:00
-- url     : https://prove2.me/submissions/5e49d6fd-d007-476f-b880-4f6a8228acba

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Definitions.hex_7c.hex_9b.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensorFourthPowerScaling
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_0e.hex_1d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_NormLtOne
import Definitions.hex_af.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SubstSingleVar
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
import Definitions.hex_f5.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_IntOpTwoFreeOf
import Definitions.hex_53.hex_51.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_XiConn
import Theorems.hex_4d.hex_ea.Thm_Formalism_L2_AlgTh_XiConnection_norm_root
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
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps imgLat Th alphaQ opU taylorMv
  dualLat linSubst relIdx)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.AlgTh.XiConnection
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.AlgTh.XiConnection
theorem _root_.solution (ι : ℂ ≃+* ℂ_[p]) (y : ℝ) (N : ℕ) (hN : 0 < N) (k : ℤ) (hy : (N : ℝ) * y = k) :
    ‖ι (Complex.exp (-(Real.pi : ℂ) * Complex.I * (y : ℂ)))‖ = 1 := by
  apply norm_root ι _ (2 * N) (by omega)
  rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨-k, ?_⟩
  have e : (N : ℂ) * (y : ℂ) = (k : ℂ) := by exact_mod_cast hy
  push_cast
  linear_combination (-(2 * (Real.pi : ℂ) * Complex.I)) * e
end Formalism.L2.AlgTh.XiConnection
