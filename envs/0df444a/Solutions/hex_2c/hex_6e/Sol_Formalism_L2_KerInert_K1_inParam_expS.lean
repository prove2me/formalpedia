-- Prove2me | solution 1 for Formalism.L2.KerInert.K1.inParam_expS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:56:30.710283+00:00
-- url     : https://prove2.me/submissions/5074a24f-d286-4700-91e3-37823c153073

import Definitions.hex_8d.hex_42.Def_Formalism_LocalToGlobal_InertKernelTheory_FirstKernelGeneratorOfOrthogonal
import Definitions.hex_5e.hex_cf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpSeries
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
import Theorems.hex_ed.hex_71.Thm_Formalism_L2_KerInert_K1_expS_eq
import Theorems.hex_6d.hex_a5.Thm_Formalism_L2_KerInert_K1_cc_logX
import Theorems.hex_cc.hex_ff.Thm_Formalism_L2_KerInert_K1_cc_inParam
import Theorems.hex_1d.hex_02.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_subst_expS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.K1
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D Formalism.L2.Th1.Top
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF cob UnrOK IsLawOfLog at1)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.G.Pend (k0ToC wittFractionAlgebraCp OcC)
variable {l : ℕ} [Fact l.Prime]
variable {l : ℕ} [Fact l.Prime]
local notation "lgC" => lgF ℂ_[l] l
namespace Formalism.L2.KerInert.K1
theorem _root_.solution {σ : Type} [Finite σ] (g : MvPowerSeries σ (K0 l)) (hg : MvPowerSeries.constantCoeff g = 0) :
    inParam l (expS l g) = expS l (inParam l g) := by
  rw [expS_eq g hg, expS_eq _ (cc_inParam g hg)]
  exact Formalism.HermitianLattices.ExpSeriesBivariate.ExpSeriesAddition.subst_expS _ cc_logX g hg
end Formalism.L2.KerInert.K1
