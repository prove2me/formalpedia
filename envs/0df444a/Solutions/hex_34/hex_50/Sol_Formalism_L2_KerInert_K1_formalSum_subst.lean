-- Prove2me | solution 1 for Formalism.L2.KerInert.K1.formalSum_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:57:19.070235+00:00
-- url     : https://prove2.me/submissions/42e8ded1-f79b-4807-afe2-3f07ef47bdb1

import Definitions.hex_8d.hex_42.Def_Formalism_LocalToGlobal_InertKernelTheory_FirstKernelGeneratorOfOrthogonal
import Definitions.hex_5e.hex_cf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpSeries
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
import Theorems.hex_31.hex_d1.Thm_Formalism_L2_KerInert_K1_hasSubst_pair_of_constantCoeff_eq_zero
import Theorems.hex_10.hex_ad.Thm_Formalism_HermitianLattices_WeilRepresentation_CocycleEighthPower_sub2
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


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
open Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.K1
theorem _root_.solution {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ (K0 p)} (ha : MvPowerSeries.HasSubst a)
    (be : MvPowerSeries (Fin 2) (K0 p)) (x y : MvPowerSeries σ (K0 p))
    (hx : MvPowerSeries.constantCoeff x = 0) (hy : MvPowerSeries.constantCoeff y = 0) :
    MvPowerSeries.subst a (sub2 p be x y) = sub2 p be (MvPowerSeries.subst a x) (MvPowerSeries.subst a y) := by
  unfold sub2
  rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_pair_of_constantCoeff_eq_zero x y hx hy) ha]
  exact congrArg (MvPowerSeries.subst · be) (funext fun j => by fin_cases j <;> rfl)
end Formalism.L2.KerInert.K1
