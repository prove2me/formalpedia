-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.algFact_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:28:39.414419+00:00
-- url     : https://prove2.me/submissions/3a4f8509-0cb5-4a30-9276-bcc63a297567

import Mathlib
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_e8.hex_a0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BaseChangeCompatible
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_77.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_GeneralIntegrality
import Definitions.hex_58.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsIntegralOfMemQbar
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Theorems.hex_30.hex_89.Thm_Formalism_L2_KerInert_AlgP_U_thZero_algEnt
import Theorems.hex_47.hex_a9.Thm_Formalism_L2_KerInert_AlgP_isTors_of_torsPrime
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_18.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestB_taylor_lin
import Theorems.hex_0b.hex_29.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_stdOK
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_80.hex_95.Thm_Formalism_L2_Th1_F_Universal_IsU_mul
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4 matH stdH)
open Formalism.L2.KerInert.AlgP
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (hSS : StdStep)
    (hKT : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Ker.Base D cc δ),
      Formalism.MainNotions.TaylorLogMetric.IsCurveIdeal D cc → Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → KapAlg B ∧ KerTransAlg B) : AlgFact := by
  intro D cc δ B hcc hδ χ hχ p _ hp5 hin N N'
  have hS : B.StdOK := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SO.stdOK B hcc hδ
  obtain ⟨hK, hT⟩ := hKT D cc δ B hcc hδ
  have h2 : ∀ s : Formalism.MainNotions.TaylorLogMetric.VC D N N',
      Formalism.MainNotions.TaylorLogMetric.TorsPrime D p (Formalism.MainNotions.TaylorLogMetric.La D B.tor (Formalism.MainNotions.StandardLatticesGL3.stdL D N) (Formalism.MainNotions.StandardLatticesGL3.stdL D N')) s →
      AlgEnt D (Formalism.MainNotions.TaylorLogMetric.U D B.tor s (B.thZero N N')) := fun s hs =>
    U_thZero_algEnt B hS hK hT N N' s (isTors_of_torsPrime B s hs)
  refine ⟨fun M M' hA hM hM' t ht => ?_, h2⟩
  have : Algebra.IsAlgebraic ℚ Formalism.MainNotions.TaylorLogMetric.Qbar :=
    ⟨fun x => IntermediateField.isAlgebraic_iff.2 (mem_algebraicClosure_iff.1 x.2)⟩
  let lam : Formalism.MainNotions.TaylorLogMetric.Qbar →+* ℂ_[p] := (IsAlgClosed.lift : Formalism.MainNotions.TaylorLogMetric.Qbar →ₐ[ℚ] ℂ_[p]).toRingHom
  obtain ⟨m, c, s, hc, hs, heq⟩ := hSS D cc δ B hcc hδ χ hχ p hp5 hin lam N N' M M' hA hM hM' t ht
  have hG : ∀ k, AlgEnt D (Formalism.MainNotions.TaylorLogMetric.U D B.tor (s k) (B.thZero N N')) := fun k => h2 (s k) (hs k)
  rw [heq]
  refine ⟨?_, fun α => ?_⟩
  · intro z _
    have h := Finset.analyticAt_sum (f := fun k w => c k * Formalism.MainNotions.TaylorLogMetric.U D B.tor (s k) (B.thZero N N') w) Finset.univ
      fun k _ => analyticAt_const.mul ((hG k).1 z (Set.mem_univ _))
    rw [Finset.sum_fn] at h
    exact h
  rw [Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB.taylor_lin c _ (fun k m => (hG k).1.contDiff) α]
  exact sum_mem fun k _ => mul_mem (hc k).1 ((hG k).2 α)
end Formalism.L2.KerInert.AlgP
