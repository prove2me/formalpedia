-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.kerB_analytic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:21:03.915696+00:00
-- url     : https://prove2.me/submissions/eb55729b-4830-487c-87a5-e209af825d6c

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
import Theorems.hex_ca.hex_50.Thm_Formalism_L2_KerInert_AlgP_thMM_analytic
import Theorems.hex_1d.hex_45.Thm_Formalism_L2_KerInert_AlgP_fourth_tensor_theta_eq_kernel
import Theorems.hex_ff.hex_a3.Thm_Formalism_L2_KerInert_AlgP_fourth_tensor_analytic
import Theorems.hex_80.hex_6c.Thm_Formalism_L2_Ker_Base_kappa_ne_zero
import Theorems.hex_1f.hex_a2.Thm_Formalism_L2_Ker_KapChoice_kappa_ne_zero
import Theorems.hex_6e.hex_3b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_smul
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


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
theorem _root_.solution (B : Ker.Base D cc δ) (hS : B.StdOK) : AnalyticOnNhd ℂ (kerB B) Set.univ := by
  have h4 := fourth_tensor_analytic (thMM_analytic B hS)
  rw [fourth_tensor_theta_eq_kernel B hS] at h4
  intro z hz
  have h5 := (analyticAt_const (v := B.kappa⁻¹)).smul (h4 z hz)
  have e : ((fun _ : Fin 4 × D.what₂.Tau → ℂ => B.kappa⁻¹) • (B.kappa • kerB B) : (Fin 4 × D.what₂.Tau → ℂ) → ℂ) =
      kerB B := by
    funext z
    show B.kappa⁻¹ * (B.kappa * kerB B z) = kerB B z
    rw [← mul_assoc, inv_mul_cancel₀ B.kappa_ne_zero, one_mul]
  rw [e] at h5
  exact h5
end Formalism.L2.KerInert.AlgP
