-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.U_thZero_algEnt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:26:16.076704+00:00
-- url     : https://prove2.me/submissions/d2ddcb53-5b10-4986-93de-8c5c7ddda575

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
import Theorems.hex_97.hex_92.Thm_Formalism_L2_KerInert_AlgP_taylor_mem_of
import Theorems.hex_6a.hex_94.Thm_Formalism_L2_KerInert_AlgP_analyticOnNhd_sel
import Theorems.hex_cb.hex_1f.Thm_Formalism_L2_KerInert_AlgP_coefInMv_sel
import Theorems.hex_85.hex_f4.Thm_Formalism_L2_KerInert_AlgP_coefInMv_prod
import Theorems.hex_3b.hex_94.Thm_Formalism_L2_KerInert_AlgP_mem_Qbar_of
import Theorems.hex_50.hex_ab.Thm_Formalism_L2_KerInert_AlgP_trM_analytic
import Theorems.hex_70.hex_82.Thm_Formalism_L2_KerInert_AlgP_theta_translates_algebraic
import Theorems.hex_8b.hex_b1.Thm_Formalism_L2_KerInert_AlgP_U_thZero_unc
import Theorems.hex_57.hex_dd.Thm_Formalism_L2_KerInert_AlgP_analytic_of_unc
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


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
theorem _root_.solution (B : Ker.Base D cc δ) (hS : B.StdOK) (hK : KapAlg B) (hKT : KerTransAlg B) (N N' : ℕ)
    (s : Formalism.MainNotions.TaylorLogMetric.VC D N N') (hs : ∀ b : Fin N' × Fin N, IsTors B (fun τ => s τ b.1 b.2)) :
    AlgEnt D (Formalism.MainNotions.TaylorLogMetric.U D B.tor s (B.thZero N N')) := by
  have hA : ∀ b : Fin N' × Fin N, AlgMv (trM B (fun τ => s τ b.1 b.2) B.thMM) := fun b =>
    theta_translates_algebraic D cc δ B hS hK hKT _ (hs b)
  have hQ : ∀ b : Fin N' × Fin N, CoefInMv (trM B (fun τ => s τ b.1 b.2) B.thMM) Formalism.MainNotions.TaylorLogMetric.Qbar := by
    intro b ν
    obtain ⟨M, hMf, hM⟩ := hA b
    exact mem_Qbar_of hMf (hM ν)
  have h := coefInMv_prod
    (fun (b : Fin N' × Fin N) (w : D.what₂.Tau × Fin N' × Fin N → ℂ) => trM B (fun τ => s τ b.1 b.2) B.thMM (fun t => w (t, b)))
    (fun b => analyticOnNhd_sel _ (trM_analytic B hS _) (fun t => (t, b))) Formalism.MainNotions.TaylorLogMetric.Qbar
    (fun b => coefInMv_sel _ (trM_analytic B hS _) (fun t => (t, b)) _ (hQ b))
  rw [← U_thZero_unc] at h
  exact ⟨analytic_of_unc _ h.2, fun α => taylor_mem_of D N N' _ h.2 _ h.1 α⟩
end Formalism.L2.KerInert.AlgP
