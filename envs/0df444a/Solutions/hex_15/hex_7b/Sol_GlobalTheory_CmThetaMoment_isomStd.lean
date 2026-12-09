-- Prove2me | solution 1 for GlobalTheory.CmThetaMoment.isomStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:01:36.039614+00:00
-- url     : https://prove2.me/submissions/9f9b2d7b-a3c4-4769-9f1a-d91869e19156

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_4a.hex_35.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementReBase
import Definitions.hex_91.hex_2a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HalfTorsionNotMemCmLattice
import Definitions.hex_35.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_IsTorsionPointStandardCM
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_1e.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_9f.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PFamily
import Definitions.hex_47.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormKappaSqMulDetSplitPrimeStatement
import Definitions.hex_b6.hex_95.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsStandardIsometryFourthPowerSplitPrime
import Theorems.hex_b7.hex_49.Thm_P2M_GlobalTheory_CmThetaMoment_thMMReBase__f8a526da4952
import Theorems.hex_4f.hex_4d.Thm_GlobalTheory_CmThetaMoment_stdLat_congr
import Theorems.hex_cb.hex_10.Thm_GlobalTheory_CmThetaMoment_stdData_congr
import Theorems.hex_00.hex_86.Thm_GlobalTheory_CmThetaMoment_kernel4_congr
import Theorems.hex_57.hex_82.Thm_GlobalTheory_CmThetaMoment_isomStdCm
import Theorems.hex_50.hex_e1.Thm_Formalism_L2_Ker_Base_half_not_mem
import Theorems.hex_e4.hex_b1.Thm_Formalism_L2_Ker_KS_hOne_congr
import Theorems.hex_02.hex_81.Thm_Formalism_L2_Ker_KS_stdH_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_50.hex_d8.Thm_PI_KLW_Unimod_neg_mem
import Theorems.hex_36.hex_97.Thm_PI_TwoDivisibility_half_not_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN Formalism.L2.KerInert
open Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open Formalism.L2.Th1.F (cmTheta)
open GlobalTheory GlobalTheory.CmThetaMoment
namespace GlobalTheory.CmThetaMoment
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ), IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → jacobiSym (-(D.host.d : ℤ)) q = 1 → Nat.Coprime (Ideal.absNorm cc) q → ∀ (ι : ℂ ≃+* ℂ_[q]), ∃ (g : (Fin 4 × D.what₂.Tau → ℂ) ≃ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (e : ℂ), Formalism.L2.Th1.H.StdData B.L B.ω₀ (hOne B.L D.what₂.Tau) B.lamM (Formalism.L2.Th1.H.alphaQ B.cq (Formalism.L2.Th1.H.matH (hOne B.L D.what₂.Tau))) (Formalism.L2.Th1.H.alphaQ B.cq (Formalism.L2.Th1.H.stdH B.L (Fin 4 × D.what₂.Tau))) g ∧ ¬ q ∣ Formalism.L2.Th1.H.relIdx (Formalism.L2.Th1.H.stdLat B.L (Fin 4 × D.what₂.Tau)) (Formalism.L2.Th1.H.imgLat (g : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (Formalism.L2.Th1.H.pow4 B.lamM)) ∧ ‖ι e‖ = 1 ∧ Formalism.L2.Th1.H.tens4 B.thMM = e • Formalism.L2.Th1.H.kernel4 B.L B.ω₀ B.lamM (Formalism.L2.Th1.H.alphaQ B.cq (Formalism.L2.Th1.H.stdH B.L (Fin 4 × D.what₂.Tau))) g := by
  intro D cc δ B hcc hδ q _ hq2 hj hco ι
  obtain ⟨a₀, gg, b₀, c₀, ha, hd, hl, B', hcm, -, hIs, hlat, -, -, -, hω, -, hth⟩ := thMMReBase' D cc δ B hcc
  have h : B.L.lattice = B'.L.lattice := hlat.symm
  obtain ⟨G, e, hS, hidx, he, hten⟩ := isomStdCm D cc δ B' hcc hδ a₀ b₀ c₀ ha hd _ hl hcm hIs q hq2 hj hco ι
  have hωB' : (B.ω₀ - B'.ω₀) / 2 ∈ B'.L.lattice := h ▸ hω
  have hω' : (B'.ω₀ - B.ω₀) / 2 ∈ B.L.lattice := by
    have := neg_mem hω
    rwa [show -((B.ω₀ - B'.ω₀) / 2) = (B'.ω₀ - B.ω₀) / 2 by ring] at this
  have hk : kernel4 B'.L B'.ω₀ B'.lamM (alphaQ B'.cq (stdH B'.L (Fin 4 × D.what₂.Tau))) G
      = kernel4 B.L B.ω₀ B.lamM (alphaQ B.cq (stdH B.L (Fin 4 × D.what₂.Tau))) G :=
    kernel4_congr hlat hω' (Base.half_not_mem B) B.lamM B.cq G
  refine ⟨G, e, ?_, ?_, he, ?_⟩
  · have hS' := hS
    rw [← KS.hOne_congr h, ← KS.stdH_congr h] at hS'
    exact stdData_congr h hωB' (Base.half_not_mem B) hS'
  · rw [stdLat_congr h]; exact hidx
  · rw [← hth, hten, hk]
end GlobalTheory.CmThetaMoment
