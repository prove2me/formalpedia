-- Prove2me | solution 1 for Formalism.L2.Th1.H.quadraticSemicharacterIdentityReformulated_of_kernelRatio_of_localStandard_of_kappaExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:22:28.875887+00:00
-- url     : https://prove2.me/submissions/23472101-4074-4d1e-a46b-ce821671c873

import Definitions.hex_65.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactAltForm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_09.hex_88.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyPhaseQuadratic
import Definitions.hex_ba.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_GaussSumEighthPower
import Definitions.hex_66.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_UnitaryEighthOf
import Definitions.hex_04.hex_09.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_RelIndexEqAbsDetReal
import Definitions.hex_64.hex_66.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleEighthProof
import Definitions.hex_73.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_StdDataCmProof
import Definitions.hex_d4.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_FinitelyGeneratedModPow
import Theorems.hex_92.hex_b5.Thm_Formalism_L2_Th1_H_KR_imgLat_trans
import Theorems.hex_4d.hex_bc.Thm_Formalism_L2_Th1_H_KR_norm_mul_eq_one
import Theorems.hex_b1.hex_5f.Thm_Formalism_L2_Th1_H_quadraticSemicharacterIdentityEquivalent_of_kernelRatio
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_6f.hex_57.Thm_Formalism_L2_Th1_H_Cay_selfDual_img
import Theorems.hex_79.hex_d3.Thm_Formalism_L2_Th1_H_CmData_isSelfDual_matH_blk4_pow4
import Theorems.hex_0c.hex_ae.Thm_Formalism_L2_Th1_H_CmData_selfDual_img
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_41.hex_d9.Thm_Formalism_L2_Th1_H_StdDataCm_proof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open KR
namespace Formalism.L2.Th1.H
theorem _root_.solution (hK : KernelRatio) (hL : LocalStandard) (hκ : KappaExists) : quadraticSemicharacterIdentityReformulated := by
  intro a b c d ha hd lam hlam hOK n _ _ h Λ g₀ hg₀ hsd hst i1 i2
  obtain ⟨h4, hodd, h8, hprime⟩ := hOK
  have hsda := CmData.selfDual_img _ _ g₀ hg₀ _ (CmData.isSelfDual_matH_blk4_pow4 h Λ hsd)
  have hsta : ∀ x ∈ imgLat (g₀ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ),
      Formalism.L2.Th1.F.cmTheta b d • x ∈ imgLat (g₀ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ) := by
    rintro x ⟨x', hx', rfl⟩
    refine ⟨Formalism.L2.Th1.F.cmTheta b d • x', fun a' => hst _ (hx' a'), ?_⟩
    simp
  obtain ⟨κ, hκ0, hκalg, hκabs, hκl⟩ := hκ a b c d ha hd lam hlam ⟨h4, hodd, h8, hprime⟩ (Fin 4 × n) _ hsda hsta i1 i2
  refine ⟨κ, hκ0, hκalg, hκabs, fun θ hθ hθκ l _ ι => ?_⟩
  obtain ⟨δ, hδiso, hδfix, j1, jl, j2⟩ := hL a b c d ha hd lam hlam ⟨h4, hodd, h8, hprime⟩ (Fin 4 × n) _ hsda hsta i1 i2
    l Fact.out
  have hκδ := hκl l ι δ hδiso j1 jl j2
  rw [← imgLat_trans] at j1 jl j2
  have hg₁ : IsIsom (matH (blk4 h)) (stdH (cmL a b d ha hd lam hlam) (Fin 4 × n))
      ((g₀.trans δ : (Fin 4 × n → ℂ) ≃ₗ[ℂ] (Fin 4 × n → ℂ)) : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) := by
    intro x y
    have h1 := hδiso (g₀ x) (g₀ y)
    have h0 := hg₀ x y
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply] at h0 h1 ⊢
    rw [h1, h0]
  have D0 := StdDataCm_proof a b c d ha hd lam hlam h4 hodd h8 n h Λ g₀ hg₀ hsd hst i1 i2
  have D1 := StdDataCm_proof a b c d ha hd lam hlam h4 hodd h8 n h Λ (g₀.trans δ) hg₁ hsd hst j1 j2
  have hcomp : g₀.symm.trans (g₀.trans δ) = δ := by
    ext x
    simp
  have hfix : ∀ x, (g₀.trans δ) x = g₀ x → x = 0 := by
    intro x hx
    have h1 : g₀ x = 0 := hδfix _ hx
    simpa using congrArg g₀.symm h1
  rw [← hcomp] at hκδ
  refine ⟨g₀.trans δ, hg₁, jl, j2, ?_, fun lg linv ph hlog hph hTr t N hN hlN hNt O _ τ γ B' hB =>
    quadraticSemicharacterIdentityEquivalent_of_kernelRatio hK l _ ι _ lg linv ph hlog hph hTr n h Λ _ _ g₀ (g₀.trans δ) D0 D1 hfix jl κ hκδ θ hθ hθκ
      t N hN hlN hNt O τ γ B' hB⟩
  obtain ⟨e, he8, he⟩ := hK _ _ n h Λ _ _ g₀ (g₀.trans δ) D0 D1 hfix
  exact ⟨κ * e, norm_mul_eq_one ι κ e _ he8 hκδ, by rw [hθκ, he, smul_smul]⟩
end Formalism.L2.Th1.H
