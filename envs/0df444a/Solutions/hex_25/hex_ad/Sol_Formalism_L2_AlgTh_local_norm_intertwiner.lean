-- Prove2me | solution 1 for Formalism.L2.AlgTh.local_norm_intertwiner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T14:53:54.639153+00:00
-- url     : https://prove2.me/submissions/8ad31de6-97d6-4d48-8cfc-34b1bc818218

import Definitions.hex_f3.hex_82.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementNorm
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_f7.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_NormInter
import Theorems.hex_5d.hex_91.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_semiChar_congr
import Theorems.hex_de.hex_61.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_not_dvd_relIdx
import Theorems.hex_75.hex_13.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_inter_isom
import Theorems.hex_d6.hex_eb.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_relative_index_fourth_power
import Theorems.hex_d1.hex_15.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_hermitian_fourth_block
import Theorems.hex_ca.hex_a1.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_fourth_tensor_intertwiner
import Theorems.hex_c5.hex_a9.Thm_Formalism_L2_AlgTh_ImageLatticeRepresentatives_odd_b
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_09.hex_a6.Thm_Formalism_L2_Th1_H_CmData_odd_b
import Theorems.hex_9c.hex_2c.Thm_Formalism_L2_Th1_H_Inv_inter_smul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_01.hex_5b.Thm_Formalism_L2_Th1_H_alphaQSemi
import Theorems.hex_c8.hex_ce.Thm_Formalism_L2_Th1_H_interFixed
import Theorems.hex_92.hex_d3.Thm_Formalism_L2_Th1_H_repsExist
import Theorems.hex_ba.hex_90.Thm_Formalism_L2_Th1_H_stdDataCm
import Theorems.hex_d7.hex_8b.Thm_Formalism_L2_Th1_H_stdHBasic
import Theorems.hex_d9.hex_24.Thm_Formalism_L2_Th1_H_stdSelfDual
import Theorems.hex_b7.hex_e1.Thm_Formalism_L2_Th1_H_stdSemiChar
import Theorems.hex_4e.hex_ed.Thm_Formalism_L2_Th1_H_tripleEighth
import Theorems.hex_b0.hex_87.Thm_Formalism_L2_Th1_H_tripleFormula
import Theorems.hex_65.hex_27.Thm_P2M_Formalism_L2_Th1_H_product_theta_mem__287cef1bc27a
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
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH Sesq altE IsSelfDual IsHerm IsPosDef IsLat IsReps IsSemiChar imgLat Th alphaQ opU
  relIdx inter fixedBy stdH stdLat blk4 pow4 slice tens4 kernel4 sumU IsIsom F0 StdData TripleData tripleMu)
open Formalism.L2.Th1.GD (LocNorm)
open ImageLatticeRepresentatives
namespace Formalism.L2.AlgTh
theorem _root_.solution : LocNormInter := by
  intro a₀ b₀ c₀ dK ha hdK lam hlam hcm n _ _ h Λ₁ Λ₂ hH _ _ _ hSD₁ hSD₂ hSt₁ hSt₂ θ hθ p _ ι h12 h21 hp12 hLN
  classical
  obtain ⟨g₁, ε, hI, hidx, hidx2, hε, htens⟩ := hLN

  have hαs₂ : IsSemiChar (matH h) Λ₂ (alphaQ (Real.sqrt dK / 2) (matH h)) :=
    (Formalism.L2.Th1.H.alphaQSemi _ (matH h) hH b₀ dK (odd_b hcm) Λ₂ (le_of_eq hSD₂.symm) hSt₂).2.2
  have htens1 := fourth_tensor_intertwiner h hH Λ₁ Λ₂ _ hαs₂ h12 θ hθ

  have hBC : relIdx (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ₁))
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ₂)) = relIdx Λ₁ Λ₂ ^ 4 := by
    rw [← relative_index_fourth_power h12]
    exact AddSubgroup.relIndex_map_map_of_injective _ _ g₁.injective
  have hCB : relIdx (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ₂))
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ₁)) = relIdx Λ₂ Λ₁ ^ 4 := by
    rw [← relative_index_fourth_power h21]
    exact AddSubgroup.relIndex_map_map_of_injective _ _ g₁.injective
  have hBC0 : relIdx (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ₁))
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ₂)) ≠ 0 := by
    rw [hBC]; exact pow_ne_zero _ h12
  have hCB0 : relIdx (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ₂))
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ₁)) ≠ 0 := by
    rw [hCB]; exact pow_ne_zero _ h21
  have hstdB0 : relIdx (stdLat (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n))
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ₁)) ≠ 0 := by
    intro h0; exact hidx (h0 ▸ dvd_zero p)
  have hstdC0 : relIdx (stdLat (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n))
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ₂)) ≠ 0 :=
    AddSubgroup.relIndex_ne_zero_trans hstdB0 hBC0
  have hCstd0 : relIdx (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ₂))
      (stdLat (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n)) ≠ 0 :=
    AddSubgroup.relIndex_ne_zero_trans hCB0 hidx2
  have hpBC : ¬ p ∣ relIdx (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ₁))
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ₂)) := by
    rw [hBC]; intro hd; exact hp12 ((Fact.out : p.Prime).dvd_of_dvd_pow hd)
  have hpC := not_dvd_relIdx p hidx hpBC hstdC0

  have hD1 := Formalism.L2.Th1.H.stdDataCm a₀ b₀ c₀ dK ha hdK lam hlam hcm.1 hcm.2.1 hcm.2.2.1 n h Λ₁ g₁ hI hSD₁ hSt₁
    hstdB0 hidx2
  have hD2 := Formalism.L2.Th1.H.stdDataCm a₀ b₀ c₀ dK ha hdK lam hlam hcm.1 hcm.2.1 hcm.2.2.1 n h Λ₂ g₁ hI hSD₂ hSt₂
    hstdC0 hCstd0
  have hSH := Formalism.L2.Th1.H.stdHBasic (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n)
  have hF0 := Formalism.L2.Th1.H.product_theta_mem' (cmL a₀ b₀ dK ha hdK lam hlam) (lam * a₀) (Fin 4 × n) hD1.per hD1.half _ hD1.betaStd
  have hscStd : IsSemiChar (stdH (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n))
      (stdLat (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n))
      (alphaQ (Real.sqrt dK / 2) (stdH (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n))) :=
    semiChar_congr (Formalism.L2.Th1.H.stdSemiChar (cmL a₀ b₀ dK ha hdK lam hlam) (lam * a₀) (Fin 4 × n) hD1.per)
      hD1.betaStd
  have hK1fix := Formalism.L2.Th1.H.interFixed _ _ hSH.2.1 _ _ _ hD1.betaSemi hstdB0 _ hF0.1.2

  have hTD : TripleData (stdH (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n))
      (alphaQ (Real.sqrt dK / 2) (stdH (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n)))
      (stdLat (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n))
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ₁))
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ₂)) :=
    { herm := hSH.2.1
      sd₁ := Formalism.L2.Th1.H.stdSelfDual _ _
      sd₂ := hD1.selfDual
      sd₃ := hD2.selfDual
      sc₁ := hscStd
      sc₂ := hD1.betaSemi
      sc₃ := hD2.betaSemi
      i₁₂ := hstdB0
      i₂₁ := hidx2
      i₁₃ := hstdC0
      i₃₁ := hCstd0
      i₂₃ := hBC0
      i₃₂ := hCB0 }
  obtain ⟨S₂, hS₂⟩ := (Formalism.L2.Th1.H.repsExist _ _ _ hstdB0).1
  obtain ⟨S₃, hS₃⟩ := (Formalism.L2.Th1.H.repsExist _ _ _ hBC0).1
  have hF0ne : F0 (cmL a₀ b₀ dK ha hdK lam hlam) (lam * a₀) (Fin 4 × n) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 0
    rw [hF0.2] at h1
    exact one_ne_zero h1
  have hμ8 := Formalism.L2.Th1.H.tripleEighth _ _ _ _ _ _ hTD ⟨_, hF0.1.2, hF0ne⟩ S₂ S₃ hS₂ hS₃
  have hμn : ‖ι (tripleMu (stdH (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n))
      (alphaQ (Real.sqrt dK / 2) (stdH (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n)))
      (stdLat (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n))
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ₁))
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ₂)) S₂ S₃)‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num : (8 : ℕ) ≠ 0), ← norm_pow, ← map_pow, hμ8,
      map_one, norm_one]
  have hα4 : (fun x => ∏ a, alphaQ (Real.sqrt dK / 2) (matH h) (slice a x)) =
      fun x => alphaQ (Real.sqrt dK / 2) (stdH (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n)) (g₁ x) := by
    funext x; exact (hD1.betaAlpha x).symm
  obtain ⟨μ, hμ⟩ : ∃ μ, tripleMu (stdH (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n))
      (alphaQ (Real.sqrt dK / 2) (stdH (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n)))
      (stdLat (cmL a₀ b₀ dK ha hdK lam hlam) (Fin 4 × n))
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ₁))
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ₂)) S₂ S₃ = μ := ⟨_, rfl⟩
  rw [hμ] at hμn
  refine ⟨g₁, ε * μ, hI, hpC, hCstd0, ?_, ?_⟩
  · rw [map_mul, norm_mul, hμn, mul_one]; exact hε
  · funext z
    rw [htens1, htens, Formalism.L2.Th1.H.Inv.inter_smul, hα4]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hT := inter_isom _ _ (hermitian_fourth_block h hH) hSH.2.1 g₁ hI _ (pow4 Λ₁) (pow4 Λ₂) hD2.betaSemi
      (by rw [relative_index_fourth_power h12]; exact pow_ne_zero _ h12) _ hK1fix z
    have hTr := Formalism.L2.Th1.H.tripleFormula _ _ _ _ _ _ hTD S₂ S₃ hS₂ hS₃ _ hF0.1.2 (g₁ z)
    rw [hμ] at hTr
    unfold kernel4
    rw [hT, hTr]
    ring
end Formalism.L2.AlgTh
