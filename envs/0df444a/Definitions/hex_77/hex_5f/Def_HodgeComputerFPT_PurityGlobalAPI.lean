-- Prove2me | Definitions.hex_77.hex_5f.Def_HodgeComputerFPT_PurityGlobalAPI
-- name    : HodgeComputerFPT_PurityGlobalAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:54:24.99918+00:00
-- url     : https://prove2.me/theorems/775f59bc-55ab-5c66-adea-5a8581941054
-- title:
--   PurityGlobalAPI: Lean Downstream Wrapper for `FptPurityGlobal`
-- statement:
--   Re-exports all public definitions and theorems of `FptPurityGlobal` with minimal
--   downstream `.olean` footprint.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPurityGlobal.lean

import Definitions.hex_e1.hex_a3.Def_HodgeComputerFPT_PurityGlobal_GysinDef
import Theorems.hex_1f.hex_d3.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityGlobal_extMain

/-!
# PurityGlobalAPI: Lean Downstream Wrapper for `FptPurityGlobal`

Re-exports all public definitions and theorems of `FptPurityGlobal` with minimal
downstream `.olean` footprint.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptPurityBadLocus

namespace FptPurityGlobal

theorem globalGysinClass_restrict_U1
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    H_dR_pullback (f := U1_x_TK_open.ι) (sX := sU1xTK) (sY := sCxTK) sU1xTK_eq hU1xTK_cov hCxTK_cov 4
        (globalGysinClass hTK_purity) =
      H_dR_support_to_H_dR sWM'_eq hU1xTK_cov hWM'_cov 4 gysinClassM' :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_extMain).globalGysinClass_restrict_U1 hTK_purity

theorem globalGysinClass_restrict_U1_eq_cocycle
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    H_dR_pullback (f := U1_x_TK_open.ι) (sX := sU1xTK) (sY := sCxTK) sU1xTK_eq hU1xTK_cov hCxTK_cov 4
        (globalGysinClass hTK_purity) =
      H_dR_equiv sU1xTK hU1xTK_cov cov20 4
        ((cechDeRhamComplex sU1xTK cov20).mkH 4 gysinDataU1xTK.cocycle gysinDataU1xTK.cocycle_closed) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_extMain).globalGysinClass_restrict_U1_eq_cocycle hTK_purity

theorem globalGysinClass_restrict_A0
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov 4
        (globalGysinClass hTK_purity) = 0 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_extMain).globalGysinClass_restrict_A0 hTK_purity

theorem prodIdMap_pullback_restrict_A0_eq_zero (f : T_K ⟶ T_K) (hf : f ≫ sTK = sTK)
    (hA0 : A0_open ≤ f ⁻¹ᵁ A0_open) (n : ℤ) (α : H_dR sCxTK hCxTK_cov n)
    (hα : H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov n α = 0) :
    H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov n
        (H_dR_pullback (prodIdMap_comp_sCxTK f hf) hCxTK_cov hCxTK_cov n α) = 0 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_extMain).prodIdMap_pullback_restrict_A0_eq_zero f hf hA0 n α hα

theorem globalGysinClass_biEigen_restrict_A0
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q))
    (ω_T σ_T : T_K ⟶ T_K) (hω : ω_T ≫ sTK = sTK) (hσ : σ_T ≫ sTK = sTK)
    (hωA0 : ω_T ⁻¹ᵁ A0_open = A0_open) (hσA0 : σ_T ⁻¹ᵁ A0_open = A0_open) :
    H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov 4
        (biEigenProj ω_T σ_T hω hσ 4 (globalGysinClass hTK_purity)) = 0 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_extMain).globalGysinClass_biEigen_restrict_A0 hTK_purity ω_T σ_T hω hσ hωA0 hσA0

theorem globalGysinClass_omegaSigma_biEigen_restrict_A0
    (hTK_purity : ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q)) :
    H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov 4
        (biEigenProj omegaTK sigmaTK omegaTK_comp_sTK sigmaTK_comp_sTK 4
          (globalGysinClass hTK_purity)) = 0 :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_extMain).globalGysinClass_omegaSigma_biEigen_restrict_A0 hTK_purity

end FptPurityGlobal

end


