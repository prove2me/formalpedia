-- Prove2me | Definitions.hex_00.hex_f4.Def_HodgeComputerFPT_GysinBindGlobal_Class
-- name    : HodgeComputerFPT_GysinBindGlobal_Class
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T19:05:03.457159+00:00
-- url     : https://prove2.me/theorems/00f4b5f1-0589-59c3-adb9-2abbaefe0cb5
-- title:
--   HodgeComputer definitions: GysinBindGlobal Class
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindGlobal_Class` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindGlobal.lean

import Definitions.hex_2e.hex_1d.Def_HodgeComputerFPT_GysinBindGlobal_Core
import Definitions.hex_9c.hex_3f.Def_HodgeComputerFPT_CechOmegaLiftAPI
import Theorems.hex_ed.hex_73.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindGlobal_purity

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open FptSymbols FptNormContactMap HodgeComputer.CechDeRham FptCech FptPurityBadLocus FptPurityGlobal
open FptGysinClass FptGysinBindChart FptGysinBindP3
open scoped TensorProduct

namespace FptGysinBindGlobal

/-- Unconditional threefold de Rham purity on `T_K \ U_{FG}` below degree `4`. -/
theorem hTK_purity :
    ∀ q : ℤ, q < 4 →
      Subsingleton (H_dR_support (j := U_FG_open.ι) (sX := sTK) rfl ⟨tkCover4⟩ hU_FG_cov q) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindGlobal_purity.hTK_purity

/-- Unconditional global algebraic de Rham Gysin class `γ_glob ∈ H⁴_{dR}(C ×_K T_K / K)`. -/
def gammaGlob : H_dR sCxTK hCxTK_cov 4 :=
  globalGysinClass hTK_purity

/-- Unconditional `(ζ₃, -1)` bi-eigenprojection `γ_{glob, ζ₃, -} ∈ H⁴_{dR}(C ×_K T_K / K)`. -/
def gammaGlob_biEigen : H_dR sCxTK hCxTK_cov 4 :=
  biEigenProj omegaTK sigmaTK omegaTK_comp_sTK sigmaTK_comp_sTK 4 gammaGlob

/-- The bi-eigenprojected global class vanishes upon restriction to `C ×_K A₀`. -/
theorem gammaGlob_biEigen_restrict_A0 :
    H_dR_pullback (f := (prodDataCxTK.π₂ ⁻¹ᵁ A0_open).ι) (sY := sCxTK) rfl hCxA0_cov hCxTK_cov 4
        gammaGlob_biEigen = 0 :=
  globalGysinClass_omegaSigma_biEigen_restrict_A0 hTK_purity

structure GysinBindGlobalMainBundle : Prop where
  gammaGlob_biEigen_eigenvalues :
    H_dR_pullback idOmegaCxTKProdHom.hP hCxTK_cov hCxTK_cov 4 gammaGlob_biEigen =
        zeta3K • gammaGlob_biEigen ∧
      H_dR_pullback idSigmaCxTKProdHom.hP hCxTK_cov hCxTK_cov 4 gammaGlob_biEigen =
        (-1 : K) • gammaGlob_biEigen
  restrict_U1_kunnethPushforward_gammaGlob_biEigen_cup_omegaR :
    ∀ (S : ArtSysR1), S.f = gensArtR1 → S.d = degsArt4 →
      ∀ (trFun : H_dR sTK ⟨tkCover4⟩ 6 → K)
        (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
        (htr_smul : ∀ (c : K) (x : H_dR sTK ⟨tkCover4⟩ 6), trFun (c • x) = c * trFun x),
      (∀ y : H_dR sTK ⟨tkCover4⟩ 6,
        trFun (H_dR_pullback omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y) →
      (∀ y : H_dR sTK ⟨tkCover4⟩ 6,
        trFun (H_dR_pullback sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y) →
      (∀ (e : Fin 4 →₀ ℕ) (he : ∑ j : Fin 4, e j = 4 * S.N - 4),
        trFun (H_dR_pullback piTK_comp_sP3 ⟨tkCover4⟩ ⟨p3StdCover⟩ 6 (stdEulerClass S.hN e he)) =
          if e = diagExpP3 S.N then 1 else 0) →
      applyPullbackP3 (f := curveU1.ι) (sY := sC) rfl ⟨curveU1Cover1⟩ ⟨curveCover2⟩ 1
          (kunnethPushforward16 prodDataCxTK ⟨curveCover2⟩ ⟨tkCover4⟩ hCxTK_cov
            trFun htr_add htr_smul
            (cup43 hCxTK_cov gammaGlob_biEigen
              (applyPullbackP3 prodDataCxTK.h₂ hCxTK_cov FptCechOmegaLift.hTK_cov 3 FptCechOmegaLift.omegaR_TK))) =
        (-(1 / 3 : K)) • r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N))
  kunnethProj13_gammaGlob_biEigen_ne_zero_of_r1OneForm_ne_zero :
    ∀ (S : ArtSysR1), S.f = gensArtR1 → S.d = degsArt4 →
      ∀ (trFun : H_dR sTK ⟨tkCover4⟩ 6 → K),
        (∀ x y, trFun (x + y) = trFun x + trFun y) →
        (∀ (c : K) (x : H_dR sTK ⟨tkCover4⟩ 6), trFun (c • x) = c * trFun x) →
      (∀ y : H_dR sTK ⟨tkCover4⟩ 6,
        trFun (H_dR_pullback omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y) →
      (∀ y : H_dR sTK ⟨tkCover4⟩ 6,
        trFun (H_dR_pullback sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y) →
      (∀ (e : Fin 4 →₀ ℕ) (he : ∑ j : Fin 4, e j = 4 * S.N - 4),
        trFun (H_dR_pullback piTK_comp_sP3 ⟨tkCover4⟩ ⟨p3StdCover⟩ 6 (stdEulerClass S.hN e he)) =
          if e = diagExpP3 S.N then 1 else 0) →
      r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N)) ≠ 0 →
      kunnethProj13 prodDataCxTK ⟨curveCover2⟩ ⟨tkCover4⟩ hCxTK_cov gammaGlob_biEigen ≠ 0
  exists_nonzero_biEigen_res_A0_eq_zero :
    kunnethProj13 prodDataCxTK ⟨curveCover2⟩ ⟨tkCover4⟩ hCxTK_cov gammaGlob_biEigen ≠ 0 →
    ∃ w : H_dR sTK ⟨tkCover4⟩ 3,
      w ≠ 0 ∧
      H_dR_pullback omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 3 w = zeta3K • w ∧
      H_dR_pullback sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 3 w = -w ∧
      H_dR_pullback (f := A0_open.ι) (sY := sTK) rfl hA0_cov ⟨tkCover4⟩ 3 w = 0

end FptGysinBindGlobal


