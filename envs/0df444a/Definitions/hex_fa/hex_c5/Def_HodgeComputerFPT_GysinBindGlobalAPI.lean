-- Prove2me | Definitions.hex_fa.hex_c5.Def_HodgeComputerFPT_GysinBindGlobalAPI
-- name    : HodgeComputerFPT_GysinBindGlobalAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T19:39:18.106166+00:00
-- url     : https://prove2.me/theorems/fac54413-2490-5d8f-8773-a27b75af9d76
-- title:
--   HodgeComputer definitions: GysinBindGlobalAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindGlobalAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindGlobal.lean

import Definitions.hex_00.hex_f4.Def_HodgeComputerFPT_GysinBindGlobal_Class
import Theorems.hex_d1.hex_2d.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindGlobal_main

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open FptSymbols FptNormContactMap HodgeComputer.CechDeRham FptCech FptPurityBadLocus FptPurityGlobal
open FptGysinClass FptGysinBindChart FptGysinBindP3
open scoped TensorProduct

namespace FptGysinBindGlobal

theorem gammaGlob_biEigen_eigenvalues :
    H_dR_pullback idOmegaCxTKProdHom.hP hCxTK_cov hCxTK_cov 4 gammaGlob_biEigen =
        zeta3K • gammaGlob_biEigen ∧
      H_dR_pullback idSigmaCxTKProdHom.hP hCxTK_cov hCxTK_cov 4 gammaGlob_biEigen =
        (-1 : K) • gammaGlob_biEigen :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindGlobal_main.gammaGlob_biEigen_eigenvalues

theorem restrict_U1_kunnethPushforward_gammaGlob_biEigen_cup_omegaR (S : ArtSysR1)
    (hf : S.f = gensArtR1) (hd : S.d = degsArt4)
    (trFun : H_dR sTK ⟨tkCover4⟩ 6 → K)
    (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
    (htr_smul : ∀ (c : K) (x : H_dR sTK ⟨tkCover4⟩ 6), trFun (c • x) = c * trFun x)
    (htr_omega : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (H_dR_pullback omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y)
    (htr_sigma : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (H_dR_pullback sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y)
    (htr_pi : ∀ (e : Fin 4 →₀ ℕ) (he : ∑ j : Fin 4, e j = 4 * S.N - 4),
      trFun (H_dR_pullback piTK_comp_sP3 ⟨tkCover4⟩ ⟨p3StdCover⟩ 6 (stdEulerClass S.hN e he)) =
        if e = diagExpP3 S.N then 1 else 0) :
    applyPullbackP3 (f := curveU1.ι) (sY := sC) rfl ⟨curveU1Cover1⟩ ⟨curveCover2⟩ 1
        (kunnethPushforward16 prodDataCxTK ⟨curveCover2⟩ ⟨tkCover4⟩ hCxTK_cov
          trFun htr_add htr_smul
          (cup43 hCxTK_cov gammaGlob_biEigen
            (applyPullbackP3 prodDataCxTK.h₂ hCxTK_cov FptCechOmegaLift.hTK_cov 3 FptCechOmegaLift.omegaR_TK))) =
      (-(1 / 3 : K)) • r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindGlobal_main.restrict_U1_kunnethPushforward_gammaGlob_biEigen_cup_omegaR
    S hf hd trFun htr_add htr_smul htr_omega htr_sigma htr_pi

theorem kunnethProj13_gammaGlob_biEigen_ne_zero_of_r1OneForm_ne_zero (S : ArtSysR1)
    (hf : S.f = gensArtR1) (hd : S.d = degsArt4)
    (trFun : H_dR sTK ⟨tkCover4⟩ 6 → K)
    (htr_add : ∀ x y, trFun (x + y) = trFun x + trFun y)
    (htr_smul : ∀ (c : K) (x : H_dR sTK ⟨tkCover4⟩ 6), trFun (c • x) = c * trFun x)
    (htr_omega : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (H_dR_pullback omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y)
    (htr_sigma : ∀ y : H_dR sTK ⟨tkCover4⟩ 6,
      trFun (H_dR_pullback sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFun y)
    (htr_pi : ∀ (e : Fin 4 →₀ ℕ) (he : ∑ j : Fin 4, e j = 4 * S.N - 4),
      trFun (H_dR_pullback piTK_comp_sP3 ⟨tkCover4⟩ ⟨p3StdCover⟩ 6 (stdEulerClass S.hN e he)) =
        if e = diagExpP3 S.N then 1 else 0)
    (heta : r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N)) ≠ 0) :
    kunnethProj13 prodDataCxTK ⟨curveCover2⟩ ⟨tkCover4⟩ hCxTK_cov gammaGlob_biEigen ≠ 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindGlobal_main.kunnethProj13_gammaGlob_biEigen_ne_zero_of_r1OneForm_ne_zero
    S hf hd trFun htr_add htr_smul htr_omega htr_sigma htr_pi heta

theorem exists_nonzero_biEigen_res_A0_eq_zero
    (hne : kunnethProj13 prodDataCxTK ⟨curveCover2⟩ ⟨tkCover4⟩ hCxTK_cov gammaGlob_biEigen ≠ 0) :
    ∃ w : H_dR sTK ⟨tkCover4⟩ 3,
      w ≠ 0 ∧
      H_dR_pullback omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 3 w = zeta3K • w ∧
      H_dR_pullback sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 3 w = -w ∧
      H_dR_pullback (f := A0_open.ι) (sY := sTK) rfl hA0_cov ⟨tkCover4⟩ 3 w = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindGlobal_main.exists_nonzero_biEigen_res_A0_eq_zero hne

end FptGysinBindGlobal


