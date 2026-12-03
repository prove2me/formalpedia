-- Prove2me | Definitions.hex_25.hex_d0.Def_HodgeComputerFPT_ResidueLawAPI
-- name    : HodgeComputerFPT_ResidueLawAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:36:23.947775+00:00
-- url     : https://prove2.me/theorems/25d00df3-a640-58eb-99e2-18a928371786
-- title:
--   HodgeComputer definitions: ResidueLawAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_ResidueLawAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptResidueLaw.lean

import Definitions.hex_e9.hex_4f.Def_HodgeComputerFPT_ResidueLaw_KoszulAPI
import Definitions.hex_a3.hex_d1.Def_HodgeComputerFPT_ResidueLaw_ResP3
import Theorems.hex_2f.hex_dc.Thm_HodgeComputer_FourPlusTwoResidual_Proof_residueLaw_sigma_loc

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham FptCyclicHomotopy

namespace FptResidueLaw

universe u

theorem resP3_sigma (K : Type u) [Field K] [CharZero K] (x : H_dR (sP3 K) ⟨p3StdCover K⟩ 6) :
    resP3 K (H_dR_pullback (sigmaP3_comp_sP3 K) ⟨p3StdCover K⟩ ⟨p3StdCover K⟩ 6 x) = resP3 K x :=
  HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_sigma_loc.{u}.resP3_sigma K x

/-- **Global Algebraic Trace `trT : H^6_{dR}(T/K) →ₗ[K] K`** defined as `resP3 ∘ trPi`! -/
def trT {K : Type u} [Field K] [CharZero K] {H : MvPolynomial (Fin 4) K}
    (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    H_dR (sT K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ 6 →ₗ[K] K :=
  (resP3 K).comp (trPi hS ζ hζ 6)

theorem trT_comp_pullback {K : Type u} [Field K] [CharZero K] {H : MvPolynomial (Fin 4) K}
    (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : H_dR (sP3 K) ⟨p3StdCover K⟩ 6) :
    trT hS ζ hζ (H_dR_pullback (piTK_comp_sP3 K H hS.isHomog)
      ⟨tkStdCover K H hS.isHomog⟩ ⟨p3StdCover K⟩ 6 x) = resP3 K x := by
  change resP3 K (((trPi hS ζ hζ 6).comp
    (H_dR_pullback (piTK_comp_sP3 K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ ⟨p3StdCover K⟩ 6)) x) = _
  rw [trPi_comp_pullback, LinearMap.id_apply]

theorem trT_comp_omega {K : Type u} [Field K] [CharZero K] {H : MvPolynomial (Fin 4) K}
    (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : H_dR (sT K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ 6) :
    trT hS ζ hζ (H_dR_pullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
      ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ 6 x) = trT hS ζ hζ x := by
  change resP3 K (trPi hS ζ hζ 6 _) = resP3 K (trPi hS ζ hζ 6 x)
  rw [trPi_comp_omega]

theorem trT_comp_sigma {K : Type u} [Field K] [CharZero K] {H : MvPolynomial (Fin 4) K}
    (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (hσH : sigmaP3Poly K H = H)
    (x : H_dR (sT K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ 6) :
    trT hS ζ hζ (H_dR_pullback (sigmaTK_comp_sT K H hS.isHomog hσH)
      ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ 6 x) = trT hS ζ hζ x := by
  change resP3 K (trPi hS ζ hζ 6 _) = resP3 K (trPi hS ζ hζ 6 x)
  rw [trPi_comp_sigma, resP3_sigma]

lemma deRhamMap_projSecToLocAway_XiG_injective (K : Type u) [Field K] [CharZero K] (i : Fin 4)
    {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) (p : ℕ) :
    Function.Injective (deRhamMap (projSecToLocAway K (MvPolynomial.X i * G)) p) :=
  HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_sigma_loc.{u}.deRhamMap_projSecToLocAway_XiG_injective K i G hG p

end FptResidueLaw


