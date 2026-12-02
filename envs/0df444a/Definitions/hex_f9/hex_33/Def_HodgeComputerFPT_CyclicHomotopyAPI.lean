-- Prove2me | Definitions.hex_f9.hex_33.Def_HodgeComputerFPT_CyclicHomotopyAPI
-- name    : HodgeComputerFPT_CyclicHomotopyAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:22:13.113826+00:00
-- url     : https://prove2.me/theorems/f933379f-31d8-55c6-95cd-9f745fa4b6b2
-- title:
--   HodgeComputer definitions: CyclicHomotopyAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_CyclicHomotopyAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptCyclicHomotopy.lean

import Definitions.hex_87.hex_20.Def_HodgeComputerFPT_Cyclic_GlobalAPI
import Theorems.hex_55.hex_3f.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cyclic_global_trace
import Theorems.hex_db.hex_4e.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cyclic_global_qi_main

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u

section FinalCyclicAPI

variable {K : Type u} [Field K] [CharZero K]
variable {H : MvPolynomial (Fin 4) K}
variable (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- Global algebraic trace `Tr_π : H^n_dR(T/K) →ₗ[K] H^n_dR(ℙ³/K)`. -/
def trPi (n : ℤ) :
    H_dR (sT K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ n →ₗ[K]
      H_dR (sP3 K) ⟨p3StdCover K⟩ n :=
  Classical.choose (HodgeComputer.FourPlusTwoResidual.Proof.cyclic_global_trace.{u}.exists_trPi hS ζ hζ) n

theorem trPi_comp_pullback (n : ℤ) :
    (trPi hS ζ hζ n).comp
        (H_dR_pullback (piTK_comp_sP3 K H hS.isHomog)
          ⟨tkStdCover K H hS.isHomog⟩ ⟨p3StdCover K⟩ n) = LinearMap.id :=
  (Classical.choose_spec (HodgeComputer.FourPlusTwoResidual.Proof.cyclic_global_trace.{u}.exists_trPi hS ζ hζ)).comp_pullback n

theorem trPi_comp_omega (n : ℤ) (x : H_dR (sT K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ n) :
    trPi hS ζ hζ n
        (H_dR_pullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
          ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ n x) =
      trPi hS ζ hζ n x :=
  (Classical.choose_spec (HodgeComputer.FourPlusTwoResidual.Proof.cyclic_global_trace.{u}.exists_trPi hS ζ hζ)).comp_omega n x

theorem trPi_comp_sigma (hσH : sigmaP3Poly K H = H) (n : ℤ)
    (x : H_dR (sT K H hS.isHomog) ⟨tkStdCover K H hS.isHomog⟩ n) :
    trPi hS ζ hζ n
        (H_dR_pullback (sigmaTK_comp_sT K H hS.isHomog hσH)
          ⟨tkStdCover K H hS.isHomog⟩ ⟨tkStdCover K H hS.isHomog⟩ n x) =
      H_dR_pullback (sigmaP3_comp_sP3 K) ⟨p3StdCover K⟩ ⟨p3StdCover K⟩ n (trPi hS ζ hζ n x) :=
  (Classical.choose_spec (HodgeComputer.FourPlusTwoResidual.Proof.cyclic_global_trace.{u}.exists_trPi hS ζ hζ)).comp_sigma hσH n x

/-- Main global quasi-isomorphism `H^n_dR(T/K)[ζ] ≃ₗ[K] H^n(Ω•(π⁻¹ U_H)[ζ])`. -/
def H_dR_cyclic_zeta_equiv_open (n : ℤ) :
    H_dR_cyclic_zeta hS.isHomog ζ hζ n ≃ₗ[K]
      (eigenComplex (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
        (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).H n :=
  Classical.choose (HodgeComputer.FourPlusTwoResidual.Proof.cyclic_global_qi_main.{u}.exists_H_dR_cyclic_zeta_equiv_open hS ζ hζ n)

theorem openTH_H_dR_equiv_comp_H_dR_cyclic_zeta_equiv_open (n : ℤ)
    (x : H_dR_cyclic_zeta hS.isHomog ζ hζ n) :
    openTH_H_dR_equiv hS n
        ((eigenIncl (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
          (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).mapH n
          (H_dR_cyclic_zeta_equiv_open hS ζ hζ n x)) =
      H_dR_pullback (sX := sTH hS.isHomog) (f := (openTH hS.isHomog).ι) rfl
        (openTHHasFinAffineCover hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n x.1 :=
  (Classical.choose_spec (HodgeComputer.FourPlusTwoResidual.Proof.cyclic_global_qi_main.{u}.exists_H_dR_cyclic_zeta_equiv_open hS ζ hζ n)).comp_eq x

theorem H_dR_cyclic_zeta_equiv_open_sigma (hσH : sigmaP3Poly K H = H) (n : ℤ)
    (x : H_dR_cyclic_zeta hS.isHomog ζ hζ n) :
    let σT := H_dR_pullback (sigmaTK_comp_sT K H hS.isHomog hσH)
      (tkHasFinAffineCover K H hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n
    let hσx : σT x.1 ∈ H_dR_cyclic_zeta hS.isHomog ζ hζ n :=
      HodgeComputer.FourPlusTwoResidual.Proof.cyclic_global_qi_main.{u}.mem_H_dR_eigen_of_comm (tkHasFinAffineCover K H hS.isHomog)
        (omegaTK_comp_sT K H hS.isHomog ζ hζ) (sigmaTK_comp_sT K H hS.isHomog hσH)
        (omegaTK_comm_sigmaTK K H hS.isHomog ζ hζ hσH) ζ n x.2
    (eigenIncl (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
      (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).mapH n
        (H_dR_cyclic_zeta_equiv_open hS ζ hζ n ⟨σT x.1, hσx⟩) =
      (deRhamComplexMap (sigmaOpenTHAlg hS hσH)).mapH n
        ((eigenIncl (deRhamComplex K (Sec (sT K H hS.isHomog) (openTH hS.isHomog)))
          (deRhamComplexMap (omegaOpenTHAlg hS ζ hζ)) ζ).mapH n
          (H_dR_cyclic_zeta_equiv_open hS ζ hζ n x)) := by
  intro σT hσx
  apply (openTH_H_dR_equiv hS n).injective
  rw [openTH_H_dR_equiv_comp_H_dR_cyclic_zeta_equiv_open hS ζ hζ n ⟨σT x.1, hσx⟩,
      ← HodgeComputer.FourPlusTwoResidual.Proof.cyclic_global_qi_main.{u}.openTH_H_dR_equiv_sigma hS hσH n,
      openTH_H_dR_equiv_comp_H_dR_cyclic_zeta_equiv_open hS ζ hζ n x]
  exact HodgeComputer.FourPlusTwoResidual.Proof.cyclic_global_qi_main.{u}.H_dR_pullback_comm_sq (sX := sTH hS.isHomog) (sY := sT K H hS.isHomog)
    (sZ := sTH hS.isHomog) (sW := sT K H hS.isHomog)
    rfl (sigmaTK_comp_sT K H hS.isHomog hσH) (sigmaTH_comp_sTH hS hσH) rfl
    (sigmaTH_comp_ι hS hσH).symm
    (openTHHasFinAffineCover hS.isHomog) (tkHasFinAffineCover K H hS.isHomog)
    (openTHHasFinAffineCover hS.isHomog) (tkHasFinAffineCover K H hS.isHomog) n x.1

end FinalCyclicAPI

end FptCyclicHomotopy


