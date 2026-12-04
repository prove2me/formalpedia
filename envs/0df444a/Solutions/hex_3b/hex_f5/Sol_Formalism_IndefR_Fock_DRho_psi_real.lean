-- Prove2me | solution 1 for Formalism.IndefR.Fock.DRho.psi_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:34:43.364679+00:00
-- url     : https://prove2.me/submissions/423c1d2f-8b88-4536-82dd-8b2bb4447cac

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Theorems.hex_d5.hex_14.Thm_Formalism_IndefR_Fock_DRho_thC_incA
import Theorems.hex_53.hex_98.Thm_Formalism_IndefR_Fock_DRho_re_thC
import Theorems.hex_5c.hex_c1.Thm_Formalism_IndefR_Fock_DRho_psi_of_snd
import Theorems.hex_c9.hex_4a.Thm_Formalism_IndefR_Fock_DRho_thC_hO
import Theorems.hex_4b.hex_c9.Thm_Formalism_IndefR_Fock_DRho_finPart_hO
import Theorems.hex_11.hex_69.Thm_Formalism_IndefR_Fock_DRho_symplOH_eq_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix
open scoped TensorProduct ContDiff ComplexOrder ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DRho
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D)
namespace Formalism.IndefR.Fock.DRho
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) (a y : WO S T)
    (hy : ∀ i j, finPart D (y i j) = 0) :
    ψ (symplOH S T a y) = Complex.exp (-(Real.pi : ℂ) * Complex.I *
      ((∑ ρ, eR S T ρ (compAt (Eqv.thetaC D) ρ a) (compAt (Eqv.thetaC D) ρ y) : ℝ) : ℂ)) := by
  set w := incA D D.host.xi0 * hO S T a y with hw
  have hfw : finPart D w = 0 := by rw [hw, RingHom.map_mul, finPart_hO S T a y hy, mul_zero]
  rw [symplOH_eq_coord, psi_of_snd D hψ _ (fin_coord_zero D w hfw).1]
  congr 1
  have hρ : ∀ ρ, Eqv.thetaC D ρ (fstA D.host.F ((basR D (AF D.host.F)).repr w 0) ⊗ₜ[D.host.F] (1 : D.host.E)) =
      ((eR S T ρ (compAt (Eqv.thetaC D) ρ a) (compAt (Eqv.thetaC D) ρ y) / 2 : ℝ) : ℂ) := by
    intro ρ
    rw [Eqv.thetaC_tmul, map_one, mul_one, ← re_thC]
    congr 1
    rw [hw, (infPart D).map_mul, (Eqv.thetaC D ρ).map_mul, thC_incA, thC_hO, eR, eM]
    ring
  rw [Finset.sum_congr rfl fun ρ _ => hρ ρ, ← Complex.ofReal_sum, ← Finset.sum_div]
  push_cast
  ring
end Formalism.IndefR.Fock.DRho
