-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSZeta.integrand_theta_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:03:31.300263+00:00
-- url     : https://prove2.me/submissions/8f294d63-0349-4c01-a4c6-f4b86cf00d42

import Mathlib
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Definitions.hex_50.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralFunctionalEquation
import Theorems.hex_0d.hex_96.Thm_GlobalTheory_CompanionTheory_RSZeta_Aut_inv2
import Theorems.hex_69.hex_ed.Thm_GlobalTheory_CompanionTheory_RSZeta_Dt_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSZeta
namespace GlobalTheory.CompanionTheory.RSZeta
theorem _root_.solution {H : G2 → ℂ} {Φ Φ' : (Fin 2 → 𝔸[ℚ]) → ℂ} (c : HeckeCharacter ℚ) (s : ℂ) (g : G2)
    (hth : th Φ g + Φ 0 = (((Dt g)⁻¹ : ℝ) : ℂ) * (th Φ' (inv2 g) + Φ' 0)) :
    H g * cdet c g * ((Dt g : ℝ) : ℂ) ^ s * th Φ g =
      H g * cdet c g * ((Dt g : ℝ) : ℂ) ^ (s - 1) * th Φ' (inv2 g)
        + Φ' 0 * (H g * cdet c g * ((Dt g : ℝ) : ℂ) ^ (s - 1))
        - Φ 0 * (H g * cdet c g * ((Dt g : ℝ) : ℂ) ^ s) := by
  have hD := Dt_ne g
  have hp : ((Dt g : ℝ) : ℂ) ^ (s - 1) = ((Dt g : ℝ) : ℂ) ^ s * (((Dt g)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.cpow_sub _ _ hD, Complex.cpow_one, Complex.ofReal_inv, div_eq_mul_inv]
  have ht : th Φ g = (((Dt g)⁻¹ : ℝ) : ℂ) * (th Φ' (inv2 g) + Φ' 0) - Φ 0 := by
    rw [← hth]; ring
  rw [hp, ht]; ring
end GlobalTheory.CompanionTheory.RSZeta
