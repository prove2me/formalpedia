-- Prove2me | solution 1 for Formalism.IndefR.Fin.idem_class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:14:20.964356+00:00
-- url     : https://prove2.me/submissions/6b108108-18c7-493e-b2d9-719f3561b580

import Definitions.hex_d4.hex_42.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSum
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Theorems.hex_27.hex_8f.Thm_Formalism_IndefR_Fin_cA_cA
import Theorems.hex_06.hex_2c.Thm_Formalism_IndefR_Fin_cA_phiE
import Theorems.hex_4f.hex_2b.Thm_Formalism_IndefR_Fin_compV_phiE
import Theorems.hex_b9.hex_ac.Thm_Formalism_IndefR_Fin_phiE_zero
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 800000
namespace Formalism.IndefR.Fin
theorem _root_.solution (P : HeightOneSpectrum (𝓞 D.host.E)) (hP : ¬ Lev.IsConjPl (D := D) P P)
    (e₀ : AE D) (ι : D.host.E →ₐ[D.host.F] (belowPl P).adicCompletion D.host.F)
    (hs₀ : e₀ + cA D e₀ = phiE (belowPl P) 1)
    (hz : ∀ z : AE D, z * e₀ = e₀ * phiE (belowPl P) (compV (belowPl P) ι (finPart D z)))
    (hκ : compV (belowPl P) ι (finPart D e₀) = 1) (he₀ : e₀ * e₀ = e₀) (hc₀ : e₀ * cA D e₀ = 0)
    (e : AE D) (h1 : e * e = e) (h2 : e * cA D e = 0) (h3 : e + cA D e = phiE (belowPl P) 1) :
    e = e₀ ∨ e = cA D e₀ := by
  have hκφ : compV (belowPl P) ι (finPart D (phiE (belowPl P) 1)) = 1 := compV_phiE (belowPl P) ι 1
  have hsum : compV (belowPl P) ι (finPart D e) + compV (belowPl P) ι (finPart D (cA D e)) = 1 := by
    rw [← map_add, ← map_add, h3, hκφ]
  have hidem : compV (belowPl P) ι (finPart D e) * compV (belowPl P) ι (finPart D e) =
      compV (belowPl P) ι (finPart D e) := by rw [← map_mul, ← map_mul, h1]
  have heps : e * phiE (belowPl P) 1 = e := by rw [← h3, mul_add, h1, h2, add_zero]
  have heps₀ : e₀ * phiE (belowPl P) 1 = e₀ := by rw [← hs₀, mul_add, he₀, hc₀, add_zero]
  have hceps₀ : cA D e₀ * phiE (belowPl P) 1 = cA D e₀ := by
    have := congrArg (cA D) heps₀; rwa [map_mul, cA_phiE] at this
  have hA := hz e
  have hB : e * cA D e₀ = cA D e₀ * phiE (belowPl P) (compV (belowPl P) ι (finPart D (cA D e))) := by
    have := congrArg (cA D) (hz (cA D e))
    rwa [map_mul, map_mul, cA_cA, cA_phiE] at this
  have hdec : e = e₀ * phiE (belowPl P) (compV (belowPl P) ι (finPart D e)) +
      cA D e₀ * phiE (belowPl P) (compV (belowPl P) ι (finPart D (cA D e))) := by
    linear_combination hA + hB - e * hs₀ - heps
  have hq : compV (belowPl P) ι (finPart D e) * (compV (belowPl P) ι (finPart D e) - 1) = 0 := by
    linear_combination hidem
  rcases mul_eq_zero.1 hq with h0 | h1''
  · right
    have hc1 : compV (belowPl P) ι (finPart D (cA D e)) = 1 := by rw [h0, zero_add] at hsum; exact hsum
    rw [hdec, h0, hc1, phiE_zero, mul_zero, zero_add, hceps₀]
  · left
    have h1' : compV (belowPl P) ι (finPart D e) = 1 := by linear_combination h1''
    have hc0 : compV (belowPl P) ι (finPart D (cA D e)) = 0 := by rw [h1'] at hsum; linear_combination hsum
    rw [hdec, h1', hc0, phiE_zero, mul_zero, add_zero, heps₀]
end Formalism.IndefR.Fin
