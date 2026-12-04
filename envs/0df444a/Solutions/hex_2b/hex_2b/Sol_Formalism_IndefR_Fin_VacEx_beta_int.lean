-- Prove2me | solution 1 for Formalism.IndefR.Fin.VacEx.beta_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:08:08.171215+00:00
-- url     : https://prove2.me/submissions/94e9c89e-8aa4-4176-8266-986e04af2ff3

import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_82.hex_db.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_VacExA
import Theorems.hex_d2.hex_a5.Thm_Formalism_IndefR_Fin_VacEx_eDy_spec
import Theorems.hex_5b.hex_19.Thm_Formalism_IndefR_Fin_VacEx_eDy_of_not
import Theorems.hex_20.hex_b4.Thm_Formalism_IndefR_Fin_VacEx_placeIdem_mul
import Theorems.hex_4d.hex_e1.Thm_Formalism_IndefR_Fin_VacEx_dyadic_idempotent_mul_place_idempotent
import Theorems.hex_58.hex_d9.Thm_Formalism_IndefR_Fin_VacEx_half_mem_int
import Theorems.hex_5c.hex_2a.Thm_Formalism_IndefR_Fin_VacEx_two_halfE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 400000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.VacEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D)
variable {S T}
namespace Formalism.IndefR.Fin.VacEx
theorem _root_.solution (hdy : DyadIdem D) {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F} (hε : IsPlaceIdem D v ε) :
    finPart D (halfE D * (algebraMap (AF D.host.F) (AE D) ε * (1 + e2 D - cA D (e2 D)))) ∈ intAE D := by
  have hce : cA D (algebraMap (AF D.host.F) (AE D) ε) = algebraMap (AF D.host.F) (AE D) ε := PHeisTh.cA_algebraMap ε
  have h1 : algebraMap (AF D.host.F) (AE D) ε * (1 + e2 D - cA D (e2 D)) =
      algebraMap (AF D.host.F) (AE D) ε + eDy v - cA D (eDy v) := by
    rw [← dyadic_idempotent_mul_place_idempotent hdy hε, map_mul, hce]; ring
  rw [h1]
  by_cases h2 : (2 : 𝓞 D.host.F) ∈ v.asIdeal
  · obtain ⟨⟨hee, hec, -⟩, hint, ε', hε', hs⟩ := eDy_spec hdy v h2
    have hεε : ε' = ε := by
      have a := placeIdem_mul hε' hε
      have b := placeIdem_mul hε hε'
      rw [if_pos rfl] at a b
      rw [← a, mul_comm, b]
    subst hεε
    rw [← hs]
    have : halfE D * (eDy v + cA D (eDy v) + eDy v - cA D (eDy v)) = eDy (D := D) v := by
      have h2' : halfE D * 2 = 1 := by
        unfold halfE
        rw [← map_ofNat (algebraMap (AF D.host.F) (AE D)) 2, ← map_mul, mul_comm, two_halfE, map_one]
      calc halfE D * (eDy v + cA D (eDy v) + eDy v - cA D (eDy v)) = (halfE D * 2) * eDy v := by ring
        _ = eDy v := by rw [h2', one_mul]
    rw [this]; exact hint
  · rw [eDy_of_not v h2, add_zero, map_zero, sub_zero]
    unfold halfE
    rw [← map_mul]
    exact half_mem_int h2 hε
end Formalism.IndefR.Fin.VacEx
