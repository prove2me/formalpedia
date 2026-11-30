-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_ProjectivePlaneOverRationals_proof_fafe32d3662b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:44.963268+00:00
-- url     : https://prove2.me/submissions/32b830c5-7f53-42a0-b18c-8e649cbc0896

import Mathlib
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
import Theorems.hex_87.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_comap_extC_2984c1ec4fc9
import Theorems.hex_94.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_sC_not_mem_a5e61ceac2f8
import Theorems.hex_27.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isMultiHomog_sC_dc1315169f25
import Theorems.hex_73.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isProjVar_of_mem_minimalPrimes_c1e13f50ad6f
import Theorems.hex_f4.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isLocSmooth_anti_7972bfb953ca
import Theorems.hex_6f.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_comps_descend_ec0e6b41a67c
import Theorems.hex_dc.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_sum_components_1a93de937e05
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiHomogIdeal IsMultiProjPrime)
noncomputable section
open BaseChange
namespace GroundTheory.Heights₂.Heights.Inter
namespace ProjectivePlaneOverRationals
theorem _root_.solution (hPL2 : ProjectiveLineTwo.Statement) (hBCM : BCMult.Statement) : ProjectivePlaneOverRationals.Statement := by
  intro K _ _ ι _ P0 e L A A' s s' hP hResZ hResW hResW' hL hA hA' hAs hAs' hnc
  obtain ⟨a, hAa, hs, hsP⟩ := hAs
  obtain ⟨a', hAa', hs', hs'P⟩ := hAs'
  have := hP.1.isPrime
  have hM : (extC P0).minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ _
  have key : ∑ᶠ Z ∈ (extC P0).minimalPrimes,
      ((∑ᶠ Wa ∈ comps Z (sC s), (NumbersDVR.divCycle Z (sC s) Wa : ℝ) *
          zInt Wa e (fun j => logH (L j)) (secNorm A' (sC s'))) +
        zInt Z (e + 1) (Fin.cons (logH A') fun j => logH (L j)) (secNorm A (sC s))) =
      ∑ᶠ Z ∈ (extC P0).minimalPrimes,
      ((∑ᶠ Wa ∈ comps Z (sC s'), (NumbersDVR.divCycle Z (sC s') Wa : ℝ) *
          zInt Wa e (fun j => logH (L j)) (secNorm A (sC s))) +
        zInt Z (e + 1) (Fin.cons (logH A) fun j => logH (L j)) (secNorm A' (sC s'))) := by
    refine finsum_mem_congr rfl fun Z hZ => ?_
    exact hPL2 K ι Z e L A A' (sC s) (sC s') (isProjVar_of_mem_minimalPrimes hP hZ) (hResZ Z hZ)
      (fun Wa hWa => hResW _ (comps_descend hP hsP hZ hWa).1 Wa (comps_descend hP hsP hZ hWa).2)
      (fun Wa hWa => hResW' _ (comps_descend hP hs'P hZ hWa).1 Wa (comps_descend hP hs'P hZ hWa).2)
      (fun j => isLocSmooth_anti hZ.1.2 (hL j)) (isLocSmooth_anti hZ.1.2 hA)
      (isLocSmooth_anti hZ.1.2 hA')
      ⟨a, hAa, isMultiHomog_sC hs, sC_not_mem (comap_extC hZ) hsP⟩
      ⟨a', hAa', isMultiHomog_sC hs', sC_not_mem (comap_extC hZ) hs'P⟩
      fun Wa h1 h2 => hnc _ (comps_descend hP hsP hZ h1).1 (comps_descend hP hs'P hZ h2).1
  rw [finsum_mem_add_distrib hM, finsum_mem_add_distrib hM,
    sum_components hP hsP (fun W hW Wa hWa => hBCM K ι P0 e s a W Wa hP hs hsP hW hWa)
      (fun Wa => zInt Wa e (fun j => logH (L j)) (secNorm A' (sC s'))),
    sum_components hP hs'P (fun W hW Wa hWa => hBCM K ι P0 e s' a' W Wa hP hs' hs'P hW hWa)
      (fun Wa => zInt Wa e (fun j => logH (L j)) (secNorm A (sC s)))] at key
  unfold zIntQ
  exact key
end ProjectivePlaneOverRationals
end GroundTheory.Heights₂.Heights.Inter
