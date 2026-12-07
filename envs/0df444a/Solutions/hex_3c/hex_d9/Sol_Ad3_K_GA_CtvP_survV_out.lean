-- Prove2me | solution 1 for Ad3.K.GA.CtvP.survV_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:15:47.522633+00:00
-- url     : https://prove2.me/submissions/6d890f39-05b7-4bd5-83fa-0bb9a03a1a3e

import Definitions.hex_05.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_HeisenbergLowerCommuteMiddle
import Definitions.hex_e3.hex_d5.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_InverseLowerLeftNeZero
import Theorems.hex_61.hex_00.Thm_Ad3_K_GA_CtvP_inv_upper
import Theorems.hex_c4.hex_87.Thm_Ad3_K_GA_CtvP_gV_out

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing Classical
open Ad3 Ad3.K Ad3.K.GA Ad3.K.GA.CtvP
variable {K : Type} [Field K] [NumberField K]
open Ad3.K.GA.unipotentTranslateContinuity
local notation "𝔞" => algebraMap K 𝔸[K]
variable {ξ : Fin 2 → K} (hξ0 : ξ 0 ≠ 0) (hξ1 : ξ 1 ≠ 0)
namespace Ad3.K.GA.CtvP
theorem _root_.solution :
    (Quotient.mk _ (gV hξ0 hξ1) : NQ K).out.val 1 0 = 0 ∧
      ((Quotient.mk _ (gV hξ0 hξ1) : NQ K).out⁻¹).val 0 0 = ξ 0 ∧
      (Quotient.mk _ (gV hξ0 hξ1) : NQ K).out.val 0 0 /
        (Quotient.mk _ (gV hξ0 hξ1) : NQ K).out.val 1 1 = ξ 1 := by
  obtain ⟨h10, h00, h11⟩ := gV_out hξ0 hξ1
  refine ⟨h10, ?_, ?_⟩
  · have e := (inv_upper _ h10).2
    rw [h00] at e
    exact (mul_inv_eq_one₀ hξ0).1 e
  · rw [h00, h11]
    field_simp
end Ad3.K.GA.CtvP
