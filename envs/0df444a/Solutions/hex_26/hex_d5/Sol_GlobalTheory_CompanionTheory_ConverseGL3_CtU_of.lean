-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConverseGL3.CtU_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:22:07.497218+00:00
-- url     : https://prove2.me/submissions/b84909f4-49a8-49ea-8d40-9845e433c972

import Mathlib
import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_bc.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConverseTheoremConstantTerm
import Theorems.hex_91.hex_66.Thm_GlobalTheory_CompanionTheory_ConverseGL3_setIntegral_tsum_eq_zero
import Theorems.hex_11.hex_19.Thm_GlobalTheory_CompanionTheory_ConverseGL3_continuous_uni
import Theorems.hex_db.hex_fd.Thm_GlobalTheory_CompanionTheory_ConverseGL3_continuous_lowM
import Theorems.hex_3d.hex_fa.Thm_GlobalTheory_CompanionTheory_ConverseGL3_term_Y
import Theorems.hex_a4.hex_8d.Thm_P2M_GlobalTheory_CompanionTheory_ConverseGL3_term_Y__8804d99bf145
import Theorems.hex_c6.hex_0a.Thm_GroundTheory_Automorphic_FourierWhittaker_exists_isCompact_superset_vecDomain
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.GA
open GroundTheory.Automorphic.FourierWhittaker
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConverseGL3
local notation "A" => algebraMap ℚ 𝔸[ℚ]
attribute [local instance] GlobalTheory.CompanionTheory.ConverseGL3.countable_GL2
namespace GlobalTheory.CompanionTheory.ConverseGL3
theorem _root_.solution (h : MajU) (h2 : ContW) : CtU := by
  intro V hV W hW g
  have hc := h2 V hV W hW
  have hpsi := hV.psi W hW
  obtain ⟨C, hC, hDC⟩ := exists_isCompact_superset_vecDomain (K := ℚ) (ι := Fin 2)
  refine ⟨?_, ?_⟩
  · have hcont : Continuous fun y : Fin 2 → 𝔸[ℚ] => (uni 0 (y 0) (y 1) * g : G3) :=
      (continuous_uni (continuous_apply 0) (continuous_apply 1)).mul continuous_const
    obtain ⟨b, hb, hbd⟩ := h V hV W hW _ (hC.image hcont)
    exact setIntegral_tsum_eq_zero
      (F := fun q y => W (dia (e1 q.out) * (uni 0 (y 0) (y 1) * g)))
      (fun q => hc.comp (continuous_const.mul hcont)) hb
      (fun q y hy => hbd q _ ⟨y, hDC hy, rfl⟩) (fun q => term_Y hpsi q.out g)
  · have hcont : Continuous fun y : Fin 2 → 𝔸[ℚ] => (lowM (y 0) * uni 0 0 (y 1) * g : G3) :=
      ((continuous_lowM (continuous_apply 0)).mul
        (continuous_uni continuous_const (continuous_apply 1))).mul continuous_const
    obtain ⟨b, hb, hbd⟩ := h V hV W hW _ (hC.image hcont)
    exact setIntegral_tsum_eq_zero
      (F := fun q y => W (dia (e1 q.out) * (lowM (y 0) * uni 0 0 (y 1) * g)))
      (fun q => hc.comp (continuous_const.mul hcont)) hb
      (fun q y hy => hbd q _ ⟨y, hDC hy, rfl⟩) (fun q => term_Y' hc hpsi q.out g)
end GlobalTheory.CompanionTheory.ConverseGL3
