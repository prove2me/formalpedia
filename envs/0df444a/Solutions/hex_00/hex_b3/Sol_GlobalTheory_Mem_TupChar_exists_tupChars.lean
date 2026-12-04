-- Prove2me | solution 1 for GlobalTheory.Mem.TupChar.exists_tupChars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:19:53.286962+00:00
-- url     : https://prove2.me/submissions/0bf294e1-95c7-449a-ad83-1edb7ceb37f8

import Mathlib
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationVacuumCosetVectorsGrid
import Definitions.hex_0e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpOfOrder
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoInfMulProd
import Definitions.hex_e1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTupChars
import Theorems.hex_c3.hex_0e.Thm_GlobalTheory_Mem_TupChar_chrEq_mul
import Theorems.hex_c8.hex_a8.Thm_GlobalTheory_Mem_TupChar_unramEverywhere
import Theorems.hex_58.hex_40.Thm_Formalism_HC_An_Induces_unique
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_7a.hex_2b.Thm_Formalism_L2_Host_HChar_isUnitary_of_order
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_8b.hex_0c.Thm_GlobalTheory_Chain_StepVac_hasInfExp_mul
import Theorems.hex_ee.hex_f0.Thm_GlobalTheory_Chain_StepVac_hasInfExp_of_order
import Theorems.hex_33.hex_b9.Thm_GlobalTheory_Chain_StepVac_hasInfQ_tau
import Theorems.hex_ae.hex_16.Thm_GlobalTheory_CharTransport_exists_chrEq
import Theorems.hex_85.hex_be.Thm_GlobalTheory_GridWeil_triv_base
import Theorems.hex_60.hex_3e.Thm_GlobalTheory_HeckeInfExp_hasInfExp_of_chrEq
import Theorems.hex_71.hex_1e.Thm_GlobalTheory_IdeleNormChar_existsUnique_isEta
import Theorems.hex_b7.hex_4c.Thm_GlobalTheory_IdemModTwo_SplitAt_unique
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_5c.hex_1c.Thm_GlobalTheory_Mem_Chr_HChar_isUnitary_of_order
import Theorems.hex_8b.hex_c6.Thm_GlobalTheory_Mem_Chr_IsDelta_unitary
import Theorems.hex_c5.hex_06.Thm_GlobalTheory_Mem_EtaTilde_isEta_res
import Theorems.hex_1f.hex_63.Thm_GlobalTheory_Mem_Th_isHC_one
import Theorems.hex_52.hex_e5.Thm_GlobalTheory_Member_exists_isInfFam_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TupChar
namespace GlobalTheory.Mem.TupChar
theorem _root_.solution : ∀ (D : D7) (C : Formalism.L2.Host.CharFrame D) (xi : D.what₂.Tup → Formalism.L2.Host.HChar D.host.E), (∀ μ, ∃ n : ℕ, 0 < n ∧ (xi μ).OrderDvd n) → (∀ μ, (xi μ).TrivOn D.host.F) → ∃ (chr : D.what₂.Tup → ℕ → IdC D) (eta : IdC D), (∀ μ j, IsHC D (chr μ j)) ∧ (∀ μ (j : Fin D.R.m) τ, HasInfExp D (chr μ (j.1 + 1)) τ (-(D.hc τ).e j)) ∧ (∀ μ j, 1 ≤ j → j ≤ D.R.m → ResEta D (chr μ j) 0) ∧ IsHeckeChar D eta ∧ (∀ τ, HasInfExp D eta τ (1 / 2)) ∧ ResEta D eta 1 ∧ UnramEverywhere D eta ∧ (∀ μ (j : Fin D.R.m), Formalism.IndefR.Links.ChrEq (chr μ (j.1 + 1)) (C.mu0 j * xi μ)) ∧ Formalism.IndefR.Links.ChrEq eta C.eta := by
  intro D C xi hfin htriv
  classical
  choose n hn ho using hfin
  choose m hm using fun j => GlobalTheory.CharTransport.exists_chrEq D (C.mu0 j) (C.isMu0 j).unitary
  choose x hx using fun μ => GlobalTheory.CharTransport.exists_chrEq D (xi μ) (Formalism.L2.Host.HChar.isUnitary_of_order (hn μ) (ho μ))
  obtain ⟨η, hη⟩ := GlobalTheory.CharTransport.exists_chrEq D C.eta C.isEta.unitary
  obtain ⟨θ, hθ⟩ := GlobalTheory.Member.exists_isInfFam_family D
  have hres := GlobalTheory.Mem.EtaTilde.isEta_res D η C.eta hη C.isEta
  have hexp : ∀ μ (j : Fin D.R.m) τ, HasInfExp D (m j * x μ) τ (-(D.hc τ).e j) := fun μ j τ => by
    have := GlobalTheory.Chain.StepVac.hasInfExp_mul (GlobalTheory.HeckeInfExp.hasInfExp_of_chrEq D _ _ _ (hm j)
      (GlobalTheory.Chain.StepVac.hasInfQ_tau (C.isMu0 j).inf) τ)
      (GlobalTheory.Chain.StepVac.hasInfExp_of_order hθ (hx μ) (hn μ) (ho μ) τ)
    rwa [add_zero, Formalism.L2.Host.eExp, Equiv.symm_apply_apply] at this
  let chr : D.what₂.Tup → ℕ → IdC D := fun μ j =>
    if h : 1 ≤ j ∧ j ≤ D.R.m then m ⟨j - 1, by omega⟩ * x μ else 1
  have hchr : ∀ μ (j : Fin D.R.m), chr μ (j.1 + 1) = m j * x μ := fun μ j =>
    dif_pos (⟨Nat.le_add_left _ _, j.2⟩ : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ D.R.m)
  refine ⟨chr, η, fun μ j => ?_, fun μ j τ => hchr μ j ▸ hexp μ j τ, fun μ j h1 h2 => ?_, hη.1, fun τ => ?_,
    ⟨⟨_, hres⟩, fun η' h' a => ?_⟩, unramEverywhere hη C.isEta.unr, fun μ j => hchr μ j ▸ chrEq_mul (hm j) (hx μ), hη⟩
  · by_cases h : 1 ≤ j ∧ j ≤ D.R.m
    · rw [show chr μ j = _ from dif_pos h]
      exact ⟨(chrEq_mul (hm _) (hx μ)).1, fun τ => ⟨_, hexp μ _ τ⟩⟩
    · rw [show chr μ j = _ from dif_neg h]
      exact isHC_one D
  · rw [show chr μ j = _ from dif_pos ⟨h1, h2⟩]
    refine ⟨⟨_, hres⟩, fun η' _ a => ?_⟩
    rw [pow_zero, MonoidHom.mul_apply, GlobalTheory.GridWeil.triv_base (hm _) (C.isMu0 _).triv a,
      GlobalTheory.GridWeil.triv_base (hx μ) (htriv μ) a, mul_one]
  · exact GlobalTheory.HeckeInfExp.hasInfExp_of_chrEq D _ _ _ hη
      (GlobalTheory.Chain.StepVac.hasInfQ_tau (a := fun _ => 1 / 2) ⟨_, fun _ => by norm_num, C.isEta.inf⟩) τ
  · rw [(GlobalTheory.IdeleNormChar.existsUnique_isEta D).unique h' hres, pow_one, MonoidHom.comp_apply]
end GlobalTheory.Mem.TupChar
