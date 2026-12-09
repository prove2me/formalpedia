-- Prove2me | solution 1 for GlobalTheory.UnipKill.pow_mem_of_isUStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T20:41:45.05377+00:00
-- url     : https://prove2.me/submissions/dd337ca4-b9b0-4c79-a17b-cb799da8a2e4

import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_11.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowMemArithmeticSubgroupOfStabilizer
import Theorems.hex_52.hex_9b.Thm_GlobalTheory_UnipKill_isUStab_pow
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipKill
open ReciprocityTheory.ChartRestriction.G.FD NumberField
namespace GlobalTheory.UnipKill
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
    (X : Data E N) (g : GL (Fin N) E), IsUStab X.Gm X.Λ g → ∃ k : ℕ, 0 < k ∧ g ^ k ∈ X.Γ := by
  intro E _ _ _ N X g hg
  obtain ⟨S, hS⟩ := X.Γ_index
  have h : ∀ n : ℕ, ∃ s : S, (s : GL (Fin N) E)⁻¹ * g ^ n ∈ X.Γ := fun n => by
    obtain ⟨s, hs, hmem⟩ := hS _ (isUStab_pow hg n)
    exact ⟨⟨s, hs⟩, hmem⟩
  choose f hf using h
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite f
  have key : ∀ a b : ℕ, a < b → f a = f b → ∃ k : ℕ, 0 < k ∧ g ^ k ∈ X.Γ := by
    intro a b hlt hf'
    refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
    have h1 := X.Γ.mul_mem (X.Γ.inv_mem (hf a)) (hf b)
    rw [hf'] at h1
    have : ((f b : GL (Fin N) E)⁻¹ * g ^ a)⁻¹ * ((f b : GL (Fin N) E)⁻¹ * g ^ b) = g ^ (b - a) := by
      rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc (f b : GL (Fin N) E), mul_inv_cancel,
        one_mul, ← Nat.add_sub_cancel' hlt.le, pow_add, ← mul_assoc, inv_mul_cancel, one_mul,
        Nat.add_sub_cancel_left]
    rwa [this] at h1
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h hfab
  · exact key b a h hfab.symm
end GlobalTheory.UnipKill
