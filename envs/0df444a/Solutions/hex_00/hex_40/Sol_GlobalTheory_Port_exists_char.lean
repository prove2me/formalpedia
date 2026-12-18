-- Prove2me | solution 1 for GlobalTheory.Port.exists_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T23:26:10.046319+00:00
-- url     : https://prove2.me/submissions/7e1a41ef-20ed-4360-bfdd-055a7f04bd7c

import Mathlib
import Definitions.hex_c3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MemberChainFormsLevelPrimeEqMember
import Definitions.hex_47.hex_9d.Def_Formalism_LocalToGlobal_HermitianForms_DefsGH
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_b5.hex_89.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FinIdx
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ChiFinOfGlevH
import Theorems.hex_be.hex_3d.Thm_GlobalTheory_Port_unit_of_root
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cc.hex_2b.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_mul
import Theorems.hex_79.hex_49.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_one
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c7.hex_f3.Thm_Formalism_MainNotions_PairMembershipBlocks_val_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Port
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChartsLv
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Port
theorem _root_.solution {G₀ LL O K : Type} [Group G₀] [Field LL] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [IsFractionRing O K] (emb : LL →+* ℂ) (e : LL →+* K) (χ : G₀ →* ℂˣ) (hrat : ∀ a, ∃ r : LL, emb r = (χ a : ℂ))
    (hfin : ∃ n : ℕ, 0 < n ∧ ∀ a, χ a ^ n = 1) :
    ∃ ψ : G₀ →* Oˣ, ∀ a (r : LL), emb r = (χ a : ℂ) → algebraMap O K (ψ a : O) * e r = 1 := by
  have ex : ∀ a : G₀, ∃ o : Oˣ, ∀ r : LL, emb r = (χ a : ℂ) → algebraMap O K (o : O) * e r = 1 := by
    intro a
    obtain ⟨r, hr⟩ := hrat a
    obtain ⟨n, hn, hc⟩ := hfin
    have hrn : r ^ n = 1 := emb.injective (by
      rw [map_pow, hr, map_one, ← Units.val_pow_eq_pow_val, hc, Units.val_one])
    obtain ⟨o, ho⟩ := unit_of_root (O := O) (e r) n hn (by rw [← map_pow, hrn, map_one])
    exact ⟨o, fun r' hr' => by rw [emb.injective (hr'.trans hr.symm)]; exact ho⟩
  choose f hf using ex
  refine ⟨MonoidHom.mk' f ?_, fun a r hr => hf a r hr⟩
  intro a b
  obtain ⟨ra, hra⟩ := hrat a
  obtain ⟨rb, hrb⟩ := hrat b
  have h1 := hf (a * b) (ra * rb) (by rw [map_mul, hra, hrb, map_mul, Units.val_mul])
  have h2 := hf a ra hra
  have h3 := hf b rb hrb
  have h4 : algebraMap O K ((f a * f b : Oˣ) : O) * e (ra * rb) = 1 := by
    rw [Units.val_mul, map_mul, map_mul]
    calc _ = (algebraMap O K (f a : O) * e ra) * (algebraMap O K (f b : O) * e rb) := by ring
      _ = 1 := by rw [h2, h3, one_mul]
  have hne : e (ra * rb) ≠ 0 := fun h0 => by rw [h0, mul_zero] at h1; exact zero_ne_one h1
  exact Units.ext (IsFractionRing.injective O K (mul_right_cancel₀ hne (h1.trans h4.symm)))
end GlobalTheory.Port
