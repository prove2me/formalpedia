-- Prove2me | solution 1 for GlobalTheory.FiniteHermitian.hasOrthonormal_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:16:21.040897+00:00
-- url     : https://prove2.me/submissions/3ede0049-ee1c-4ed3-974e-a0b7e5a08a49

import Mathlib
import Definitions.hex_56.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthonormalBasisUnimodularHermitianLocalRi
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthonormalOfFinite
import Theorems.hex_97.hex_22.Thm_GlobalTheory_FiniteHermitian_isLocalRing_of_idempotent
import Theorems.hex_77.hex_13.Thm_GlobalTheory_FiniteHermitian_exists_of_split
import Theorems.hex_b9.hex_24.Thm_GlobalTheory_FiniteHermitian_exists_of_glue
import Theorems.hex_6c.hex_9c.Thm_GlobalTheory_FiniteHermitian_exists_mod_idempotent
import Theorems.hex_10.hex_b7.Thm_GlobalTheory_FiniteHermitian_card_quot_lt
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_Core_Rk_Exh_exists_orthonormal_of_isLocalRing
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.FiniteHermitian
namespace GlobalTheory.FiniteHermitian
theorem _root_.solution (k : ℕ) :
    ∀ (R : Type) [CommRing R] [Finite R], Nat.card R = k → HasOrthonormal R := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro R _ _ hk s hs hτ hn n Q hQ hu
    haveI hfin : ∀ I : Ideal R, Finite (R ⧸ I) := fun I =>
      Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := I))
    by_cases h1 : ∃ e : R, IsIdempotentElem e ∧ s e = e ∧ e ≠ 0 ∧ e ≠ 1
    · obtain ⟨e, he, hse, h0, h1⟩ := h1
      obtain ⟨A, hA⟩ := exists_mod_idempotent s hs hτ hn e he hse
        (ih _ (hk ▸ card_quot_lt e h0) _ rfl) Q hQ hu
      obtain ⟨B, hB⟩ := exists_mod_idempotent s hs hτ hn (1 - e) he.one_sub
        (by rw [map_sub, map_one, hse])
        (ih _ (hk ▸ card_quot_lt (1 - e) (sub_ne_zero.2 h1.symm)) _ rfl) Q hQ hu
      rw [sub_sub_cancel] at hB
      exact exists_of_glue s e he hse Q A B hA hB
    · have hfix : ∀ e : R, IsIdempotentElem e → s e = e → e = 0 ∨ e = 1 := by
        intro e he hse
        by_contra hc
        push Not at hc
        exact h1 ⟨e, he, hse, hc.1, hc.2⟩
      by_cases h2 : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1
      · rcases subsingleton_or_nontrivial R with hR | hR
        · exact ⟨1, Subsingleton.elim _ _⟩
        · haveI := isLocalRing_of_idempotent h2
          obtain ⟨a, ha⟩ :=
            GlobalTheory.Core.Rk.Exh.exists_orthonormal_of_isLocalRing R s hs hτ hn n Q hQ hu
          exact ⟨a.1, ha⟩
      · push Not at h2
        obtain ⟨e, he, h0, h1⟩ := h2
        have hee : e * e = e := he.eq
        have hff : s e * s e = s e := by rw [← map_mul, hee]
        have hz : e * s e = 0 := by
          rcases hfix (e * s e) (he.mul (he.map s)) (by rw [map_mul, hs, mul_comm]) with h | h
          · exact h
          · exact absurd (by linear_combination (1 - e) * h + s e * hee) h1
        have ho : e + s e = 1 := by
          rcases hfix (e + s e) (show (e + s e) * (e + s e) = e + s e by
            linear_combination hee + hff + 2 * hz) (by rw [map_add, hs, add_comm]) with h | h
          · exact absurd (by linear_combination e * h - hee - hz) h0
          · exact h
        exact exists_of_split s e he (by linear_combination ho) Q hQ hu
end GlobalTheory.FiniteHermitian
