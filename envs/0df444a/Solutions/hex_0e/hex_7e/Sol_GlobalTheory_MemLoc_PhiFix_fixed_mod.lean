-- Prove2me | solution 1 for GlobalTheory.MemLoc.PhiFix.fixed_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:05:06.899708+00:00
-- url     : https://prove2.me/submissions/a5d832ab-e768-4b8b-99fe-d71184d57ed9

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_7b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsBdRPlusSectionOfTheta
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_97.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFixedEqPadicInt
import Theorems.hex_13.hex_7e.Thm_GlobalTheory_MemLoc_PhiFix_pow_eq_mul
import Theorems.hex_b1.hex_c1.Thm_GlobalTheory_MemLoc_PhiFix_phi_mod
import Theorems.hex_4a.hex_f3.Thm_GlobalTheory_MemLoc_PhiFix_thetaP_mem
import Theorems.hex_42.hex_f3.Thm_GlobalTheory_MemLoc_PhiFix_exists_int_nilpotent
import Theorems.hex_fe.hex_53.Thm_GlobalTheory_MemLoc_PhiFix_add_int_eq_zero
import Theorems.hex_f9.hex_0a.Thm_GlobalTheory_MemLoc_PhiFix_acrisFrobeniusRingHom_algebraMap_envelope
import Theorems.hex_9f.hex_83.Thm_GlobalTheory_MemLoc_PhiFix_alg_eq
import Theorems.hex_d7.hex_03.Thm_GlobalTheory_MemLoc_PhiFix_phiA_alg
import Theorems.hex_90.hex_38.Thm_GlobalTheory_CrisMaps_phiA_extends
import Theorems.hex_db.hex_fb.Thm_GlobalTheory_MemLoc_acris_basic
import Theorems.hex_2a.hex_88.Thm_GlobalTheory_RingBasics_frob_lift
import Theorems.hex_c2.hex_b5.Thm_P2M_GlobalTheory_MemLoc_SecEx___surjective_068d5f829173
import Theorems.hex_d0.hex_e8.Thm_P2M_GlobalTheory_MemLoc_SecEx_fontaineTheta_algebraMap__55fa5165a750
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_d3.hex_42.Thm_WittFrobeniusLift_Bridge_RingBasics_frob_lift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.PhiFix
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.MemLoc.PhiFix
theorem _root_.solution (x : Per.Acris l) (hx : phiA l x = x) : ∃ c : ℤ, (l : Per.Acris l) ∣ x - c := by
  obtain ⟨-, -, hd, hdv⟩ := acris_basic l
  obtain ⟨s, z, hs⟩ := hd x 1
  obtain ⟨a, t, ht, e⟩ := phi_mod l s s.2
  have e0 : (⟨Per.extP (Per.φA l) s, (GlobalTheory.CrisMaps.phiA_extends l).mem _ s.2⟩ : Per.Acris0 l) =
      algebraMap (Per.Ainf l) (Per.Acris0 l) a + (l : Per.Acris0 l) * ⟨t, ht⟩ := Subtype.ext (by simpa using e)
  have h1 : x = algebraMap (Per.Ainf l) (Per.Acris l) a + (l : Per.Acris l) *
      (algebraMap (Per.Acris0 l) (Per.Acris l) ⟨t, ht⟩ + phiA l z) := by
    have h := congrArg (phiA l) hs
    rw [hx, map_add, acrisFrobeniusRingHom_algebraMap_envelope, e0, map_add, ← alg_eq, pow_one, map_mul, map_mul, map_natCast,
      map_natCast] at h
    linear_combination h
  generalize algebraMap (Per.Acris0 l) (Per.Acris l) ⟨t, ht⟩ + phiA l z = w at h1
  obtain ⟨v, hv⟩ := GlobalTheory.RingBasics.frob_lift l a
  have h2 : (l : Per.Acris l) ∣ algebraMap (Per.Ainf l) (Per.Acris l) (a ^ l - a) := by
    have h := congrArg (phiA l) h1
    rw [hx, map_add, phiA_alg, hv, map_add, map_mul, map_mul, map_natCast, map_natCast] at h
    refine ⟨w - phiA l w - algebraMap (Per.Ainf l) (Per.Acris l) v, ?_⟩
    rw [map_sub]
    linear_combination h1 - h
  have h3 : (l : Per.OC l) ∣ Per.θ l a ^ l - Per.θ l a := by
    have h := h2
    rw [alg_eq, ← pow_one (l : Per.Acris l), hdv, pow_one] at h
    obtain ⟨q, hq⟩ := h
    have hq' : algebraMap (Per.Ainf l) (Per.AinfP l) (a ^ l - a) = (l : Per.AinfP l) * (q : Per.AinfP l) :=
      congrArg Subtype.val hq
    have h := congrArg (Per.θP l) hq'
    rw [SecEx.fontaineTheta_algebraMap₂, map_mul, map_natCast, map_sub, map_pow] at h
    exact ⟨⟨_, thetaP_mem l q q.2⟩, Subtype.ext h⟩
  obtain ⟨c, N, y, hy⟩ := exists_int_nilpotent l _ h3
  obtain ⟨y, rfl⟩ := SecEx.θ_surjective l y
  obtain ⟨k, hk, ek⟩ := pow_eq_mul l ((a + c) ^ N - l * y) (by
    rw [map_sub, map_pow, map_add, map_intCast, map_mul, map_natCast, hy, sub_self])
  have ek0 : algebraMap (Per.Ainf l) (Per.Acris0 l) ((a + c) ^ N - l * y) ^ l = (l : Per.Acris0 l) * ⟨k, hk⟩ :=
    Subtype.ext ek
  have ek1 := congrArg (algebraMap (Per.Acris0 l) (Per.Acris l)) ek0
  rw [map_pow, ← alg_eq, map_mul, map_natCast, map_sub, map_pow, map_add, map_intCast, map_mul,
    map_natCast] at ek1
  let π := Ideal.Quotient.mk (Ideal.span {(l : Per.Acris l)})
  have hπ : ∀ u, π u = 0 ↔ (l : Per.Acris l) ∣ u := fun u => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hl : (l : Per.Acris l ⧸ Ideal.span {(l : Per.Acris l)}) = 0 := by
    rw [← map_natCast π, hπ]
  have h4 := add_int_eq_zero l hl (π (algebraMap (Per.Ainf l) (Per.Acris l) a)) (by
    have := (hπ _).2 h2
    rwa [map_sub, map_pow, map_sub, map_pow, sub_eq_zero] at this) c ⟨N * l, by
    have := congrArg π ek1
    rwa [map_pow, map_sub, map_mul, map_mul, map_natCast, hl, zero_mul, zero_mul, sub_zero, map_pow, map_add,
      map_intCast, ← pow_mul] at this⟩
  refine ⟨-c, (hπ _).1 ?_⟩
  rw [h1, map_sub, map_add, map_mul, map_natCast, hl, map_intCast]
  push_cast
  linear_combination h4
end GlobalTheory.MemLoc.PhiFix
