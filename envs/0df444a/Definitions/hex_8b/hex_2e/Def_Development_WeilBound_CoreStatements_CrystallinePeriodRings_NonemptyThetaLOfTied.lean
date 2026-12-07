-- Prove2me | Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
-- name    : Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:18:46.102356+00:00
-- url     : https://prove2.me/theorems/8b2e4f6b-8c0a-55fe-87e9-2a5114de0822
-- title:
--   Nonempty Theta LOf Tied
-- statement:
--   Definitions and structural lemmas for Nonempty Theta LOf Tied, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/NonemptyThetaLOfTied.lean

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyThetaDeRhamFilZeroConcretePeriod
import Theorems.hex_80.hex_fb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_exists_congr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_15.hex_42.Thm_GlobalTheory_MemLoc_TiedTheta_actC_eq
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_c0.hex_fe.Thm_GroundTheory_PAdicHodge_galCp_apply
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_fd.hex_ca.Thm_GroundTheory_PAdicHodge_thetaAlgHom_algClToBdR
import Theorems.hex_27.hex_d4.Thm_GroundTheory_PAdicHodge_thetaBDeRhamPlusField_gal_smul
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
import Theorems.hex_56.hex_de.Thm_P2M_PositivityTheory_LocInh_GaloisCommutant__D_algebraMap_11744f2a3f79
import Theorems.hex_b1.hex_98.Thm_P2M_PositivityTheory_LocInh__D_aD_c0e04afa3cc2
import Theorems.hex_da.hex_90.Thm_PositivityTheory_LocInh_actC_eq
import Theorems.hex_9d.hex_83.Thm_PositivityTheory_LocInh_fil_nat
import Theorems.hex_56.hex_64.Thm_PositivityTheory_LocInh_frob_ainfMap_teich
import Theorems.hex_e8.hex_0f.Thm_PositivityTheory_LocInh_frob_coeff_tiltMap
import Theorems.hex_9d.hex_bc.Thm_PositivityTheory_LocInh_frob_oD_apply
import Theorems.hex_1f.hex_84.Thm_PositivityTheory_LocInh_isLog_iff
import Theorems.hex_57.hex_6b.Thm_PositivityTheory_LocInh_maximalIdeal_eq_span_t
import Theorems.hex_e6.hex_50.Thm_PositivityTheory_LocInh_tie_a
import Theorems.hex_da.hex_cc.Thm_PositivityTheory_LocInh_tie_fil_zero
import Theorems.hex_f4.hex_30.Thm_PositivityTheory_LocInh_tie_o
import Theorems.hex_83.hex_91.Thm_PositivityTheory_LocInh_tie_t
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_c0.hex_a4.Thm_Reformulated_AutPerF_Bcris_mem_fil_iff
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_dc.hex_2b.Thm_Reformulated_AutPerF_BdR_mem_fil_iff
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_84.hex_50.Thm_Reformulated_AutPerF_Bst_mem_fil_iff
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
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
noncomputable section
namespace PositivityTheory.LocInh
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
section SlopeTestRemainingChoices
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]
open Classical in

def thetaExt (x : Per6.BdR l) : ℂ_[l] :=
  if h : ∃ y : Per6.BdRp l, x = algebraMap (Per6.BdRp l) (Per6.BdR l) y then Per6.θD l h.choose else 0
theorem thetaExt_of_eq {x : Per6.BdR l} {y : Per6.BdRp l}
    (h : x = algebraMap (Per6.BdRp l) (Per6.BdR l) y) : thetaExt x = Per6.θD l y := by
  have h0 : ∃ y : Per6.BdRp l, x = algebraMap (Per6.BdRp l) (Per6.BdR l) y := ⟨y, h⟩
  have h1 : h0.choose = y :=
    IsPerfectoidField.algebraMap_bDeRham_injective (K := ℂ_[l]) (p := l)
      (h0.choose_spec.symm.trans h)
  rw [thetaExt, dif_pos h0, h1]
theorem theta_gal (g : GQ l) (y : Per6.BdRp l) :
    Per6.θD l (Per6.toBot g • y) = actC l g (Per6.θD l y) := by
  rw [Per6.θD, thetaBDeRhamPlusField_gal_smul, ← galCp_apply]
  rfl
theorem theta_teich (x : OCb l) (y : OC l)
    (h : PreTilt.coeff 0 x = Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)}) y) :
    ‖Per6.θD l (Per6.aD l (WittVector.teichmuller l x)) - (y : ℂ_[l])‖ ≤ ‖(l : ℂ_[l])‖ := by
  rw [θD_aD, frob_ainfMap_teich, WittVector.fontaineTheta_teichmuller]
  have h1 := (PreTilt.mk_untilt_eq_coeff_zero (Per6.tiltMap l x)).trans (frob_coeff_tiltMap x 0 y h)
  rw [Ideal.Quotient.eq] at h1
  have h2 := (mem_span_singleton_pow_iff (K := ℂ_[l]) (a := (l : normInteger ℂ_[l]))
    (x := PreTilt.untilt (Per6.tiltMap l x) - Per6.intEquiv l y) 1).1 (by rwa [pow_one])
  rw [pow_one, AddSubgroupClass.coe_sub, Subring.coe_natCast] at h2
  exact h2
theorem zpow_succ_mul_iff {R F : Type} [CommRing R] [Field F] (f : R →+* F) {t : F} (ht : t ≠ 0)
    (a : ℤ) (x : F) : (∃ b, x = t ^ (a + 1) * f b) ↔ ∃ y, (∃ b, y = t ^ a * f b) ∧ x = t * y := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨_, ⟨b, rfl⟩, by rw [zpow_add_one₀ ht]; ring⟩
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨b, by rw [zpow_add_one₀ ht]; ring⟩
theorem filD_succ_iff {π : Per6.BdRp l}
    (hπ : IsLocalRing.maximalIdeal (Per6.BdRp l) = Ideal.span {π}) (a : ℤ) (x : Per6.BdR l) :
    x ∈ Per6.FilD l (a + 1) ↔
      ∃ y ∈ Per6.FilD l a, x = algebraMap (Per6.BdRp l) (Per6.BdR l) π * y := by
  refine (IsPerfectoidField.mem_fil_iff hπ).trans ((zpow_succ_mul_iff _
    (IsPerfectoidField.algebraMap_ne_zero_of_maximalIdeal_eq_span hπ) a x).trans ?_)
  exact exists_congr fun y => and_congr_left fun _ => (IsPerfectoidField.mem_fil_iff hπ).symm
theorem mu_sub_t_mem (ε : OCb l) (hε : PreTilt.untilt (Per6.tiltMap l ε) = 1) :
    Per6.aD l (WittVector.teichmuller l ε - 1) - fontaineT (Per6.tiltMap l ε) hε ∈
      RingHom.ker (Per6.θD l) ^ 2 := by
  have h := (isLog_iff ε _).2 ⟨hε, rfl⟩ 2
  have h2 : fontaineT (Per6.tiltMap l ε) hε - (Per6.aD l (WittVector.teichmuller l ε) - 1) ∈
      RingHom.ker (Per6.θD l) ^ 2 := by
    simpa using h
  rw [map_sub, map_one, ← neg_sub]
  exact neg_mem h2
variable {P : LocPrime l} {AI : LocAinf l P} (T : LocTied6 l P AI)
theorem tie_theta_a (a : Ainf l) : thetaExt (T.eD (P.ιB (AI.ιA a))) = Per6.θD l (Per6.aD l a) :=
  thetaExt_of_eq (tie_a T a)
def thetaL : ThetaL P AI where
  θ x := thetaExt (T.eD x)
  θ_one := (thetaExt_of_eq (y := 1) (by rw [map_one, map_one])).trans (map_one _)
  θ_add x hx y hy := by
    obtain ⟨a, ha⟩ := (tie_fil_zero T _ x).1 hx
    obtain ⟨b, hb⟩ := (tie_fil_zero T _ y).1 hy
    rw [thetaExt_of_eq ha, thetaExt_of_eq hb,
      thetaExt_of_eq (y := a + b) (by rw [map_add, map_add, ha, hb]), map_add]
  θ_mul x hx y hy := by
    obtain ⟨a, ha⟩ := (tie_fil_zero T _ x).1 hx
    obtain ⟨b, hb⟩ := (tie_fil_zero T _ y).1 hy
    rw [thetaExt_of_eq ha, thetaExt_of_eq hb,
      thetaExt_of_eq (y := a * b) (by rw [map_mul, map_mul, ha, hb]), map_mul]
  θ_onto c := by
    obtain ⟨y, hy⟩ := IsPerfectoidField.surjective_thetaBDeRhamPlusField (K := ℂ_[l]) l c
    have e := T.eD.apply_symm_apply (algebraMap (Per6.BdRp l) (Per6.BdR l) y)
    exact ⟨_, (tie_fil_zero T _ _).2 ⟨y, e⟩, (thetaExt_of_eq e).trans hy⟩
  θ_ker x hx := by
    obtain ⟨a, ha⟩ := (tie_fil_zero T _ x).1 hx
    rw [thetaExt_of_eq ha, T.fil, ha]
    refine Iff.trans ?_ (fil_nat a 1).symm
    rw [pow_one, RingHom.mem_ker]
  θ_act g x hx := by
    obtain ⟨a, ha⟩ := (tie_fil_zero T _ x).1 hx
    rw [thetaExt_of_eq ha, actC_eq, ← theta_gal]
    exact thetaExt_of_eq (by rw [T.actD, ha, GaloisCommutant.σD_algebraMap])
  θ_Om x := (thetaExt_of_eq ((tie_o T x).trans (frob_oD_apply x))).trans
    (thetaAlgHom_algClToBdR l x)
  θ_int a := by
    rw [tie_theta_a, θD_aD]
    exact mem_normInteger.1 (Subtype.property _)
  θ_teich x y h := by
    rw [tie_theta_a]
    exact theta_teich x y h
  fil_succ_iff_mul_t a x := by
    rw [T.fil, filD_succ_iff (maximalIdeal_eq_span_t AI), ← tie_t T]
    constructor
    · rintro ⟨y, hy, h⟩
      refine ⟨T.eD.symm y, (T.fil _ _ _).2 (by rwa [RingEquiv.apply_symm_apply]),
        T.eD.injective ?_⟩
      rw [map_mul, RingEquiv.apply_symm_apply, h]
    · rintro ⟨y, hy, h⟩
      exact ⟨T.eD y, (T.fil _ _ _).1 hy, by rw [h, map_mul]⟩
  t_μ := by
    rw [T.fil, map_sub, tie_a, tie_t, ← map_sub]
    exact (fil_nat _ 2).2 (mu_sub_t_mem AI.ε (untilt_ε AI))
end SlopeTestRemainingChoices
end PositivityTheory.LocInh


