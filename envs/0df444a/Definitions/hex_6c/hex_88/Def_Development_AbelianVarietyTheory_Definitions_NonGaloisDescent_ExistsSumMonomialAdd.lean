-- Prove2me | Definitions.hex_6c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSumMonomialAdd
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSumMonomialAdd
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T21:02:12.975394+00:00
-- url     : https://prove2.me/theorems/6c88ebe3-abec-5e7c-975e-d53e14d658b6
-- title:
--   Exists Sum Monomial Add
-- statement:
--   Definitions and structural lemmas for Exists Sum Monomial Add, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsSumMonomialAdd.lean

import Mathlib
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsGenIsUnitSub
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Theorems.hex_05.hex_77.Thm_AdicMapAlgebra_Bridge_AdicMaps_adicMap_alg
import Theorems.hex_64.hex_09.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_theta_mu
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_d0.Thm_GlobalTheory_AdicMaps_adicMap_alg
import Theorems.hex_38.hex_fa.Thm_GlobalTheory_BKReal_PiSys_gal_pi
import Theorems.hex_a1.hex_43.Thm_GlobalTheory_BKReal_PiSys_theta_mu
import Theorems.hex_62.hex_87.Thm_GlobalTheory_BK_A_le_S
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_8d.hex_09.Thm_GlobalTheory_BK_coeff_N
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_90.hex_38.Thm_GlobalTheory_CrisMaps_phiA_extends
import Theorems.hex_79.hex_27.Thm_GlobalTheory_CrisMaps_sigA_extends
import Theorems.hex_79.hex_2c.Thm_GlobalTheory_Cyc_IoMap_frobA_apply
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_84.hex_0a.Thm_GlobalTheory_Decompl_crd_natCast_mul
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_4e.hex_ce.Thm_GlobalTheory_Decompl_ext_crd
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_01.hex_68.Thm_GlobalTheory_HWL_TensorWitt_complete_tensor
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_ab.hex_29.Thm_GlobalTheory_MemLoc_ActLaws_act_laws
import Theorems.hex_18.hex_49.Thm_GlobalTheory_MemLoc_Model_theta_mu
import Theorems.hex_2f.hex_3e.Thm_GlobalTheory_MemLoc_acris_torsionFree_complete
import Theorems.hex_db.hex_c4.Thm_GlobalTheory_MemLoc_exists_dividedPower_mem_Acris0
import Theorems.hex_7e.hex_26.Thm_GlobalTheory_RingBasics_exists_pow_div_factorial
import Theorems.hex_db.hex_fc.Thm_GlobalTheory_RingIface_aB_eq_alg
import Theorems.hex_12.hex_46.Thm_GlobalTheory_RingIface_tower
import Theorems.hex_7c.hex_85.Thm_P2M_FrobeniusApplyA_Bridge_RingBasics__A_apply_dfc57016e47f
import Theorems.hex_66.hex_aa.Thm_P2M_GlobalTheory_RingBasics__A_apply_a7d0145e67ac
import Theorems.hex_dc.hex_67.Thm_PowDivFactorialAlt_Bridge_RingBasics_exists_pow_div_factorial
import Theorems.hex_82.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_tower
import Theorems.hex_03.hex_d8.Thm_Reformulated_AutPerF_Acris_factorial_mul_dpow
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
import Theorems.hex_96.hex_94.Thm_ScalarTowerAlt_Bridge_tower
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
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK Filter Topology
open scoped Formalism.Per
namespace GlobalTheory.BKReal
section Ext
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  (l : ℕ) [hl : Fact l.Prime] [NormedAlgebra ℚ_[l] K] (e : ℕ) [NeZero e]
omit [IsUltrametricDist K] in

theorem eq_sum_monomial_add (x : K⟦X⟧) (N : ℕ) : x = ∑ n ∈ Finset.range N, monomial n (coeff n x) +
    X ^ N * PowerSeries.mk fun n => coeff (n + N) x := by
  ext n
  simp only [map_add, map_sum, coeff_monomial, coeff_X_pow_mul', coeff_mk, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with h1 h2 h2
  · omega
  · simp
  · simp [Nat.sub_add_cancel h2]
  · omega
omit [NeZero e] in

theorem exists_sum_monomial_add {x : K⟦X⟧} (hx : x ∈ S O K e) (m : ℕ) : ∃ N₀, ∀ N ≥ N₀, ∃ h ∈ S O K e,
    x = ∑ n ∈ Finset.range N, monomial n (coeff n x) + (l : K⟦X⟧) ^ m * h := by
  have h0 : (l : K) ^ m ≠ 0 := pow_ne_zero _ (BK.l_ne_zero l)
  obtain ⟨N₀, hN⟩ := eventually_atTop.1 (hx.2.eventually (ge_mem_nhds (norm_pos_iff.2 h0)))
  refine ⟨N₀, fun N hN' => ⟨mk fun n => if n < N then 0 else ((l : K) ^ m)⁻¹ * coeff n x,
    ⟨fun n => ?_, ?_⟩, ?_⟩⟩
  · rw [coeff_mk]
    split_ifs with h
    · simp
    · rw [norm_mul, norm_inv, mul_assoc, inv_mul_le_one₀ (norm_pos_iff.2 h0)]
      exact hN n (by omega)
  · have := hx.2.const_mul ‖((l : K) ^ m)⁻¹‖
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [coeff_mk, if_neg (by omega), norm_mul, mul_assoc]
  · ext n
    rw [← map_natCast (C : K →+* K⟦X⟧), ← map_pow]
    simp only [map_add, map_sum, coeff_monomial, coeff_C_mul, coeff_mk, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · simp
    · rw [zero_add, mul_inv_cancel_left₀ h0]
omit [NeZero e] in

theorem monomial_mem_invL (n : ℕ) (c : K) : monomial n c ∈ invL l (A O K) := by
  rw [monomial_eq_C_mul_X_pow]
  exact mul_mem (HasK.C_mem c) (pow_mem HasU.X_mem n)
variable (O K) in

abbrev Sb : Subalgebra O K⟦X⟧ := S O K e ⊓ invL l (A O K)
omit [NeZero e] in

theorem sameJets_Sb : SameJets (Subalgebra.inclusion (inf_le_left : Sb O K l e ≤ S O K e)).toRingHom
    (l : Sb O K l e) where
  div m x := by
    obtain ⟨N, hN⟩ := exists_sum_monomial_add l e x.2 m
    obtain ⟨h, hh, hx⟩ := hN N le_rfl
    refine ⟨⟨_, Subalgebra.sum_mem _ fun n (_ : n ∈ Finset.range N) =>
      ⟨monomial_mem_S (x.2.1 n), monomial_mem_invL l n _⟩⟩, ⟨h, hh⟩, Subtype.ext ?_⟩
    rw [map_natCast]
    simpa using hx
  dvd m g h hg := by
    rw [map_natCast] at hg
    have h1 : (g : K⟦X⟧) = (l : K⟦X⟧) ^ m * h := by simpa using congrArg Subtype.val hg
    obtain ⟨k, hk⟩ := g.2.2
    refine ⟨⟨h, h.2, k + m, ?_⟩, Subtype.ext (by simpa using h1)⟩
    rw [h1, ← mul_assoc] at hk
    simpa [pow_add] using hk
variable {R : Type} [CommRing R]
variable [Algebra O R]
theorem exists_extend_S (htf : ∀ x : R, (l : R) * x = 0 → x = 0) [IsAdicComplete (Ideal.span {(l : R)}) R]
    (f : A O K →ₐ[O] R) (hd : ∀ q : ℕ, ∃ d, (q.factorial : R) * d = f (uIn _) ^ (e * q)) :
    ∃ g : S O K e →ₐ[O] R, ∀ x : A O K, g ⟨x, A_le_S l e x.2⟩ = f x := by
  let j := algebraMap R (Localization.Away (l : R))
  have hj : Function.Injective j := IsLocalization.injective _ (Submonoid.powers_le.2
    (mem_nonZeroDivisors_iff.2 ⟨htf, fun x hx => htf x (by rw [mul_comm, hx])⟩))
  have hu : IsUnit ((j.comp f.toRingHom) (l : A O K)) := by
    rw [map_natCast, ← map_natCast j]; exact IsLocalization.Away.algebraMap_isUnit _
  let F : invL l (A O K) →+* Localization.Away (l : R) := IsLocalization.Away.lift (l : A O K) hu
  have hF : ∀ (x : K⟦X⟧) (h : x ∈ A O K) (h' : x ∈ invL l (A O K)), F ⟨x, h'⟩ = j (f ⟨x, h⟩) :=
    fun x h _ => IsLocalization.Away.lift_eq (S := invL l (A O K)) (l : A O K) hu ⟨x, h⟩
  have hn : ∀ n : ℕ, n ≠ 0 → IsUnit (n : Localization.Away (l : R)) := fun n hn => by
    simpa only [map_natCast] using
      ((natCast_ne_zero' (K := K) l hn).isUnit.map (algebraMap K (invL l (A O K)))).map F
  have hu' : F (uIn _) = j (f (uIn _)) := hF _ _ _
  have h1 : ∀ (n : ℕ) (c : K), ‖c‖ * wS K e n ≤ 1 → F ⟨_, monomial_mem_invL l n c⟩ ∈ j.range := by
    intro n c hc
    obtain ⟨b, hb⟩ := (IsUnitBall.mem_range_iff (O := O) (c * ((n / e).factorial : K))).2 (by
      rwa [norm_mul])
    obtain ⟨d, hd⟩ := hd (n / e)
    refine ⟨algebraMap O R b * f (uIn _) ^ (n % e) * d, (hn _ (n / e).factorial_ne_zero).mul_left_cancel ?_⟩
    have h2 : ((n / e).factorial : invL l (A O K)) * ⟨_, monomial_mem_invL l n c⟩ =
        ⟨algebraMap O (A O K) b, le_away _ _ (algebraMap O (A O K) b).2⟩ * uIn _ ^ n := Subtype.ext (by
      change ((((n / e).factorial : ℕ) : invL l (A O K)) : K⟦X⟧) * monomial n c = algebraMap O K⟦X⟧ b * X ^ n
      rw [algebraMap_eq_C, hb, monomial_eq_C_mul_X_pow]
      simp only [SubringClass.coe_natCast, map_mul, map_natCast]
      ring)
    have h3 := congrArg F h2
    rw [map_mul, map_natCast, map_mul, map_pow, hu', hF _ (algebraMap O (A O K) b).2] at h3
    rw [h3, ← map_natCast j, ← map_pow j, ← map_mul j, ← map_mul j, mul_left_comm, hd, mul_assoc, ← pow_add,
      Nat.mod_add_div]
    exact congrArg (fun y => j (y * _)) (f.commutes b).symm
  have h2 : ∀ x : Sb O K l e, ∃ r, j r =
      (F.comp (Subalgebra.inclusion (inf_le_right : Sb O K l e ≤ invL l (A O K))).toRingHom) x := by
    rintro ⟨x, hx, k, hk⟩
    have hk' : ((l : A O K) : K⟦X⟧) ^ k * (mk fun n => coeff (n + e * l ^ k) x) ∈ A O K := fun n => by
      have h3 : ((l : A O K) : K⟦X⟧) ^ k = C ((l : K) ^ k) := by simp
      have := hk (n + e * l ^ k)
      rw [h3, coeff_C_mul] at this ⊢
      rwa [coeff_mk]
    have h3 : (⟨x, k, hk⟩ : invL l (A O K)) =
        ∑ n ∈ Finset.range (e * l ^ k), ⟨_, monomial_mem_invL l n (coeff n x)⟩ +
          uIn _ ^ (e * l ^ k) * ⟨_, k, hk'⟩ := Subtype.ext (by
      simpa using eq_sum_monomial_add x (e * l ^ k))
    change F ⟨x, k, hk⟩ ∈ j.range
    rw [h3, map_add, map_sum]
    refine add_mem (sum_mem fun n _ => h1 n _ (hx.1 n)) ?_
    obtain ⟨d, hd⟩ := hd (l ^ k)
    obtain ⟨m, hm⟩ := Nat.dvd_factorial (pow_pos hl.out.pos k) le_rfl
    refine ⟨m * d * f ⟨_, hk'⟩, ((hn l hl.out.ne_zero).pow k).mul_left_cancel ?_⟩
    have h4 : (l : invL l (A O K)) ^ k * ⟨_, k, hk'⟩ = ⟨_, le_away _ _ hk'⟩ := Subtype.ext (by simp)
    have h5 := congrArg F h4
    rw [map_mul, map_pow, map_natCast, hF _ hk'] at h5
    rw [map_mul F, map_pow, hu', mul_left_comm, h5, ← map_pow, ← hd, hm]
    simp only [map_mul, map_natCast, Nat.cast_mul, Nat.cast_pow, map_pow]
    ring
  let g₀ := liftInj _ j hj h2
  have hle : Ideal.span {(l : Sb O K l e)} ≤ (Ideal.span {(l : R)}).comap g₀ := by simp [Ideal.span_le]
  let g : S O K e →+* R := (AdicCompletion.ofAlgEquiv (Ideal.span {(l : R)})).symm.toRingEquiv.toRingHom.comp
    ((GlobalTheory.AdicMaps.adicMap _ _ g₀ hle).comp (sameJets_Sb l e).toCompl)
  have hg : ∀ x : A O K, g ⟨x, A_le_S l e x.2⟩ = f x := fun x => by
    have h3 := (sameJets_Sb (O := O) (K := K) l e).toCompl_ι ⟨x, A_le_S l e x.2, le_away _ _ x.2⟩
    have h4 : g₀ ⟨x, A_le_S l e x.2, le_away _ _ x.2⟩ = f x := hj ((liftInj_spec _ _ _ _ _).trans (hF _ x.2 _))
    refine (congrArg (fun y => (AdicCompletion.ofAlgEquiv (Ideal.span {(l : R)})).symm
      (GlobalTheory.AdicMaps.adicMap _ _ g₀ hle y)) h3).trans ?_
    rw [GlobalTheory.AdicMaps.adicMap_alg, h4]
    exact (AdicCompletion.ofAlgEquiv (Ideal.span {(l : R)})).symm.commutes _
  exact ⟨{ toRingHom := g, commutes' := fun o => (hg (algebraMap O _ o)).trans (f.commutes o) }, hg⟩
variable (K) in

def descN (i : ℕ) : Module.End K K⟦X⟧ := Polynomial.aeval (N K).toLinearMap (descPochhammer K i)
omit [IsUltrametricDist K] in

theorem coeff_descN (i : ℕ) (f : K⟦X⟧) (n : ℕ) :
    coeff n (descN K i f) = (n.descFactorial i : K) * coeff n f := by
  induction i generalizing f with
  | zero => simp [descN]
  | succ i ih =>
    rw [descN, descPochhammer_succ_right, map_mul, Module.End.mul_apply, ← descN, ih,
      ← descPochhammer_eval_eq_descFactorial K n (i + 1), descPochhammer_succ_eval,
      descPochhammer_eval_eq_descFactorial, map_sub, Polynomial.aeval_X, map_natCast, LinearMap.sub_apply,
      map_sub, Module.End.natCast_apply, map_nsmul, nsmul_eq_mul, Derivation.coeFn_coe, coeff_N]
    ring
omit [NeZero e] in

theorem descN_mem_S (i : ℕ) {f : K⟦X⟧} (hf : f ∈ S O K e) : descN K i f ∈ S O K e := by
  have key : ∀ n, ‖coeff n (descN K i f)‖ * wS K e n ≤ ‖coeff n f‖ * wS K e n := fun n => by
    rw [coeff_descN, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K _)) (wS_nonneg e n)
  exact ⟨fun n => (key n).trans (hf.1 _),
    squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (wS_nonneg e n)) key hf.2⟩
end Ext
variable {l : ℕ} [hl : Fact l.Prime]
theorem phiA_eq_frobA_pt (w : Ainf l) : Per.φA l w = GlobalTheory.Cyc.IoMap.frobA l w :=
  (GlobalTheory.RingBasics.φA_apply l w).trans (GlobalTheory.Cyc.IoMap.frobA_apply l w).symm
theorem phiA_zl_pt (z : ℤ_[l]) : Per.φA l (algebraMap ℤ_[l] (Ainf l) z) = algebraMap ℤ_[l] (Ainf l) z :=
  (phiA_eq_frobA_pt _).trans ((GlobalTheory.Cyc.IoMap.frobA l).commutes z)
scoped instance algZlAcris : Algebra ℤ_[l] (Per.Acris l) :=
  ((algebraMap (Ainf l) (Per.Acris l)).comp (algebraMap ℤ_[l] (Ainf l))).toAlgebra
scoped instance algZlBcris : Algebra ℤ_[l] (Per.Bcris l) :=
  ((Per.aB l).comp (algebraMap ℤ_[l] (Ainf l))).toAlgebra
variable (l) in

def ainfToAcris : Ainf l →ₐ[ℤ_[l]] Per.Acris l where
  toRingHom := algebraMap (Ainf l) (Per.Acris l)
  commutes' _ := rfl
variable (l) in

def acrisToBcris : Per.Acris l →ₐ[ℤ_[l]] Per.Bcris l where
  toRingHom := algebraMap (Per.Acris l) (Per.Bcris l)
  commutes' _ := (GlobalTheory.RingIface.aB_eq_alg l _).symm
variable (l) in

def frobC : Per.Acris l →ₐ[ℤ_[l]] Per.Acris l where
  toRingHom := GlobalTheory.MemLoc.phiA l
  commutes' z := ((GlobalTheory.CrisMaps.phiA_extends l).alg _).trans (congrArg (algebraMap (Ainf l) _) (phiA_zl_pt z))
def galC (g : GQ l) : Per.Acris l →ₐ[ℤ_[l]] Per.Acris l where
  toRingHom := GlobalTheory.MemLoc.sigA g
  commutes' z := ((GlobalTheory.CrisMaps.sigA_extends g).alg _).trans (congrArg (algebraMap (Ainf l) _) ((galA g).commutes z))
variable (l) in

def frobB : Per.Bcris l →ₐ[ℤ_[l]] Per.Bcris l where
  toRingHom := Per.φB l
  commutes' z := ((GlobalTheory.MemLoc.ActLaws.act_laws l).2.2.2.2.2.2.1 _).trans (congrArg (Per.aB l) (phiA_zl_pt z))
def galB (g : GQ l) : Per.Bcris l →ₐ[ℤ_[l]] Per.Bcris l where
  toRingHom := Per.σB g
  commutes' z := ((GlobalTheory.MemLoc.ActLaws.act_laws l).2.2.2.2.2.1 g _).trans
    (congrArg (Per.aB l) ((galA g).commutes z))
theorem acris_nat_cancel {n : ℕ} (hn : n ≠ 0) {x : Per.Acris l} (h : (n : Per.Acris l) * x = 0) : x = 0 := by
  have h0 : ((n : ℕ) : ℤ_[l]) ≠ 0 := by exact_mod_cast hn
  have h1 := congrArg (algebraMap ℤ_[l] (Per.Acris l)) (PadicInt.unitCoeff_spec h0)
  rw [map_natCast, map_mul, map_pow, map_natCast] at h1
  rw [h1, mul_assoc, ((PadicInt.unitCoeff h0).isUnit.map _).mul_right_eq_zero] at h
  generalize ((n : ℕ) : ℤ_[l]).valuation = k at h
  induction k generalizing x with
  | zero => simpa using h
  | succ k ih =>
    exact (GlobalTheory.MemLoc.acris_torsionFree_complete l).1 x (ih (by rw [← mul_assoc, ← pow_succ, h]))
theorem exists_dpow {x : Ainf l} (hx : Per.θ l x = 0) (n : ℕ) :
    ∃ y : Per.Acris l, (n.factorial : Per.Acris l) * y = ainfToAcris l x ^ n := by
  obtain ⟨g, hg, h⟩ := GlobalTheory.MemLoc.exists_dividedPower_mem_Acris0 l x hx n
  have h1 : (n.factorial : Per.Acris0 l) * ⟨g, hg⟩ = algebraMap (Per.Ainf l) (Per.Acris0 l) x ^ n :=
    Subtype.ext (by simpa using h)
  have h2 := congrArg (algebraMap (Per.Acris0 l) (Per.Acris l)) h1
  rw [map_mul, map_natCast, map_pow, ← GlobalTheory.RingIface.tower] at h2
  exact ⟨_, h2⟩
def dpow (x : Ainf l) (hx : Per.θ l x = 0) (n : ℕ) : Per.Acris l := (exists_dpow hx n).choose
theorem factorial_mul_dpow (x : Ainf l) (hx : Per.θ l x = 0) (n : ℕ) :
    (n.factorial : Per.Acris l) * dpow x hx n = ainfToAcris l x ^ n := (exists_dpow hx n).choose_spec
theorem PiSys.exists_dpow_teich {e : ℕ} (ϖ : PiSys l e) (q : ℕ) :
    ∃ d : Per.Acris l, (q.factorial : Per.Acris l) * d = ainfToAcris l ϖ.teich ^ (e * q) := by
  have hE : Per.θ l (ϖ.teich ^ e + l) = 0 := by
    rw [map_add, map_pow, ϖ.theta_teich, ϖ.seqO_zero, map_natCast, neg_add_cancel]
  choose c hc using GlobalTheory.RingBasics.exists_pow_div_factorial l
  have hc' : ∀ n : ℕ, (n.factorial : Per.Acris l) * algebraMap ℤ_[l] _ (c n) = (l : Per.Acris l) ^ n :=
    fun n => by simpa only [map_mul, map_natCast, map_pow] using congrArg (algebraMap ℤ_[l] (Per.Acris l)) (hc n)
  have h1 : ainfToAcris l ϖ.teich ^ e = ainfToAcris l (ϖ.teich ^ e + l) + -(l : Per.Acris l) := by
    rw [map_add, map_pow, map_natCast, add_neg_cancel_right]
  refine ⟨∑ k ∈ Finset.range (q + 1), dpow _ hE k * ((-1) ^ (q - k) * algebraMap ℤ_[l] _ (c (q - k))), ?_⟩
  rw [pow_mul, h1, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)),
    ← factorial_mul_dpow _ hE, neg_pow (l : Per.Acris l), ← hc']
  push_cast
  ring
section Coeff
variable {a : ℕ} [NeZero a] {O : Type} [CommRing O] [Algebra ℤ_[l] O] (t : Wq l a →ₐ[ℤ_[l]] O)
variable (l O) in

abbrev OCr : Type := O ⊗[ℤ_[l]] Per.Acris l
variable (l O) in

abbrev OB : Type := O ⊗[ℤ_[l]] Per.Bcris l
variable (l O) in

def toOCr : OA l O →ₐ[O] OCr l O := Algebra.TensorProduct.map (AlgHom.id _ _) (ainfToAcris l)
variable (l O) in

def toOB : OCr l O →ₐ[O] OB l O := Algebra.TensorProduct.map (AlgHom.id _ _) (acrisToBcris l)
variable (l O) in

def frobOCr : OCr l O →ₐ[O] OCr l O := Algebra.TensorProduct.map (AlgHom.id _ _) (frobC l)
variable (O) in

def galOCr (g : GQ l) : OCr l O →ₐ[O] OCr l O := Algebra.TensorProduct.map (AlgHom.id _ _) (galC g)
variable (l O) in

def frobOB : OB l O →ₐ[O] OB l O := Algebra.TensorProduct.map (AlgHom.id _ _) (frobB l)
variable (O) in

def galOB (g : GQ l) : OB l O →ₐ[O] OB l O := Algebra.TensorProduct.map (AlgHom.id _ _) (galB g)
def constC : (ZMod a → O) →ₐ[O] OCr l O := (toOCr l O).comp (constA t)
def constB : (ZMod a → O) →ₐ[O] OB l O := (toOB l O).comp (constC t)
theorem isUnit_l_OB : IsUnit (l : OB l O) := by
  simpa only [map_natCast] using (GlobalTheory.MemLoc.isUnit_l_Bcris l).map
    (Algebra.TensorProduct.includeRight : Per.Bcris l →ₐ[ℤ_[l]] OB l O)
variable [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
theorem complete_OCr : IsAdicComplete (Ideal.span {(l : OCr l O)}) (OCr l O) := by
  have h := GlobalTheory.HWL.TensorWitt.complete_tensor (Module.Free.chooseBasis ℤ_[l] O) (l : Per.Acris l)
    (h := (GlobalTheory.MemLoc.acris_torsionFree_complete l).2)
  rwa [show ((1 : O) ⊗ₜ[ℤ_[l]] (l : Per.Acris l)) = (l : OCr l O) from
    map_natCast (Algebra.TensorProduct.includeRight : Per.Acris l →ₐ[ℤ_[l]] OCr l O) l] at h
theorem nat_cancel_OCr {n : ℕ} (hn : n ≠ 0) {x : OCr l O} (h : (n : OCr l O) * x = 0) : x = 0 := by
  refine GlobalTheory.Decompl.ext_crd (Module.Free.chooseBasis ℤ_[l] O) fun i => ?_
  rw [map_zero]
  refine acris_nat_cancel hn ?_
  rw [← GlobalTheory.Decompl.crd_natCast_mul, h, map_zero]
namespace PiSys
variable {e : ℕ} [NeZero e] (O) (K : Type) [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (ϖ : PiSys l e)
theorem exists_iS : ∃ g : S O K e →ₐ[O] OCr l O,
    ∀ x : A O K, g ⟨x, A_le_S l e x.2⟩ = toOCr l O (ϖ.iA O K x) := by
  have := complete_OCr (l := l) (O := O)
  refine exists_extend_S l e (fun _ => nat_cancel_OCr hl.out.ne_zero) ((toOCr l O).comp (ϖ.iA O K)) fun q => ?_
  obtain ⟨d, hd⟩ := ϖ.exists_dpow_teich q
  refine ⟨1 ⊗ₜ d, ?_⟩
  have h := congrArg (Algebra.TensorProduct.includeRight : Per.Acris l →ₐ[ℤ_[l]] OCr l O) hd
  rw [map_mul, map_natCast, map_pow] at h
  rw [AlgHom.comp_apply, iA_u]
  exact h
def iS : S O K e →ₐ[O] OCr l O := (ϖ.exists_iS O K).choose
def iSl : invL l (S O K e) →ₐ[O] OB l O where
  toRingHom := IsLocalization.Away.lift (l : S O K e) (g := ((toOB l O).comp (ϖ.iS O K)).toRingHom)
    (by rw [map_natCast]; exact isUnit_l_OB)
  commutes' o := (IsLocalization.Away.lift_eq (S := invL l (S O K e)) (l : S O K e) _
    (algebraMap _ _ o)).trans (((toOB l O).comp (ϖ.iS O K)).commutes o)
variable {O}
def iC : (ZMod a → S O K e) →ₐ[O] OCr l O := glue (constC t) (ϖ.iS O K)
def iB : (ZMod a → invL l (S O K e)) →ₐ[O] OB l O := glue (constB t) (ϖ.iSl O K)
variable (O a) in

def muDiv (g : ↥(GK (ϖ.field a))) (n : ℕ) : OCr l O :=
  1 ⊗ₜ dpow (ϖ.mu g) (ϖ.theta_mu (ϖ.gal_pi a g)) n
end PiSys
end Coeff
end GlobalTheory.BKReal


