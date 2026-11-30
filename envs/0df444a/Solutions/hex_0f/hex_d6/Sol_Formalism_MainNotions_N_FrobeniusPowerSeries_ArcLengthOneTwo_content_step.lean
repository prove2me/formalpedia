-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthOneTwo.content_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:53:16.08611+00:00
-- url     : https://prove2.me/submissions/c5dbbe71-25a5-4635-a48d-b86d7f4fe304

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_6b.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCaseAOfP9
import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
import Definitions.hex_e1.hex_78.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ContentStep
import Theorems.hex_7f.hex_ef.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthOneTwo_content_div
import Theorems.hex_77.hex_c3.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthOneTwo_l_mem_max
import Theorems.hex_5f.hex_79.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthOneTwo_letE_idem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_86.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_dist_ps
import Theorems.hex_2d.hex_31.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_p_ne_zero
import Theorems.hex_79.hex_55.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_ps_letter
import Theorems.hex_19.hex_66.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_ringData_of_caseA_of_p9
import Theorems.hex_fa.hex_76.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_sat_A_core
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_34.hex_cd.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__A_letE_a31227fbc73d
import Theorems.hex_33.hex_97.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_____cc_7c062fb0dc6c
import Theorems.hex_9c.hex_ef.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_cc__pow_0e7f9c4458e6
import Theorems.hex_b5.hex_2c.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_dist__pow_a0afbcba0901
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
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
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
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
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthOneTwo
open PowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [FiniteDimensional Qp LL]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthOneTwo
theorem _root_.solution (W : LocWach PD LL O v n) (hcase : Formalism.MainNotions.LiftingTheory.CaseA W) (hP9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hO : ∀ x : O, 0 ≤ v (algebraMap O LL x)) (c : ZMod n) (b₀ y κ : ℕ) (hy : 1 ≤ y) (f : W.EE) (x : O)
    (h1 : InFr W c 1 (qA W ^ b₀) f)
    (h2 : InFr W c (ps W 1 ^ y) (qA W ^ b₀)
      (lE W κ * f - algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE x)) :
    ∃ x'' : O, InFr W c (ps W 1 ^ y) (qA W ^ b₀)
      (lE W (deA PD.p b₀ y) * f - algebraMap (LetA O n) W.EE (letE c) * algebraMap O W.EE x'') := by
  haveI : Fact PD.p.Prime := Fact.mk PD.hp
  have hR := GS.ringData_of_caseA_of_p9 W hcase hP9
  have hp0 := GS.p_ne_zero W
  have hlm := l_mem_max W hO
  obtain ⟨u₀, hu₀, e1⟩ := h1
  obtain ⟨u₁, hu₁, e2⟩ := h2
  have hlE : ∀ k : ℕ, algebraMap (LetA O n) W.EE (lA W ^ k) = lE W k := by
    intro k; simp [lA, lE]
  have hxE : ∀ z : O, algebraMap (LetA O n) W.EE (algebraMap O (LetA O n) z) = algebraMap O W.EE z :=
    fun z => (IsScalarTower.algebraMap_apply O (LetA O n) W.EE z).symm
  have hlA : ∀ z : O, ∀ k : ℕ, algebraMap O (LetA O n) (((PD.p : ℕ) : O) ^ k * z) =
      lA W ^ k * algebraMap O (LetA O n) z := by
    intro z k; simp [lA, map_mul, map_pow, map_natCast]

  have hG : letE c * (lA W ^ κ * u₀ - qA W ^ b₀ * algebraMap O (LetA O n) x) =
      letE c * ps W 1 ^ y * u₁ := by
    apply W.EE_inj
    simp only [map_mul, map_sub, map_one, mul_one, hlE, hxE] at e1 e2 ⊢
    linear_combination e2 - lE W κ * e1

  have hGc := congrFun hG c
  have hLc : (letE (O := O) c : LetA O n) c = 1 := by simp [letE]
  have hlAc : (lA W) c = C ((PD.p : ℕ) : O) := by simp [lA]
  have hxc : (algebraMap O (LetA O n) x) c = C x := rfl
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, hLc, one_mul, hlAc, hxc] at hGc

  obtain ⟨-, ⟨w, hw⟩, -, -⟩ := hR
  have hq : qA W c = W.π₀ c + C ((PD.p : ℕ) : O) := by simp [qA, lA]
  have hPc : ps W 1 c = (w : LetA O n) c * W.π₀ c * qA W c ^ (PD.p - 1) + C ((PD.p : ℕ) : O) := by
    rw [GS.ps_letter 1 c, pow_one, hw]; rfl
  have hp1 : 1 ≤ PD.p := PD.hp.one_lt.le
  have hQp : qA W c ^ PD.p = qA W c ^ (PD.p - 1) * qA W c := by
    rw [← pow_succ, Nat.sub_add_cancel hp1]
  have hP : ps W 1 c = C ((PD.p : ℕ) : O) * (1 - (w : LetA O n) c * qA W c ^ (PD.p - 1)) +
      (w : LetA O n) c * qA W c ^ PD.p := by
    rw [hPc, hQp]
    have hπ : W.π₀ c = qA W c - C ((PD.p : ℕ) : O) := by rw [hq]; ring
    rw [hπ]; ring
  have hcc0 : constantCoeff (W.π₀ c) = 0 := GS.π₀₁_cc (GS.ringData_of_caseA_of_p9 W hcase hP9)
  have hccq : constantCoeff (qA W c) = ((PD.p : ℕ) : O) := by
    rw [hq, map_add, hcc0, constantCoeff_C, zero_add]
  have hε : IsUnit (1 - (w : LetA O n) c * qA W c ^ (PD.p - 1)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_mul, map_pow, hccq]
    apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
    rw [← IsLocalRing.mem_maximalIdeal]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hlm _ (by have := PD.hp.two_le; omega))
  have hPd : IsDist (ps W 1 c) := GS.dist_ps (GS.ringData_of_caseA_of_p9 W hcase hP9) 1 (GS.dist_φpow (GS.ringData_of_caseA_of_p9 W hcase hP9) 1) c
  have hPw : 1 ≤ wdeg (ps W 1 c) := by
    unfold wdeg
    have hne : ((ps W 1 c).map (IsLocalRing.residue O)).order ≠ ⊤ := by
      rw [Ne, order_eq_top]; exact hPd
    have hcc : constantCoeff ((ps W 1 c).map (IsLocalRing.residue O)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        GS.ps_letter 1 c, map_add, GS.cc_φpow (GS.ringData_of_caseA_of_p9 W hcase hP9) 1 c, constantCoeff_C, zero_add]
      exact (IsLocalRing.residue_eq_zero_iff _).2 hlm
    have h1 : 1 ≤ ((ps W 1 c).map (IsLocalRing.residue O)).order :=
      one_le_order_iff_constCoeff_eq_zero.2 hcc
    rw [← ENat.natCast_toNat hne] at h1
    exact_mod_cast h1
  obtain ⟨x', hx'⟩ := content_div hlm hp0 hε hP hPd hPw b₀ y κ hy x hGc

  by_cases hκ : κ ≤ deA PD.p b₀ y
  · refine ⟨((PD.p : ℕ) : O) ^ (deA PD.p b₀ y - κ) * x, lA W ^ (deA PD.p b₀ y - κ) * u₁,
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.natCast_mem _ _) _) hu₁, ?_⟩
    have hsplit : lE W (deA PD.p b₀ y) = lE W (deA PD.p b₀ y - κ) * lE W κ := by
      rw [lE, lE, lE, ← pow_add, Nat.sub_add_cancel hκ]
    rw [← hxE, hlA, hsplit]
    simp only [map_mul, map_sub, map_one, mul_one, hlE, hxE] at e2 ⊢
    linear_combination lE W (deA PD.p b₀ y - κ) * e2
  · have hκ' : κ = (κ - deA PD.p b₀ y) + deA PD.p b₀ y := by omega
    have hLmem : (letE (O := O) c : LetA O n) ∈ W.AΔ := fun δ _ => GS.γA_letE W δ c
    have hsat : lA W ^ (κ - deA PD.p b₀ y) *
        (letE c * (lA W ^ deA PD.p b₀ y * u₀ - qA W ^ b₀ * algebraMap O (LetA O n) x')) =
        ps W 1 ^ y * (letE c * u₁) := by
      have hx'' : algebraMap O (LetA O n) x =
          lA W ^ (κ - deA PD.p b₀ y) * algebraMap O (LetA O n) x' := by rw [hx', hlA]
      rw [hx'', hκ', pow_add] at hG
      rw [Nat.add_sub_cancel] at hG
      linear_combination hG
    have hpi : ps W 1 ^ y ∈ PiPs W :=
      Submonoid.pow_mem _ (Submonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_range_self 1))) y
    obtain ⟨y', hy', hz⟩ := GS.sat_A_core (GS.ringData_of_caseA_of_p9 W hcase hP9) hp0 hpi
      (Subalgebra.mul_mem _ hLmem hu₁) _ hsat
    refine ⟨x', y', hy', ?_⟩
    have hid := congrArg (algebraMap (LetA O n) W.EE) (letE_idem (O := O) c)
    have hzE := congrArg (algebraMap (LetA O n) W.EE) hz
    simp only [map_mul, map_sub, map_one, map_pow, mul_one, hlE, hxE] at e1 hid hzE ⊢
    linear_combination lE W (deA PD.p b₀ y) * e1 +
      algebraMap (LetA O n) W.EE (letE c) * hzE -
      (lE W (deA PD.p b₀ y) * algebraMap (LetA O n) W.EE u₀ -
        algebraMap (LetA O n) W.EE (qA W) ^ b₀ * algebraMap O W.EE x') * hid
end Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthOneTwo
