-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.lemK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:27:01.842066+00:00
-- url     : https://prove2.me/submissions/6a4ef5cb-0892-487c-a529-868ef73c1bc1

import Mathlib
import Definitions.hex_61.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsExpSmulA
import Definitions.hex_85.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ZpowNeOneOfClose
import Definitions.hex_74.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSZeroSplit
import Theorems.hex_2b.hex_54.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_smulS_zero_split
import Theorems.hex_52.hex_5c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_chi_zpow_ne_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_41.hex_54.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_LB_smulS
import Theorems.hex_06.hex_d2.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_X_pow
import Theorems.hex_dc.hex_dc.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_mul
import Theorems.hex_6e.hex_40.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_expCritN_of
import Theorems.hex_fc.hex_9e.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_expRing_of
import Theorems.hex_52.hex_4c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_expRules_of
import Theorems.hex_58.hex_be.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_isExp_self
import Theorems.hex_11.hex_c2.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_isExp_smulA
import Theorems.hex_91.hex_9b.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_isExp_unique
import Theorems.hex_58.hex_7c.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_p_ne_zero_LL
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_a4.Thm_Formalism_MainNotions_UnusedSlot80_LevR_filLev_anti
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {LL' : Type} [Field LL'] {V : Type} [AddCommGroup V] [Module LL' V]
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [NeZero n] (hdom : IsDomain O) (hFr : IsFractionRing O LL)
    (h1 : Formalism.MainNotions.DeltaInvariantLattices.WachLatticeFree W) (h3 : Formalism.MainNotions.DeltaInvariantLattices.P3W W) (h4 : Formalism.MainNotions.WachCoordinates.LevelMapHodgeFiltration W)
    (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (hD : Formalism.MainNotions.RamifiedCoefficientChains.DdREqDcris PD LL) (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W)
    (hN : GamN W) (hA' : GamA W) (hΓ : GamNΔ W) (hΔ : PtTrans W) : Formalism.MainNotions.RamifiedCoefficientChains.Sh.LemK W := by
  intro hA T hT i ζ hζ x d hDL hd ⟨j, hj⟩
  have hp := p_ne_zero_LL W
  obtain ⟨-, -, hAdd, hO, -, hGam, -⟩ := expRules_of W h4 hN hA' hA T hT i ζ hζ
  have hCr := expCritN_of W hA hdom hFr h1 h3 h4 h5 hD hR hΓ hΔ T hT i ζ hζ x d hDL hd
  have hLv1 : ∀ (z : ↥(W.N T)) (k : ℤ), W.levN T i ζ z k ∈ Formalism.MainNotions.WachCoordinates.FilLev W T i 0 (-k) :=
    (h4 T hT i 0 ζ (by rwa [zero_add, pow_one])).1
  have hFl : Antitone (Formalism.MainNotions.WachCoordinates.FilLev W T i 0) := Formalism.MainNotions.UnusedSlot80.LevR.filLev_anti W T i 0
  have hcoef : ∀ k : ℤ, k ≠ 0 → d k ∈ Formalism.MainNotions.WachCoordinates.FilLev W T i 0 (-k) := by
    intro k hk
    have hE := hO (((PD.p : ℕ) : O) ^ j) _ _ (hAdd _ _ _ _ (hGam x d hd) (hO (-1) x d hd))
    have hz : ((PD.p : ℕ) : O) ^ j • (W.γ T x + (-1 : O) • x) ∈ W.N T := by
      rw [neg_one_smul, ← sub_eq_add_neg]; exact hj
    have huq := congrFun (isExp_unique W T i ζ hE (isExp_self W T i ζ hz)) k
    have hmem := hLv1 ⟨_, hz⟩ k
    rw [← huq] at hmem
    simp only [Pi.add_apply] at hmem
    have e : algebraMap O LL (((PD.p : ℕ) : O) ^ j) •
        ((algebraMap O LL (W.χΓ W.gam : O)) ^ k • d k + algebraMap O LL (-1) • d k) =
        (algebraMap O LL (((PD.p : ℕ) : O) ^ j) * ((algebraMap O LL (W.χΓ W.gam : O)) ^ k - 1)) •
          d k := by
      rw [map_neg, map_one, neg_one_smul, ← sub_eq_add_neg, mul_smul, sub_smul, one_smul]
    have hc0 : algebraMap O LL (((PD.p : ℕ) : O) ^ j) *
        ((algebraMap O LL (W.χΓ W.gam : O)) ^ k - 1) ≠ 0 := by
      refine mul_ne_zero ?_ (sub_ne_zero.2 (chi_zpow_ne_one W hA k hk))
      rw [map_pow, map_natCast]; exact pow_ne_zero _ hp
    rw [e] at hmem
    have := (Formalism.MainNotions.WachCoordinates.FilLev W T i 0 (-k)).smul_mem
      (algebraMap O LL (((PD.p : ℕ) : O) ^ j) * ((algebraMap O LL (W.χΓ W.gam : O)) ^ k - 1))⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  refine ⟨hcoef, fun y hy => ⟨?_, ?_⟩⟩
  · obtain ⟨u, hu, hlq⟩ := (expRing_of W hR hA i ζ hζ).1
    obtain ⟨m, hm⟩ := hd.1
    have hEq := isExp_unique W T i ζ (isExp_self W T i ζ hy) (isExp_smulA W T i ζ hd _)
    have hc := hLv1 ⟨_, hy⟩ (y : ℤ)
    rw [hEq, map_pow, hlq, mul_pow, mul_comm, smulS_mul hm, smulS_X_pow (LB_smulS hm _)] at hc
    simp only [sub_self] at hc
    have hsplit := smulS_zero_split hFl hm (fun k hk => hcoef k (by omega)) (u ^ y)
    have h2 : PowerSeries.constantCoeff (u ^ y) • d 0 ∈ Formalism.MainNotions.WachCoordinates.FilLev W T i 0 (-(y : ℤ)) := by
      have := Submodule.sub_mem _ hc (hFl (show -(y : ℤ) ≤ 1 by omega) hsplit)
      rwa [sub_sub_cancel] at this
    have hcu : PowerSeries.constantCoeff (u ^ y) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ (PowerSeries.isUnit_iff_constantCoeff.1 hu).ne_zero
    have := (Formalism.MainNotions.WachCoordinates.FilLev W T i 0 (-(y : ℤ))).smul_mem
      (PowerSeries.constantCoeff (u ^ y))⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ hcu, one_smul] at this
  · constructor
    · intro hx
      have := (hCr ⟨y, hy⟩).1 hx 0
      simpa using this
    · intro h0
      refine (hCr ⟨y, hy⟩).2 fun k => ?_
      by_cases hk : k = 0
      · subst hk; simpa using h0
      · exact hcoef k hk
end Formalism.MainNotions.N.Pv.LocalLengthBound
