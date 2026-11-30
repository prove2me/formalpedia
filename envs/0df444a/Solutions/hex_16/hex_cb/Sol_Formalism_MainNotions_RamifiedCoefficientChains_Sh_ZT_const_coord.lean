-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT.const_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:00:17.597132+00:00
-- url     : https://prove2.me/submissions/26f509ac-a19a-49e4-872e-0eaefc1776f4

import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_79.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingHypothesesOfCrystalline
import Theorems.hex_a5.hex_2b.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_dl__pow_aa4cda1a37c4
import Theorems.hex_8d.hex_08.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_dl_sub
import Theorems.hex_87.hex_47.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_dl_smulO
import Theorems.hex_61.hex_e7.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT__pow_mem_pullJ_2e7ec2514949
import Theorems.hex_49.hex_68.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_evalZero_mul
import Theorems.hex_8f.hex_75.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_evalZero_X_eq_pi0
import Theorems.hex_ea.hex_ea.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_evalZero_C
import Theorems.hex_37.hex_94.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_evalZero_sub
import Theorems.hex_0f.hex_e3.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_trunc_dl
import Theorems.hex_70.hex_8f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_smulO_eq
import Theorems.hex_b2.hex_d6.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_trunc_split
import Theorems.hex_d1.hex_4b.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_dl_of____ceb37404764a
import Theorems.hex_06.hex_26.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_p_ne_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
open Classical
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open Formalism.MainNotions.CrystallineLiftingInputs (DL InPN pullJ fMX TCase IsTrunc InI IsSer IsRem eY PolesFin TTool2 THor)
open Formalism.MainNotions.LiftingTheory (qp pk CaseA)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W} {T : LocLat G Qp LL O}
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
theorem _root_.solution [IsDomain O] (hR9 : R9 W T) (hO : ∀ c : O, ((PD.p : ℕ) : O) * c = 0 → c = 0)
    {i : ZMod n} {j X σ r : ℕ} {e : Fin r → W.DD T}
    (hU : ∀ x ∈ pullJ W T i j, DL W T (i + (j : ZMod n)) x →
      ∃! a : Fin r → PowerSeries O, x = ∑ k, at0 W (a k) • ((W.φD T) ^ j) (e k))
    (he1 : ∀ k, e k ∈ W.N T ∧ DL W T i (e k)) {k : Fin r} {zk : W.DD T} (hI : InI W T i (e k))
    (ht : IsTrunc W T i j 1 X σ (e k) zk) (FinalFormK : Fin r → PowerSeries O)
    (hZk : zk = ∑ m, at0 W (FinalFormK m) • ((W.φD T) ^ j) (e m)) (hzJ : zk ∈ pullJ W T i j) :
    ∀ m, PowerSeries.constantCoeff (FinalFormK m) = if m = k then ((PD.p : ℕ) : O) ^ σ else 0 := by
  set vv : Fin r → W.DD T := fun m => ((W.φD T) ^ j) (e m) with hvv
  obtain ⟨E, x', hx'J, hx'⟩ := trunc_split hR9 ht
  have hyD : DL W T (i + (j : ZMod n)) (((PD.p : ℕ) : O) ^ E • (((PD.p : ℕ) : O) ^ σ • vv k - zk)) :=
    dl_smulO W _ (dl_sub W (dl_smulO W _ (dl_φpow W (he1 k).2 j)) (trunc_dl hR9 hO hI ht))
  have hyJ : ((PD.p : ℕ) : O) ^ E • (((PD.p : ℕ) : O) ^ σ • vv k - zk) ∈ pullJ W T i j :=
    Submodule.smul_of_tower_mem _ _ (Submodule.sub_mem _ (Submodule.smul_of_tower_mem _ _
      (φpow_mem_pullJ W (he1 k).1 (he1 k).2 j)) hzJ)
  have hx'D : DL W T (i + (j : ZMod n)) x' := dl_of_π₀ hR9 hyD hx'
  obtain ⟨b, hb⟩ := (hU x' hx'J hx'D).exists
  have hs : ∑ m, (algebraMap O (LetA O n) (if m = k then ((PD.p : ℕ) : O) ^ σ else 0)) • vv m =
      ((PD.p : ℕ) : O) ^ σ • vv k := by
    rw [Finset.sum_eq_single k (fun m _ hm => by rw [if_neg hm, map_zero, zero_smul]) (by simp),
      if_pos rfl, algebraMap_smul]
  have e1 : ((PD.p : ℕ) : O) ^ E • (((PD.p : ℕ) : O) ^ σ • vv k - zk) =
      ∑ m, at0 W (PowerSeries.C (((PD.p : ℕ) : O) ^ E) *
        (PowerSeries.C (if m = k then ((PD.p : ℕ) : O) ^ σ else 0) - FinalFormK m)) • vv m := by
    rw [hZk, ← hs, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← sub_smul, smulO_eq, smul_smul, evalZero_mul W hR9.hz, evalZero_sub W hR9.hz, evalZero_C, evalZero_C]
  have e2 : ((PD.p : ℕ) : O) ^ E • (((PD.p : ℕ) : O) ^ σ • vv k - zk) =
      ∑ m, at0 W (PowerSeries.X * b m) • vv m := by
    rw [hx', hb, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_smul, evalZero_mul W hR9.hz, evalZero_X_eq_pi0 W hR9.hz]
  have huq := (hU _ hyJ hyD).unique e1 e2
  intro m
  have hm := congrArg PowerSeries.constantCoeff (congrFun huq m)
  simp only [map_mul, map_sub, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, zero_mul] at hm
  have hm2 := (mul_eq_zero.1 hm).resolve_left (pow_ne_zero _ (p_ne_zero W))
  rw [sub_eq_zero] at hm2
  exact hm2.symm
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
