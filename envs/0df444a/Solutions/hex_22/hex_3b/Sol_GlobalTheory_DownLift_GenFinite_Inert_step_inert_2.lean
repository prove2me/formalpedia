-- Prove2me | solution 2 for GlobalTheory.DownLift.GenFinite.Inert.step_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T05:41:19.207142+00:00
-- url     : https://prove2.me/submissions/a970fb36-d2fb-4b21-b27d-38ae6fb241ea

import Mathlib
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert
import Definitions.hex_4b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedLocalPairActsOnVacuaByHeisenbergComb
import Definitions.hex_66.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweUnramifiedAllVacua
import Definitions.hex_6c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnramifiedLocalPairOfInertWeilDatum
import Definitions.hex_aa.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperspecialFixesAllChainVacuaAtInertPrime
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingCharactersUnramifiedOffLevels
import Definitions.hex_f7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelOperatorsAtPrimeOffLevelDatum
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockVectorsChainIsVacuumOffThetaLevels
import Definitions.hex_0e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperspecialFixesVacuaGoodInertPlace
import Definitions.hex_c6.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLocalGenerationInertPlaceOffLevel
import Theorems.hex_73.hex_58.Thm_GlobalTheory_DownLift_GenFinite_Inert_gen_killed
import Theorems.hex_fc.hex_c4.Thm_GlobalTheory_DownLift_GenFinite_Inert_rel_transfer_at
import Theorems.hex_30.hex_58.Thm_GlobalTheory_DownLift_GenFinite_Inert_commAt_om
import Theorems.hex_87.hex_4e.Thm_GlobalTheory_DownLift_GenFinite_Inert_commAt_heis
import Theorems.hex_8a.hex_7d.Thm_GlobalTheory_DownLift_GenFinite_Inert_commAt_one
import Theorems.hex_bc.hex_0f.Thm_GlobalTheory_DownLift_GenFinite_Inert_CommAt_vac
import Theorems.hex_77.hex_72.Thm_GlobalTheory_DownLift_GenFinite_Inert_mem_dropPl
import Theorems.hex_a0.hex_40.Thm_GlobalTheory_DownLift_GenFinite_Inert_suppIn_of_drop
import Theorems.hex_84.hex_4b.Thm_GlobalTheory_DownLift_GenFinite_Inert_suppF_of_drop
import Theorems.hex_63.hex_f4.Thm_GlobalTheory_DownLift_GenFinite_Inert_suppIn_of_suppF
import Theorems.hex_38.hex_dd.Thm_GlobalTheory_DownLift_GenFinite_Inert_exists_fixed
import Theorems.hex_78.hex_81.Thm_GlobalTheory_DownLift_GenFinite_Inert_pure_one
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_2e.hex_7a.Thm_Formalism_L2_Theta_r_odd
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_11.hex_04.Thm_GlobalTheory_EtaProduct_cA_algebraMap
import Theorems.hex_55.hex_67.Thm_GlobalTheory_FinWeilO_IsLatRep_inert
import Theorems.hex_c6.hex_b3.Thm_GlobalTheory_FinWeilO_cA_algebraMap
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_FixAllGood_unrPl_chrTh
import Theorems.hex_1f.hex_55.Thm_GlobalTheory_GoodPrimes_isConjPl_iff
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e5.hex_f8.Thm_GlobalTheory_Hk3_SplitMatch_unr
import Theorems.hex_da.hex_db.Thm_GlobalTheory_IdemSupport_cA_algebraMap
import Theorems.hex_68.hex_b0.Thm_GlobalTheory_IdemSupport_exists_comp
import Theorems.hex_c4.hex_1d.Thm_GlobalTheory_IdemSupport_exists_isPrimeIdem
import Theorems.hex_d0.hex_00.Thm_GlobalTheory_IdemSupport_isConjPl_iff
import Theorems.hex_f0.hex_8d.Thm_GlobalTheory_IdemSupport_placeIdem_unique
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_IdemSupport_place_idem
import Theorems.hex_72.hex_15.Thm_GlobalTheory_IdemSupport_under_cP
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_e2.hex_a3.Thm_GlobalTheory_InertChar_core
import Theorems.hex_13.hex_98.Thm_GlobalTheory_InertDoubleCoset_core
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_1c.hex_ba.Thm_GlobalTheory_LevOp_level_operators
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_PlaceModel_symplO_smul
import Theorems.hex_87.hex_5e.Thm_GlobalTheory_PlaceModel_symplO_zero_right
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_88.hex_7e.Thm_GlobalTheory_SplitScalar_heisL_apply
import Theorems.hex_27.hex_14.Thm_GlobalTheory_SplitScalar_heisO_add_of_orth
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_24.hex_75.Thm_GlobalTheory_SplitScalar_symplO_smul
import Theorems.hex_a5.hex_30.Thm_GlobalTheory_SplitScalar_symplO_zero_right
import Theorems.hex_c0.hex_46.Thm_GlobalTheory_T_splittingCharacters_unramified_offLevels
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_UU_IsCPMap_exists_comp
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_51.hex_eb.Thm_GlobalTheory_VacFixInert_inert_data
import Theorems.hex_96.hex_df.Thm_GlobalTheory_VacFixInert_r_odd
import Theorems.hex_38.hex_c3.Thm_GlobalTheory_VacFixInert_vacFix_of_inert
import Theorems.hex_9e.hex_00.Thm_GlobalTheory_VacGood_fock_vacua_good
import Theorems.hex_ab.hex_e6.Thm_GlobalTheory_WeilChange_heisO_smul
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenFinite GlobalTheory.DownLift.GenFinite.Inert
open GlobalTheory.Hk3
open GlobalTheory.SplitScalar GlobalTheory.FinWeilO GlobalTheory.IdemSupport
variable {D : D7}
set_option maxHeartbeats 1600000
namespace GlobalTheory.DownLift.GenFinite.Inert
theorem _root_.solution : GlobalTheory.Hk3.HoweUnram → ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.LiftRows.Given R F → R.FullP → ∀ (i : Fin D.R.m) (t : T) (Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))) (v : HeightOneSpectrum (𝓞 D.host.F)), v ∈ Sb → (∀ ε, IsPlaceIdem D v ε → ∀ e, IsSplitIdem D e → e * algebraMap (AF D.host.F) (AE D) ε = 0) → (∀ PP, PP ∈ R.Pg ∨ PP ∈ R.Q t → ¬ GlobalTheory.DownLift.GenFinite.Over PP v) → ∀ (f : WO (Vc D i) (Wc D i) → ℂ), GlobalTheory.DownLift.GenFinite.TypeIn R i t Sb f → GlobalTheory.DownLift.GenFinite.CleanIn R i t Sb f → GlobalTheory.DownLift.GenFinite.LikeOff R i t Sb f → f ∈ Submodule.span ℂ (GlobalTheory.DownLift.GenFinite.StepGen R i t (GlobalTheory.DownLift.GenFinite.dropPl Sb v)) := by
  intro hH D G _ _ Pl0 T A Ks _ _ _ R F hG hFP i t Sb v hv hns hoff f hT hCl hL
  classical
  have hC := hG.core
  obtain ⟨Φ, hΦ⟩ := exists_comp D
  obtain ⟨P, rfl, hP⟩ := exists_fixed hns
  obtain ⟨ε, hε, -, hc, hpi⟩ := GlobalTheory.VacFixInert.inert_data hP
  obtain ⟨e, e', he⟩ := exists_isPrimeIdem hΦ P
  obtain ⟨rfl, rfl⟩ := hpi e e' he
  set e := algebraMap (AF D.host.F) (AE D) ε with he_def
  have hee : e * e = e := place_idem hΦ hε
  have hce : cA D e = e := GlobalTheory.IdemSupport.cA_algebraMap ε
  have hgood : Good R t P := fun PP h => by
    refine ⟨fun h' => hoff PP h (by rw [h']; rfl), fun h' => hoff PP h ?_⟩
    have h1 := under_cP PP
    rw [← (isConjPl_iff PP P).1 h'] at h1
    exact congrArg HeightOneSpectrum.asIdeal h1.symm
  have hV : (Vc D i).rank = D.R.r + D.R.t := D.sp.V_rank _ (Nat.le_add_left _ _) i.2
  have hWr : (Wc D i).rank = D.R.r := D.sp.W_rank _ (Nat.le_add_left _ _) i.2
  have unr := GlobalTheory.FixAllGood.unrPl_chrTh ((GlobalTheory.T.splittingCharacters_unramified_offLevels R F hC.lev t P hgood).2 ((i : ℕ) + 1) (by omega) i.2)
      (GlobalTheory.T.splittingCharacters_unramified_offLevels R F hC.lev t P hgood).1
  have hr : Odd D.R.r := GlobalTheory.VacFixInert.r_odd
  have ht : Odd D.R.t := D.R.t_odd
  have hfx : VacFix R.ψ (R.ωP i t) P :=
    GlobalTheory.VacFixInert.vacFix_of_inert R.ψ (R.ωP i t) P (hFP i t).inert
      (by rw [hV, hWr]; have := ht.pos; omega) (by left; rw [hV]; exact hr.add_odd ht) hP unr.1 unr.2
  have hW := (hFP i t).datum
  obtain ⟨n, hβ⟩ := hC.lev.βV i
  have hlev := (GlobalTheory.LevOp.level_operators (Vc D i) (R.βV i) (R.ΛV i) (1 ^ n) (R.datVt i t) hβ P
      (by rw [one_pow, Nat.cast_one]; exact (Ideal.ne_top_iff_one _).1 P.isPrime.ne_top) hgood).1
  have hvP : IsVacAt R.ψ _ _ P (R.vP i t) := by
    have h := (GlobalTheory.VacGood.fock_vacua_good R F hC t P hgood).2.2 i 1
    have e1 : R.ptP i t 1 = R.vP i t := pure_one _ _
    rwa [e1] at h
  have hK : ∀ k ∈ hyp (Vc D i) P, R.ωP i t (k, 1) f = f := fun k hk => by
    obtain ⟨-, a, a', ha, sk⟩ := id hk
    rw [(hpi a a' ha).2] at sk
    rw [hT.2 k (hlev k hk).1 (suppIn_of_suppF hv hε sk), (hlev k hk).2, inv_one, one_smul]
  refine Submodule.span_mono ?_ (gen_killed hH hW hP hfx he hT.1 hK)
  rintro _ ⟨g, s, hs, hA, rfl⟩
  refine ⟨g, s, ⟨hs.1, fun κ hκ hsup => ?_⟩, fun PP a ha tr z hz hov κ hκ hsup => ?_, ⟨hs.1, fun c hc h0 => ?_⟩, rfl⟩
  · have h := hA (R.ωP i t (κ, 1) - (levChi (Vc D i) (R.βV i) (R.datVt i t) κ)⁻¹ • 1)
      ((commSub _ _ _ e).sub_mem (commAt_om hW (suppF_of_drop hsup hε)) ((commSub _ _ _ e).smul_mem _ commAt_one))
      (sub_eq_zero.2 (hT.2 κ hκ (suppIn_of_drop hsup)))
    exact sub_eq_zero.1 h
  · have e1 : ∀ φ, avgW R i t PP a tr z κ φ = (∑ g, (mirC R i PP a tr z g *
        (levChi (Vc D i) (R.βV i) (flagL (R.datVt i t)) (κ g))⁻¹) • R.ωP i t ((κ g)⁻¹, 1)) φ := fun φ => by
      rw [LinearMap.sum_apply]; rfl
    rw [e1]
    refine hA _ ((commSub _ _ _ e).sum_mem fun g _ => ?_) ?_
    · by_cases hg : mirC R i PP a tr z g = 0
      · rw [hg, zero_mul, zero_smul]; exact (commSub _ _ _ e).zero_mem
      · exact (commSub _ _ _ e).smul_mem _
          (commAt_om hW ((suppGroup _ (1 - e)).inv_mem (suppF_of_drop (hsup g hg) hε)))
    · rw [← e1]
      obtain ⟨w, hw, how⟩ := hov
      exact hCl PP a ha tr z hz ⟨w, (mem_dropPl.1 hw).2, how⟩ κ hκ fun g hg => suppIn_of_drop (hsup g hg)
  · have hz : ∀ u : WO (Vc D i) (Wc D i), e • (1 - e) • u = 0 := fun u => by
      rw [smul_smul, mul_sub, mul_one, hee, sub_self, zero_smul]
    have hh : ∀ u : WO (Vc D i) (Wc D i), IsHalf e (e • u) := fun u => by rw [isHalf_iff, smul_smul, hee]
    have hoffu : ∀ u : c.support, OffPl Sb ((1 - e) • (u : WO (Vc D i) (Wc D i))) := fun u => by
      refine ⟨(finSub _ _).smul_mem (1 - e) (hc u u.2).1, fun w hw ε' hε' a b => ?_⟩
      by_cases hwv : w = P.under (𝓞 D.host.F)
      · subst hwv
        rw [placeIdem_unique hε' hε]
        exact congrFun (congrFun (hz u) a) b
      · rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm, (hc u u.2).2 w (mem_dropPl.2 ⟨hwv, hw⟩) ε' hε' a b, mul_zero]
    have hcm : ∀ u : c.support, CommAt R.ψ _ _ e (c u • heisL R.ψ _ _ ((1 - e) • (u : WO (Vc D i) (Wc D i)))) := fun u =>
      (commSub _ _ _ e).smul_mem _ (commAt_heis hW.std hce (hoffu u).1 (hz u))
    have hdec : ∀ φ, (c.sum fun u z => z • heisO R.ψ (Vc D i) (Wc D i) u φ) =
        ∑ u : c.support, heisO R.ψ _ _ (e • (u : WO (Vc D i) (Wc D i)))
          ((c u • heisL R.ψ _ _ ((1 - e) • (u : WO (Vc D i) (Wc D i)))) φ) := fun φ => by
      rw [Finsupp.sum, ← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : symplO _ _ (e • (u : WO (Vc D i) (Wc D i))) ((1 - e) • (u : WO (Vc D i) (Wc D i))) = 0 := by
        rw [symplO_smul, hce, hz, symplO_zero_right]
      rw [LinearMap.smul_apply, heisO_smul, heisL_apply, ← heisO_add_of_orth _ _ _ h1, ← add_smul, add_sub_cancel, one_smul]
    have hpi' : ∀ e' f', IsPrimeIdem P e' f' → e' = e := fun e' f' h => (hpi e' f' h).1
    rw [hdec] at h0 ⊢
    refine rel_transfer_at hW hP hfx he _ (fun u => hh _) _ _ (fun u => (hcm u).vac hpi' hce hvP)
      (fun u => (hcm u).vac hpi' hce hs) (fun a ha => ?_) h0
    have e1 : ∀ φ, ∑ u : c.support, a u • (c u • heisL R.ψ _ _ ((1 - e) • (u : WO (Vc D i) (Wc D i)))) φ =
        (∑ u : c.support, a u • (c u • heisL R.ψ _ _ ((1 - e) • (u : WO (Vc D i) (Wc D i))))) φ := fun φ => by
      rw [LinearMap.sum_apply]; rfl
    let c' : WO (Vc D i) (Wc D i) →₀ ℂ :=
      ∑ u : c.support, Finsupp.single ((1 - e) • (u : WO (Vc D i) (Wc D i))) (a u * c u)
    have e2 : ∀ φ, (c'.sum fun u z => z • heisO R.ψ (Vc D i) (Wc D i) u φ) =
        ∑ u : c.support, a u • (c u • heisL R.ψ _ _ ((1 - e) • (u : WO (Vc D i) (Wc D i)))) φ := fun φ => by
      rw [← Finsupp.linearCombination_apply ℂ, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finsupp.linearCombination_single, mul_smul]
      rfl
    have hc' : c' ∈ Finsupp.supported ℂ ℂ {u | OffPl Sb u} :=
      Submodule.sum_mem _ fun u _ => Finsupp.single_mem_supported ℂ _ (hoffu u)
    rw [e1]
    refine hA _ ((commSub _ _ _ e).sum_mem fun u _ => (commSub _ _ _ e).smul_mem _ (hcm u)) ?_
    rw [← e1, ← e2]
    exact hL.2 c' (fun u hu => hc' hu) ((e2 _).trans ha)
end GlobalTheory.DownLift.GenFinite.Inert
