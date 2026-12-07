-- Prove2me | solution 1 for UpperTheory.Gal.Int.Cong.exists_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:35:30.404978+00:00
-- url     : https://prove2.me/submissions/725e5181-2785-49d3-84b4-0b4e274d5b9b

import Definitions.hex_e9.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LimWPhi
import Definitions.hex_0c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLevelAwayAdapted
import Definitions.hex_67.hex_74.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_OpenCompactMap
import Theorems.hex_17.hex_b9.Thm_UpperTheory_Gal_Int_Cong_exists_locLev
import Theorems.hex_0f.hex_46.Thm_UpperTheory_Gal_Int_Cong_map_intU
import Theorems.hex_18.hex_6f.Thm_UpperTheory_Gal_Int_Cong_open_compact_map
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_4b.hex_cf.Thm_GlobalTheory_Chamber_IsOrth_mono
import Theorems.hex_c4.hex_fd.Thm_GlobalTheory_Chamber_IsPar_mono
import Theorems.hex_2f.hex_22.Thm_GlobalTheory_CongL_CongUW2_mono
import Theorems.hex_5a.hex_a3.Thm_GlobalTheory_CongL_SeedWU2_mono
import Theorems.hex_fe.hex_03.Thm_GlobalTheory_Cong_AdaptLev_eq_of_cLoc_eq
import Theorems.hex_a1.hex_fa.Thm_GlobalTheory_Cong_AdaptLev_eq_of_not_apart_of_not_split
import Theorems.hex_24.hex_7d.Thm_GlobalTheory_Cong_AdaptLev_fix_of_fixed
import Theorems.hex_af.hex_d3.Thm_GlobalTheory_Cong_AdaptLev_intU_congr
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_Cong_AdaptLev_intU_le_locU
import Theorems.hex_e8.hex_73.Thm_GlobalTheory_Cong_AdaptLev_isCompact_of_le
import Theorems.hex_3e.hex_8e.Thm_GlobalTheory_Cong_AdaptLev_mem_intU
import Theorems.hex_94.hex_38.Thm_GlobalTheory_Cong_AdaptLev_mem_intU_of
import Theorems.hex_6c.hex_e3.Thm_GlobalTheory_Cong_AdaptLev_mem_levelOf
import Theorems.hex_b6.hex_fb.Thm_GlobalTheory_Cong_AdaptLev_mem_levelOf_iff_of_locU
import Theorems.hex_fb.hex_9b.Thm_GlobalTheory_Cong_AdaptLev_not_apart_symm
import Theorems.hex_49.hex_31.Thm_GlobalTheory_Cong_AdaptLev_not_apart_trans
import Theorems.hex_7b.hex_a3.Thm_GlobalTheory_Cong_LevelExt_one_of_cLoc
import Theorems.hex_58.hex_fd.Thm_GlobalTheory_Cong_LinApprox_mono
import Theorems.hex_64.hex_65.Thm_GlobalTheory_Cong_PolyApprox_mono
import Theorems.hex_8e.hex_09.Thm_GlobalTheory_Cong_not_apart_self
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_GKModule_IsAdmissibleSub_mono
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_27.hex_23.Thm_GlobalTheory_InertTrivial_Gen_intU
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_00.hex_ed.Thm_GlobalTheory_Mem_Base_RootsIn_mono
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_44.hex_5e.Thm_GlobalTheory_T_definiteUnitaryIntegralBelowPlace_compact_open
import Theorems.hex_8e.hex_40.Thm_GlobalTheory_T_exists_vector_fixed_by_product_localLevels
import Theorems.hex_6b.hex_08.Thm_GlobalTheory_T_fixed_of_fixed_by_local_levels
import Theorems.hex_aa.hex_bf.Thm_GlobalTheory_T_isLevelAway_definiteUnitaryLevelFromLocalLevels
import Theorems.hex_08.hex_c3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_mono
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_32.hex_4a.Thm_GroundTheory_LocalField_IsElementaryAt_mono
import Theorems.hex_a5.hex_1d.Thm_GroundTheory_LocalField_IsElementary_mono
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono
import Theorems.hex_77.hex_1f.Thm_UpperTheory_V_BShape_mono
import Theorems.hex_d3.hex_6f.Thm_UpperTheory_V_Chr_SumLe_mono
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.CongW
open GlobalTheory.Cong.AdaptLev
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Cong
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}
namespace UpperTheory.Gal.Int.Cong
theorem _root_.solution {T : Finset (HeightOneSpectrum (𝓞 E))} {U : Submodule ℂ (UA E a → ℂ)} (hU : AutOffT T U)
    {w₀ v' : HeightOneSpectrum (𝓞 E)} (hw₀ : IsSplitAt w₀) (hv' : IsSplitAt v') (hap : Apart v' w₀) :
    ∃ (K : Subgroup (UA E a)) (Kw : Levels E a) (Kv : Subgroup (GL (Fin a) (v'.adicCompletion E))),
      IsLevelAway w₀ K ∧ IsOpen (Kv : Set (GL (Fin a) (v'.adicCompletion E))) ∧
      (∃ φ ∈ U, φ ≠ 0 ∧ ∀ x ∈ K ⊓ Kv.comap (cLoc v'), RU E a x φ = φ) ∧ Kw v' = GlobalTheory.LFun.KGL v' a ∧
      (∀ w, IsSplitAt w → Apart w w₀ → IsOpen (Kw w : Set (GL (Fin a) (w.adicCompletion E))) ∧
        IsCompact (Kw w : Set (GL (Fin a) (w.adicCompletion E)))) ∧
      (∀ w, IsSplitAt w → Apart w v' → (∃ B, SatU U w B) → Kw w = GlobalTheory.LFun.KGL w a) ∧
      (∀ w, ¬ IsSplitAt w → w ∉ T → ∀ x ∈ locU a w, cLoc w x ∈ GlobalTheory.LFun.KGL w a → x ∈ K) ∧
      ∀ w, IsSplitAt w → Apart w w₀ → ∀ x ∈ locU a w, x ∈ K ↔ cLoc w x ∈ Kw w := by
  classical
  obtain ⟨H, hleI, hopen, hfib, hfix, hint, hae⟩ := exists_locLev hU.1 w₀
  have hle : ∀ w, H w ≤ locU a w := fun w => (hleI w).trans (intU_le_locU w)
  have hcpt : ∀ w, IsCompact (H w : Set (UA E a)) := fun w => isCompact_of_le (hleI w) (hopen w) (GlobalTheory.T.definiteUnitaryIntegralBelowPlace_compact_open E a w).1
  obtain ⟨φ, hφU, hφ0, hφH⟩ := GlobalTheory.T.exists_vector_fixed_by_product_localLevels E a U hU.1 w₀ H hle hfib hcpt
    (hae.mono fun w hw x hx => by rw [hw] at hx; exact (mem_intU.1 hx).2 w (not_apart_self w)) hopen (fun w _ => hfix w)
  have hφ := GlobalTheory.T.fixed_of_fixed_by_local_levels E a w₀ H hle hfib hcpt hopen hae φ (hU.1.aut φ hφU) hφH
  let H' : HeightOneSpectrum (𝓞 E) → Subgroup (UA E a) := fun w => if Apart w v' then H w else intU a w
  have h1 : ∀ w, Apart w v' → H' w = H w := fun w h => if_pos h
  have h2 : ∀ w, ¬ Apart w v' → H' w = intU a w := fun w h => if_neg h
  have hleI' : ∀ w, H' w ≤ intU a w := fun w => by
    by_cases h : Apart w v'
    · rw [h1 w h]; exact hleI w
    · rw [h2 w h]
  have hle' : ∀ w, H' w ≤ locU a w := fun w => (hleI' w).trans (intU_le_locU w)
  have hopen' : ∀ w, IsOpen (((H' w).subgroupOf (locU a w)) : Set (locU a w)) := fun w => by
    by_cases h : Apart w v'
    · rw [h1 w h]; exact hopen w
    · rw [h2 w h]; exact (GlobalTheory.T.definiteUnitaryIntegralBelowPlace_compact_open E a w).2
  have hcpt' : ∀ w, IsCompact (H' w : Set (UA E a)) := fun w => isCompact_of_le (hleI' w) (hopen' w) (GlobalTheory.T.definiteUnitaryIntegralBelowPlace_compact_open E a w).1
  have hfib' : ∀ w u, ¬ Apart w u → H' w = H' u := fun w u h => by
    by_cases hw : Apart w v'
    · have hu : Apart u v' := by
        by_contra hu
        exact not_apart_trans h hu hw
      rw [h1 w hw, h1 u hu, hfib w u h]
    · rw [h2 w hw, h2 u (not_apart_trans (not_apart_symm h) hw), intU_congr h]
  have hint' : ∀ w, H w = intU a w → H' w = intU a w := fun w h => by
    by_cases hw : Apart w v'
    · rw [h1 w hw, h]
    · exact h2 w hw
  refine ⟨levelOf a w₀ H', fun w => (H' w).map (cLoc w), (H v').map (cLoc v'),
    GlobalTheory.T.isLevelAway_definiteUnitaryLevelFromLocalLevels E a w₀ H' hle' hfib' hcpt' hopen' (hae.mono hint'), (open_compact_map hv' (hleI v') (hopen v')).1,
    ⟨φ, hφU, hφ0, fun x hx => hφ x ?_⟩, ?_, fun w hw _ => open_compact_map hw (hleI' w) (hopen' w), ?_, ?_, ?_⟩
  · obtain ⟨hx1, y, hy, e⟩ := Subgroup.mem_inf.1 hx
    obtain ⟨g1, g2, g3⟩ := mem_levelOf.1 hx1
    refine mem_levelOf.2 ⟨g1, g2, fun w hw => ?_⟩
    by_cases h : Apart w v'
    · rw [← h1 w h]; exact g3 w hw
    · refine ⟨y, by rw [hfib w v' h]; exact hy, ?_⟩
      have := GlobalTheory.Cong.LevelExt.one_of_cLoc hv' (y * x⁻¹) (by rw [map_mul, map_inv, e, mul_inv_cancel]) w h
      rwa [map_mul, map_inv, mul_inv_eq_one] at this
  · show (H' v').map (cLoc v') = _
    rw [h2 v' (not_apart_self v'), map_intU hv']
  · rintro w hw - ⟨B, σ, hσ, hB⟩
    obtain ⟨φ', hφ'U, hφ'0, hφ'⟩ := fix_of_fixed hw σ hσ hB.1
    show (H' w).map (cLoc w) = _
    rw [hint' w (hint w ⟨φ', hφ'U, hφ'0, fun x hx =>
      hφ' x (mem_intU.1 hx).1 ((mem_intU.1 hx).2 w (not_apart_self w))⟩), map_intU hw]
  · intro w hw hT x hx hk
    have hap : Apart w w₀ := by
      unfold Apart
      intro h
      have := eq_of_not_apart_of_not_split hw (show ¬ Apart w₀ w from fun h' => h' h.symm)
      exact hw (this ▸ hw₀)
    obtain ⟨φ', hφ'U, hφ'0, hφ'⟩ := hU.2 w hw hT
    exact (mem_levelOf_iff_of_locU hle' hfib' hap hx).2 (by
      rw [hint' w (hint w ⟨φ', hφ'U, hφ'0, fun y hy =>
        hφ' y (mem_intU.1 hy).1 ((mem_intU.1 hy).2 w (not_apart_self w))⟩)]
      exact mem_intU_of hx hk)
  · intro w hw hap x hx
    rw [mem_levelOf_iff_of_locU hle' hfib' hap hx]
    show x ∈ H' w ↔ cLoc w x ∈ (H' w).map (cLoc w)
    constructor
    · intro h
      exact ⟨x, h, rfl⟩
    · rintro ⟨y, hy, e⟩
      rw [← eq_of_cLoc_eq (hle' w hy) hx e]
      exact hy
end UpperTheory.Gal.Int.Cong
