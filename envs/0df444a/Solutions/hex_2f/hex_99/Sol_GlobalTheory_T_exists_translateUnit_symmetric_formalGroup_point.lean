-- Prove2me | solution 1 for GlobalTheory.T.exists_translateUnit_symmetric_formalGroup_point
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:10:06.466234+00:00
-- url     : https://prove2.me/submissions/529d2ba6-79b0-458c-96e2-f7e9ef055745

import Mathlib
import Definitions.hex_ac.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsTranslateUnitSymmetricFormalGroupPoint
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_0c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsTranslateUnitSymmetricFormalGroupPointStatement
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Theorems.hex_0e.hex_7e.Thm_Formalism_L2_Pj_isChart_iff
import Theorems.hex_c4.hex_bc.Thm_Formalism_L2_Pj_isGerm_iff
import Theorems.hex_6b.hex_3c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdPh_cc_psIn
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_32.hex_5c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_id
import Theorems.hex_8d.hex_d2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jet_hom_ext
import Theorems.hex_49.hex_ed.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_germSt_holds
import Theorems.hex_41.hex_81.Thm_GlobalTheory_FormalLog_evHom_apply
import Theorems.hex_f4.hex_65.Thm_GlobalTheory_FrameBiextId_PP_op
import Theorems.hex_a9.hex_a6.Thm_GlobalTheory_FrameBiextId_VV_mul
import Theorems.hex_0e.hex_d2.Thm_GlobalTheory_FrameBiextId_formalSeriesValueAtThreePoints_eq_ev
import Theorems.hex_87.hex_14.Thm_GlobalTheory_FrameBiextId_frame_biext_dictionary_first_partial_law
import Theorems.hex_17.hex_16.Thm_GlobalTheory_FrameBiextId_frame_biext_dictionary_second_partial_law
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_88.hex_ab.Thm_GlobalTheory_FrameBiextId_jQ_X
import Theorems.hex_1e.hex_28.Thm_GlobalTheory_FrameBiextId_jQ_psJet
import Theorems.hex_30.hex_26.Thm_GlobalTheory_FrameBiextId_psJet_X
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_40.hex_15.Thm_GlobalTheory_FrameBiextId_val_peG
import Theorems.hex_a1.hex_4f.Thm_GlobalTheory_JetSer_top_le_preimage_comp
import Theorems.hex_d5.hex_b4.Thm_GlobalTheory_LinkEps_linkEps
import Theorems.hex_1f.hex_3a.Thm_GlobalTheory_LinkRel_VV_ext_pref
import Theorems.hex_81.hex_d8.Thm_GlobalTheory_LinkRel_ee_eps
import Theorems.hex_cc.hex_99.Thm_GlobalTheory_LinkRel_exists_pref
import Theorems.hex_65.hex_2f.Thm_GlobalTheory_LinkRel_mem_frame
import Theorems.hex_e7.hex_4b.Thm_GlobalTheory_ModelSquareFunctions_surjective_appTop_square
import Theorems.hex_43.hex_d4.Thm_GlobalTheory_PlaceFormPt_formPt_spec
import Theorems.hex_b3.hex_d9.Thm_GlobalTheory_PlaceInt_evC_eq_algHom
import Theorems.hex_f9.hex_b2.Thm_GlobalTheory_PlaceInt_exists_algHom_evC
import Theorems.hex_ad.hex_2b.Thm_GlobalTheory_PlaceInt_frameTie_holds
import Theorems.hex_f2.hex_ea.Thm_GlobalTheory_PlaceInt_integralBiext_gauge_eig_bound
import Theorems.hex_58.hex_bd.Thm_GlobalTheory_RegularGerm_exists_sec_id
import Theorems.hex_77.hex_b7.Thm_GlobalTheory_RegularGerm_germIs_unique
import Theorems.hex_18.hex_c2.Thm_GlobalTheory_RegularGerm_isGerm_of_sv
import Theorems.hex_e7.hex_aa.Thm_GlobalTheory_RegularGerm_jetPt_fst
import Theorems.hex_7d.hex_60.Thm_GlobalTheory_RegularGerm_jetPt_snd
import Theorems.hex_15.hex_59.Thm_GlobalTheory_RegularGerm_psJet_map
import Theorems.hex_98.hex_fb.Thm_GlobalTheory_RegularGerm_sv_of_isGerm
import Theorems.hex_9b.hex_48.Thm_GlobalTheory_RegularGerm_tie_alg
import Theorems.hex_55.hex_9a.Thm_GlobalTheory_SymMove_act_unique
import Theorems.hex_43.hex_fd.Thm_GlobalTheory_T_constantSection_eq_limitChart_point
import Theorems.hex_5c.hex_59.Thm_GlobalTheory_T_eval_iotaSeries_eq_quadratic_inversion_partials
import Theorems.hex_37.hex_28.Thm_GlobalTheory_T_eval_thetaSeries_mul_quadratic_partials
import Theorems.hex_48.hex_a5.Thm_GlobalTheory_T_exists_powerSeries_limit_of_compatible_jetPoints
import Theorems.hex_45.hex_f5.Thm_GlobalTheory_T_exists_symmetric_lift_odd_order_localRing
import Theorems.hex_c7.hex_20.Thm_GlobalTheory_T_spec_powerSeries_hom_ext_of_jets
import Theorems.hex_31.hex_2d.Thm_GlobalTheory_T_symmetricLift_order_symmetry_multiplicativity
import Theorems.hex_f4.hex_29.Thm_GlobalTheory_ThetaPtMove_exists_secRel
import Theorems.hex_42.hex_57.Thm_GlobalTheory_ThetaPtMove_over_one
import Theorems.hex_8f.hex_c1.Thm_GlobalTheory_ThetaPtMove_over_pow
import Theorems.hex_b5.hex_45.Thm_GlobalTheory_ThetaPtMove_psi_ext
import Theorems.hex_d9.hex_b7.Thm_GlobalTheory_ThetaPtMove_symLift_move
import Theorems.hex_a6.hex_78.Thm_GlobalTheory_TransUnit_LiftLaws_pull
import Theorems.hex_7f.hex_36.Thm_GlobalTheory_TransUnit_Sm_sub_act
import Theorems.hex_d1.hex_9d.Thm_GlobalTheory_TransUnit_Sm_sub_const
import Theorems.hex_68.hex_e4.Thm_GlobalTheory_TransUnit_Sm_sub_gen
import Theorems.hex_44.hex_da.Thm_GlobalTheory_TransUnit_VV_eq
import Theorems.hex_ed.hex_f5.Thm_GlobalTheory_TransUnit_base_ext
import Theorems.hex_93.hex_d1.Thm_GlobalTheory_TransUnit_besselUnipotentSubgroup_zero_subsingleton
import Theorems.hex_a6.hex_e1.Thm_GlobalTheory_TransUnit_cstH_eq
import Theorems.hex_fa.hex_f7.Thm_GlobalTheory_TransUnit_cstH_ext
import Theorems.hex_97.hex_f6.Thm_GlobalTheory_TransUnit_evA_eq_ev
import Theorems.hex_a6.hex_5a.Thm_GlobalTheory_TransUnit_evA_gen
import Theorems.hex_6f.hex_26.Thm_GlobalTheory_TransUnit_evU_val
import Theorems.hex_ec.hex_ce.Thm_GlobalTheory_TransUnit_exists_read_gen
import Theorems.hex_42.hex_92.Thm_GlobalTheory_TransUnit_gs_read
import Theorems.hex_8c.hex_ef.Thm_GlobalTheory_TransUnit_homAt_id_comp
import Theorems.hex_b4.hex_3d.Thm_GlobalTheory_TransUnit_lift_base
import Theorems.hex_1d.hex_00.Thm_GlobalTheory_TransUnit_psum_mem
import Theorems.hex_78.hex_a5.Thm_GlobalTheory_TransUnit_ptOf_act
import Theorems.hex_0e.hex_dd.Thm_GlobalTheory_TransUnit_ptOf_gen
import Theorems.hex_40.hex_7e.Thm_GlobalTheory_TransUnit_ptOf_sub
import Theorems.hex_ee.hex_5f.Thm_GlobalTheory_TransUnit_range_mem
import Theorems.hex_e3.hex_81.Thm_GlobalTheory_TransUnit_read_lift
import Theorems.hex_36.hex_5f.Thm_GlobalTheory_TransUnit_smallPointsSubstitutionAlgHom_single_point
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_TransUnit_smallPointsSubstitutionAlgHom_three_points
import Theorems.hex_37.hex_aa.Thm_GlobalTheory_TransUnit_toSm_ac
import Theorems.hex_6f.hex_55.Thm_GlobalTheory_TransUnit_top_le_wchart
import Theorems.hex_71.hex_43.Thm_GlobalTheory_TransUnit_trU_laws
import Theorems.hex_94.hex_32.Thm_GlobalTheory_TransUnit_unitSeriesValueThreePoints_smallPoints
import Theorems.hex_75.hex_b5.Thm_GlobalTheory_TransUnit_unitSeriesValueThreePoints_substitution
import Theorems.hex_03.hex_43.Thm_GlobalTheory_TransUnit_unitSeriesValueTwoPoints_substitution
import Theorems.hex_1b.hex_94.Thm_GlobalTheory_TransUnit_unit_ext_jets
import Theorems.hex_aa.hex_17.Thm_GlobalTheory_TransUnit_unit_ext_pref
import Theorems.hex_ba.hex_56.Thm_GlobalTheory_existsUnique_isTwistPull
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_b5.hex_91.Thm_GlobalTheory_isAbelianScheme_of_pullback_univ
import Theorems.hex_ae.hex_24.Thm_P2M_GlobalTheory_RegularGerm_gs_spMap_to__55b452829e56
import Theorems.hex_70.hex_7e.Thm_P2M_GlobalTheory_ThetaPtMove_psi_fst__593f73f6caa4
import Theorems.hex_2c.hex_b3.Thm_P2M_GlobalTheory_ThetaPtMove_psi_snd__014c8d7c58c3
import Theorems.hex_b0.hex_d4.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_zero__bb72846b09b6
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_2a.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_lift_transl
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_d1.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_twist_val
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
import Theorems.hex_8e.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_const_ev_eq
import Theorems.hex_4c.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_triple_points_zero_constant
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.TransUnit
namespace GlobalTheory.TransportGerm
open GlobalTheory.RegularGerm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)] {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io}
omit [StarRing (𝓞 E)]
end GlobalTheory.TransportGerm
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.TransUnit
namespace GlobalTheory.TransportGerm
open GlobalTheory.RegularGerm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)] {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io}
end GlobalTheory.TransportGerm
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.TransUnit
namespace GlobalTheory.TransportGerm
open GlobalTheory.RegularGerm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)] {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io}
set_option maxHeartbeats 800000
theorem exists_rel (C : IntegralChartA3 Xo c T io y) {k : ℕ} {F : SecN Xo (xOf y) k} (hF : Regular C k F) :
    ∃ s σ, RelFibre C s F ∧ RelModel C s σ := by
  letI := io.toAlgebra
  obtain ⟨σ, σt, hT1, hT2⟩ := hF
  obtain ⟨σ', hσ'⟩ := exists_sec_id C.I.G (k : ℤ) σ (baseOver (Sp T.V))
  obtain ⟨s, hs⟩ := exists_sec_id C.I.t' (k : ℤ) σt (baseOver (Sp T.Fr))
  refine ⟨s, σ', fun Z r z J J' hJ hJ' => ?_, fun Z r z J J' hJ hJ' => ?_⟩
  · have q := hT1 Z (r ≫ (snd (baseOver (Sp T.Fr)) C.I.t'.G).left)
      (r ≫ ThetaPtMove.psi (f := xOf y) C.I.m1.cart
      (T := baseOver (Sp T.Fr)) (T₀ := ptO Xo (xOf y)) (𝟙 (Sp T.Fr)) (base₁ y))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ThetaPtMove.psi_snd' _ _ _)).trans
        (Category.assoc _ _ _).symm))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((ThetaPtMove.psi_fst' _ _ _).trans
        ((Over.w (fst (baseOver (Sp T.Fr)) C.I.t'.G)).trans (Over.w (snd (baseOver (Sp T.Fr)) C.I.t'.G)).symm))).trans
          (Category.assoc _ _ _).symm)) z J J' hJ hJ'
    rw [Category.comp_id, ← hs Z r z J' hJ'] at q
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    exact q
  · have q := hT2 Z (r ≫ (snd (baseOver (Sp T.Fr)) C.I.t'.G).left) z J J' hJ hJ'
    rw [Category.comp_id, ← hs Z r z J' hJ'] at q
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    refine (hσ' Z _ z J hJ).trans (Eq.trans (congrArg (fun p => sval σ p z J) ?_) q)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ThetaPtMove.psi_snd' _ _ _)).trans
      (Category.assoc _ _ _).symm)
end GlobalTheory.TransportGerm
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.TransUnit
namespace GlobalTheory.TransportGerm
open GlobalTheory.RegularGerm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)] {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io}
set_option maxHeartbeats 1600000
theorem germIs_of_rel (hFT : ReciprocityTheory.ChartRestriction.G.PullbackSections.FrameTieSt Xo c) (C : IntegralChartA3 Xo c T io y) {k : ℕ}
    {s : LB.Sec (LPow C.I.t'.G C.I.t'.PP.L (k : ℤ) (baseOver (Sp T.Fr)))} {F : SecN Xo (xOf y) k}
    {σ : LB.Sec (LPow C.I.G.G C.I.G.PP.L (k : ℤ) (baseOver (Sp T.V)))} (h₁ : RelFibre C s F) (h₂ : RelModel C s σ)
    {g : PS T.V 1 (chD C.ch)} (hg : IsGermG C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.actT C.eT C.wPT k σ g) :
    GermIs C k F g := by
  letI := io.toAlgebra
  obtain ⟨x', hx1, hx2, eL', heL'⟩ := hFT T io y C
  refine (isGerm_iff y.1 _ _ _ _ _ _ _ _).2
    (isGerm_of_sv ((isChart_iff y.1 _ _ _ _ _).1 C.ch.chart) C.ch.prim.1 C.ch.frame.gen fun m z J hJ => ?_)
  obtain ⟨J', hJ', -⟩ := exists_good C.I.t'.PP.L C.I.t'.PP.isLB z (K := PEmpty) PEmpty.elim PEmpty.elim
    (fun a => a.elim) (fun a => a.elim)
  obtain ⟨J'', hJ'', -⟩ := exists_good C.I.G.PP.L C.I.G.PP.isLB z (K := PEmpty) PEmpty.elim PEmpty.elim
    (fun a => a.elim) (fun a => a.elim)
  let ρ : Sp (Jet T.Fr (Fin 1 × Fin (chD C.ch)) m) ⟶ Sp (Jet T.V (Fin 1 × Fin (chD C.ch)) m) :=
    spMap (jetCoef (algebraMap T.V T.Fr) (Fin 1 × Fin (chD C.ch)) m)
  let i : Sp (Jet T.Fr (Fin 1 × Fin (chD C.ch)) m) ⟶ Sp (Jet T.Fr (Fin 1 × Fin (chD C.ch)) m) := 𝟙 _
  obtain ⟨f₁, f₂⟩ := heL' m _ i z J J' J'' hJ hJ' hJ''
  have a₁ := h₁ _ (i ≫ jetPt (x' m)) z J J' hJ hJ'
  have a₂ := h₂ _ (i ≫ jetPt (x' m)) z J'' J' hJ'' hJ'
  have a₃ := sv_of_isGerm hg m (i ≫ ρ) z hJ''
  have e₀ : (i ≫ jetPt (x' m)) ≫ (snd (baseOver (Sp T.Fr)) C.I.t'.G).left = i ≫ (x' m).left :=
    (Category.assoc _ _ _).trans (congrArg (i ≫ ·) (jetPt_snd (x' m)))
  have e₁ : (i ≫ jetPt (x' m)) ≫ ThetaPtMove.psi (f := xOf y) C.I.m1.cart
      (T := baseOver (Sp T.Fr)) (T₀ := ptO Xo (xOf y)) (𝟙 (Sp T.Fr)) (base₁ y) = i ≫ jetPt (C.ch.x m) := by
    refine (Category.assoc _ _ _).trans (congrArg (i ≫ ·) (ThetaPtMove.psi_ext ?_ ?_))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ThetaPtMove.psi_fst' _ _ _)).trans
        ((congrArg (_ ≫ ·) (Category.comp_id _)).trans ((jetPt_fst (x' m)).trans (jetPt_fst (C.ch.x m)).symm)))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ThetaPtMove.psi_snd' _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (jetPt_snd (x' m))).trans
          ((hx1 m).trans (jetPt_snd (C.ch.x m)).symm))))
  have e₂ : (i ≫ jetPt (x' m)) ≫ ThetaPtMove.psi C.I.m2.cart
      (T := baseOver (Sp T.Fr)) (T₀ := baseOver (Sp T.V)) (spMap (algebraMap T.V T.Fr)) (base₂ T) = (i ≫ ρ) ≫ jetPt (C.xT m) := by
    refine (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (ThetaPtMove.psi_ext ?_ ?_)).trans
      (Category.assoc _ _ _).symm)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ThetaPtMove.psi_fst' _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (jetPt_fst (x' m))).trans
          (Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (ρ ≫ ·) (jetPt_fst (C.xT m)))).symm))))
      have q := congrArg (· ≫ C.I.G.G.hom) (hx2 m)
      have q₁ : (x' m).left ≫ C.I.t'.G.hom = spMap (algebraMap T.Fr (Jet T.Fr (Fin 1 × Fin (chD C.ch)) m)) :=
        (Over.w (x' m)).trans (Category.comp_id _)
      have q₂ : (C.xT m).left ≫ C.I.G.G.hom = spMap (algebraMap T.V (Jet T.V (Fin 1 × Fin (chD C.ch)) m)) :=
        (Over.w (C.xT m)).trans (Category.comp_id _)
      exact (congrArg (· ≫ _) q₁).symm.trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) C.I.m2.cart.1.w.symm).trans ((Category.assoc _ _ _).symm.trans
          (q.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) q₂))))))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ThetaPtMove.psi_snd' _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (jetPt_snd (x' m))).trans
          ((hx2 m).trans ((Category.assoc _ _ _).trans (congrArg (ρ ≫ ·) (jetPt_snd (C.xT m)))).symm))))
  rw [e₀, e₁, zpow_natCast, Units.val_pow_eq_pow_val] at a₁
  rw [e₀, e₂, zpow_natCast, Units.val_pow_eq_pow_val] at a₂
  rw [Category.comp_id] at f₁ f₂
  refine (tie_alg a₁ a₂ a₃ f₁ f₂).trans (congrArg₂ (· * ·) ?_ rfl)
  rw [psJet_map]
  exact gs_spMap_toΓ _ i z _
end GlobalTheory.TransportGerm
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.TransUnit
namespace GlobalTheory.TransportGerm
open GlobalTheory.RegularGerm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)] {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io}
set_option maxHeartbeats 800000
theorem germIs_translate : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), FrTrunc C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.eT → ∀ (k : ℕ), Odd k → ∀ (a : ptO Xo (xOf y) ⟶ Xo.univ.t.G) (aV : baseOver (Sp T.V) ⟶ C.I.G.G) (r : Sp T.Fr ⟶ C.I.t'.G.left), r ≫ C.I.t'.G.hom = 𝟙 _ → r ≫ C.I.m1.φ = a.left → r ≫ C.I.m2.φ = spMap (algebraMap T.V T.Fr) ≫ aV.left → ∀ U : ThetaGrp C.I.G.G C.I.G.PP.L (k : ℤ) (baseOver (Sp T.V)), SymLift C.I.G.G C.I.G.PP.L (k : ℤ) k aV U → ∀ (F F' : SecN Xo (xOf y) k) (f f' : PS T.V 1 (chD C.ch)), Regular C k F → GermIs C k F f → Moves Xo a F F' → (∀ σ σ' : LB.Sec (LPow C.I.G.G C.I.G.PP.L (k : ℤ) (baseOver (Sp T.V))), IsGermG C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.actT C.eT C.wPT k σ f → IsActOf C.I.G.G C.I.G.PP.L (k : ℤ) U σ σ' → IsGermG C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.actT C.eT C.wPT k σ' f') → GermIs C k F' f' := by
  intro E _ _ _ H Dw l Xo c _ hstar T io y C hC k hk a aV r hr hr1 hr2 U hU F F' f f' hF hf hM hyp
  letI := io.toAlgebra
  have hFT := GlobalTheory.PlaceInt.frameTie_holds E H Dw l Xo c hstar
  have hA : IsAbelianScheme C.I.t'.G := isAbelianScheme_of_pullback_univ E H Dw l Xo _ C.I.t' _ C.I.m1
  obtain ⟨hak, U₀, hU₀, hact⟩ := hM
  obtain ⟨s, σ, h₁, h₂⟩ := exists_rel C hF
  obtain ⟨g, hg⟩ := germSt_holds E H (Sp T.V) C.I.G T.V (𝟙 _) (chD C.ch) C.FT C.actT
    (Fin (chD C.ch)) C.tgT (fun j => Pi.single j (1 : T.V)) C.xT C.ph1T C.ph2T C.syT C.adT C.eT C.wPT
    C.chartT C.frameT C.primT hC k σ
  obtain rfl : g = f := germIs_unique C k F _ _ (germIs_of_rel hFT C h₁ h₂ hg) hf
  obtain ⟨σ', hσ', -⟩ := existsUnique_isTwistPull _ _ _ C.I.G.PP.isLB _ (translT _ U.pt) (translPt _ U.pt)
    (lift_snd _ _) k k U.φ U.isGen σ
  let x : baseOver (Sp T.Fr) ⟶ C.I.t'.G := Over.homMk r hr
  have hx₁ : (𝟙 (Sp T.Fr) : (baseOver (Sp T.Fr)).left ⟶ (ptO Xo (xOf y)).left) ≫ a.left = x.left ≫ C.I.m1.φ :=
    (Category.id_comp _).trans hr1.symm
  have hx₂ : (spMap (algebraMap T.V T.Fr) : (baseOver (Sp T.Fr)).left ⟶ (baseOver (Sp T.V)).left) ≫ aV.left =
      x.left ≫ C.I.m2.φ := hr2.symm
  have hn : x ^ k = 1 := by
    refine Over.OverMorphism.ext (C.I.m1.cart.1.hom_ext ?_ ((Over.w _).trans (Over.w _).symm))
    have p := ThetaPtMove.over_pow (f := xOf y) C.I.m1.cart
      (T := baseOver (Sp T.Fr)) (T₀ := ptO Xo (xOf y)) (𝟙 (Sp T.Fr)) (base₁ y) hx₁ k
    rw [hak] at p
    exact p.symm.trans (ThetaPtMove.over_one (f := xOf y) C.I.m1.cart
      (T := baseOver (Sp T.Fr)) (T₀ := ptO Xo (xOf y)) (𝟙 (Sp T.Fr)) (base₁ y))
  obtain ⟨θ₁, l₁, m₁⟩ := ThetaPtMove.symLift_move (f := xOf y) C.I.m1.cart
      (T := baseOver (Sp T.Fr)) (T₀ := ptO Xo (xOf y)) (𝟙 (Sp T.Fr)) (base₁ y) C.I.rig1.1
    Xo.univ.t.PP.isLB C.I.t'.PP.isLB hx₁ hn hU₀
  obtain ⟨θ₂, l₂, m₂⟩ := ThetaPtMove.symLift_move C.I.m2.cart
      (T := baseOver (Sp T.Fr)) (T₀ := baseOver (Sp T.V)) (spMap (algebraMap T.V T.Fr)) (base₂ T) C.I.rig2.1
    C.I.G.PP.isLB C.I.t'.PP.isLB hx₂ hn hU
  obtain ⟨s₁, r₁⟩ := ThetaPtMove.exists_secRel (f := xOf y) C.I.m1.cart
      (T := baseOver (Sp T.Fr)) (T₀ := ptO Xo (xOf y)) (𝟙 (Sp T.Fr)) (base₁ y) C.I.rig1.1
    Xo.univ.t.PP.isLB C.I.t'.PP.isLB F'
  obtain ⟨s₂, r₂⟩ := ThetaPtMove.exists_secRel C.I.m2.cart
      (T := baseOver (Sp T.Fr)) (T₀ := baseOver (Sp T.V)) (spMap (algebraMap T.V T.Fr)) (base₂ T) C.I.rig2.1
    C.I.G.PP.isLB C.I.t'.PP.isLB σ'
  obtain rfl : s₁ = s₂ := SymMove.act_unique firstFiveLaws.1.globalFns hA C.I.t'.PP.isLB hk l₁ l₂
    (m₁ _ _ _ _ h₁ r₁ hact) (m₂ _ _ _ _ h₂ r₂ hσ')
  exact germIs_of_rel hFT C r₁ r₂ (hyp σ σ' hg hσ')
end GlobalTheory.TransportGerm
end
end
section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.TransUnit
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.germ_symmetricTranslate_fibre_eq_model : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), FrTrunc C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.eT → ∀ (k : ℕ), Odd k → ∀ (a : ptO Xo (xOf y) ⟶ Xo.univ.t.G) (aV : baseOver (Sp T.V) ⟶ C.I.G.G) (r : Sp T.Fr ⟶ C.I.t'.G.left), r ≫ C.I.t'.G.hom = 𝟙 _ → r ≫ C.I.m1.φ = a.left → r ≫ C.I.m2.φ = spMap (algebraMap T.V T.Fr) ≫ aV.left → ∀ U : ThetaGrp C.I.G.G C.I.G.PP.L (k : ℤ) (baseOver (Sp T.V)), SymLift C.I.G.G C.I.G.PP.L (k : ℤ) k aV U → ∀ (F F' : SecN Xo (xOf y) k) (f f' : PS T.V 1 (chD C.ch)), Regular C k F → GermIs C k F f → Moves Xo a F F' → (∀ σ σ' : LB.Sec (LPow C.I.G.G C.I.G.PP.L (k : ℤ) (baseOver (Sp T.V))), IsGermG C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.actT C.eT C.wPT k σ f → IsActOf C.I.G.G C.I.G.PP.L (k : ℤ) U σ σ' → IsGermG C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.actT C.eT C.wPT k σ' f') → GermIs C k F' f' := by
  first | exact @GlobalTheory.TransportGerm.germIs_translate | exact GlobalTheory.TransportGerm.germIs_translate | (intros; apply GlobalTheory.TransportGerm.germIs_translate <;> assumption)
end
section
noncomputable section
open MvPowerSeries
namespace GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.FormalLog
variable {k : Type} [CommRing k] {d : ℕ}
variable {n l : ℕ}
end GlobalTheory.FrameBiextId
end
end
section
noncomputable section
open MvPowerSeries
namespace GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.FormalLog
variable {k : Type} [CommRing k] {d : ℕ}
variable {n l : ℕ}
end GlobalTheory.FrameBiextId
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
end Model
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
variable {e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m} {ε₀ : PS V 2 d} (hε : PowGerm.IsEps t x e j ε₀)
include hε
omit hX hc hj hε
theorem unitSeriesValueTwoPoints_smallPoints (f : (PS V 2 d)ˣ) (u v : Q V d n) : (u2 f (toSm B u) (toSm B v)).val = E2 f.val u v :=
  (congrArg (evA · f.val) (funext fun j => by fin_cases j <;> rfl)).trans (evA_toSm (B := B) ![u, v] f.val)
end Model
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
variable {e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m} {ε₀ : PS V 2 d} (hε : PowGerm.IsEps t x e j ε₀)
include hε
omit hX
theorem ee_gu {ε : (PS V 2 d)ˣ} (h : ε.val = ε₀) {m : ℕ} {y : (jOG (𝟙 (Sp V)) d m n).left} {J}
    (hJ : Pref t.PP.L j y J) (u v : Q V d n) : ee x e y J u v =
      gu (A := Jet V (Fin n × Fin d) m) y (Units.map (jetA (V := V) (Fin n × Fin d) m : PS V n d →* _) (u2 ε (toSm B u) (toSm B v))) :=
  Units.ext ((ee_eps hc.zero hj hε hJ u v).symm.trans ((VV_eq m y _).trans (by rw [← h, ← unitSeriesValueTwoPoints_smallPoints (B := B)]; rfl)))
end Model
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
end Model
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
include hX
end Model
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts
namespace GlobalTheory.TransUnit
section Small
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable {B : FB V d O} {l m n : ℕ}
end Small
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts
namespace GlobalTheory.TransUnit
section Small
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable {B : FB V d O} {l m n : ℕ}
end Small
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts
namespace GlobalTheory.TransUnit
section Small
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O]
variable {B : FB V d O} {l m n : ℕ}
end Small
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
end Model
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
variable {e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m} {ε₀ : PS V 2 d} (hε : PowGerm.IsEps t x e j ε₀)
include hε
theorem cub_diff (hf : IsFrameG t (𝟙 (Sp V)) d x B.G.F B.A.act B.ph1 B.ph2 B.sy B.ad e) {ε : (PS V 2 d)ˣ}
    (h : ε.val = ε₀) {θ p₁ p₂ : (PS V 3 d)ˣ} (h₁ : p₁.val = B.ph1) (h₂ : p₂.val = B.ph2)
    (hθ : ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra V A]
      (ψ : PS V n d →ₐ[V] A) (z : Sp A) (J), Pref t.PP.L j z J → ∀ a b c : Sm B n,
      cubV t.cub (T := overAt (𝟙 (Sp V)) A) z J (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X a)
        (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X b) (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X c) =
        gu z (Units.map (ψ : PS V n d →* A) (u3 θ a b c))) (a b c : Sm B n) :
    u3 θ a b c = u3 p₁ a b c * (u2 ε (a * b) c / (u2 ε a c * u2 ε b c)) ∧
    u3 θ a b c = u3 p₂ a b c * (u2 ε a (b * c) / (u2 ε a b * u2 ε a c)) := by
  let g : Fin 3 → Sm B 3 := fun i => toSm B (gen i)
  have r : u3 θ (g 0) (g 1) (g 2) = u3 p₁ (g 0) (g 1) (g 2) * (u2 ε (g 0 * g 1) (g 2) / (u2 ε (g 0) (g 2) * u2 ε (g 1) (g 2))) ∧
      u3 θ (g 0) (g 1) (g 2) = u3 p₂ (g 0) (g 1) (g 2) * (u2 ε (g 0) (g 1 * g 2) / (u2 ε (g 0) (g 1) * u2 ε (g 0) (g 2))) := by
    refine ⟨unit_ext_jets j fun m y J hJ => ?_, unit_ext_jets j fun m y J hJ => ?_⟩
    · have q := frame_biext_dictionary_first_partial_law hJ.1 hf (gen 0 : Q V d 3) (gen 1) (gen 2)
      have c := hθ 3 _ (jetA _ m) y J hJ (g 0) (g 1) (g 2)
      simp only [g, jet_ptOf hX] at c
      rw [VV_eq, ← h₁, ← unitSeriesValueThreePoints_smallPoints (B := B), c, ee_gu hc hj hε h hJ, ee_gu hc hj hε h hJ, ee_gu hc hj hε h hJ,
        toSm_op] at q
      have q' : gu (A := Jet V (Fin 3 × Fin d) m) y (Units.map (jetA (V := V) (Fin 3 × Fin d) m : PS V 3 d →* _) (u3 p₁ (g 0) (g 1) (g 2))) = _ :=
        Units.ext q
      simp only [map_mul, map_div, q', g]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_inv]
      abel
    · have q := frame_biext_dictionary_second_partial_law hJ.1 hf (gen 0 : Q V d 3) (gen 1) (gen 2)
      have c := hθ 3 _ (jetA _ m) y J hJ (g 0) (g 1) (g 2)
      simp only [g, jet_ptOf hX] at c
      rw [VV_eq, ← h₂, ← unitSeriesValueThreePoints_smallPoints (B := B), c, ee_gu hc hj hε h hJ, ee_gu hc hj hε h hJ, ee_gu hc hj hε h hJ,
        toSm_op] at q
      have q' : gu (A := Jet V (Fin 3 × Fin d) m) y (Units.map (jetA (V := V) (Fin 3 × Fin d) m : PS V 3 d →* _) (u3 p₂ (g 0) (g 1) (g 2))) = _ :=
        Units.ext q
      simp only [map_mul, map_div, q', g]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_inv]
      abel
  have s : ∀ i, Sm.sub ![a, b, c] (g i) = ![a, b, c] i := Sm.sub_gen _
  have r₁ := congrArg (evU ![a, b, c]) r.1
  have r₂ := congrArg (evU ![a, b, c]) r.2
  simp only [map_mul (evU _), map_div (evU _), ← unitSeriesValueThreePoints_substitution, ← unitSeriesValueTwoPoints_substitution, map_mul (Sm.sub _), s] at r₁ r₂
  exact ⟨r₁, r₂⟩
end Model
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
variable {e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m} {ε₀ : PS V 2 d} (hε : PowGerm.IsEps t x e j ε₀)
include hε
omit hX hc hj hε
theorem evA_one (f : PS V 1 d) : evA ![(1 : Sm B n)] f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) := by
  rw [evA_apply]
  refine evC_eq_algHom _ (fun p => (![(1 : Sm B n)] p.1).2 p.2) ((Algebra.ofId V (PS V n d)).comp
    { (MvPowerSeries.constantCoeff : PS V 1 d →+* V) with commutes' := fun c => MvPowerSeries.constantCoeff_C c })
    (fun p => ?_) f
  obtain ⟨i, l⟩ := p
  fin_cases i
  exact (congrArg (Algebra.ofId V (PS V n d)) (MvPowerSeries.constantCoeff_X _)).trans (map_zero _)
end Model
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
variable {e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m} {ε₀ : PS V 2 d} (hε : PowGerm.IsEps t x e j ε₀)
include hε
omit hX hc hj hε
theorem exists_unit_ph : (∃ p : (PS V 3 d)ˣ, p.val = B.ph1 ∧ ∀ (n : ℕ) (y z : Sm B n), u3 p 1 y z = 1) ∧
    ∃ p : (PS V 3 d)ˣ, p.val = B.ph2 ∧ ∀ (n : ℕ) (y z : Sm B n), u3 p y 1 z = 1 := by
  have un : ∀ (f : PS V 3 d) (b : Fin 3 → Pt V 2 d), (∀ i, TB.WickVanishing.GP (b i)) → ev b f = 1 → IsUnit f := fun f b hb h => by
    have := congrArg MvPowerSeries.constantCoeff h
    rw [TB.WickVanishing.gt_const_ev_eq _ hb, map_one] at this
    rw [MvPowerSeries.isUnit_iff_constantCoeff, this]
    exact isUnit_one
  have g0 := TB.WickVanishing.gp_pt (k := V) (d := d) (0 : Fin 2)
  have g1 := TB.WickVanishing.gp_pt (k := V) (d := d) (1 : Fin 2)
  refine ⟨⟨(un _ _ (TB.WickVanishing.triple_points_zero_constant TB.WickVanishing.gp_zero₂ g0 g1) B.cocycleLeft_zero_fst).unit, rfl, fun n y z => ?_⟩,
    ⟨(un _ _ (TB.WickVanishing.triple_points_zero_constant g0 TB.WickVanishing.gp_zero₂ g1) B.cocycleRight_zero_snd).unit, rfl, fun n y z => ?_⟩⟩
  · have h : u3 (un _ _ (TB.WickVanishing.triple_points_zero_constant TB.WickVanishing.gp_zero₂ g0 g1) B.cocycleLeft_zero_fst).unit (1 : Sm B 2) (Sm.gen B 0) (Sm.gen B 1) = 1 :=
      Units.ext ((unitSeriesValueThreePoints_smallPoints (B := B) _ 0 (gen 0) (gen 1)).trans ((formalSeriesValueAtThreePoints_eq_ev _ _ _ _).trans B.cocycleLeft_zero_fst))
    have := congrArg (evU ![y, z]) h
    rwa [← unitSeriesValueThreePoints_substitution, map_one, map_one, Sm.sub_gen, Sm.sub_gen] at this
  · have h : u3 (un _ _ (TB.WickVanishing.triple_points_zero_constant g0 TB.WickVanishing.gp_zero₂ g1) B.cocycleRight_zero_snd).unit (Sm.gen B 0) (1 : Sm B 2) (Sm.gen B 1) = 1 :=
      Units.ext ((unitSeriesValueThreePoints_smallPoints (B := B) _ (gen 0) 0 (gen 1)).trans ((formalSeriesValueAtThreePoints_eq_ev _ _ _ _).trans B.cocycleRight_zero_snd))
    have := congrArg (evU ![y, z]) h
    rwa [← unitSeriesValueThreePoints_substitution, map_one, map_one, Sm.sub_gen, Sm.sub_gen] at this
end Model
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
variable {e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m} {ε₀ : PS V 2 d} (hε : PowGerm.IsEps t x e j ε₀)
include hε
theorem germ_read {ε : (PS V 2 d)ˣ} (h : ε.val = ε₀) {wP : PrimTyG t} {ρ : (PS V 1 d)ˣ}
    (hρ : ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra V A]
      (ψ : PS V n d →ₐ[V] A) (z : Sp A) (J), Pref t.PP.L j z J → ∀ a : Sm B n,
      val wP (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X a).left z J = gu z (Units.map (ψ : PS V n d →* A) (u1 ρ a)))
    {k : ℕ} {s : LB.Sec (LPow t.G t.PP.L (k : ℤ) (baseOver (Sp V)))} {S f : PS V 1 d}
    (hS : ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra V A]
      (ψ : PS V n d →ₐ[V] A) (z : Sp A) (J), Pref t.PP.L j z J → ∀ (a : Sm B n) (σ : overAt (𝟙 (Sp V)) A ⟶ baseOver (Sp V)),
      RegularGerm.sv t s (lift σ (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X a)).left z J = cstH z (ψ (evA ![a] S)))
    (hg : IsGermG t (𝟙 (Sp V)) d x B.A.act e wP k s f) :
    S = f * ((u1 ρ (Sm.gen B 0) * u2 ε (Sm.gen B 0) (Sm.act B H.w0 (Sm.gen B 0))) ^ k).val := by
  have id1 : ∀ f : PS V 1 d, evA ![(Sm.gen B 0 : Sm B 1)] f = f := fun f =>
    (congrArg (evA · f) (funext fun j => by fin_cases j; rfl)).trans (evA_gen f)
  refine VV_ext_pref j fun m y J hJ => ?_
  have q := RegularGerm.sv_of_isGerm hg m (𝟙 _) y hJ.1
  have a := hS 1 _ (jetA _ m) y J hJ (Sm.gen B 0) (jBaseG (𝟙 (Sp V)) d m 1)
  have b := hρ 1 _ (jetA _ m) y J hJ (Sm.gen B 0)
  rw [ptOf_gen, hX m] at a b
  rw [id1] at a
  have i : 𝟙 _ ≫ RegularGerm.jetPt (x m) = (lift (jBaseG (𝟙 (Sp V)) d m 1) (x m)).left := by
    rw [Category.id_comp, RegularGerm.jetPt, ← Over.comp_left, ptSecT, lift_whiskerRight, Category.id_comp]
  have i0 : (Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jQ m (gen : Fin 1 → Q V d 1))).left = 𝟙 _ := by
    have : jQ m (gen : Fin 1 → Q V d 1) = AlgHom.id V _ := GermD.jet_hom_ext fun p => (jQ_X m _ p).trans (psJet_X m p)
    rw [this, GermD.homAt_id, Over.id_left]
  have c := val_peG x hJ.1 e (gen : Fin 1 → Q V d 1)
    ![fun j => MvPolynomial.X ((0 : Fin 1), j), fun j => psIn d m ![0] (B.A.act H.w0 j)] (gen 0) (ac (AQ B.A H.w0) (gen 0))
    (by rintro ⟨l, j⟩; fin_cases l; exacts [FrameBiextId.hX 0 j, hA _ 0 j])
    (by rintro ⟨l, j⟩; fin_cases l; exacts [MvPolynomial.constantCoeff_X _ _, (FBIdPh.cc_psIn d m _ _).trans (B.A.const _ j)])
  rw [i0, sq_ac, sq_gen, ee_gu hc hj hε h hJ, toSm_ac] at c
  have v : val (eLG t (𝟙 (Sp V)) d x B.A.act e wP m) (𝟙 _) y J = gu (A := Jet V (Fin 1 × Fin d) m) y
      (Units.map (jetA (V := V) (Fin 1 × Fin d) m : PS V 1 d →* _) (u1 ρ (Sm.gen B 0) * u2 ε (Sm.gen B 0) (Sm.act B H.w0 (Sm.gen B 0)))) := by
    rw [map_mul, map_mul]
    refine (val_mul hJ.1 _ _ _).trans (congrArg₂ (· * ·) ((val_pull hJ.1 _ _ _).trans ?_) c)
    rw [Category.id_comp]
    exact b
  rw [i, v, ← map_pow, ← map_pow] at q
  rw [VV_mul, VV_eq, ← a, q, VV_eq m y (Units.val _)]
  rfl
end Model
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
variable {e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m} {ε₀ : PS V 2 d} (hε : PowGerm.IsEps t x e j ε₀)
include hε
omit hX
theorem isUnit_eps : IsUnit ε₀ := by
  obtain ⟨u, hu⟩ := exists_read_gen (j := j)
    (φ := cφG t ![jptG t (𝟙 (Sp V)) d x 0 (0 : Fin 2), jptG t (𝟙 (Sp V)) d x 0 (1 : Fin 2)]) (ε := cε 2) (e 0)
    (𝟙 (Sp (Jet V (Fin 2 × Fin d) 0))) (fun I y _ => Set.mem_iInter.1 (mem_frame hc.zero hj 0 y) I)
  have h : psJet 0 ε₀ = u.val := cstH_ext fun z => by
    obtain ⟨J, hJ⟩ := exists_pref t.PP.L j t.PP.isLB (Z := Sp (Jet V (Fin 2 × Fin d) 0)) z
    have a := hu _ (RingHom.id _) z J hJ
    have i : spMap (RingHom.id (Jet V (Fin 2 × Fin d) 0)) = 𝟙 _ := Spec.map_id _
    rw [i, Category.id_comp] at a
    have b := hε 0 z J hJ.1 (fun I => hJ.2 _ (Set.mem_iInter.1 (mem_frame hc.zero hj 0 z) I))
    exact (cstH_eq z _).trans (b.symm.trans (congrArg Units.val a))
  let χ : PS V 2 d →ₐ[V] V := (jetAug : Jet V _ 0 →ₐ[V] V).comp (jetA _ 0)
  have hs : Function.Surjective (χ : PS V 2 d →+* V) := fun a => ⟨algebraMap V _ a, χ.commutes a⟩
  have : IsLocalHom (χ : PS V 2 d →+* V) := IsLocalHom.of_surjective _ hs
  refine isUnit_of_map_unit (χ : PS V 2 d →+* V) _ ?_
  show IsUnit (jetAug (psJet 0 ε₀))
  rw [h]
  exact u.isUnit.map _
end Model
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
end Model
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
end Model
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
theorem range_mem' (W : t.G.left.Opens) (hW : ⊤ ≤ η[t.G].left ⁻¹ᵁ W) {p : limO V d n ⟶ t.G}
    (hp : p ∈ (ptH hX hc n).range) {q : Sp (PS V n d) ⟶ t.G.left} (e : q = p.left) : ⊤ ≤ q ⁻¹ᵁ W :=
  e ▸ range_mem hX hc W hW hp
end Model
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
theorem read_cub : ∃ θ : (PS V 3 d)ˣ, ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra V A]
    (ψ : PS V n d →ₐ[V] A) (z : Sp A) (J), Pref t.PP.L j z J → ∀ a b c : Sm B n,
      cubV t.cub (T := overAt (𝟙 (Sp V)) A) z J (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X a)
        (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X b) (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X c) =
        gu z (Units.map (ψ : PS V n d →* A) (u3 θ a b c)) := by
  obtain ⟨θ, hθ⟩ := exists_read_gen (j := j) (φ := thφ t.G (x3 t.G)) (ε := thε) t.cub.t
    (lift (ptOf X (Sm.gen B (0 : Fin 3))) (lift (ptOf X (Sm.gen B 1)) (ptOf X (Sm.gen B 2)))).left (fun I => by
      refine range_mem' hX hc _ hj (psum_mem hX hc _ (x3 t.G) (fun i => ?_) I.down) (Over.comp_left _ _ _ _ _).symm
      fin_cases i
      · exact ⟨Sm.gen B 0, by simp [x3]; rfl⟩
      · exact ⟨Sm.gen B 1, by simp [x3]; rfl⟩
      · exact ⟨Sm.gen B 2, by simp [x3]; rfl⟩)
  refine ⟨θ, fun n A _ _ ψ z J hJ a b c => Eq.trans ?_ (hθ A (ψ.comp (evA ![a, b, c])) z J hJ)⟩
  have e : lift (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X a) (lift (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X b)
      (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X c)) = Formalism.L2.Pj.homAt (𝟙 (Sp V)) (ψ.comp (evA ![a, b, c])) ≫
      lift (ptOf X (Sm.gen B (0 : Fin 3))) (lift (ptOf X (Sm.gen B 1)) (ptOf X (Sm.gen B 2))) := by
    simp only [← GermD.homAt_comp, comp_lift, Category.assoc, ptOf_sub, Sm.sub_gen]
    rfl
  rw [cubV, e]
  rfl
end Model
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
theorem read_prim (wP : PrimTyG t) : ∃ ρ : (PS V 1 d)ˣ, ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra V A]
    (ψ : PS V n d →ₐ[V] A) (z : Sp A) (J), Pref t.PP.L j z J → ∀ a : Sm B n,
      val wP (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X a).left z J = gu z (Units.map (ψ : PS V n d →* A) (u1 ρ a)) := by
  have g : X ∈ (ptH hX hc 1).range := ⟨Sm.gen B 0, ptOf_gen⟩
  obtain ⟨ρ, hρ⟩ := exists_read_gen (j := j) wP X.left (by
    rintro (i | I)
    · exact range_mem' hX hc _ hj g (Category.comp_id _)
    · refine range_mem' hX hc _ hj (psum_mem hX hc X ![𝟙 t.G, t.act.act H.w0] (fun i => ?_) I.down) (Over.comp_left _ _ _ _ _).symm
      fin_cases i
      · exact (congrArg (· ∈ (ptH hX hc 1).range) (Category.comp_id X)).mpr g
      · exact ⟨Sm.act B H.w0 (Sm.gen B 0), (ptOf_act hX hc _ _).trans (by rw [ptOf_gen]; rfl)⟩)
  refine ⟨ρ, fun n A _ _ ψ z J hJ a => Eq.trans ?_ (hρ A (ψ.comp (evA ![a])) z J hJ)⟩
  rw [ptOf, ← Category.assoc, GermD.homAt_comp]
  rfl
end Model
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Read
variable {A : Type} [CommRing A]
variable {X Y : Scheme.{0}} {L : LB X} {j : L.ι} {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
theorem exists_read_sec (s : LB.Sec (LB.LinComb L φ ε)) (r : Sp A ⟶ Y) (h : ∀ k, ⊤ ≤ (r ≫ φ k) ⁻¹ᵁ L.U j) :
    ∃ u : A, ∀ (A' : Type) [CommRing A'] (ψ : A →+* A') (z : Sp A') (J), Pref L j z J →
      sval s (spMap ψ ≫ r) z J = cstH z (ψ u) := by
  have h' := top_le_wchart r h
  refine ⟨_, fun A' _ ψ z J hJ => Eq.trans ?_ (gs_read r _ h' (s.f fun _ => j) ψ z)⟩
  exact sval_of s _ z J (fun _ => j) fun k =>
    hJ.2 _ (Set.mem_iInter.1 (JetSer.top_le_preimage_comp (spMap ψ) r _ h' (show z ∈ ⊤ from trivial)) k)
end Read
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
theorem read_sec {k : ℤ} (s : LB.Sec (LPow t.G t.PP.L k (baseOver (Sp V)))) :
    ∃ S : PS V 1 d, ∀ (n : ℕ) (A : Type) [CommRing A] [Algebra V A]
    (ψ : PS V n d →ₐ[V] A) (z : Sp A) (J), Pref t.PP.L j z J → ∀ (a : Sm B n) (σ : overAt (𝟙 (Sp V)) A ⟶ baseOver (Sp V)),
      RegularGerm.sv t s (lift σ (Formalism.L2.Pj.homAt (𝟙 (Sp V)) ψ ≫ ptOf X a)).left z J = cstH z (ψ (evA ![a] S)) := by
  obtain ⟨S, hS⟩ := exists_read_sec (j := j) (φ := fun _ : Fin 1 => (snd (baseOver (Sp V)) t.G).left) (ε := fun _ => k) s
    (lift (toBase _) X).left (fun _ => range_mem hX hc _ hj (p := lift (toBase _) X ≫ snd _ _)
      ⟨Sm.gen B 0, ptOf_gen.trans (lift_snd _ _).symm⟩)
  refine ⟨S, fun n A _ _ ψ z J hJ a σ => Eq.trans ?_ (hS A (ψ.comp (evA ![a])) z J hJ)⟩
  rw [lift_base]
end Model
end GlobalTheory.TransUnit
end
end
section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi
section Alg
variable {A U : Type} [CommGroup A] [CommGroup U]
namespace IsCub
variable {θ : A → A → A → U} (h : IsCub θ)
include h
end IsCub
end Alg
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
section Model
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
variable {e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m} {ε₀ : PS V 2 d} (hε : PowGerm.IsEps t x e j ε₀)
include hε
omit hX hc hj hε
theorem model_unit {tg : Fin d → (Sp (DualNumber V) ⟶ t.G.left)}
    (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg (fun j : Fin d => Pi.single j (1 : V)) x)
    (hf : IsFrameG t (𝟙 (Sp V)) d x B.G.F B.A.act B.ph1 B.ph2 B.sy B.ad e) {wP : PrimTyG t} (hP : IsPrimG t wP)
    (htr : FrTrunc t (𝟙 (Sp V)) d x e) (hs : Function.Surjective (t.G ⊗ t.G).hom.appTop.hom)
    {K : Type} [Field K] [Algebra ℚ K] [Algebra V K] [IsFractionRing V K] {h : PS K 2 d} (hh : B.IsCanonGauge K h)
    {Θ : PS V 3 d} {jo : PS V 1 d} (hΘ : IsTheta B K h H.w0 Θ) (hjo : IsIota B K h H.w0 jo) {k : ℕ} (hk : Odd k)
    {α : Fin d → V} (hα : Small α) (hαk : ∀ n, (Sm.const B α hα : Sm B n) ^ k = 1) (aV : baseOver (Sp V) ⟶ t.G)
    (haV : ∀ m : ℕ, ∃ ψ : Jet V (Fin 1 × Fin d) m →ₐ[V] V ⧸ maximalIdeal V ^ (m + 1),
      (∀ p, ψ (Ideal.Quotient.mk _ (MvPolynomial.X p)) = Ideal.Quotient.mk _ (α p.2)) ∧
      spMap (Ideal.Quotient.mk (maximalIdeal V ^ (m + 1))) ≫ aV.left =
        spMap (ψ : Jet V (Fin 1 × Fin d) m →+* V ⧸ maximalIdeal V ^ (m + 1)) ≫ (x m).left) :
    ∃ (U : ThetaGrp t.G t.PP.L (k : ℤ) (baseOver (Sp V))) (u : PS V 1 d), SymLift t.G t.PP.L (k : ℤ) k aV U ∧
      TrUnit B Θ jo k α u ∧ ∀ (f : PS V 1 d) (σ σ' : LB.Sec (LPow t.G t.PP.L (k : ℤ) (baseOver (Sp V)))),
        IsGermG t (𝟙 (Sp V)) d x B.A.act e wP k σ f → IsActOf t.G t.PP.L (k : ℤ) U σ σ' →
        IsGermG t (𝟙 (Sp V)) d x B.A.act e wP k σ' (u * shift B.G.F (fun _ => α) f) := by
  obtain ⟨X, hX⟩ := GlobalTheory.T.exists_powerSeries_limit_of_compatible_jetPoints V t.G d x hc.trunc
  let a : ∀ n, Sm B n := fun n => Sm.const B α hα
  have ha : ∀ n, toBase _ ≫ aV = ptOf X (a n) := fun n => Over.OverMorphism.ext
    ((congrArg (· ≫ aV.left) (Category.comp_id _)).trans (GlobalTheory.T.constantSection_eq_limitChart_point V d _ B t.G x X hX α hα aV.left haV n).symm)
  have hak : aV ^ k = 1 := by
    have q : toBase (limO V d 0) ≫ aV ^ k = 1 := by
      rw [MonObj.comp_pow, ha]
      exact (map_pow (ptH hX hc 0) _ _).symm.trans ((congrArg _ (hαk 0)).trans (map_one _))
    let s : baseOver (Sp V) ⟶ limO V d 0 := Over.homMk (spMap (MvPowerSeries.constantCoeff : PS V 0 d →+* V)) (by
      show spMap _ ≫ spMap _ ≫ 𝟙 _ = 𝟙 _
      rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
      congr 2)
    have := congrArg (s ≫ ·) q
    simp only [← Category.assoc, MonObj.comp_one] at this
    rwa [base_ext (s ≫ _) (𝟙 _), Category.id_comp] at this
  obtain ⟨U, hU⟩ := GlobalTheory.T.exists_symmetric_lift_odd_order_localRing E H V t hs k hk aV hak
  obtain ⟨j, hj0⟩ := Geo.Tor.exists_chart t.PP.isLB (η[t.G].left (closedPoint V))
  have hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j :=
    ((IsLocalRing.closedPoint_mem_iff (R := V) (η[t.G].left ⁻¹ᵁ t.PP.L.U j)).1 hj0).ge
  obtain ⟨ε₀, hε⟩ := LinkEps.linkEps E H V t d _ _ _ _ _ _ tg x e wP hc hf hP htr j hj
  obtain ⟨ε, hε'⟩ := isUnit_eps hc hj hε
  obtain ⟨ρ, hρ⟩ := read_prim hX hc hj wP
  obtain ⟨θ, hθ⟩ := read_cub hX hc hj
  obtain ⟨φ, hφ⟩ := read_lift hX hc hj U (a 1) (hU.pt_eq ▸ ha 1)
  obtain ⟨⟨p₁, h₁, x₁⟩, p₂, h₂, x₂⟩ := exists_unit_ph (B := B)
  have cd := fun n (a b c : Sm B n) => cub_diff hX hc hj hε hf hε' h₁ h₂ hθ a b c
  have hθ' : ∀ n (i : (z : Sp (PS V n d)) × {J // Pref t.PP.L j z J}) (a b c : Sm B n),
      cubV t.cub (T := limO V d n) i.1 i.2.1 (ptH hX hc n a) (ptH hX hc n b) (ptH hX hc n c) = gu i.1 (u3 θ a b c) :=
    fun n i a b c => by
      have := hθ n _ (AlgHom.id V _) i.1 i.2.1 i.2.2 a b c
      simp only [homAt_id_comp] at this
      exact this
  have LL : ∀ n, LiftLaws (u3 θ) (u1 ρ) (u1 φ) (Sm.act B H.w0) (a n) k := fun n =>
    LiftLaws.pull (ptH hX hc n) (fun i : (z : Sp (PS V n d)) × {J // Pref t.PP.L j z J} => gu i.1)
      (fun u v => unit_ext_pref j) (w' := fun p => p ≫ t.act.act H.w0)
      (ρ' := fun i p => val wP p.left i.1 i.2.1)
      (φ' := fun i p => CommPairing.tval U (lift (toBase _) p).left i.1 i.2.1)
      (fun p => (ptOf_act hX hc _ p).symm) (hθ' n)
      (fun i p => by
        have := hρ n _ (AlgHom.id V _) i.1 i.2.1 i.2.2 p
        rw [homAt_id_comp] at this
        exact this)
      (fun i p => by
        have := hφ n _ (AlgHom.id V _) i.1 i.2.1 i.2.2 p (toBase _)
        rw [homAt_id_comp] at this
        exact this)
      (fun i => by
        have := GlobalTheory.T.symmetricLift_order_symmetry_multiplicativity E H _ t hs wP hP.1 k aV U hU (limO V d n) (toBase _) i.1 i.2.1 i.2.2.1
        rw [ha] at this
        exact this)
  have e₁ : ∀ n (z : Sm B n), u2 ε 1 z = 1 := fun n z => by
    have q : u3 θ 1 1 z = 1 := unit_ext_pref j fun i => by
      rw [← hθ', map_one, map_one]; exact (isCub_cubV t.cub i.2.2.1).face _ _
    have := (cd n 1 1 z).1
    rw [q, x₁, _root_.one_mul, _root_.one_mul, div_mul_cancel_left] at this
    exact inv_eq_one.1 this.symm
  have e₂ : ∀ n (z : Sm B n), u2 ε z 1 = 1 := fun n z => by
    have q : u3 θ z 1 1 = 1 := unit_ext_pref j fun i => by
      rw [← hθ', map_one, map_one]; exact (isCub_cubV t.cub i.2.2.1).face₂ _ _
    have := (cd n z 1 1).2
    rw [q, x₂, _root_.one_mul, _root_.one_mul, div_mul_cancel_left] at this
    exact inv_eq_one.1 this.symm
  let u : ∀ n, Sm B n → (PS V n d)ˣ := fun n => trU (u1 ρ) (u1 φ) (u2 ε) (Sm.act B H.w0) (a n) k
  have TL := fun n => trU_laws (Sm.act B H.w0) (LL n) (hαk n) (fun x y z => (cd n x y z).1) (fun x y z => (cd n x y z).2)
    (e₁ n) (e₂ n)
  have sa : ∀ {m n} (b : Fin m → Sm B n), Sm.sub b (a m) = a n := fun b => Sm.sub_const b α hα
  have us : ∀ {m n} (b : Fin m → Sm B n) (p : Sm B m), evU b (u m p) = u n (Sm.sub b p) := fun b p => by
    simp only [u, trU, map_mul (evU _), map_div (evU _), map_pow (evU _), ← besselUnipotentSubgroup_zero_subsingleton, ← unitSeriesValueTwoPoints_substitution, Sm.sub_act,
      map_mul (Sm.sub _), sa]
  have ev1 : ∀ {n} (p : Sm B n), evA ![p] (u 1 (Sm.gen B 0)).val = (u n p).val := fun p =>
    congrArg Units.val ((us ![p] _).trans (congrArg _ (Sm.sub_gen _ 0)))
  have sh : ∀ f, shift B.G.F (fun _ => α) f = evA ![a 1 * Sm.gen B 0] f := fun f => by
    rw [mul_comm, smallPointsSubstitutionAlgHom_single_point]
    exact congrArg (evV · f) (funext fun i => by fin_cases i; rfl)
  refine ⟨U, (u 1 (Sm.gen B 0)).val, hU, ⟨Units.isUnit _, ?_, ?_, ?_⟩, fun f σ σ' hg hact => ?_⟩
  · have q := congrArg Units.val ((TL 2).1 (Sm.gen B 0) (Sm.gen B 1))
    have r := GlobalTheory.T.eval_thetaSeries_mul_quadratic_partials V d _ B K h H.w0 hh p₁ p₂ h₁ h₂ Θ hΘ 2 (Sm.gen B 0) (Sm.gen B 1) (a 2)
    rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, ← Units.eq_inv_of_mul_eq_one_right r] at q
    rw [← evA_one (B := B), ev1]
    exact (congrArg (· * _) ((smallPointsSubstitutionAlgHom_single_point (Sm.gen B 0 * Sm.gen B 1) _).symm.trans (ev1 _))).trans (q.trans
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) ((ev1 _).symm.trans (smallPointsSubstitutionAlgHom_single_point _ _)) ((ev1 _).symm.trans (smallPointsSubstitutionAlgHom_single_point _ _)))
        (congrArg (· ^ k) (smallPointsSubstitutionAlgHom_three_points _ _ _ _))))
  · have it : ∀ i : ℕ, (fun f : PS V 1 d => (u 1 (Sm.gen B 0)).val * shift B.G.F (fun _ => α) f)^[i] 1 =
        (∏ l ∈ Finset.range i, u 1 (a 1 ^ l * Sm.gen B 0)).val := fun i => by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply', ih, sh, ← evU_val, map_prod, Finset.prod_range_succ', pow_zero,
          _root_.one_mul, mul_comm, Units.val_mul]
        simp only [us, map_mul, map_pow, sa, Sm.sub_gen, Matrix.cons_val_zero, pow_succ, _root_.mul_assoc]
    rw [it, (TL 1).2.1, Units.val_one]
  · have q := congrArg Units.val (TL 0).2.2
    have r := GlobalTheory.T.eval_iotaSeries_eq_quadratic_inversion_partials V d _ B K h H.w0 hh p₁ p₂ h₁ h₂ jo hjo 0 (a 0)
    rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, ← r] at q
    rw [← evA_one (B := B), ev1]
    exact (congrArg₂ (· * ·) (congrArg (_ * · ^ k) (smallPointsSubstitutionAlgHom_single_point (a 0) _).symm)
      ((smallPointsSubstitutionAlgHom_single_point (a 0)⁻¹ _).symm.trans (ev1 _))).trans q
  · obtain ⟨f', hf'⟩ := germSt_holds E H _ t V (𝟙 _) d _ _ _ tg _ x _ _ _ _ e wP hc hf hP htr k σ'
    obtain ⟨S, hS⟩ := read_sec hX hc hj σ
    obtain ⟨S', hS'⟩ := read_sec hX hc hj σ'
    have g := germ_read hX hc hj hε hε' hρ hS hg
    have g' := germ_read hX hc hj hε hε' hρ hS' hf'
    have id1 : ∀ f : PS V 1 d, evA ![(Sm.gen B 0 : Sm B 1)] f = f := fun f =>
      (congrArg (evA · f) (funext fun j => by fin_cases j; rfl)).trans (evA_gen f)
    have key : S' = (u1 φ (Sm.gen B 0)).val * evA ![a 1 * Sm.gen B 0] S := cstH_ext fun z => by
      obtain ⟨J, hJ⟩ := exists_pref t.PP.L j t.PP.isLB z
      have q := twist_val hact (lift (toBase _) (ptOf X (Sm.gen B (0 : Fin 1)))).left z hJ.1
      have b₁ := hS' 1 _ (AlgHom.id V _) z J hJ (Sm.gen B 0) (toBase _)
      have b₂ := hS 1 _ (AlgHom.id V _) z J hJ (a 1 * Sm.gen B 0) (toBase _)
      have b₃ := hφ 1 _ (AlgHom.id V _) z J hJ (Sm.gen B 0) (toBase _)
      rw [homAt_id_comp] at b₁ b₂ b₃
      rw [← Over.comp_left, lift_transl, show toBase _ ≫ U.pt = ptOf X (a 1) from hU.pt_eq ▸ ha 1, ← ptOf_mul hX hc] at q
      rw [id1] at b₁
      rw [map_mul]
      exact b₁.symm.trans (q.trans (congrArg₂ (· * ·) (congrArg Units.val b₃) b₂))
    have : f' = (u 1 (Sm.gen B 0)).val * shift B.G.F (fun _ => α) f := by
      rw [g, g', map_mul, ← evU_val, map_pow, map_mul, ← besselUnipotentSubgroup_zero_subsingleton, ← unitSeriesValueTwoPoints_substitution, Sm.sub_act, Sm.sub_gen] at key
      rw [sh, (Units.eq_mul_inv_iff_mul_eq _).2 key]
      simp only [u, trU, Matrix.cons_val_zero, div_eq_mul_inv, mul_pow, inv_pow, mul_inv, Units.val_mul]
      ring
    exact this ▸ hf'
end Model
end GlobalTheory.TransUnit
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
namespace GlobalTheory.TransUnit
theorem exists_trUnit : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), FrTrunc C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.eT → ∀ B : FB T.V (chD C.ch) (𝓞 E), IsBT C B → ∀ (Θ : PS T.V 3 (chD C.ch)) (jo : PS T.V 1 (chD C.ch)), IsTheta B T.Fr (gaugeOf C) H.w0 Θ → IsIota B T.Fr (gaugeOf C) H.w0 jo → ∀ (k : ℕ), Odd k → ∀ (a : (ptO Xo (xOf y) ⟶ Xo.univ.t.G)) α, FormPt C a α → a ^ k = 1 → ∃ u : PS T.V 1 (chD C.ch), TrUnit B Θ jo k α u ∧ ∀ (F F' : SecN Xo (xOf y) k) (f : PS T.V 1 (chD C.ch)), Regular C k F → GermIs C k F f → Moves Xo a F F' → GermIs C k F' (u * shift B.G.F (fun _ => α) f) := by
  intro E _ _ _ H Dw l Xo c _ hstar T io y C hC B hB Θ jo hΘ hjo k hk a α hFP hak
  obtain ⟨f1, fu, fm, -, -⟩ := GlobalTheory.PlaceFormPt.formPt_spec E H Dw l Xo c hstar T io y C B hB
  have hh := ((integralBiext_gauge_eig_bound E H Dw l Xo c hstar T io y C).choose_spec.2 B hB).1
  have hα := hFP.1
  have hαk : ∀ n, (Sm.const B α hα : Sm B n) ^ k = 1 := by
    have cc : ∀ p : Sm B 0, (cpt fun i => MvPowerSeries.constantCoeff (p.1 i) : Pt T.V 0 (chD C.ch)) = p.1 :=
      fun p => funext fun i => MvPowerSeries.ext fun e => by
        obtain rfl : e = 0 := Subsingleton.elim _ _
        simp [cpt]
    have pw : ∀ i : ℕ, FormPt C (a ^ i) fun l => MvPowerSeries.constantCoeff (((Sm.const B α hα : Sm B 0) ^ i).1 l) := by
      intro i
      induction i with
      | zero => rw [pow_zero, pow_zero]; exact (congrArg (FormPt C 1) (funext fun l => map_zero MvPowerSeries.constantCoeff)).mpr f1
      | succ i ih => rw [pow_succ]; exact fm _ _ _ _ _ ih hFP (by rw [cc, cc, pow_succ]; rfl)
    have z := (fu _ _ _ _ (pw k) f1).1 hak
    have z0 : (Sm.const B α hα : Sm B 0) ^ k = 1 := Subtype.ext (by
      rw [← cc, z]; exact funext fun i => map_zero _)
    intro n
    rw [← Sm.sub_const (Fin.elim0 : Fin 0 → Sm B n), ← map_pow, z0, map_one]
  obtain ⟨-, aV, r, h0, r0, r1, r2, hψ⟩ := hFP
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB
  obtain ⟨U, u, hU, hu, hg⟩ := model_unit (B := B) (t := C.I.G) (x := C.xT) (e := C.eT) (b1 ▸ b2 ▸ C.chartT)
    (b1 ▸ b2 ▸ b3 ▸ b4 ▸ b5 ▸ b6 ▸ C.frameT) C.primT hC
    (ModelSquareFunctions.surjective_appTop_square E H Dw l Xo c T io y.1 C.I) hh hΘ hjo hk hα hαk
    (Over.homMk aV h0) hψ
  refine ⟨u, hu, fun F F' f hF hf hm => GlobalTheory.T.germ_symmetricTranslate_fibre_eq_model E H Dw l Xo c hstar T io y C hC k hk a _ r r0 r1 r2 U hU F F' f _
    hF hf hm fun σ σ' => ?_⟩
  rw [← b2]
  exact hg f σ σ'
end GlobalTheory.TransUnit
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), FrTrunc C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT C.eT → ∀ B : FB T.V (chD C.ch) (𝓞 E), IsBT C B → ∀ (Θ : PS T.V 3 (chD C.ch)) (jo : PS T.V 1 (chD C.ch)), IsTheta B T.Fr (gaugeOf C) H.w0 Θ → IsIota B T.Fr (gaugeOf C) H.w0 jo → ∀ (k : ℕ), Odd k → ∀ (a : (ptO Xo (xOf y) ⟶ Xo.univ.t.G)) α, FormPt C a α → a ^ k = 1 → ∃ u : PS T.V 1 (chD C.ch), TrUnit B Θ jo k α u ∧ ∀ (F F' : SecN Xo (xOf y) k) (f : PS T.V 1 (chD C.ch)), Regular C k F → GermIs C k F f → Moves Xo a F F' → GermIs C k F' (u * shift B.G.F (fun _ => α) f) := by
  first | exact @GlobalTheory.TransUnit.exists_trUnit | exact GlobalTheory.TransUnit.exists_trUnit | (intros; apply GlobalTheory.TransUnit.exists_trUnit <;> assumption)
