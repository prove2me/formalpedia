-- Prove2me | solution 1 for GlobalTheory.T.packages_exist_frobeniusComplexConjugation
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:32:22.958493+00:00
-- url     : https://prove2.me/submissions/2b1db648-7975-4546-9097-94a2162a0032

import Mathlib
import Definitions.hex_dc.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PackagesExistFrobeniusComplexConjugation
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_c2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PackagesExistFrobeniusComplexConjugationStatement
import Theorems.hex_ae.hex_09.Thm_Formalism_HC_Frame_card_A
import Theorems.hex_a1.hex_5f.Thm_Formalism_HC_HostRaw_two_mem_small
import Theorems.hex_47.hex_16.Thm_Formalism_L2_FormalSeriesBounds_RF_blkAdmC
import Theorems.hex_f9.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_RF_valBlocksC_G
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_19.hex_37.Thm_Formalism_L2_FormalSeriesBounds_embIntSt_holds
import Theorems.hex_d5.hex_78.Thm_Formalism_L2_Pj_valV_ne_zero
import Theorems.hex_56.hex_81.Thm_GlobalTheory_AlphaPair_NonDeg_of_perf
import Theorems.hex_11.hex_26.Thm_GlobalTheory_AlphaPair_NonDeg_of_torExt
import Theorems.hex_2b.hex_03.Thm_GlobalTheory_AlphaPair_ev_map_eq_one
import Theorems.hex_11.hex_3b.Thm_GlobalTheory_CharDepth_ValExt_exists_local_extension
import Theorems.hex_01.hex_cc.Thm_GlobalTheory_CharDepth_exists_types_valuationRing
import Theorems.hex_de.hex_35.Thm_GlobalTheory_CharDepth_isEigBasis_valExt
import Theorems.hex_2a.hex_91.Thm_GlobalTheory_CharMinor_exists_minor_le
import Theorems.hex_38.hex_04.Thm_GlobalTheory_CharMinor_family_cast_iff
import Theorems.hex_68.hex_3c.Thm_GlobalTheory_CharMinor_isCh_map
import Theorems.hex_88.hex_40.Thm_GlobalTheory_CharMinor_span_res_eq
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_CharSquare_alt_le
import Theorems.hex_bd.hex_7d.Thm_GlobalTheory_CharSquare_cc_inCol
import Theorems.hex_cc.hex_e2.Thm_GlobalTheory_CharSquare_char_inCol
import Theorems.hex_7f.hex_3e.Thm_GlobalTheory_CharSquare_exists_unit
import Theorems.hex_1b.hex_b0.Thm_GlobalTheory_CharSquare_intS_inCol
import Theorems.hex_91.hex_35.Thm_GlobalTheory_CharSquare_isSat_fst
import Theorems.hex_d7.hex_e7.Thm_GlobalTheory_CharSquare_lin_u
import Theorems.hex_28.hex_47.Thm_GlobalTheory_CharSquare_tsum_alt
import Theorems.hex_89.hex_44.Thm_GlobalTheory_ChartBaseChange_exists_baseChange
import Theorems.hex_b6.hex_d9.Thm_GlobalTheory_CubNondeg_main
import Theorems.hex_53.hex_c5.Thm_GlobalTheory_EmbCount_card_emb
import Theorems.hex_57.hex_80.Thm_GlobalTheory_JetProd_jetProd
import Theorems.hex_3a.hex_5e.Thm_GlobalTheory_JetSer_gen_ext_val
import Theorems.hex_65.hex_ce.Thm_GlobalTheory_LN_ega_holds
import Theorems.hex_ed.hex_7a.Thm_GlobalTheory_LN_exists_polAV_of_polAt
import Theorems.hex_04.hex_f9.Thm_GlobalTheory_LN_isAdmissible_of_complete_DVR_charZero
import Theorems.hex_c5.hex_bc.Thm_GlobalTheory_LabSelf_arithS_tauC
import Theorems.hex_5d.hex_69.Thm_GlobalTheory_LabSelf_not_inPsi_conj
import Theorems.hex_4d.hex_5b.Thm_GlobalTheory_OrbitPlace_exists_placeU_of_frobenius_orbit
import Theorems.hex_6e.hex_6f.Thm_GlobalTheory_PlaceClosedField_exists_closed_field_over_place
import Theorems.hex_53.hex_ff.Thm_GlobalTheory_PowGerm_starSt
import Theorems.hex_07.hex_37.Thm_GlobalTheory_PowGerm_univSt_holds
import Theorems.hex_fc.hex_76.Thm_GlobalTheory_QuadTrace_cmHost_idempotent_trace_eq_one
import Theorems.hex_b8.hex_f0.Thm_GlobalTheory_RigidIsoCube_surjective_appTop_of_baseChange
import Theorems.hex_e5.hex_2c.Thm_GlobalTheory_RigidIsoCube_surjective_snd_of_generic
import Theorems.hex_97.hex_af.Thm_GlobalTheory_RowAt_gap_sums
import Theorems.hex_9f.hex_cc.Thm_GlobalTheory_RowLaw_upG_mvExp_char_mem_intGerm
import Theorems.hex_ff.hex_c8.Thm_GlobalTheory_RowLawSquare_rlaw_rawSelf
import Theorems.hex_0f.hex_87.Thm_GlobalTheory_T_abelianPart_projection_respects_orthogonality
import Theorems.hex_84.hex_86.Thm_GlobalTheory_T_all_six_abelian_scheme_laws_hold
import Theorems.hex_4e.hex_a4.Thm_GlobalTheory_T_blockProd_mem_at_selfConj_places
import Theorems.hex_0a.hex_3c.Thm_GlobalTheory_T_chartValues_bound_products_on_planes
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_T_degenerate_direction_of_not_nondegenerate
import Theorems.hex_c9.hex_66.Thm_GlobalTheory_T_eq_one_of_cubWeil_trivial_of_generic
import Theorems.hex_df.hex_d1.Thm_GlobalTheory_T_exists_algClosed_residueField_valuedField
import Theorems.hex_d5.hex_aa.Thm_GlobalTheory_T_exists_finite_extension_split_special_fibre_point
import Theorems.hex_8f.hex_a7.Thm_GlobalTheory_T_exists_formalChart_point_nilpotent_coordinates
import Theorems.hex_0c.hex_f6.Thm_GlobalTheory_T_exists_isTorusExtensionOnPoints_mod_ideal
import Theorems.hex_df.hex_fa.Thm_GlobalTheory_T_exists_linearUniformisation_of_complete_dvr
import Theorems.hex_a8.hex_1a.Thm_GlobalTheory_T_exists_ringHom_valuationRing_of_embOK
import Theorems.hex_86.hex_06.Thm_GlobalTheory_T_exists_selfConjugatePlaceData_intChart
import Theorems.hex_e3.hex_23.Thm_GlobalTheory_T_exists_torusExtension_points_pullback_fieldPoint
import Theorems.hex_fa.hex_5a.Thm_GlobalTheory_T_exists_uniformisation_complete_local_normal_prime
import Theorems.hex_e2.hex_0c.Thm_GlobalTheory_T_finite_flat_surjective_mul_by_n_abelianScheme
import Theorems.hex_8c.hex_9f.Thm_GlobalTheory_T_flag_of_letterNumbering_rowData
import Theorems.hex_13.hex_49.Thm_GlobalTheory_T_frame_partial_laws_nilpotent_coordinates
import Theorems.hex_a4.hex_57.Thm_GlobalTheory_T_integralFramedPoint_model_polarised_generic_fibre
import Theorems.hex_ca.hex_02.Thm_GlobalTheory_T_linearUniformisation_triples_torsion
import Theorems.hex_62.hex_bb.Thm_GlobalTheory_T_not_nondegenerate_of_degenerate_series_direction
import Theorems.hex_23.hex_d4.Thm_GlobalTheory_T_rankMaximal_rawSelf_of_ndg
import Theorems.hex_27.hex_64.Thm_GlobalTheory_T_rowLaw_formal_statements_selfConjugate
import Theorems.hex_24.hex_75.Thm_GlobalTheory_T_universalChart_points_over_field_point
import Theorems.hex_11.hex_3e.Thm_GlobalTheory_ThetaDvr_thetaNZ_of_polAt
import Theorems.hex_95.hex_9c.Thm_GlobalTheory_UU_exists_degData_unif_unconditional
import Theorems.hex_9f.hex_ec.Thm_GlobalTheory_UnifAfterExt_exists_generic_square
import Theorems.hex_6c.hex_94.Thm_GlobalTheory_UnifAfterExt_exists_split_baseChange
import Theorems.hex_32.hex_11.Thm_GlobalTheory_UnifAfterExt_isOpen_of_range_generic_subset
import Theorems.hex_d5.hex_39.Thm_GlobalTheory_UnifAfterExt_polAt_of_sabMap
import Theorems.hex_79.hex_cb.Thm_GlobalTheory_ValExp_exists_mulVal
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_67.hex_98.Thm_GlobalTheory_integralChart_baseChange
import Theorems.hex_d9.hex_9d.Thm_GlobalTheory_integralChart_formalBiext
import Theorems.hex_6a.hex_de.Thm_GlobalTheory_nuLocC_le_nuPlE_baseChange
import Theorems.hex_23.hex_19.Thm_GlobalTheory_psiUnitOn_abLocus_pel
import Theorems.hex_68.hex_59.Thm_GlobalTheory_twistBaseChange_and_valuation_statements
import Theorems.hex_4a.hex_3e.Thm_GlobalTheory_uniformisation_dvr_unconditional
import Theorems.hex_51.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocusOne
import Theorems.hex_fb.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_5b.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_comp
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
import Theorems.hex_e7.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_genPull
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
namespace GlobalTheory.AlphaPair
theorem perf_of_polAV {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] [CharZero O] (P : Out.PolAV (Sp O))
    [IsCommMonObj P.A] [IsNoetherianRing O] (L : RigLB P.A) (hL : L.L = P.L) (c : CubicalStr P.A L) {n : ℕ} (hn : 1 ≤ n) :
    IsFinite ((𝟙 P.A) ^ n : P.A ⟶ P.A).left ∧ Perf n P.A c := by
  have hl := GlobalTheory.firstFiveLaws.1
  let K := AlgebraicClosure (FractionRing O)
  have hi : Function.Injective (algebraMap O K) := by
    rw [IsScalarTower.algebraMap_eq O (FractionRing O) K]
    exact (algebraMap (FractionRing O) K).injective.comp (IsFractionRing.injective O _)
  have : CharZero K := charZero_of_injective_algebraMap hi
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  obtain ⟨f₁, f₂, f₃⟩ := GlobalTheory.T.finite_flat_surjective_mul_by_n_abelianScheme hl O P.A P.isAb P.L P.isLB P.ample n hn
  refine ⟨f₁, GlobalTheory.T.eq_one_of_cubWeil_trivial_of_generic O K hi P.A P.g P.smoothDim L c n hn f₁ f₂
    ((hl.mulN _ P n hn).2.2.2.2 K _ hnK) fun y hy hp => ?_⟩
  have ht := CubNondeg.main hl _ P.A P.isAb L c K _ n hnK f₁ f₂ f₃ y hy hp
  rw [hL] at ht
  obtain ⟨u, hu⟩ := ht
  exact P.ktriv K _ y fun _ => ⟨⊤, trivial, _, LB.isGen_genPull _ u hu _⟩
end GlobalTheory.AlphaPair
end
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.uniformisation_completeDVR : GlobalTheory.LN.USt := by
  first | exact @GlobalTheory.uniformisation_dvr_unconditional | exact GlobalTheory.uniformisation_dvr_unconditional | (intros; apply GlobalTheory.uniformisation_dvr_unconditional <;> assumption)
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
namespace GlobalTheory
theorem LN.uDvrSt_holds : GlobalTheory.LN.UDvrSt := by
  obtain ⟨L, L2, L3, L4, L5, -⟩ := GlobalTheory.T.all_six_abelian_scheme_laws_hold
  intro E _ _ _ H V _ _ _ hV t hp hs
  have := hV.1
  exact GlobalTheory.T.exists_uniformisation_complete_local_normal_prime L L2 L3 L4 L5 LN.ega_holds GlobalTheory.T.uniformisation_completeDVR GlobalTheory.T.linearUniformisation_triples_torsion E H V _ (LN.isAdmissible_of_complete_DVR_charZero V hV)
    (by letI := Ideal.Quotient.field (IsLocalRing.maximalIdeal V); infer_instance) t hp hs
    (GlobalTheory.ThetaDvr.thetaNZ_of_polAt L L2 E H V t hp)
end GlobalTheory
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS FB ev)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PtGermCompare
end GlobalTheory.PtGermCompare
end
end
section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS FB ev)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PtGermCompare
end GlobalTheory.PtGermCompare
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
namespace GlobalTheory.AlphaPair
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem nonDeg_of_polAt {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] (hV : GlobalTheory.LN.CDvr V) (t : SAB H (Sp V))
    (ht : GlobalTheory.LN.PolAt t (Out.jK V)) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (β : V →+* Ω) (hβ : ∀ a ∈ maximalIdeal V, β a = 0) : NonDeg p (spMap β) t.G t.cub := by
  obtain ⟨W, _, _, _, f, β', t', m, hW, hf, hβ', ht', hs⟩ := GlobalTheory.T.exists_finite_extension_split_special_fibre_point E H V hV t ht Ω β hβ
  obtain ⟨τ, io, h₁, h₂⟩ := GlobalTheory.T.exists_torusExtension_points_pullback_fieldPoint E H _ _ _ t t' m Ω (spMap β) (spMap β') (by
    rw [← hf]; exact (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom β')).symm) p
  refine NonDeg.of_torExt h₁ h₂ ?_
  obtain ⟨P, -⟩ := GlobalTheory.LN.uDvrSt_holds E H W hW t' ht' hs
  obtain ⟨τ', io', k₁, k₂⟩ := GlobalTheory.T.exists_isTorusExtensionOnPoints_mod_ideal W _ P.D.toPre t'.G (P.U.gt 0) Ω β' hβ'
  have k₃ := GlobalTheory.T.abelianPart_projection_respects_orthogonality W _ P.D P.A t'.G P.U.toUnifPre Ω β' hβ' τ' k₂ p
  have := hW.1
  have := hW.2.2
  obtain ⟨f₁, f₂⟩ := perf_of_polAV P.D.toPre.P ⟨_, P.D.toPre.rig, P.D.toPre.P.isLB, P.D.toPre.rig_gen⟩ rfl
    P.D.toPre.cub (Fact.out : p.Prime).one_le
  have k₄ := NonDeg.of_torExt k₁ k₃ (NonDeg.of_perf f₁ f₂)
  have key : ∀ (L : RigLB t'.G) (_ : L = t'.PP) (c : CubicalStr t'.G L), NonDeg p (spMap β') t'.G c →
      NonDeg p (spMap β') t'.G t'.cub := by
    rintro L rfl c hc
    rwa [PtGermCompare.cubical_unique (PtGermCompare.surjective_cube P.U.toUnifPre) t'.cub c]
  exact key _ P.bundle _ k₄
end GlobalTheory.AlphaPair
end
end
section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
namespace GlobalTheory.AlphaPair
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem ndg_at_chart : ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l) (c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l) [StarRing (NumberField.RingOfIntegers E)], NondegenerateCharts Xo c := by
  intro E _ _ _ H Dw l Xo c inst hstar T io y C3 C _ _ V ι' hι k Y hY
  obtain rfl := PowGerm.starSt E H inst hstar
  letI := H.starRing
  letI := io.toAlgebra
  by_contra hN
  obtain ⟨Ω, _, _, _, ρ, hρ⟩ := GlobalTheory.T.exists_algClosed_residueField_valuedField C V Y.algClosed
  obtain ⟨j, hj, hjm⟩ := GlobalTheory.T.exists_ringHom_valuationRing_of_embOK T C V ι' hι
  have : Fact V.l.Prime := ⟨V.l_prime⟩
  obtain ⟨BT, hF, -, h1, h2, -⟩ := integralChart_formalBiext E H Dw l Xo c T io y C3
  have hF0 : ∀ i, MvPowerSeries.constantCoeff (C3.FT i) = 0 := fun i => hF ▸ BT.G.const i
  have e : V.RR.subtype.comp j = ι'.comp (algebraMap T.V T.Fr) := RingHom.ext hj
  have hD := GlobalTheory.T.degenerate_direction_of_not_nondegenerate C V _ _ Y T.V j C3.FT C3.ph2T hF0
    (fun i => by rw [hY.F, e, MvPowerSeries.map_comp]; exact congrArg _ (C3.gen.1.1 i))
    (by rw [hY.ph2, e, MvPowerSeries.map_comp]; exact congrArg _ C3.gen.1.2.2.2.1) Ω ρ hρ hN
  obtain ⟨P, hP, hL⟩ := GlobalTheory.T.exists_formalChart_point_nilpotent_coordinates E H T.V C3.I.G _ _ _ _ _ _ C3.chartT hF0 Ω (ρ.comp j)
  refine GlobalTheory.T.not_nondegenerate_of_degenerate_series_direction Ω V.l _ _ C3.I.G.G _ C3.I.G.cub _ _ (MvPowerSeries.map (ρ.comp j) C3.ph1T) _ P
    (fun i => by rw [MvPowerSeries.constantCoeff_map, hF0, map_zero]) ?_ ?_ ?_ hL
    (GlobalTheory.T.universalChart_points_over_field_point E H T.V C3.I.G _ _ (PowGerm.univSt_holds E H Dw l Xo c T io y C3) Ω _ P hP)
    (GlobalTheory.T.frame_partial_laws_nilpotent_coordinates E H T.V C3.I.G _ _ _ _ _ _ _ _ _ C3.frameT hF0 Ω _ P hP) hD
    (nonDeg_of_polAt ⟨T.dvr, T.cpl, T.ch0⟩ C3.I.G (GlobalTheory.T.integralFramedPoint_model_polarised_generic_fibre E H Dw l Xo c T io y.1 C3.I) V.l _
      fun a ha => (hρ _).2 (hjm a ha))
  · refine ev_map_eq_one _ _ _ _ ?_ ?_ (h1 ▸ BT.cocycleLeft_zero_fst) <;> intro a b <;> fin_cases a <;> simp [pt]
  · refine ev_map_eq_one _ _ _ _ ?_ ?_ (h1 ▸ BT.cocycleLeft_zero_snd) <;> intro a b <;> fin_cases a <;> simp [pt]
  · refine ev_map_eq_one _ _ _ _ ?_ ?_ (h2 ▸ BT.cocycleRight_zero_fst) <;> intro a b <;> fin_cases a <;> simp [pt]
end GlobalTheory.AlphaPair
end
end
section
open Formalism.L2.FormalSeriesBounds
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.biextension_nondegenerate_mod_maximalIdeal_integral_chart : ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l) (c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l) [StarRing (NumberField.RingOfIntegers E)], NondegenerateCharts Xo c := by
  first | exact @GlobalTheory.AlphaPair.ndg_at_chart | exact GlobalTheory.AlphaPair.ndg_at_chart | (intros; apply GlobalTheory.AlphaPair.ndg_at_chart <;> assumption)
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_degenerationData_uniformisation_unconditional : AllSet fun {V} _ _ _ {A} {G} _ _ s => ∃ (D : DegData V (IsLocalRing.maximalIdeal V)) (U : Unif (IsLocalRing.maximalIdeal V) D A G), U.LG = s.P.L ∧ U.gen = s.gen ∧ HEq U.cubG s.P.c := by
  first | exact @GlobalTheory.UU.exists_degData_unif_unconditional | exact GlobalTheory.UU.exists_degData_unif_unconditional | (intros; apply GlobalTheory.UU.exists_degData_unif_unconditional <;> assumption)
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
namespace GlobalTheory.UU
theorem exists_pelUnif_of_cdvr_unconditional :
    ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Host E) (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V], CDVR V → ∀ (t : SAB H (Sp V)) (A : PolAV (Sp (FractionRing V))) (gen : (Over.pullback (jK V)).obj t.G ≅ A.A), IsMonHom gen.hom → (∃ w : LB.Iso (A.L.pull gen.hom.left) (t.PP.L.pull (pullback.fst t.G.hom (jK V))), w.IsGen) → (∃ S : SplitExt (Sp (IsLocalRing.ResidueField V)), S.IsGt ((Over.pullback (spMap (IsLocalRing.residue V))).obj t.G)) → ∃ P : PELUnif (maximalIdeal V) t, P.A = A ∧ HEq P.U.gen gen ∧ P.TorsionIso :=
  GlobalTheory.T.exists_linearUniformisation_of_complete_dvr GlobalTheory.T.exists_degenerationData_uniformisation_unconditional GlobalTheory.T.all_six_abelian_scheme_laws_hold.1 GlobalTheory.T.all_six_abelian_scheme_laws_hold.2.1 GlobalTheory.T.all_six_abelian_scheme_laws_hold.2.2.1
    GlobalTheory.T.all_six_abelian_scheme_laws_hold.2.2.2.1 GlobalTheory.T.all_six_abelian_scheme_laws_hold.2.2.2.2.1
    GlobalTheory.twistBaseChange_and_valuation_statements.2.1
    GlobalTheory.twistBaseChange_and_valuation_statements.2.2.1
    GlobalTheory.twistBaseChange_and_valuation_statements.2.2.2.1
    GlobalTheory.twistBaseChange_and_valuation_statements.2.2.2.2
end GlobalTheory.UU
end
section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_pel_uniformisation_complete_dvr : ∀ (E : Type) [Field E] [NumberField E] [NumberField.IsCMField E] (H : Host E) (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V], CDVR V → ∀ (t : SAB H (Sp V)) (A : PolAV (Sp (FractionRing V))) (gen : (Over.pullback (jK V)).obj t.G ≅ A.A), IsMonHom gen.hom → (∃ w : LB.Iso (A.L.pull gen.hom.left) (t.PP.L.pull (pullback.fst t.G.hom (jK V))), w.IsGen) → (∃ S : SplitExt (Sp (IsLocalRing.ResidueField V)), S.IsGt ((Over.pullback (spMap (IsLocalRing.residue V))).obj t.G)) → ∃ P : PELUnif (maximalIdeal V) t, P.A = A ∧ HEq P.U.gen gen ∧ P.TorsionIso := by
  first | exact @GlobalTheory.UU.exists_pelUnif_of_cdvr_unconditional | exact GlobalTheory.UU.exists_pelUnif_of_cdvr_unconditional | (intros; apply GlobalTheory.UU.exists_pelUnif_of_cdvr_unconditional <;> assumption)
end
section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
namespace GlobalTheory.UnifAfterExt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem isOpen_and_uniformised (W : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [hz : CharZero W]
    (hc : IsAdicComplete (maximalIdeal W) W) (t : SAB H (Sp W)) (hp : GlobalTheory.LN.PolAt t (jK W))
    (hS : ∃ S : SplitExt (Sp (ResidueField W)), S.IsGt ((Over.pullback (spMap (residue W))).obj t.G)) :
    IsOpen (abLocus t.G) ∧ UniformisationConclusion t (abLocus t.G) := by
  obtain ⟨L₁, L₂, L₃, L₄, L₅⟩ := GlobalTheory.firstFiveLaws
  have hW : GlobalTheory.LN.CDvr W := ⟨inferInstance, hc, hz⟩
  have hadm : GlobalTheory.LN.admitted W (maximalIdeal W) := by
    refine ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance⟩, hc, hz, inferInstance, ?_⟩
    letI := Ideal.Quotient.field (maximalIdeal W)
    infer_instance
  have ho := isOpen_of_range_generic_subset W _ (abLocusOne _ _ t.semi _ _ hp.1)
  obtain ⟨A, -, gen, hg, hw, -⟩ := GlobalTheory.LN.exists_polAV_of_polAt L₁ L₂ E H W t hp
  obtain ⟨P, -, -, hP⟩ := GlobalTheory.T.exists_pel_uniformisation_complete_dvr E H W hW t A gen hg hw hS
  exact ⟨ho, P, GlobalTheory.psiUnitOn_abLocus_pel L₁ L₂ L₃ L₄ L₅ E H W _ hadm t P hP ho, hP⟩
end GlobalTheory.UnifAfterExt
end
section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
namespace GlobalTheory.UnifAfterExt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
theorem exists_finite_ext_uniformised : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (T : Formalism.L2.Pj.CDVR) (t : SAB H (Sp T.V)) (tK : SAB H (Sp T.Fr)) (_ : SABMap tK t (jK T.V)) (x : Sp T.Fr ⟶ Xo.X) (_ : SABMap tK Xo.univ.t x), T.FinRes → ∃ (T' : Formalism.L2.Pj.CDVR) (φ : T.V →+* T'.V) (t' : SAB H (Sp T'.V)) (_ : SABMap t' t (spMap φ)), Function.Injective φ ∧ φ.Finite ∧ T'.FinRes ∧ IsOpen (abLocus t'.G) ∧ UniformisationConclusion t' (abLocus t'.G) := by
  intro E _ _ _ H Dw l Xo T t tK mK x mx hT
  have : Finite (ResidueField T.V) := hT
  obtain ⟨W, _, _, _, hc, _, hf, hi, hr, hS⟩ := exists_split_baseChange T.V t.G t.semi
  have hz : CharZero W := charZero_of_injective_ringHom hi
  obtain ⟨t', m, hS'⟩ : ∃ (t' : SAB H (Sp W)) (_ : SABMap t' t (spMap (algebraMap T.V W))),
      ∃ S : SplitExt (Sp (ResidueField W)), S.IsGt ((Over.pullback (spMap (residue W))).obj t'.G) := by
    obtain ⟨PP', cub, sym, adj, prim, m, -⟩ := sabPull Out.CubePf.cubePull (spMap (algebraMap T.V W)) t
    exact ⟨_, m, hS⟩
  obtain ⟨gam, hsq⟩ := exists_generic_square (algebraMap T.V W) hi
  have hp := polAt_of_sabMap m mK mx Xo.univ.proper Xo.univ.ample Xo.univ.ktriv (jK W) gam hsq
  obtain ⟨ho, hN⟩ := isOpen_and_uniformised W hc t' hp hS'
  exact ⟨{ V := W }, algebraMap T.V W, t', m, hi, RingHom.finite_algebraMap.2 hf, hr, ho, hN⟩
end GlobalTheory.UnifAfterExt
end
section
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CharDepth
theorem nonempty_unifChart : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (Ch : IntegralChartA3 Xo c T io y), y.IsAlg → ∀ (p : ℕ) [Fact p.Prime] (X : ValExt T p), Nonempty (UnifChart Ch X) := by
  intro E _ _ _ H Dw l Xo c T io y Ch hy p _ X
  let _ := H.starRing
  obtain ⟨T', φ, t', m, hi, hf, -, -, P, -⟩ :=
    GlobalTheory.UnifAfterExt.exists_finite_ext_uniformised E H Dw l Xo T Ch.I.G Ch.I.t' Ch.I.m2 _ Ch.I.m1 hy
  obtain ⟨ι', hl, hι⟩ := ValExt.exists_local_extension T T' φ hi hf p X
  obtain ⟨F', x', act', hF, hA, hc, ha⟩ := GlobalTheory.integralChart_baseChange E H Dw l Xo c T io y Ch T' φ t' m
  have key : ∀ {σ : Type} (f : MvPowerSeries σ T.V),
      MvPowerSeries.map ι' (MvPowerSeries.map φ f) = MvPowerSeries.map X.ι f := by
    intro σ f
    ext n
    simp only [MvPowerSeries.coeff_map, ← hι, RingHom.comp_apply]
  refine ⟨⟨T', ι', hl, t', P, F', x', hc, act', ha, ?_, fun a => ?_⟩⟩
  · funext i
    show MvPowerSeries.map ι' (F'.F i) = _
    rw [hF]
    exact key _
  · funext i
    show MvPowerSeries.map ι' (act'.act a i) = _
    rw [hA]
    exact key _
end GlobalTheory.CharDepth
end
section
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace GlobalTheory.CharMinor
section SlopeTestRemainingChoices
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs GlobalTheory.CharDepth IsLocalRing
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
theorem colength_bound (p : ℕ) [Fact p.Prime] (hU : UpFSt p) (hp2 : p ≠ 2) (E : Type) [Field E] [NumberField E]
    [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) :
    letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (Ch : IntegralChartA3 Xo c T io y)
    (X : ValExt T p), y.IsAlg → ¬ (p : ℤ) ∣ NumberField.discr E →
    ∀ (d : ℕ) [NeZero d] (tau : ZMod d → (E →+* ℂ)), Function.Injective tau →
    (∀ s x, X.v (X.ιF (io (embK c (tau (s + 1)) x)) - X.ιF (io (embK c (tau s) x)) ^ p) < 1) →
    ∀ s : ZMod d, ∃ xs : NNReal, HasAF X.v (fun i => MvPowerSeries.map X.ι (Ch.FT i))
      (fun (i : Fin (Dw.mult (tau s))) j => X.ι (Ch.uvecT ⟨tau s, i⟩ j)) xs ∧
      (X.v (p : X.C) : ℝ) ^ (∑' i : ℕ, ((p : ℝ) ^ (-((i : ℝ) + 1))) *
        (Dw.mult (ComplexEmbedding.conjugate (tau (s + ((i + 1 : ℕ) : ZMod d)))) : ℝ)) ≤ xs := by
  letI := H.starRing
  intro T io y Ch X hy hdisc d _ tau htau hfrob s
  obtain ⟨U⟩ := GlobalTheory.CharDepth.nonempty_unifChart E H Dw l Xo c T io y Ch hy p X
  obtain ⟨τT, -, hty, hinj, -, hconj⟩ := exists_types_valuationRing E H l c T io p X
  set τO : (E →+* ℂ) → (𝓞 E →+* X.O) := fun τ => X.ι.comp (τT τ) with hτO
  have heig := fun τ => (isEigBasis_valExt E H Dw l Xo c T io y Ch p X τO hty τ).1
  have hcard := (GlobalTheory.EmbCount.card_emb E p X.C X.v X.O X.ints 0 (by simp)).2
  have hpos : 0 < Module.finrank ℚ E := Module.finrank_pos
  haveI : Finite (𝓞 E →+* X.O) := Nat.finite_of_card_ne_zero (by omega)
  have hbij : Function.Bijective τO := by
    refine hinj.bijective_of_nat_card_le ?_
    rw [hcard, Nat.card_eq_fintype_card, NumberField.Embeddings.card E ℂ]
  let e := Equiv.ofBijective τO hbij
  have he : ∀ τ, e.symm (τO τ) = τ := fun τ => e.symm_apply_apply τ
  have hfr : ∀ s x, τO (tau (s + 1)) x - τO (tau s) x ^ p ∈ maximalIdeal X.O := by
    intro s x
    rw [mem_maximalIdeal, mem_nonunits_iff, X.ints.isUnit_iff_valuation_eq_one, map_sub, map_pow, hty, hty]
    exact (hfrob s x).ne
  obtain ⟨w, hwn, t, ht, hb⟩ := GlobalTheory.OrbitPlace.exists_placeU_of_frobenius_orbit E p X.C X.v X.O X.ints X.nonunit.out hdisc d (fun s => τO (tau s))
    (hinj.comp htau) hfr
  subst hwn
  have hact : actMap U.ι' U.act = fun a i => MvPowerSeries.map X.ι (Ch.actT a i) := funext U.act_eq
  have hnu : ¬ IsUnit ((p : U.T'.V)) := fun h => X.nonunit.out (by have h' := h.map U.ι'; rwa [map_natCast] at h')
  have hd' : ¬ ((p : ℤ) ∣ Algebra.discr ℤ (Module.Free.chooseBasis ℤ (𝓞 E))) := by
    rwa [NumberField.discr_eq_discr E (Module.Free.chooseBasis ℤ (𝓞 E))]
  have hadd : ∀ (j : Fin w.n) (k : ℕ), (((j + Fin.ofNat w.n k : Fin w.n).val : ℕ) : ZMod w.n) =
      ((j.val : ℕ) : ZMod w.n) + (k : ZMod w.n) := by
    intro j k
    rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add, Fin.val_ofNat, ZMod.natCast_mod]
  have hone : ∀ j : Fin w.n, (((j + 1 : Fin w.n).val : ℕ) : ZMod w.n) = ((j.val : ℕ) : ZMod w.n) + 1 := by
    intro j
    have := hadd j 1
    rwa [Nat.cast_one] at this
  let j0 : Fin w.n := ⟨s.val, ZMod.val_lt s⟩
  have hj0 : ((j0.val : ℕ) : ZMod w.n) = s := ZMod.natCast_zmod_val s
  obtain ⟨xs, hxs, hle⟩ := hU U.T'.V hnu U.t.G U.P.D U.P.A U.P.U.toUnifPre _ U.F U.x U.chart hp2 (𝓞 E)
    U.t.act.toRingAct U.P.oD U.P.oA U.P.lin hd' U.act U.acts X.C X.v X.O X.ints U.ι' U.ι'_local w t hb
    (fun j a => by rw [ht, ht, hone]; exact hfr _ a)
    (fun σ => Dw.mult (e.symm σ)) (fun σ i k => X.ι (Ch.uvecT ⟨e.symm σ, i⟩ k))
    (fun σ => by
      rw [hact]
      have := heig (e.symm σ)
      rwa [show τO (e.symm σ) = σ from e.apply_symm_apply σ] at this) j0
  refine ⟨xs, ?_, ?_⟩
  · rw [← U.law_eq]
    refine (family_cast_iff (fun _ g => HasAF X.v (U.F.mapF U.ι') g xs)
      (fun (τ : E →+* ℂ) (i : Fin (Dw.mult τ)) k => X.ι (Ch.uvecT ⟨τ, i⟩ k)) ?_).1 hxs
    rw [ht, hj0, he]
  · have h2 := NNReal.coe_le_coe.2 hle
    rw [NNReal.coe_rpow, map_natCast] at h2
    refine le_of_eq_of_le ?_ h2
    congr 1
    refine tsum_congr fun i => ?_
    rw [ht, hadd, hj0]
    congr 3
    rw [Equiv.eq_symm_apply]
    ext a
    show X.ι (τT _ a) = X.ι (τT _ _)
    rw [hconj]
    rfl
end SlopeTestRemainingChoices
end GlobalTheory.CharMinor
end
section
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace GlobalTheory.CharMinor
theorem exists_chars_minor_le : (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H) (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], (∀ x : 𝓞 E, star x = H.bar x) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C3 : IntChart T io y) (C : Type) [Field C] [CharZero C] (V : VF C) (ι : T.Fr →+* C), EmbOK T V ι → ∀ (k : ℕ) (Y : FBChart C V (𝓞 E) (chD C3.ch)), IsBC C3 ι k Y → y.IsAlg → ¬ (V.l : ℤ) ∣ NumberField.discr E → ∀ (d : ℕ) [NeZero d] (tau : ZMod d → (E →+* ℂ)), Function.Injective tau → FrobOrd V io ι tau → ∀ (s : ZMod d) (n : ℕ) (w : Fin n → Fin (Dw.mult (tau s)) → C), IsSat V w → ∃ χ : Fin n → PS C 1 (chD C3.ch), (∀ ρ, IntS V (χ ρ) ∧ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.IsCh Y.B.G.F (χ ρ)) ∧ V.v (Matrix.of fun ρ q : Fin n => ∑ x, (∑ i, ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.dl (χ ρ) i * ι (chartUnitVectors C3 ⟨tau s, x⟩ i)) * w q x).det ≤ (((∑' i : ℕ, ((V.l : ℝ) ^ (-((i : ℝ) + 1))) * (Dw.mult (ComplexEmbedding.conjugate (tau (s + ((i + 1 : ℕ) : ZMod d)))) : ℝ)) : ℝ) : WithTop ℝ) := by
  intro hU E _ _ _ H Dw lv Xo c inst hstar
  obtain rfl : inst = H.starRing := GlobalTheory.PowGerm.starSt E H inst hstar
  letI := H.starRing
  intro T io y C3 C _ _ V ι hι k Y hY hy hdisc d _ tau htau hfrob s n w hw
  haveI := Y.algClosed
  haveI : Fact V.l.Prime := ⟨V.l_prime⟩
  obtain ⟨vm, hT, h0, h1, hle, hlt, hcpl, ⟨hzp⟩⟩ := GlobalTheory.ValExp.exists_mulVal C V Y.cpl
  have hv := Valuation.integer.integers vm
  let ιO : T.V →+* vm.integer := (ι.comp (algebraMap T.V T.Fr)).codRestrict vm.integer
    fun t => (hle _).2 (embIntSt_holds T C V ι hι t)
  have hl0 : ((V.l : ℕ) : T.Fr) ≠ 0 := by exact_mod_cast V.l_prime.ne_zero
  have hvl : (vV T.V ((V.l : ℕ) : T.Fr) : ℝ) ≠ 0 := by
    intro h
    have := hι _ hl0
    rw [map_natCast, V.v_l, h, div_zero] at this
    exact one_ne_zero (by exact_mod_cast this : (1 : ℝ) = 0)
  have hval : ∀ x : T.Fr, x ≠ 0 → (vm (ι x) : ℝ) =
      (vm (V.l : C) : ℝ) ^ ((vV T.V x : ℝ) / (vV T.V (V.l : T.Fr) : ℝ)) := by
    intro x hx
    obtain ⟨t, ht1, ht2⟩ := hT (ι x) ((map_ne_zero ι).2 hx)
    rw [hι x hx] at ht1
    rw [ht2, WithTop.coe_injective ht1]
  have hloc : IsLocalHom ιO := ⟨fun a ha => by
    have h2 : vm (ι (algebraMap T.V T.Fr a)) = 1 := hv.isUnit_iff_valuation_eq_one.1 ha
    have ha0 : algebraMap T.V T.Fr a ≠ 0 := by
      intro h; rw [h, map_zero, map_zero] at h2; exact zero_ne_one h2
    have h3 := hval _ ha0
    rw [h2, NNReal.coe_one, eq_comm, ← Real.rpow_zero (vm (V.l : C) : ℝ),
      Real.rpow_right_inj h0 h1.ne, div_eq_zero_iff, or_iff_left hvl, Int.cast_eq_zero] at h3
    have h4 : valV T.V (algebraMap T.V T.Fr a) = 1 := by
      have h5 := WithZero.exp_log (valV_ne_zero (V := T.V) ha0)
      unfold vV at h3
      rw [neg_eq_zero] at h3
      rw [← h5, h3, WithZero.exp_zero]
    by_contra hna
    have h6 : valV T.V (algebraMap T.V T.Fr a) < 1 :=
      (HeightOneSpectrum.valuation_lt_one_iff_mem _ a).2 hna
    exact h6.ne h4⟩
  have hnu : Fact (¬ IsUnit ((V.l : ℕ) : vm.integer)) := ⟨by
    rw [hv.isUnit_iff_valuation_eq_one, map_natCast]
    intro h; rw [h] at h1; simp at h1⟩
  let X : GlobalTheory.CharDepth.ValExt T V.l :=
    { C := C, v := vm, O := vm.integer, ints := hv, nonunit := hnu, cpl := hcpl, zp := hzp, ι := ιO,
      ι_local := hloc, ιF := ι, comp := fun _ => rfl, val := hval }
  obtain ⟨xs, ⟨N, u, hu, hlen⟩, hB⟩ := colength_bound V.l (hU V.l) Y.l_odd E H Dw lv Xo c T io y C3 X hy hdisc d
    tau htau (fun s x => (hlt _).2 (hfrob s x)) s
  rw [span_res_eq] at hlen
  obtain ⟨g, hg⟩ := exists_minor_le V vm hT h0 h1 hle _ xs hlen _ hB w hw
  have hF : Y.B.G.F = fun i => MvPowerSeries.map (algebraMap vm.integer C) (MvPowerSeries.map ιO (C3.FT i)) := by
    funext i
    rw [hY.F i, show (a3B C3).G.F i = _ from C3.gen.1.1 i]
    rfl
  refine ⟨fun ρ => MvPowerSeries.map (algebraMap vm.integer C) (u (g ρ)), fun ρ => ⟨fun μ => ?_, ?_⟩, ?_⟩
  · exact (hle _).1 (MvPowerSeries.coeff μ (u (g ρ))).2
  · rw [hF]
    refine isCh_map _ _ (fun i => ?_) _ (hu (g ρ))
    apply Subtype.ext
    have := Y.B.G.const i
    rw [hF] at this
    exact this
  · refine le_of_eq_of_le ?_ hg
    congr 2
    ext ρ q
    rw [Matrix.of_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    simp only [Matrix.of_apply, ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.res, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    refine Eq.trans ?_ (map_sum (algebraMap vm.integer C) _ _).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show chartUnitVectors C3 ⟨tau s, x⟩ i = _ from C3.gen.1.2.2.2.2.2.2 _ i, mul_comm]
    rfl
end GlobalTheory.CharMinor
end
section
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.exists_characters_bounded_minor_eigenspace : (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H) (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], (∀ x : 𝓞 E, star x = H.bar x) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C3 : IntChart T io y) (C : Type) [Field C] [CharZero C] (V : VF C) (ι : T.Fr →+* C), EmbOK T V ι → ∀ (k : ℕ) (Y : FBChart C V (𝓞 E) (chD C3.ch)), IsBC C3 ι k Y → y.IsAlg → ¬ (V.l : ℤ) ∣ NumberField.discr E → ∀ (d : ℕ) [NeZero d] (tau : ZMod d → (E →+* ℂ)), Function.Injective tau → FrobOrd V io ι tau → ∀ (s : ZMod d) (n : ℕ) (w : Fin n → Fin (Dw.mult (tau s)) → C), IsSat V w → ∃ χ : Fin n → PS C 1 (chD C3.ch), (∀ ρ, IntS V (χ ρ) ∧ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.IsCh Y.B.G.F (χ ρ)) ∧ V.v (Matrix.of fun ρ q : Fin n => ∑ x, (∑ i, ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.dl (χ ρ) i * ι (chartUnitVectors C3 ⟨tau s, x⟩ i)) * w q x).det ≤ (((∑' i : ℕ, ((V.l : ℝ) ^ (-((i : ℝ) + 1))) * (Dw.mult (ComplexEmbedding.conjugate (tau (s + ((i + 1 : ℕ) : ZMod d)))) : ℝ)) : ℝ) : WithTop ℝ) := by
  first | exact @GlobalTheory.CharMinor.exists_chars_minor_le | exact GlobalTheory.CharMinor.exists_chars_minor_le | (intros; apply GlobalTheory.CharMinor.exists_chars_minor_le <;> assumption)
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace GlobalTheory.CharSquare
open GlobalTheory.RowLawSquare
theorem chSt_rawSelf : (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H) (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], (∀ x : 𝓞 E, star x = H.bar x) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C3 : IntChart T io y) (C : Type) [Field C] [CharZero C] (V : VF C) (ι : T.Fr →+* C), EmbOK T V ι → ∀ (k : ℕ) (Y : FBChart C V (𝓞 E) (chD C3.ch)), IsBC C3 ι k Y → y.IsAlg → ∀ (Orb : Type) [Fintype Orb] (lab : LabS E Orb), ArithS V io ι lab → lab.RankOK Dw → ∀ p : ∀ o, SelfData Y 2 (lab.II Dw o), IsSelfOf C3 ι Y lab p → ∀ (o : Orb) (Hc : ∀ g, (Y.rawSelf (p o)).CartHyp V g), RawChart.CHSt Hc := by
  intro hup E _ _ _ H Dw lv Xo c _ hst T io y C3 C _ _ V ι hι k Y hY hy Orb _ lab hA hR p hp o Hc g a hbig w hw hw0
  have ha : a = ((g.val : ℕ) : ZMod 2) := (hp.big o g a).1 hbig
  have h1 : ∀ q i, w q ⟨1, i⟩ = 0 := fun q i => hw0 q _ (by
    simp only [FBChart.rawSelf, hp.ty0, hp.hd, ha]
    fin_cases g <;> decide)
  obtain ⟨χ, hχ, hdet⟩ := GlobalTheory.T.exists_characters_bounded_minor_eigenspace hup E H Dw lv Xo c hst T io y C3 C V ι hι k Y hY hy hA.unr 2 (lab.tau o)
    (fun s s' h => (Prod.ext_iff.1 (hA.inj (a₁ := (o, s)) (a₂ := (o, s')) h)).2) (hA.frob o) 0 _ _ (isSat_fst hw h1)
  obtain ⟨col, hcol⟩ := exists_unit Y (p o) 0 g
  refine ⟨fun ρ x => ∑ i, MvPowerSeries.coeff (Finsupp.single i 1) (inCol col (un1 (χ ρ))) *
    (Y.rawSelf (p o)).u g x i, fun ρ x => ?_, fun S t ht ρ => ?_, fun _ => ?_, fun hall => ?_⟩
  · exact VF.Ge.sum fun i _ => (intS_inCol col (hχ ρ).1 _).mul_int
      ((rlaw_rawSelf C V _ _ Y 2 _ (p o)).uint g x i)
  · exact GlobalTheory.RowLaw.upG_mvExp_char_mem_intGerm C V 2 _ _ _ (rlaw_rawSelf C V _ _ Y 2 _ (p o)) Hc _
      (intS_inCol col (hχ ρ).1) (by rw [cc_inCol, (hχ ρ).2.1]) (char_inCol Y (p o) col (hχ ρ).2) g S t ht
  · have hl : (1 : ℝ) < V.l := by exact_mod_cast V.l_prime.one_lt
    have hm : ∀ i : ℕ, ComplexEmbedding.conjugate (lab.tau o (0 + ((i + 1 : ℕ) : ZMod 2))) = lab.tau o i := fun i => by
      rw [← hA.conj]
      congr 1
      push_cast
      generalize (i : ZMod 2) = z
      revert z
      decide
    simp only [hm] at hdet
    rw [tsum_alt V.l hl ((lab.n : ℝ) + lab.j) lab.j' (fun i : ℕ => (Dw.mult (lab.tau o i) : ℝ))
      (fun k => by
        have : ((2 * k : ℕ) : ZMod 2) = 0 := by push_cast; exact mul_eq_zero_of_left rfl _
        simp only [this, (hR o).1, Nat.cast_add])
      (fun k => by
        have : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by
          push_cast; rw [mul_eq_zero_of_left (show (2 : ZMod 2) = 0 from rfl), zero_add]
        simp only [this, (hR o).2])] at hdet
    have hM : (Matrix.of fun ρ q : Fin (Y.rawSelf (p o)).n => ∑ x, (∑ i, MvPowerSeries.coeff (Finsupp.single i 1)
        (inCol col (un1 (χ ρ))) * (Y.rawSelf (p o)).u g x i) * w q x) =
        (p o).gm 0 col g • Matrix.of fun ρ q : Fin (Y.rawSelf (p o)).n => ∑ x, (∑ i, Pdiv.ChartF.dl (χ ρ) i *
          ι (chartUnitVectors C3 ⟨lab.tau o 0, x⟩ i)) * w q ⟨0, x⟩ := by
      ext ρ q
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, lin_u, hp.ty0, hp.e]
      rw [Fintype.sum_sigma, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
      simp only [h1, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    rw [hM, Matrix.det_smul, V.v.map_mul, V.v.map_pow, hcol, smul_zero, zero_add]
    refine hdet.trans (WithTop.coe_le_coe.2 ?_)
    simp only [FBChart.rawSelf, hp.n, hp.j, hp.j', Formalism.IncomingBounds.gam]
    exact alt_le _ hl _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact absurd (((hp.big o g 0).1 (hall 0)).trans ((hp.big o g 1).1 (hall 1)).symm) (by decide)
end GlobalTheory.CharSquare
end
end
section
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.characterBound_selfConjugate_degreeTwo_integralChart : (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H) (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], (∀ x : 𝓞 E, star x = H.bar x) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C3 : IntChart T io y) (C : Type) [Field C] [CharZero C] (V : VF C) (ι : T.Fr →+* C), EmbOK T V ι → ∀ (k : ℕ) (Y : FBChart C V (𝓞 E) (chD C3.ch)), IsBC C3 ι k Y → y.IsAlg → ∀ (Orb : Type) [Fintype Orb] (lab : LabS E Orb), ArithS V io ι lab → lab.RankOK Dw → ∀ p : ∀ o, SelfData Y 2 (lab.II Dw o), IsSelfOf C3 ι Y lab p → ∀ (o : Orb) (Hc : ∀ g, (Y.rawSelf (p o)).CartHyp V g), RawChart.CHSt Hc := by
  first | exact @GlobalTheory.CharSquare.chSt_rawSelf | exact GlobalTheory.CharSquare.chSt_rawSelf | (intros; apply GlobalTheory.CharSquare.chSt_rawSelf <;> assumption)
end
section
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace GlobalTheory.RowAt
theorem supplyC_selfConj : (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H) (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], (∀ x : 𝓞 E, star x = H.bar x) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C3 : IntChart T io y) (C : Type) [Field C] [CharZero C] (V : VF C) (ι : T.Fr →+* C), EmbOK T V ι → ∀ (k : ℕ) (Y : FBChart C V (𝓞 E) (chD C3.ch)), IsBC C3 ι k Y → y.IsAlg → ∀ (Orb : Type) [Fintype Orb] (lab : LabS E Orb), ArithS V io ι lab → Function.Surjective (fun x : Orb × ZMod 2 => lab.tau x.1 x.2) → lab.RankOK Dw → lab.j' < lab.n → ∀ (a : (E →+* ℂ) × ℕ → ℕ), DomW Dw a → ∀ (nW : ℕ) (ν : ℝ), (ν : EReal) ≤ nuLocC C3 (eOf T V) k a nW → SupplyC V Orb lab.n (lab.j + lab.j') (fun o s => Dw.mult (lab.tau o s)) (fun o s => gap (Dw.mult (lab.tau o s)) fun i => a (lab.tau o s, i)) nW ν := by
  intro hUp E _ _ _ H Dw lv Xo c _ hstar T io y C3 C _ _ V ι hι k Y hY halg Orb _ lab ha hsurj hr hj a hdom nW ν hν
  obtain ⟨p, hp, hsep, hrk⟩ := GlobalTheory.T.exists_selfConjugatePlaceData_intChart E H Dw lv Xo c hstar T io y C3 C V ι hι k Y hY Orb lab ha
  obtain ⟨hCart, hAx, hG0, hC, hR1⟩ := GlobalTheory.T.rowLaw_formal_statements_selfConjugate
  have hndg : NDG Y := GlobalTheory.T.biextension_nondegenerate_mod_maximalIdeal_integral_chart E H Dw lv Xo c hstar T io y C3 C V ι hι k Y hY
  have Hy : ∀ o, (Y.rawSelf (p o)).Hyps V := fun o =>
    { charZero := inferInstance
      algClosed := Y.algClosed
      l_odd := Y.l_odd
      k_unit := Y.k_unit
      cartH := hCart C V (𝓞 E) _ Y 2 _ (p o)
      rank := (hrk hr o).1
      axes := hAx C V (𝓞 E) _ Y 2 _ (p o)
      G0 := hG0 C V (𝓞 E) _ Y 2 _ (p o) _
      CEq := hC C V (𝓞 E) _ Y 2 _ (p o) (hrk hr o).1 _
      R1 := hR1 C V (𝓞 E) _ Y 2 _ (p o) (hrk hr o).1 _
        (GlobalTheory.T.rankMaximal_rawSelf_of_ndg C V (𝓞 E) _ Y 2 _ (p o) hndg _)
      R2 := GlobalTheory.T.rankMaximal_rawSelf_of_ndg C V (𝓞 E) _ Y 2 _ (p o) hndg _
      CH := GlobalTheory.T.characterBound_selfConjugate_degreeTwo_integralChart hUp E H Dw lv Xo c hstar T io y C3 C V ι hι k Y hY halg Orb lab ha hr p hp o _ }
  have hfl := fun o => GlobalTheory.T.flag_of_letterNumbering_rowData C V 2 (fun _ => ZMod 2) (fun _ s => Dw.mult (lab.tau o s)) tyShift
    (JJ fun _ => lab.II Dw o) ((Y.rawSelf (p o)).rowData (Hy o)) (by
      intro g x
      show (if g = 0 then (p o).ty0 x else (p o).ty0 x + (p o).hd) = _
      rw [hp.ty0, hp.hd]
      unfold tyShift
      split_ifs <;> rfl)
  have hrkF : ∀ o s, ((Y.rawSelf (p o)).rowData (Hy o)).rkF 0 s = Dw.mult (lab.tau o s) :=
    fun o s => (hfl o).1 0 s
  choose F hF using fun o => (hfl o).2
  refine ⟨fun o _ => lab.II Dw o, fun o => JJ fun _ => lab.II Dw o, inferInstance, inferInstance,
    fun o => (Y.rawSelf (p o)).rowData (Hy o), F, fun o => ⟨hp.n o, ?_, (hrk hr o).2, hrkF o⟩, ?_⟩
  · show (p o).j + (p o).j' = _
    rw [hp.j, hp.j']
  · refine RF.valBlocksC_G (n := nW / 2)
      (GlobalTheory.T.chartValues_bound_products_on_planes C V (𝓞 E) _ Y 2 Orb _ p Hy (chartLetterSystem C3 V ι a) (nW / 2) nW (pairCols nW) ν hsep
        (hν.trans (GlobalTheory.nuLocC_le_nuPlE_baseChange E H Dw lv Xo c T io y C3 C V ι hι k Y hY a nW)))
      GlobalTheory.JetProd.jetProd F nW (by omega) _
      (GlobalTheory.T.blockProd_mem_at_selfConj_places E H Dw lv Xo c hstar T io y C3 C V ι hι k Y hY Orb lab ha hsurj hr hj p hp Hy F
        (fun o g s q => (hF o g s q).2) a hdom (nW / 2) nW (pairCols nW)) ?_
    refine RF.blkAdmC _ F _ (fun o => (hrk hr o).2) (fun o => ?_) (fun o s k' hk => ?_)
    · show (p o).j' < (p o).n
      rw [hp.j', hp.n]
      exact hj
    · rw [hrkF]
      by_contra hlt
      apply hk
      unfold gap
      rw [if_neg (fun h => hlt h.2)]
end GlobalTheory.RowAt
end
section
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.rowData_supplied_at_selfConjugate_places : (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H) (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], (∀ x : 𝓞 E, star x = H.bar x) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C3 : IntChart T io y) (C : Type) [Field C] [CharZero C] (V : VF C) (ι : T.Fr →+* C), EmbOK T V ι → ∀ (k : ℕ) (Y : FBChart C V (𝓞 E) (chD C3.ch)), IsBC C3 ι k Y → y.IsAlg → ∀ (Orb : Type) [Fintype Orb] (lab : LabS E Orb), ArithS V io ι lab → Function.Surjective (fun x : Orb × ZMod 2 => lab.tau x.1 x.2) → lab.RankOK Dw → lab.j' < lab.n → ∀ (a : (E →+* ℂ) × ℕ → ℕ), DomW Dw a → ∀ (nW : ℕ) (ν : ℝ), (ν : EReal) ≤ nuLocC C3 (eOf T V) k a nW → SupplyC V Orb lab.n (lab.j + lab.j') (fun o s => Dw.mult (lab.tau o s)) (fun o s => gap (Dw.mult (lab.tau o s)) fun i => a (lab.tau o s, i)) nW ν := by
  first | exact @GlobalTheory.RowAt.supplyC_selfConj | exact GlobalTheory.RowAt.supplyC_selfConj | (intros; apply GlobalTheory.RowAt.supplyC_selfConj <;> assumption)
end
section
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace GlobalTheory.PkgConj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
theorem exists_rowFam (hUp : ∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p)
    {Dw : Datum H} {lv : Level H} (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)] :
    AllPts Xo c fun N j l pl a nW ν => PhiC N l →
      Function.Bijective (fun x : RPl N.R × ZMod 2 => tauC N pl x.1 x.2) ∧
      ∃ R : RF.RowFam (parOf N j l) l 2, (∀ z, (R.X z).Alt) ∧
        (∀ z s, (R.X z).rkF 0 s = Dw.mult (tauC N pl z s)) ∧
        @RF.ValBlocksC R.C R.fC R.V (parOf N j l).Pl _ R.I R.J R.fI R.fJ R.X R.F nW (gaC N Dw pl a) ν := by
  intro hstar N j pl a hj1 hjm hP hp hq hdom la h2 _ _ hM _ T io e hover y hy C3 nW ν hν hC
  obtain ⟨C, _, _, V, ι, hVl, hι, hac, hcpl, hla, hunit, hconv⟩ :=
    GlobalTheory.PlaceClosedField.exists_closed_field_over_place E H Dw lv Xo c la T io e hover
  obtain ⟨Y, hY⟩ := GlobalTheory.ChartBaseChange.exists_baseChange E H Dw lv Xo c T io y C3 C V ι hι hac hcpl
    (hVl ▸ (fun h => h2 (h ▸ N.H.two_mem_small) : resCharOf la ≠ 2)) (GlobalTheory.QuadTrace.cmHost_idempotent_trace_eq_one E H hstar) lv.M (hunit _ hM)
  obtain ⟨hA, hS⟩ := GlobalTheory.LabSelf.arithS_tauC E H lv c N pl hP la T io C V ι hι hVl hla (hVl ▸ hC)
    (N.R.k - 1) j (N.R.m - j)
  have hmk := N.R.m_add_three_le_k
  have hp' : Dw.p = N.R.k + j - 1 := hp
  have hq' : Dw.q = N.R.m - j := hq
  have hpsi : ∀ z, InPsi H (pl z) := fun z => (hP.psi _).2 ⟨z, rfl⟩
  have hrk : (⟨tauC N pl, N.R.k - 1, j, N.R.m - j⟩ : LabS E (RPl N.R)).RankOK Dw := by
    intro z
    have h10 : ¬ (1 : ZMod 2) = 0 := by decide
    have t0 : tauC N pl z 0 = pl z := if_pos rfl
    have t1 : tauC N pl z 1 = ComplexEmbedding.conjugate (pl z) := if_neg h10
    have m0 : Dw.mult (pl z) = Dw.p := if_pos (hpsi z)
    have m1 : Dw.mult (ComplexEmbedding.conjugate (pl z)) = Dw.q :=
      if_neg (GlobalTheory.LabSelf.not_inPsi_conj H (hpsi z))
    refine ⟨?_, ?_⟩
    · show Dw.mult (tauC N pl z 0) = N.R.k - 1 + j
      rw [t0, m0]; omega
    · show Dw.mult (tauC N pl z 1) = N.R.m - j
      rw [t1, m1, hq']
  obtain ⟨I, J, fI, fJ, X, F, hX, hval⟩ := GlobalTheory.T.rowData_supplied_at_selfConjugate_places hUp E H Dw lv Xo c hstar T io y C3 C V ι hι lv.M Y hY hy
    (RPl N.R) ⟨tauC N pl, N.R.k - 1, j, N.R.m - j⟩ hA hS hrk (by show N.R.m - j < N.R.k - 1; omega) a hdom nW ν
    (hconv y C3 lv.M a nW ν hν)
  refine ⟨⟨hA.inj, hS⟩, { C := C, V := V, hVl := hVl, I := I, J := J, fI := fI, fJ := fJ, X := X, F := F, hn := ?_ },
    fun z => (hX z).2.2.1, fun z => (hX z).2.2.2, hval⟩
  intro z
  refine ⟨(hX z).1, (hX z).2.1.trans ?_⟩
  show j + (N.R.m - j) = N.R.m
  omega
end GlobalTheory.PkgConj
end
section
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace GlobalTheory.PkgConj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
private theorem rest_add (n K : ℕ) (h1 : 1 ≤ n) (hK : n ≤ K) (ga : ZMod 2 → ℕ → ℕ) :
    ∑ s : ZMod 2, ∑ k ∈ Finset.Icc 1 K, (if s = 0 ∧ k = n then (0 : ℝ) else (k : ℝ) * ga s k) =
      ∑ s : ZMod 2, ((∑ k ∈ Finset.Icc 1 K, k * ga s k : ℕ) : ℝ) - (n : ℝ) * ga 0 n := by
  have e : (n : ℝ) * ga 0 n =
      ∑ s : ZMod 2, ∑ k ∈ Finset.Icc 1 K, if s = 0 ∧ k = n then (k : ℝ) * ga s k else 0 := by
    rw [Finset.sum_eq_single 0, Finset.sum_eq_single n]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_Icc.2 ⟨h1, hK⟩) h
    · intro b _ hb; simp [hb]
    · simp
  rw [e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp
end GlobalTheory.PkgConj
end
section
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace GlobalTheory.PkgConj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
theorem packages_conj : (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H) (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], PkgPhiCSt Xo c ∧ PkgZeroCSt Xo c := by
  intro hUp E _ _ _ H Dw lv Xo c _
  refine ⟨?_, ?_⟩
  · intro hstar N j pl a hj1 hjm hP hp hq hdom la h2 hq2 hd hM hin T io e hover y hy C3 nW ν hν hC T0 θ0 C1 hdeg hrows
    obtain ⟨hbij, R, halt, hrk, hval⟩ := exists_rowFam hUp Xo c hstar N j pl a hj1 hjm hP hp hq hdom la h2 hq2 hd hM hin
      T io e hover y hy C3 nW ν hν hC
    have hmk := N.R.m_add_three_le_k
    have hp' : Dw.p = N.R.k + j - 1 := hp
    have hq' : Dw.q = N.R.m - j := hq
    have hr : N.R.r = N.R.k + N.R.m - 1 := rfl
    have hpsi : ∀ z, InPsi H (pl z) := fun z => (hP.psi _).2 ⟨z, rfl⟩
    have hmul : ∀ τ, Dw.mult τ ≤ N.R.r := fun τ => by
      unfold Datum.mult; split_ifs <;> omega
    have hgs := fun τ => gap_sums (Dw.mult τ) (fun i => a (τ, i))
      (fun i i' hi hi' => hdom τ ⟨i, lt_of_le_of_lt hi hi'⟩ ⟨i', hi'⟩ hi)
    have hmain : ∀ z, gaC N Dw pl a z 0 (N.R.k - 1) = gapW N pl a z := by
      intro z
      have t0 : tauC N pl z 0 = pl z := if_pos rfl
      have hm : Dw.mult (pl z) = Dw.p := if_pos (hpsi _)
      unfold gaC
      rw [t0, hm]
      unfold gap gapW
      rw [if_pos (by omega), if_pos (by omega)]
      rfl
    have hDF : DF Dw a = ∑ z, ∑ s : ZMod 2, ∑ k ∈ Finset.Icc 1 N.R.r, k * gaC N Dw pl a z s k := by
      unfold DF
      rw [← hbij.sum_comp (fun τ => ∑ i : Fin (Dw.mult τ), a (τ, i)), Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun s _ => ((hgs _).2 _ (hmul _)).2.symm
    refine ⟨{ R := R, alt := halt, gaC := gaC N Dw pl a, W := gapW N pl a, nW := nW, T := T0, θ0 := θ0,
              rest := restOf N Dw pl a, ν := ν, supp := ?_, main := hmain, rest_eq := ?_, what₂ := hrows,
              deg := hdeg, val := hval }, rfl, rfl⟩
    · intro z s k hk
      rw [hrk]
      exact (hgs _).1 k hk
    · show restOf N Dw pl a = ∑ z : RPl N.R, ∑ s : ZMod 2, ∑ k ∈ Finset.Icc 1 N.R.r,
        (if s = 0 ∧ k = N.R.k - 1 then (0 : ℝ) else (k : ℝ) * gaC N Dw pl a z s k)
      simp only [rest_add (N.R.k - 1) N.R.r (by omega) (by omega), hmain]
      unfold restOf
      rw [hDF, Finset.sum_sub_distrib, ← Finset.mul_sum]
      push_cast [Nat.cast_sub (show 1 ≤ N.R.k by omega)]
      rfl
  · intro hstar N j pl a hj1 hjm hP hp hq hdom la h2 hq2 hd hM hin T io e hover y hy C3 nW ν hν hC hw s hfirst hrows
    obtain ⟨-, R, -, hrk, hval⟩ := exists_rowFam hUp Xo c hstar N j pl a hj1 hjm hP hp hq hdom la h2 hq2 hd hM hin
      T io e hover y hy C3 nW ν hν hC
    have hmk := N.R.m_add_three_le_k
    have hp' : Dw.p = N.R.k + j - 1 := hp
    have hq' : Dw.q = N.R.m - j := hq
    have hr : N.R.r = N.R.k + N.R.m - 1 := rfl
    have hmul : ∀ τ, Dw.mult τ ≤ N.R.r := fun τ => by
      unfold Datum.mult; split_ifs <;> omega
    have hgs := fun τ => gap_sums (Dw.mult τ) (fun i => a (τ, i))
      (fun i i' hi hi' => hdom τ ⟨i, lt_of_le_of_lt hi hi'⟩ ⟨i', hi'⟩ hi)
    have hcard : Fintype.card (RPl N.R) = N.R.f := by
      simp [RPl, Ranks.f, Ranks.n, ZMod.card, N.R.card_A]
    refine ⟨{ R := R, gaC := gaC N Dw pl a, K := N.R.r, s := s, nW := nW, T := 1, ν := ν, T_one := le_rfl,
              w_nonneg := hw, supp := ?_, first := ?_, what₂ := ?_, val := hval }, rfl⟩
    · intro z σ k hk
      rw [hrk]
      have h := (hgs _).1 k hk
      exact ⟨h.1, h.2, h.2.trans (hmul _)⟩
    · intro z σ
      rcases Nat.eq_zero_or_pos (Dw.mult (tauC N pl z σ)) with h0 | h0
      · refine le_trans (le_of_eq (Finset.sum_eq_zero fun k _ => ?_)) (Nat.zero_le _)
        by_contra hk
        have h := (hgs _).1 k hk
        omega
      · exact le_trans (le_of_eq (((hgs _).2 _ (hmul _)).1 0 h0)) (hfirst _ h0)
    · show 4 * N.R.r * s * Fintype.card (RPl N.R) ≤ nW
      rw [hcard]; exact hrows
end GlobalTheory.PkgConj
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
set_option maxHeartbeats 1000000
theorem solution : (∀ (p : ℕ) [Fact p.Prime], ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF.UpFSt p) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H) (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], PkgPhiCSt Xo c ∧ PkgZeroCSt Xo c := by
  first | exact @GlobalTheory.PkgConj.packages_conj | exact GlobalTheory.PkgConj.packages_conj | (intros; apply GlobalTheory.PkgConj.packages_conj <;> assumption)
