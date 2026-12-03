-- Prove2me | solution 1 for P2M_LevelTowerAlt_Comparison__baseSide_a40bb3771341
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:36:48.274855+00:00
-- url     : https://prove2.me/submissions/38c92ac1-a39b-40c2-9226-b04c81b1f6f5

import Definitions.hex_4a.hex_44.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LevelFree
import Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartLocalAnalyticTrivializationStatement
import Definitions.hex_c0.hex_81.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProjectionOfChartAnalyticStatement
import Definitions.hex_8f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalFactorSmoothHermitianMetricStatement
import Definitions.hex_eb.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgePotentialSmoothOffBoundaryStatement
import Definitions.hex_63.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBoundsStatement
import Definitions.hex_c0.hex_67.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPositivePotentialDominatingStatement
import Definitions.hex_5f.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionVerticalFactorStatement
import Definitions.hex_cd.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedHodgeMetricSmoothStatement
import Definitions.hex_c0.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalHodgeMetricLogFormulaStatement
import Definitions.hex_0f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockPullbackHermLineStatement
import Definitions.hex_d0.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HermitianCombinationSmoothConjStatement
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_f1.hex_c8.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_HoloMapProj
import Theorems.hex_93.hex_ad.Thm_P2M_LevelTowerAlt_Comparison__proj_eq_c9bf6ece50c8
import Theorems.hex_bf.hex_2b.Thm_P2M_LevelTowerAlt_Comparison__exists_ext_efbadea7184f
import Theorems.hex_18.hex_c4.Thm_P2M_LevelTowerAlt_Comparison__holoMap_proj_8041ddb5841f
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_51.hex_fe.Thm_GlobalTheory_CompanionTheory_Relay_vertical_factor_smooth_hermitian_metric
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_40.Thm_GlobalTheory_T_block_pullback_herm_line
import Theorems.hex_d4.hex_a7.Thm_GlobalTheory_T_exists_positive_potential_dominating
import Theorems.hex_91.hex_4e.Thm_GlobalTheory_T_hermitian_combination_smooth_conj
import Theorems.hex_cf.hex_8c.Thm_GlobalTheory_T_local_section_vertical_factor
import Theorems.hex_2f.hex_27.Thm_GlobalTheory_T_regularized_hodge_metric_smooth
import Theorems.hex_41.hex_5a.Thm_GlobalTheory_T_regularized_weight_psh_and_bounds
import Theorems.hex_8a.hex_a7.Thm_GlobalTheory_T_vertical_factor_smooth_hermitian_metric
import Theorems.hex_74.hex_11.Thm_GlobalTheory_T_vertical_hodge_metric_log_formula
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_cb.hex_66.Thm_GroundTheory_Arith_Toric_LowerBound_sum
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_65.hex_17.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_IsValueAt_add_7960d46b8ce3
import Theorems.hex_f2.hex_32.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_IsValueAt_mul_6188985f426a
import Theorems.hex_e9.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_IsValueAt_sum_43477de92bb5
import Theorems.hex_62.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_RegularAt_add_a272ea415c83
import Theorems.hex_ef.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_RegularAt_mul_acfc3014ac29
import Theorems.hex_8f.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_RegularAt_sum_987977a81acd
import Theorems.hex_3d.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Regular_isPsh_congr_05465f95f447
import Theorems.hex_c5.hex_2b.Thm_P2M_LevelTowerAlt_Comparison__LocRe_comp_90ea750aef87
import Theorems.hex_f7.hex_fa.Thm_P2M_LevelTowerAlt_Comparison__LocRe_congr_292239221ab9
import Theorems.hex_f3.hex_d2.Thm_P2M_LevelTowerAlt_Comparison__LocRe_mul_000583146632
import Theorems.hex_40.hex_a3.Thm_P2M_LevelTowerAlt_Comparison__LocRe_sum_00c78ae53b18
import Theorems.hex_24.hex_24.Thm_P2M_LevelTowerAlt_Comparison__exists_psh_pull_a4bd9eaf09d5
import Theorems.hex_c3.hex_15.Thm_P2M_LevelTowerAlt_Comparison__holo_comp_337e2316ab0d
import Theorems.hex_a2.hex_55.Thm_P2M_LevelTowerAlt_Comparison__holo_mono_dc33cf43fdf5
import Theorems.hex_dd.hex_b8.Thm_P2M_LevelTowerAlt_Comparison__locRe_orbit_177f3fcdd8a5
import Theorems.hex_49.hex_97.Thm_P2M_LevelTowerAlt_Comparison__pot_rsmul_c382fb82da77
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_4d.hex_24.Thm_ReciprocityTheory_AnForm_M_isPshAdd
import Theorems.hex_67.hex_b3.Thm_ReciprocityTheory_AnForm_M_isPshRsmul
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_9f.hex_79.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_congr
import Theorems.hex_f3.hex_9d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_of_isPosPot
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5b.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isPotential_potOf
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open Filter Topology ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type}
  [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (D : ComponentData II Ψ K J Ω W)
namespace LevelTowerAlt.Comparison₂
theorem _root_.solution (hU : RegUnif) : BaseSide := by
  intro K _ J _ II Ψ _ Ω _ _ W _ _ D Hd M S B K' _ J' _ P' B' e R κ v Θ Mt hS hv hP hΘ hΘp hMt
  classical
  have hpl := GlobalTheory.T.block_pullback_herm_line K J K' J' κ v hv
  let lv : R.X → R.X → (Σ k, J k) → ℂ := fun x y p => R.lift x y (v p)
  have hm : ∀ x, ∀ y ∈ R.U x, lv x y ∈ mcPts (mCoordIdeal D.y) := fun x y hy => hP ▸ hpl.2.2.1 P' _ (R.mem x y hy)
  have ho : ∀ x, ∀ y ∈ R.U x, M.proj (lv y y) = M.proj (lv x y) := by
    intro x y hy
    obtain ⟨c, hc, h⟩ := R.compat x y y ⟨hy, R.mem_U y⟩
    refine (proj_eq M (hm x y hy) (hm y y (R.mem_U y))).2 ⟨fun k => c (κ k), fun k => hc _, funext fun p => ?_⟩
    simp only [lv, h, hv.2.2.1]
  have hπ := holoMap_proj D M R.A R.U (fun x => ⟨R.isOpen_U x, R.mem_U x⟩) lv (fun x p => R.holo x _) hm ho
  set π : R.X → M.Xc := fun x => M.proj (lv x x) with hπd
  have hSB : ∀ p : D.SB B, (p : ℕ) ∈ D.S := fun p => (Finset.mem_filter.1 p.2).1
  choose Ap hAa hAs hAc hAh using fun p : D.SB B => (GlobalTheory.T.vertical_factor_smooth_hermitian_metric K J II Ψ Ω W D p (hSB p)).1
  let N₀ : HermLine J := Top.combLine (fun o : Option (D.SB B) => o.elim S.ref Ap) fun _ => 1
  have hN : IsSmoothHerm N₀ := (GlobalTheory.T.hermitian_combination_smooth_conj K J _ _ _).1 fun o => by
    cases o
    exacts [S.ref_smooth, hAs _]
  have hNa : N₀.a = muTwDeg Hd B := by
    simp only [N₀, Top.combLine, Fintype.sum_option, one_smul, Option.elim, hAa, S.ref_deg, muTwDeg]
    rw [Finset.sum_coe_sort (D.SB B) D.vdeg]
    rfl
  have hNh : ∀ z ∈ mcPts (mCoordIdeal D.y),
      Real.log (N₀.h z) = Real.log (S.ref.h z) + ∑ p ∈ D.SB B, Real.log (D.vertFactor p z) := by
    intro z hz
    simp only [N₀, Top.combLine, Fintype.prod_option, zpow_one, Option.elim]
    rw [Real.log_mul (S.ref.pos z hz.1).ne' (Finset.prod_ne_zero_iff.2 fun p _ => ((Ap p).pos z hz.1).ne'),
      Real.log_prod fun p _ => ((Ap p).pos z hz.1).ne', ← Finset.sum_coe_sort (D.SB B)]
    simp only [hAh _ z hz]
  obtain ⟨ref, href⟩ := (hpl.1 N₀).exists
  obtain ⟨V, g, hV, hg, hgS, hgz⟩ := exists_ext D Hd M S
  obtain ⟨⟨C₁, hC₁⟩, hun⟩ := hU K J _ _ M D.Xo _ S V g hS hV hg hgS
  obtain ⟨Θ', hΘ', hΘ'p, -⟩ := GlobalTheory.T.exists_positive_potential_dominating K J II Ψ Ω W D M S.R.th S.R.th_pot
  obtain ⟨-, ⟨C₂, hC₂⟩, hw⟩ := GlobalTheory.T.regularized_weight_psh_and_bounds K J _ _ M D.Xo _ S Θ' hS hΘ' hΘ'p
  obtain ⟨C₃, hC₃⟩ := exists_psh_pull hπ hΘ hΘp (pot_rsmul hΘ' 1)
  have hreg := GlobalTheory.T.regularized_hodge_metric_smooth K J II Ψ Ω W D Hd M S B hS
  have hloc : ∀ x, LocRe R.A (fun y => Real.log (N₀.h (lv x y)) - S.R.th.φ (π x) (π y)) x := by
    intro x
    obtain ⟨U, hUo, hxU, -, s, hs, hs', G, hG, hG'⟩ := S.th_ref (π x) (π x) (S.R.th.mem_U _)
    have h1 : LocRe M.atlas (fun y => S.R.th.φ (π x) y - Real.log (S.ref.h (s y))) (π x) := ⟨U, hUo, hxU, G, hG, hG'⟩
    have h2 : LocRe M.atlas (fun y => ∑ p ∈ D.SB B, Real.log (D.vertFactor p (s y))) (π x) := LocRe.sum _ fun p hp => by
      obtain ⟨V', a1, a2, -, a3⟩ := GlobalTheory.T.local_section_vertical_factor II Ψ K J Ω W D p M U s (hSB ⟨p, hp⟩) hUo (fun y hy => (hs y hy).1) hs' _ hxU
      exact ⟨V', a1, a2, a3⟩
    have hO : IsOpen (R.U x ∩ π ⁻¹' U) := (R.isOpen_U x).inter (hUo.preimage hπ.1)
    have h3 := locRe_orbit (A := R.A) N₀ hO (s := lv x) (s' := fun y => s (π y))
      (fun p => holo_mono (R.holo x _) Set.inter_subset_left) (fun p => holo_mono (holo_comp (hs' p) hπ) Set.inter_subset_right)
      (fun y hy => (hs _ hy.2).1.1)
      (fun y hy => (proj_eq M (hm x y hy.1) (hs _ hy.2).1).1 ((hs _ hy.2).2.trans (ho x y hy.1))) ⟨R.mem_U x, hxU⟩
    refine ((h3.add (h2.comp hπ)).add ((h1.comp hπ).mul (-1))).congr ?_
    filter_upwards [hO.mem_nhds ⟨R.mem_U x, hxU⟩] with y hy
    rw [hNh _ (hs _ hy.2).1]
    ring
  have hval : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, ∀ y ∈ R.U x,
      Real.log ((Mt t).h (R.lift x y)) = Real.log (N₀.h (lv x y)) + S.regWeight t (π y) := by
    filter_upwards [hreg] with t ht x y hy
    rw [(hMt t).2, ht.2.2 _ (hm x y hy), hNh _ (hm x y hy), ← ho x y hy]
    ring
  have hmu : ∀ x, Real.log ((muVert Hd B).h (lv x x)) = Real.log (N₀.h (lv x x)) + g (π x) := by
    intro x
    have hx := hm x x (R.mem_U x)
    rw [GlobalTheory.T.vertical_hodge_metric_log_formula K J II Ψ Ω W D Hd B _ hx, hNh _ hx, (hgz _ hx).2]
    ring
  refine ⟨ref, max C₁ C₃, hpl.2.1 _ _ href hN, ?_, fun K₀ hK₀ hKc => ?_⟩
  · filter_upwards [hreg, hC₁, hC₂, hw 1 one_pos, hval] with t h1 h2 h3 h4 h5
    have hs := hpl.2.1 _ _ (hMt t) h1.1
    have hp := isPotential_potOf R hs
    refine ⟨hs, by rw [(hMt t).1, href.1, h1.2.1, hNa], ?_, fun x => ?_, fun x hx => ?_⟩
    · have h6 := hC₃ _ _ hp (isPotentialAdd _ _ _ S.R.th_pot (isPotential_ofFun _ _ h3.1)) h4 fun x => (hloc x).congr (by
        filter_upwards [(R.isOpen_U x).mem_nhds (R.mem_U x)] with y hy
        show Real.log ((Mt t).h (R.lift x y)) - (S.R.th.φ (π x) (π y) + S.regWeight t (π y)) = _
        rw [h5 x y hy]
        ring)
      have h7 := isPshAdd R.A _ _ (isPotentialAdd _ _ _ hp (pot_rsmul hΘ C₃)) (pot_rsmul hΘ (max C₁ C₃ - C₃)) h6
        (isPshRsmul R.A _ _ (sub_nonneg.2 (le_max_right _ _)) hΘ (TailBoundAlt.isPsh_of_isPosPot _ _ hΘp))
      refine TailBoundAlt.isPsh_congr R.A _ _ h7 (fun x y hy => ⟨hy, hy.2⟩) ?_
      funext x y
      show _ + _ * Θ.φ x y = _ + C₃ * Θ.φ x y + _ * Θ.φ x y
      ring
    · rw [h5 x x (R.mem_U x), href.2, add_sub_cancel_left]
      exact (h2.1 _).trans (le_max_left _ _)
    · rw [h5 x x (R.mem_U x), hmu]
      exact add_le_add le_rfl (h2.2 _ ((hgz _ (hm x x (R.mem_U x))).1 hx))
  · have h1 := hun (π '' K₀) (by
      rintro _ ⟨x, hx, rfl⟩
      exact (hgz _ (hm x x (R.mem_U x))).1 (hK₀ hx)) (hKc.image hπ.1)
    rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
    intro ε hε
    filter_upwards [h1 ε hε, hval] with t h2 h3 x hx
    have := h2 _ ⟨x, hx, rfl⟩
    rw [h3 x x (R.mem_U x), hmu, Real.dist_eq] at *
    rwa [show (0 : ℝ) - (Real.log (N₀.h (lv x x)) + S.regWeight t (π x) - (Real.log (N₀.h (lv x x)) + g (π x))) =
      g (π x) - S.regWeight t (π x) by ring]
end LevelTowerAlt.Comparison₂
