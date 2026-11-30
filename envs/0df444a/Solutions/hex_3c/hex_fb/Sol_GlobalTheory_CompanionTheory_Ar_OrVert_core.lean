-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.OrVert.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:05:29.055127+00:00
-- url     : https://prove2.me/submissions/1a762f27-9b62-402d-a0aa-8ce8f1ae3aa8

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_c9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DomBy
import Definitions.hex_aa.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationRingCentreInChartStatement
import Definitions.hex_ea.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompCompareGenericStatement
import Definitions.hex_c7.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompCompareFlagStatement
import Definitions.hex_67.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeEigenProjectorExistsStatement
import Definitions.hex_fa.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagCoefficientRatioIntegralStatement
import Definitions.hex_65.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeSpanProjectionBoundStatement
import Definitions.hex_19.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootLinesFlagDegreeStatement
import Definitions.hex_a6.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartLatticeNormMembershipStatement
import Definitions.hex_4a.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogDenominatorBoundPrimesStatement
import Definitions.hex_e0.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualMapComp
import Theorems.hex_24.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_OrVert_mem_flagStep_map
import Theorems.hex_f3.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_OrVert_flagStep_map_eq
import Theorems.hex_48.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_OrVert_flag_coef
import Theorems.hex_06.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_OrVert_mem_span_of_flag
import Theorems.hex_ff.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_OrVert_top_flag
import Theorems.hex_5e.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_OrVert_flag_mem_eig
import Theorems.hex_60.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_OrVert_span_mono_ring
import Theorems.hex_9f.hex_90.Thm_P2M_GlobalTheory_CompanionTheory_Ar_OrVert_spMap_comp__f817681e3dec
import Theorems.hex_c4.hex_49.Thm_P2M_GlobalTheory_CompanionTheory_Ar_OrVert_dualMap_comp__30932231ca29
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_a6.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_lat_sandwich
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_87.hex_86.Thm_GlobalTheory_T_flag_coefficient_ratio_integral
import Theorems.hex_08.hex_64.Thm_GlobalTheory_T_hodge_comp_compare_flag
import Theorems.hex_00.hex_83.Thm_GlobalTheory_T_hodge_comp_compare_generic
import Theorems.hex_55.hex_35.Thm_GlobalTheory_T_hodge_eigen_projector_exists
import Theorems.hex_35.hex_a5.Thm_GlobalTheory_T_lattice_span_projection_bound
import Theorems.hex_3b.hex_87.Thm_GlobalTheory_T_root_lines_flag_degree
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_T_valuation_ring_centre_in_chart
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_5d.hex_00.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LieFin_spMap_comp__97dcc47fb3a7
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrVert
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrVert
open Top HodgeCpt
set_option maxHeartbeats 1000000
namespace GlobalTheory.CompanionTheory.Ar.OrVert
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l)
    (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F))
    (Sys : PB.AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))) (Fx : FixedData Y Sys)
    (R : Top.RootModel (CMType H) (D.p + D.q)) (o₀ : RootOrigin Y ∅ R Fx) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ (S : Finset ℕ) (M : Top.RootModel (CMType H) (D.p + D.q)) (o : RootOrigin Y S M Fx)
      (i : R.Ω →+* M.Ω), i.comp o₀.g = o.g → (∀ p ∈ S, ∃ κ, HT.IsCp p κ ∧ HT.Sandwich o.𝔐 p κ) →
      ∀ (r : RootIx D) (cM : (k : M.K) → M.ι k) (cR : (k : R.K) → R.ι k) (W : ValuationSubring M.Ω),
        (∀ k, M.y ⟨k, cM k⟩ ≠ 0) → (∀ k, R.y ⟨k, cR k⟩ ≠ 0) → (∀ k j, M.y ⟨k, j⟩ / M.y ⟨k, cM k⟩ ∈ W) →
        (∀ k j, i (R.y ⟨k, j⟩ / R.y ⟨k, cR k⟩) ∈ W) →
        ∃ κ : M.Ω, (κ = 1 ∨ ∃ p ∈ S, HT.IsCp p κ) ∧
          ((m₀ : M.Ω) * κ) * (i ((∏ k, R.y ⟨k, cR k⟩ ^ R.xdeg r k) * o₀.e r) / ((∏ k, M.y ⟨k, cM k⟩ ^ M.xdeg r k) * o.e r)) ∈ W ∧
          ((m₀ : M.Ω) * κ) * (((∏ k, M.y ⟨k, cM k⟩ ^ M.xdeg r k) * o.e r) / i ((∏ k, R.y ⟨k, cR k⟩ ^ R.xdeg r k) * o₀.e r)) ∈ W := by
  obtain ⟨Dn, hDn, hloc⟩ := GlobalTheory.T.hodge_eigen_projector_exists E
  obtain ⟨m₁, hm₁, hsand⟩ := Sandwich.lat_sandwich E H D l Xo c Y ∅ R.Ω R.K R.ι R.y o₀.𝔐 o₀.Fl
  refine ⟨m₁ * Dn, Nat.mul_pos hm₁ hDn, ?_⟩
  intro S M o i hi hS r cM cR W h1 h2 h3 h4
  obtain ⟨q, hqc, hq⟩ := GlobalTheory.T.valuation_ring_centre_in_chart M.K M.ι M.Ω M.Ω M.y o.𝔐.X o.𝔐.ξ o.𝔐.all o.𝔐.tie (RingHom.id _) W cM h1 h3
  obtain ⟨q₀, hqc₀, hq₀⟩ := GlobalTheory.T.valuation_ring_centre_in_chart R.K R.ι R.Ω M.Ω R.y o₀.𝔐.X o₀.𝔐.ξ o₀.𝔐.all o₀.𝔐.tie i W cR h2 h4
  have hξ : o.𝔐.ξ ≫ o.𝔐.f = spMap i ≫ o₀.𝔐.ξ ≫ o₀.𝔐.f := by
    rw [o.g_over, o₀.g_over, ← hi, spMap_comp', Category.assoc]
  have hy := GlobalTheory.T.hodge_comp_compare_generic E H D l Xo c Y S ∅ M.Ω R.Ω M.K R.K M.ι R.ι M.y R.y o.𝔐 o₀.𝔐 i hξ W q q₀ hq hq₀
  obtain ⟨ι, hext, hspan, hpt, hW⟩ :=
    GlobalTheory.T.hodge_comp_compare_flag E H D l Xo c Y S ∅ M.Ω R.Ω M.K R.K M.ι R.ι M.y R.y o.𝔐 o₀.𝔐 o₀.Fl i hξ
  have hsl := hext.1
  have hspanW := hW W.toSubring q q₀ hq.1 hq₀.1 hy
  have hFl : ∀ s j, o.Fl.b s j = ι (o₀.Fl.b s j) := fun s j => (hpt _ _).1 (by
    rw [o.g_flag, o₀.g_flag, ← hi, dualMap_comp', spMap_comp', Category.assoc])
  have hWq : ∀ a ∈ regAt o.𝔐.ξ q, a ∈ W := hq.1
  obtain ⟨κ, hκ1, hκW, hκV⟩ : ∃ κ : M.Ω, (κ = 1 ∨ ∃ p ∈ S, HT.IsCp p κ) ∧ κ ∈ W ∧
      ∀ s, ∀ e ∈ o.𝔐.V s q, ((Dn : M.Ω) * κ) • e ∈ o.𝔐.M.lat q := by
    by_cases hfib : ∃ p ∈ S, InFibre o.𝔐.ξ p q
    · obtain ⟨p, hp, hin⟩ := hfib
      obtain ⟨κ, hc, hsw⟩ := hS p hp
      refine ⟨κ, Or.inr ⟨p, hp, hc⟩, hWq _ (hsw q hin).1, fun s e he => ?_⟩
      obtain ⟨T, -, hT⟩ := hloc H D l Xo c Y S M.Ω M.K M.ι M.y o.𝔐 s
      exact (hT q).2.2 p hp hin κ hsw e he
    · refine ⟨1, Or.inl rfl, one_mem _, fun s e he => ?_⟩
      obtain ⟨T, -, hT⟩ := hloc H D l Xo c Y S M.Ω M.K M.ι M.y o.𝔐 s
      rw [mul_one]
      exact (hT q).2.1 (fun p hp hin => hfib ⟨p, hp, hin⟩) e he
  have key : ∀ (s : CMType H ⊕ CMType H) (k : Fin (labelRk D s)), ∃ (b : Fin (labelRk D s) → o.𝔐.Li)
      (b₀ : Fin (labelRk D s) → o₀.𝔐.Li) (t : M.Ω) (t₀ : R.Ω),
      (∀ j, flagStep M.Ω b j = flagStep M.Ω (o.Fl.b s) j) ∧ (o.𝔐.V s).IsFrameAt b q ∧
      (∀ j, flagStep R.Ω b₀ j = flagStep R.Ω (o₀.Fl.b s) j) ∧ (o₀.𝔐.V s).IsFrameAt b₀ q₀ ∧
      b k - t • o.Fl.b s k ∈ flagStep M.Ω (o.Fl.b s) k ∧ b₀ k - t₀ • o₀.Fl.b s k ∈ flagStep R.Ω (o₀.Fl.b s) k ∧
      (((m₁ * Dn : ℕ) : M.Ω) * κ) * (i t₀ / t) ∈ W ∧ (((m₁ * Dn : ℕ) : M.Ω) * κ) * (t / i t₀) ∈ W := by
    intro s k
    obtain ⟨T, hTe, hTq⟩ := hloc H D l Xo c Y S M.Ω M.K M.ι M.y o.𝔐 s
    obtain ⟨b₀, π₀, hf₀, hfr₀, hm, hδ, hπ⟩ := hsand s q₀
    obtain ⟨U, hU, b, hf, hfr⟩ := o.Fl.sub s q (Set.mem_univ _)
    have hfr := hfr q (Set.mem_univ _) hU
    have hbF : o.Fl.b s = fun a => ι (o₀.Fl.b s a) := funext (hFl s)
    have hf' : ∀ j, flagStep M.Ω (fun a => ι (b₀ a)) j = flagStep M.Ω (o.Fl.b s) j := by
      intro j
      rw [hbF]
      exact flagStep_map_eq hsl _ _ j (hf₀ j)
    have hbe : ∀ j, ι (b₀ j) ∈ eigSp o.𝔐.ρ (o.𝔐.emb s) := fun j =>
      flag_mem_eig o.𝔐 o.Fl s (hf' _ ▸ top_flag (fun a => ι (b₀ a)) j)
    have hbin : ∀ j, b j ∈ Submodule.span M.Ω (Set.range fun a => ι (b₀ a)) := fun j =>
      mem_span_of_flag _ (labelRk D s) (by rw [hf', ← hf]; exact top_flag b j)
    obtain ⟨C1, C2⟩ := GlobalTheory.T.lattice_span_projection_bound M.Ω R.Ω i _ _ ι hext hspan W.toSubring (o₀.𝔐.M.lat q₀ : Set o₀.𝔐.Li)
      (o.𝔐.M.lat q : Set o.𝔐.Li) _ b b₀ π₀ T (Dn : M.Ω) ((Dn : M.Ω) * κ) (m₁ : R.Ω) hspanW
      (fun e he => by
        have h := (hTq q).1 e he
        rw [hfr.2] at h
        exact span_mono_ring hWq h)
      (fun j => hTe _ (hbe j)) hm hδ (fun a e he => hq₀.1 _ (hπ a e he))
      (fun j => hκV s (b j) (by rw [hfr.2]; exact Submodule.subset_span ⟨j, rfl⟩)) hbin
    obtain ⟨t, ht⟩ := flag_coef b (o.Fl.b s) hf k
    obtain ⟨t₀, ht₀⟩ := flag_coef b₀ (o₀.Fl.b s) hf₀ k
    have ht' : ι (b₀ k) - i t₀ • o.Fl.b s k ∈ flagStep M.Ω (o.Fl.b s) k := by
      have h := mem_flagStep_map hsl (o₀.Fl.b s) k ht₀
      rw [map_sub, hsl] at h
      rw [hbF]
      exact h
    have c1 := GlobalTheory.T.flag_coefficient_ratio_integral M.Ω _ W.toSubring _ (o.Fl.b s) b (fun a => ι (b₀ a)) _ k t (i t₀) hfr.1 hf hf' C1 ht ht'
    have c2 := GlobalTheory.T.flag_coefficient_ratio_integral M.Ω _ W.toSubring _ (o.Fl.b s) (fun a => ι (b₀ a)) b _ k (i t₀) t (hext.2 _ b₀ hfr₀.1) hf' hf C2 ht' ht
    refine ⟨b, b₀, t, t₀, hf, hfr, hf₀, hfr₀, ht, ht₀, ?_, ?_⟩
    · have : (((m₁ * Dn : ℕ) : M.Ω) * κ) * (i t₀ / t) = κ * (((Dn : M.Ω) * i (m₁ : R.Ω)) * (i t₀ / t)) := by
        rw [map_natCast]; push_cast; ring
      rw [this]
      exact mul_mem hκW c1
    · have : (((m₁ * Dn : ℕ) : M.Ω) * κ) * (t / i t₀) = (i (m₁ : R.Ω) * ((Dn : M.Ω) * κ)) * (t / i t₀) := by
        rw [map_natCast]; push_cast; ring
      rw [this]
      exact c2
  obtain ⟨b, b₀, t, t₀, hf, hfr, hf₀, hfr₀, ht, ht₀, x1, x2⟩ := key (rootIdx D r).1 (rootIdx D r).2
  have u1 := GlobalTheory.T.root_lines_flag_degree E H D l Xo c Y S M.Ω M.K M.ι M.y o.𝔐 o.Fl M.xdeg o.e r q cM b t o.lines hqc hf hfr ht
  have u0 := GlobalTheory.T.root_lines_flag_degree E H D l Xo c Y ∅ R.Ω R.K R.ι R.y o₀.𝔐 o₀.Fl R.xdeg o₀.e r q₀ cR b₀ t₀ o₀.lines hqc₀ hf₀ hfr₀ ht₀
  refine ⟨κ, hκ1, ?_⟩
  generalize (∏ k, M.y ⟨k, cM k⟩ ^ M.xdeg r k) * o.e r = A at u1 ⊢
  generalize (∏ k, R.y ⟨k, cR k⟩ ^ R.xdeg r k) * o₀.e r = A₀ at u0 ⊢
  have v1 : A / t ^ rootSgn D r ∈ W := hWq _ u1.2.1
  have v2 : (A / t ^ rootSgn D r)⁻¹ ∈ W := hWq _ u1.2.2
  have v3 : i (A₀ / t₀ ^ rootSgn D r) ∈ W := hq₀.1 _ u0.2.1
  have v4 : i ((A₀ / t₀ ^ rootSgn D r)⁻¹) ∈ W := hq₀.1 _ u0.2.2
  have n1 := u1.1
  have n0 := u0.1
  have hsg : rootSgn D r = 1 ∨ rootSgn D r = -1 := by
    unfold rootSgn
    split_ifs <;> simp
  rw [map_inv₀, map_div₀, map_zpow₀] at v4
  rw [map_div₀, map_zpow₀] at v3
  have n0' : i A₀ / i t₀ ^ rootSgn D r ≠ 0 := by
    rw [← map_zpow₀, ← map_div₀]
    exact (map_ne_zero i).2 n0
  rcases hsg with hsg | hsg <;> rw [hsg] at v1 v2 v3 v4 n1 n0'
  · simp only [zpow_one] at v1 v2 v3 v4 n1 n0'
    have a0 : A ≠ 0 := fun h => n1 (by simp [h])
    have t0 : t ≠ 0 := fun h => n1 (by simp [h])
    have a1 : i A₀ ≠ 0 := fun h => n0' (by simp [h])
    have t1 : i t₀ ≠ 0 := fun h => n0' (by simp [h])
    constructor
    · have e : (((m₁ * Dn : ℕ) : M.Ω) * κ) * (i A₀ / A) =
          (i A₀ / i t₀) * (A / t)⁻¹ * ((((m₁ * Dn : ℕ) : M.Ω) * κ) * (i t₀ / t)) := by
        field_simp
      rw [e]
      exact mul_mem (mul_mem v3 v2) x1
    · have e : (((m₁ * Dn : ℕ) : M.Ω) * κ) * (A / i A₀) =
          (A / t) * (i A₀ / i t₀)⁻¹ * ((((m₁ * Dn : ℕ) : M.Ω) * κ) * (t / i t₀)) := by
        field_simp
      rw [e]
      exact mul_mem (mul_mem v1 v4) x2
  · simp only [zpow_neg_one] at v1 v2 v3 v4 n1 n0'
    have a0 : A ≠ 0 := fun h => n1 (by simp [h])
    have t0 : t ≠ 0 := fun h => n1 (by simp [h])
    have a1 : i A₀ ≠ 0 := fun h => n0' (by simp [h])
    have t1 : i t₀ ≠ 0 := fun h => n0' (by simp [h])
    constructor
    · have e : (((m₁ * Dn : ℕ) : M.Ω) * κ) * (i A₀ / A) =
          (i A₀ / (i t₀)⁻¹) * (A / t⁻¹)⁻¹ * ((((m₁ * Dn : ℕ) : M.Ω) * κ) * (t / i t₀)) := by
        field_simp
      rw [e]
      exact mul_mem (mul_mem v3 v2) x2
    · have e : (((m₁ * Dn : ℕ) : M.Ω) * κ) * (A / i A₀) =
          (A / t⁻¹) * (i A₀ / (i t₀)⁻¹)⁻¹ * ((((m₁ * Dn : ℕ) : M.Ω) * κ) * (i t₀ / t)) := by
        field_simp
      rw [e]
      exact mul_mem (mul_mem v1 v4) x1
end GlobalTheory.CompanionTheory.Ar.OrVert
