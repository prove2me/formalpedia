-- Prove2me | solution 1 for GlobalTheory.frames_compatible_eventually_of_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:31:15.309362+00:00
-- url     : https://prove2.me/submissions/42d93bb8-65be-475d-b005-83484abf8126

import Mathlib
import Definitions.hex_4b.hex_95.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GCorCut
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_ed.hex_00.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetTrC
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_0f.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_BiextCoeffSecondLinear
import Definitions.hex_b1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartFormalBiext
import Definitions.hex_1f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesCoeffEqZeroOfMulCoeffEqZero
import Definitions.hex_84.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormEqZeroOfDiagExp
import Definitions.hex_ee.hex_68.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValCastProdAlong
import Definitions.hex_b0.hex_75.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FramesCompatibleEventuallyOfGerm
import Theorems.hex_dd.hex_84.Thm_GlobalTheory_FrameEventually_unit_eq_one
import Theorems.hex_75.hex_6d.Thm_Formalism_FG_InjVAux_main
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_81.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FrRatio_frRatioG
import Theorems.hex_10.hex_d6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_val_scale
import Theorems.hex_0b.hex_2c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PairEvaluation_unit_eq_one
import Theorems.hex_74.hex_6e.Thm_GlobalTheory_GermBasic_main
import Theorems.hex_b9.hex_3e.Thm_GlobalTheory_GermRatio_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_d9.hex_9d.Thm_GlobalTheory_integralChart_formalBiext
import Theorems.hex_f9.hex_47.Thm_GlobalTheory_mvPowerSeries_coeff_eq_zero_of_mul_coeff_eq_zero
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_CVA_cmHostUnit_add_conj_eq_one
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GCorCut Formalism.MainNotions.ModuliIntegralCharts.H1.CIndFrFix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open ReciprocityTheory.ChartRestriction.G.TB (dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y) (P : PELUnif (maximalIdeal T.V) C.I.G) (n : ℕ) (D' : DegData T.V (maximalIdeal T.V)) (A' : PolAV (Spec (CommRingCat.of T.Fr))) (G' : Over (Sp T.V)) [GrpObj G'] [IsCommMonObj G'] (pD : IsPowDeg D'.toPre P.D.toPre n) (pA : IsPowPolAV A' P.A n) (pG : IsPowGrp G' C.I.G.G n) (U' : Unif (maximalIdeal T.V) D' A' G') (PU : UnifPowOf pD pA pG U' P.U) (F : Type) [Field F] [CharZero F] [Algebra T.Fr F] [Algebra T.V F] [IsScalarTower T.V T.Fr F] (q : ℕ) (σ' : U'.toUnifPre.SecGF F q) (h : PS F n (chD C.ch)), 1 ≤ n → 1 ≤ q → h ≠ 0 → IsGermN P C.xT C.actT C.eT C.wPT pG PU F q σ' h → ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → LB.Gen.Corr C.I.G.PP.L _ _ _ _ (LB.pullGen C.I.G.PP.L (cφG C.I.G ![jptG C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT (m + 1) (0 : Fin 2), jptG C.I.G (𝟙 (Sp T.V)) (chD C.ch) C.xT (m + 1) (1 : Fin 2)]) (cε 2) (C.eT (m + 1)) (homAt (𝟙 (Sp T.V)) (jetTrunc : Jet T.V (Fin 2 × Fin (chD C.ch)) (m + 1) →ₐ[T.V] Jet T.V (Fin 2 × Fin (chD C.ch)) m)).left) (C.eT m) := by
  intro E _ _ _ H Dw l Xo c
  letI := H.starRing
  intro T io y C P n D' A' G' _ _ pD pA pG U' PU F _ _ _ _ _ q σ' h hn hq hh hg
  obtain ⟨k, hk⟩ := GlobalTheory.mvPowerSeries_coeff_eq_zero_of_mul_coeff_eq_zero F (Fin n × Fin (chD C.ch)) h hh
  obtain ⟨B, eF, eA, -⟩ := integralChart_formalBiext E H Dw l Xo c T io y C
  refine ⟨k + 2, fun m hm => ?_⟩
  obtain ⟨U, hU, h1, hs, hb⟩ := FrRatio.frRatioG C.chartT C.frameT m
  have hrel := GlobalTheory.GermRatio.main E H T.V (maximalIdeal T.V) C.I.G P (chD C.ch) n C.xT C.FT C.actT C.tgT _ C.chartT
    C.wPT C.primT D' A' G' pD pA pG U' PU F q σ' h C.eT C.frameT.gen hg m U hU
  have hinj : Function.Injective (algebraMap T.V F) := by
    rw [IsScalarTower.algebraMap_eq T.V T.Fr F]
    exact (algebraMap T.Fr F).injective.comp (IsFractionRing.injective T.V T.Fr)
  rw [← eF] at h1
  rw [← eA] at hb hrel
  have hone : U = 1 := FrameEventually.unit_eq_one hinj B H.bar H.w0 (ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA.cmHostUnit_add_conj_eq_one H) hn hq h k
    hk m hm U h1 hs hb hrel
  subst hone
  refine corr_of_val C.I.G.PP.isLB fun z J hJ => ?_
  refine (val_corr hJ hU (𝟙 _)).trans ((GermB.val_scale _ _ _ _ _ _ z J hJ).trans ?_)
  rw [unitΓ, map_one, map_one, _root_.one_mul]
end GlobalTheory
