-- Prove2me | solution 1 for GlobalTheory.PlaceFormPt.evJ_comp_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:00:40.856331+00:00
-- url     : https://prove2.me/submissions/58136253-2529-4aa4-8b9f-980ef32dd539

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_ce.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullback
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_ff.hex_7b.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartDataPf
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Theorems.hex_6a.hex_09.Thm_GlobalTheory_PlaceFormPt_evJ_X
import Theorems.hex_e5.hex_f8.Thm_GlobalTheory_PlaceFormPt_evJ_mk
import Theorems.hex_ca.hex_d5.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_jetMap_zR
import Theorems.hex_ae.hex_82.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_mk_psTrunc
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_8b.hex_cf.Thm_GlobalTheory_algHom_sub_aeval_truncTotal_mem
import Theorems.hex_7e.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_jet_ext
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceFormPt
variable {V : Type} [CommRing V] [IsLocalRing V] {G : Over (Sp V)} [GrpObj G] {κ : Type}
variable [IsAdicComplete (maximalIdeal V) V]
omit [IsAdicComplete (maximalIdeal V) V]
namespace GlobalTheory.PlaceFormPt
theorem _root_.solution {κ' : Type} [Fintype κ'] [DecidableEq κ'] (χ : MvPowerSeries κ' V →ₐ[V] V)
    (hχ : ∀ i, χ (MvPowerSeries.X i) ∈ maximalIdeal V) (P : κ → MvPowerSeries κ' V)
    (hP : ∀ s, MvPowerSeries.constantCoeff (P s) = 0) (δ : κ → V) (hδ : ∀ i, δ i ∈ maximalIdeal V)
    (e : ∀ s, δ s = χ (P s)) (m : ℕ) :
    (evJ _ hχ m).comp (jetSubstP m fun s => psTrunc m (P s)) = evJ δ hδ m := by
  refine Chart.jet_ext fun s => Eq.trans ?_ (evJ_X δ hδ m s).symm
  have h1 : jetSubstP m (fun s => psTrunc m (P s)) (Chart.zR m s) = Chart.pj m (P s) :=
    (jetMap_zR m _ _ s).trans (mk_psTrunc m _ (hP s)).symm
  refine (congrArg (evJ _ hχ m) h1).trans ((evJ_mk _ hχ m _).trans ?_)
  rw [e]
  exact (Ideal.Quotient.eq.2 (GlobalTheory.algHom_sub_aeval_truncTotal_mem χ hχ (m + 1) (P s))).symm
end GlobalTheory.PlaceFormPt
