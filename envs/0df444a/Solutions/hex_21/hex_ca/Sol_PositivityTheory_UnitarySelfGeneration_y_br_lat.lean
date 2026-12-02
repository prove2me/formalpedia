-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.y_br_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:16:40.067928+00:00
-- url     : https://prove2.me/submissions/04d8d65a-518f-4cf0-956a-5813676afc88

import Mathlib
import Definitions.hex_42.hex_d9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CInfGood
import Definitions.hex_f7.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BcMapBcVec
import Definitions.hex_ef.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_FlatChernWeightEqOfIndependence
import Definitions.hex_8b.hex_a6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OnbMat
import Definitions.hex_42.hex_25.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_RegularFormsIsBundleProjectiveCover
import Definitions.hex_17.hex_e9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwistedDualRegularFormsFiniteCover
import Definitions.hex_30.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CuspOnto
import Definitions.hex_c4.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AdelicGLLastRowAndDetModuleUnderLeftMultiplicati
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_93.hex_3e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_LamLevel
import Definitions.hex_a6.hex_f8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ThmFlatA
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_0e.hex_a7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_SmallOnTower
import Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_ea.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_ShareLow
import Definitions.hex_0a.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_LineDegreeClosedFormula
import Definitions.hex_b4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SpecFirstDetFormNeZero
import Definitions.hex_dd.hex_d4.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_YBrLat
import Theorems.hex_74.hex_69.Thm_PositivityTheory_UnitarySelfGeneration_YBrLat_exZ_congr
import Theorems.hex_8c.hex_f3.Thm_PositivityTheory_UnitarySelfGeneration_YBrLat_laZ_congr
import Theorems.hex_dc.hex_8f.Thm_PositivityTheory_UnitarySelfGeneration_YBrLat_lat_secZ
import Theorems.hex_f6.hex_86.Thm_PositivityTheory_UnitarySelfGeneration_YBrLat_lat_cuspZ
import Theorems.hex_f1.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Rec_Lat_mem_latZ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open YBrLat
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (h : GenFrEx Xo c) (e : Comp Xo c → Rul Xo c), CompLaws U h e → ∀ (a : WZ E) (x : ℝ), (Lat.secZ Xo c a 0 = secZ Xo c a ∧ Lat.cuspZ U a 0 = cuspZ Xo c U a ∧ Lat.lieZ Dw x a = lieFacZ Dw x a ∧ ∀ f, f ∈ Lat.latZ U a 0 ↔ f ∈ cuspZ Xo c U a ∧ ∀ la, ∀ v ∈ valSet Xo c (algCls Xo c) la, 0 ≤ v f) ∧ ∀ b, WEq Dw a b → secZ Xo c a = secZ Xo c b ∧ cuspZ Xo c U a = cuspZ Xo c U b ∧ lieFacZ Dw x a = lieFacZ Dw x b ∧ towerWt Dw a = towerWt Dw b ∧ (∀ σ, GoodEmb c σ → laZ (U σ) a = laZ (U σ) b) ∧ ∀ Z, cuspOn U h a Z = cuspOn U h b Z ∧ latOn U h a Z = latOn U h b Z := by
  intro E _ _ _ H Dw l Xo c r U h e L a x
  refine ⟨⟨lat_secZ a, lat_cuspZ U a, rfl, fun f => ?_⟩, fun b hab => ?_⟩
  · rw [Lat.mem_latZ, lat_cuspZ]
  have h1 : Rec.secZ Xo c a = Rec.secZ Xo c b := by
    unfold Rec.secZ; rw [exZ_congr hab]
  have h2 : ∀ σ, GoodEmb c σ → Rec.laZ (U σ) a = Rec.laZ (U σ) b := fun σ hσ =>
    laZ_congr (U σ) hσ (L.unf σ hσ) hab
  have h3 : Rec.cuspZ Xo c U a = Rec.cuspZ Xo c U b := by
    unfold Rec.cuspZ
    rw [h1]
    exact congrArg (Rec.secZ Xo c b ⊓ ·) (iInf_congr fun σ => iInf_congr fun hσ => by rw [h2 σ hσ])
  have h4 : ∀ Z, Rec.cuspOn U h a Z = Rec.cuspOn U h b Z := fun Z => by
    unfold Rec.cuspOn; rw [h3]
  refine ⟨h1, h3, ?_, ?_, h2, fun Z => ⟨h4 Z, ?_⟩⟩
  · have : (∑ τ : E →+* ℂ, ∑ i : Fin (Dw.mult τ), (a (τ, i) : ℝ)) =
        ∑ τ : E →+* ℂ, ∑ i : Fin (Dw.mult τ), (b (τ, i) : ℝ) :=
      Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun i _ => by rw [hab τ i i.2]
    unfold Rec.lieFacZ
    rw [this]
  · funext τ n
    have hn := n.2
    unfold towerWt
    split_ifs with hp
    · rw [hab τ.1 n (by rw [Datum.mult, if_pos τ.2]; exact hp)]
    · rw [hab (conjEmb τ.1) _ (by rw [Datum.mult, if_neg (GlobalTheory.AllWt.conj_not_mem τ)]; omega)]
  · unfold Rec.latOn; rw [h4 Z]
end PositivityTheory.UnitarySelfGeneration
