-- Prove2me | Definitions.hex_86.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemPtsOverOfMemMcPts
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemPtsOverOfMemMcPts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T04:25:48.966691+00:00
-- url     : https://prove2.me/theorems/866d7ad5-bc31-551c-a8b0-b71921e7a686
-- title:
--   Mem Pts Over Of Mem Mc Pts
-- statement:
--   Definitions and structural lemmas for Mem Pts Over Of Mem Mc Pts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemPtsOverOfMemMcPts.lean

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
import Definitions.hex_38.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CombLineHEqExp
import Definitions.hex_08.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SupMetricCombinationBoundStatement
import Definitions.hex_a8.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentNormConstantModelsStatement
import Definitions.hex_24.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformLawsRootModelBoundStatement
import Definitions.hex_70.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFormValuationEmbeddingStatement
import Definitions.hex_f8.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FormOffVarietyMulStatement
import Definitions.hex_06.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormOffSpecializationRing
import Definitions.hex_41.hex_0e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ExistsAlgPtOff
import Definitions.hex_f7.hex_a9.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_GoodTwistGoodTwist
import Definitions.hex_99.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodOriginRootWeightBoundStatement
import Definitions.hex_ea.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspLatticeMulComponentSectionStatement
import Definitions.hex_7b.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PointValuesInValueSetStatement
import Definitions.hex_ac.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LevelLawsSectionVolumeBoundStatement
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_28.hex_36.Thm_Formalism_DivisionValues_goodTwist
import Theorems.hex_c1.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_Small_goodOf_apply
import Theorems.hex_1f.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_Small_goodTwist_goodTwist
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change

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
namespace GlobalTheory.CompanionTheory.Ar.Rec.OS
section Vals
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] {𝕜 : Type} [Field 𝕜]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → 𝕜}
end Vals
section Coef
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
def zc (Dw : Datum H) (a : WZ E) : Option (RootIx Dw) → ℤ
  | none => 0
  | some r => if (r.2 : ℕ) < Dw.p then -a (r.1.1, r.2) else a (conjEmb r.1.1, Dw.p + Dw.q - 1 - r.2)
end Coef
section Fin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
end Fin
section Arch
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
def linAt (σ : c.F →+* ℂ) (U₀ : Unf Xo c (goodOf c σ) r) (k : U₀.Comp) (y : Frame (U₀.X k).Ψ r) :
    Rul Xo c →ₛₗ[σ] ℂ where
  toFun f := Small.goodTwist c σ (rdU U₀ f k y)
  map_add' f g := by
    rw [map_add]
    exact map_add (Small.goodTwist c σ) _ _
  map_smul' a f := by
    rw [map_smulₛₗ]
    change Small.goodTwist c σ (goodOf c σ a * rdU U₀ f k y) = σ a * _
    rw [map_mul, Small.goodOf_apply, Small.goodTwist_goodTwist]
end Arch
section ArchD
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c : Coeff l}
end ArchD
section Emb
end Emb
end GlobalTheory.CompanionTheory.Ar.Rec.OS
namespace GlobalTheory.CompanionTheory.Ar.Rec
end GlobalTheory.CompanionTheory.Ar.Rec


