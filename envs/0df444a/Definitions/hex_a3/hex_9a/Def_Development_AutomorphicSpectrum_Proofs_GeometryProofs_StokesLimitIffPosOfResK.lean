-- Prove2me | Definitions.hex_a3.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StokesLimitIffPosOfResK
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_StokesLimitIffPosOfResK
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T01:52:51.080349+00:00
-- url     : https://prove2.me/theorems/a39adca4-b178-5b3d-b489-0e760f152cf8
-- title:
--   Stokes Limit Iff Pos Of Res K
-- statement:
--   Definitions and structural lemmas for Stokes Limit Iff Pos Of Res K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StokesLimitIffPosOfResK.lean

import Mathlib
import Definitions.hex_ee.hex_8f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_StokesLimitBound
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuRegSmooth
import Definitions.hex_8a.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PMUcSmooth
import Definitions.hex_81.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_BRegWeightLevi
import Definitions.hex_eb.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PProjSmoothAlong
import Definitions.hex_d1.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHoloInjDerivInj
import Definitions.hex_fd.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHermExtend
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_49.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuHomMassIntegrable
import Definitions.hex_cc.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuHomCuspIntegrable
import Definitions.hex_0c.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ArithSystem
import Definitions.hex_60.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuHomDensityNonneg
import Definitions.hex_31.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuSheetLeviNonneg
import Definitions.hex_24.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PSheetChartHolo
import Definitions.hex_9c.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PRefAlongSheet
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_b0.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MeasureLimitStatementHolds
import Definitions.hex_27.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProjectionFormulaOfArithSystem
import Definitions.hex_0c.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ResolutionExistsOfResolutionStatementStatement
import Definitions.hex_7a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DegreeAndCoordinatesOfResolutionStatement
import Definitions.hex_91.hex_34.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalOrbitChartStatement
import Definitions.hex_1d.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimit
import Definitions.hex_9c.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesTelescope
import Definitions.hex_b2.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesStep
import Definitions.hex_09.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitTp
import Definitions.hex_a8.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitT
import Definitions.hex_72.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitEps
import Definitions.hex_60.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTpIntegrandLimit
import Definitions.hex_e9.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PRegAboveWeight
import Definitions.hex_87.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBdPtsNull
import Definitions.hex_a6.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PParamImageNull
import Definitions.hex_85.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PDivisorPreimageNull
import Definitions.hex_69.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PPtsBddConv
import Definitions.hex_3b.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PPtsMonoSemipos
import Definitions.hex_64.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNPoly
import Definitions.hex_0f.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNMixedExpand
import Definitions.hex_ce.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_POmNVbInt
import Definitions.hex_b4.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarChartSemipos
import Definitions.hex_92.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarSemipos
import Definitions.hex_d0.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelLogIntegrable
import Definitions.hex_0c.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBoundaryNull
import Definitions.hex_62.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PMUcChartSemipos
import Definitions.hex_dc.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PMUcLeviChart
import Definitions.hex_b3.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PAPrimeMarginCharts
import Definitions.hex_a7.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PChartVelLiftCharts
import Definitions.hex_17.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PAPrimeChartLevi
import Definitions.hex_74.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PAPrimeChartLeviLocal
import Definitions.hex_2b.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenericDegreeEqGeometricDegree
import Definitions.hex_34.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ModelPointsIntegrableStatementHolds
import Definitions.hex_ae.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TopMixedLimitOfResolution
import Definitions.hex_81.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_StokesLimitStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.StokesCompare
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology MeasureTheory
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.StokesLimitBound
section Clauses
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
def localDataToSetting_of_scaleMove (H : HodgeData D) (Cd : CuspData D O Lt) (M : XModel D) (S : LogLogRegularisationSetting M D.Xo (muLine H))
    (S' : BoundedRegularisationSetting M D.Xo H.aMu (cuspCorr H Cd)) (hS : S.IsTied) (hS' : S'.IsTied) : ComponentSetting D O Lt :=
  ⟨H, Cd, M, S, hS, S', hS', 1, 0⟩
end Clauses
def StatementFull : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (O Lt : Type) [CommRing O] [AddCommGroup Lt]
    [Module O Lt] (X : ComponentSetting D O Lt) (B : ℕ) (a : ℝ),
    IsFullIntersectionSystem II → 4 * D.f + 2 ≤ B → ArLimExists X.H X.S B → StokesLimit.Hyp X B a →
      ((D.n + 1 : ℕ) : ℝ) * (a - meanU X.H X.Cd / 2) * degMu X.H ≤ arLim X.H X.S B
def StatementDefined : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (O Lt : Type) [CommRing O] [AddCommGroup Lt]
    [Module O Lt] (X : ComponentSetting D O Lt) (B : ℕ) (a : ℝ),
    IsFullIntersectionSystem II → MeanDefined X.H X.Cd → SmoothAtSmallScale X.H X.Cd X.S X.S' B →
    4 * D.f + 2 ≤ B → ArLimExists X.H X.S B → StokesLimit.Hyp X B a →
      ((D.n + 1 : ℕ) : ℝ) * (a - meanU X.H X.Cd / 2) * degMu X.H ≤ arLim X.H X.S B
def StatementPos : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (O Lt : Type) [CommRing O] [AddCommGroup Lt]
    [Module O Lt] (X : ComponentSetting D O Lt) (B : ℕ) (a : ℝ),
    IsIntersectionSystem II → 0 < degMu X.H →
    4 * D.f + 2 ≤ B → ArLimExists X.H X.S B → StokesLimit.Hyp X B a →
      ((D.n + 1 : ℕ) : ℝ) * (a - meanU X.H X.Cd / 2) * degMu X.H ≤ arLim X.H X.S B
def StatementNonpos : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (O Lt : Type) [CommRing O] [AddCommGroup Lt]
    [Module O Lt] (X : ComponentSetting D O Lt) (B : ℕ) (a : ℝ),
    IsIntersectionSystem II → degMu X.H ≤ 0 →
    4 * D.f + 2 ≤ B → ArLimExists X.H X.S B → StokesLimit.Hyp X B a →
      ((D.n + 1 : ℕ) : ℝ) * (a - meanU X.H X.Cd / 2) * degMu X.H ≤ arLim X.H X.S B
section Mass
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Giv.MuLimit
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)] {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
end Mass
def StatementZero : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (O Lt : Type) [CommRing O] [AddCommGroup Lt]
    [Module O Lt] (X : ComponentSetting D O Lt) (B : ℕ) (a : ℝ),
    IsIntersectionSystem II → degMu X.H = 0 →
    4 * D.f + 2 ≤ B → ArLimExists X.H X.S B → StokesLimit.Hyp X B a → 0 ≤ arLim X.H X.S B
def StokesLimitMass : Prop :=
  ∀ (II : IntersectionSystem), IsFullIntersectionSystem II →
  ∀ (Ψ : Type) [Fintype Ψ] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
    (D : ComponentData II Ψ K ι Ω E) (H : HodgeData D)
    (O abelian₂ : Type) [CommRing O] [AddCommGroup abelian₂] [Module O abelian₂] (Cd : CuspData D O abelian₂)
    (M : XModel D) (S : LogLogRegularisationSetting M D.Xo (muLine H)) (S' : BoundedRegularisationSetting M D.Xo H.aMu (cuspCorr H Cd)),
    Ties H Cd S S' → CuspWeightDefined Cd →
    PtsIntegrable (e := D.n) (mCoordIdeal D.y) (fun _ => phMu H) (fun _ => 1) →
    PtsIntegrable (e := D.n) (mCoordIdeal D.y) (fun _ => phMu H) Cd.cuspWeight →
    ∀ (B : ℕ) (a : ℝ), 4 * D.f + 2 ≤ B → SmoothAtSmallScale H Cd S S' B → ArLimExists H S B →
      RegBound H Cd S' B a → ((D.n : ℝ) + 1) * (a * degMu H -
        ptsIntegral (e := D.n) (mCoordIdeal D.y) (fun _ => phMu H) Cd.cuspWeight / 2) ≤ arLim H S B
end GlobalTheory.CompanionTheory.StokesCompare


