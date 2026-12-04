-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.FibreUnique.isDiff_unique
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:38:20.634935+00:00
-- url     : https://prove2.me/submissions/c0aaf923-41b7-4638-aa64-31c6e8fb27b8

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_6c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_UnimodularAndTangentOfIsAH
import Definitions.hex_63.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UnifMetricScalar
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_b9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqZeroOfFderivEqZero
import Definitions.hex_99.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivOfLifting
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsMonHomLift
import Definitions.hex_52.hex_04.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicUniformizationDimEqStatement
import Definitions.hex_1f.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicUniformizationDiffUniqueStatement
import Definitions.hex_ce.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FibreLatticeLinearEquiv
import Theorems.hex_60.hex_5a.Thm_GlobalTheory_CompanionTheory_Ggeo_DualFibre_eq_of_isDiff_of_not_isTangent
import Theorems.hex_9a.hex_9d.Thm_GlobalTheory_TorusTransfer_tangent_bijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FibreUnique
theorem solution {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
    (hs : SmoothOfRelativeDimension g A.hom) (hc : ConnectedSpace A.left) {v : epsR ℂ ⟶ A}
    {w w' : Fin g → ℂ} (h : u.IsDiff w v) (h' : u.IsDiff w' v) : w = w' := by
  by_cases hv : IsTangent v
  · exact ((GlobalTheory.TorusTransfer.tangent_bijective u hs).1 v hv).unique h h'
  · exact GlobalTheory.CompanionTheory.Ggeo.DualFibre.eq_of_isDiff_of_not_isTangent A L g u hs hc v hv w w' h h'
