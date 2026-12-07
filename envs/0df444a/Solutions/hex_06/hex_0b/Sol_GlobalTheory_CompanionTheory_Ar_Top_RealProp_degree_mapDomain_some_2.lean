-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Top.RealProp.degree_mapDomain_some
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:16:40.438823+00:00
-- url     : https://prove2.me/submissions/b3f9d3dc-96bc-4d3d-93aa-feb3633b6e5f

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_83.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeWeightFormula
import Definitions.hex_3a.hex_79.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PolarizationPolynomialCoeffBoundStatement
import Definitions.hex_74.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeLinearFunctionalsStatement
import Definitions.hex_67.hex_38.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerGeometricAgreementStatement
import Definitions.hex_ed.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerProportional
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory.CompanionTheory.Ar.Top.RealProp
theorem solution {J : Type} (m : J →₀ ℕ) : (m.mapDomain some).degree = m.degree := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
