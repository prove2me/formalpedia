-- Prove2me | Definitions.hex_73.hex_ff.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsBounds
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsBounds
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:57:00.92624+00:00
-- url     : https://prove2.me/theorems/73ff2d9b-f37d-54f7-9339-21ef4912df86
-- title:
--   XCBm Exists Bounds
-- statement:
--   Definitions and structural lemmas for XCBm Exists Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCBmExistsBounds.lean

import Mathlib
import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
namespace PositivityTheory.Xgp.c_bm_exists_bounds
set_option linter.unusedSectionVars false
section LA
variable {m m' : Type} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
def Btw (a b : ℝ) (X : Matrix m m ℂ) : Prop :=
  X.PosDef ∧ (X - (a : ℂ) • (1 : Matrix m m ℂ)).PosSemidef ∧ ((b : ℂ) • (1 : Matrix m m ℂ) - X).PosSemidef
end LA
section An
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : Type} [Fintype m] [DecidableEq m]
end An
end PositivityTheory.Xgp.c_bm_exists_bounds


