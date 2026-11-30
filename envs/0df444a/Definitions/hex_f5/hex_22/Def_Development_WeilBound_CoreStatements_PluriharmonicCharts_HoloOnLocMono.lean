-- Prove2me | Definitions.hex_f5.hex_22.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_HoloOnLocMono
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_HoloOnLocMono
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:28:53.102782+00:00
-- url     : https://prove2.me/theorems/f5224587-940c-58ff-91fa-b8b87cdc667b
-- title:
--   Holo On Loc Mono
-- statement:
--   Definitions and structural lemmas for Holo On Loc Mono, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/HoloOnLocMono.lean

import Mathlib
import Definitions.hex_61.hex_00.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ContinuousOnPot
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
namespace PositivityTheory.Xgp.c_bm_exists_boundary
def locMono {X : Type} {n nb : ℕ} (ψ : X → Fin n → ℂ) (σ : Fin nb → Option (Fin n)) (y : X) : ℂ :=
  ∏ k, (match σ k with
    | some i => ψ y i
    | none => 1)
open Filter Topology
end PositivityTheory.Xgp.c_bm_exists_boundary


