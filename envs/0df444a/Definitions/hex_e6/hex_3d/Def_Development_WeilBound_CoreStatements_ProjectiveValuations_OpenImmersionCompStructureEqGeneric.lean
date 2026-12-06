-- Prove2me | Definitions.hex_e6.hex_3d.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_OpenImmersionCompStructureEqGeneric
-- name    : Development_WeilBound_CoreStatements_ProjectiveValuations_OpenImmersionCompStructureEqGeneric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T03:53:03.080565+00:00
-- url     : https://prove2.me/theorems/e63d9a33-6f36-5130-930d-f585cba95f2d
-- title:
--   Open Immersion Comp Structure Eq Generic
-- statement:
--   Definitions and structural lemmas for Open Immersion Comp Structure Eq Generic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ProjectiveValuations/OpenImmersionCompStructureEqGeneric.lean

import Definitions.hex_4e.hex_97.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_ExistsChartFrBor
import Definitions.hex_c1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFramesOfHolPeriods
import Definitions.hex_44.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.OntoDef GlobalTheory.CompHS
open GlobalTheory.CompanionTheory.Ar.HolExt
noncomputable section
namespace DifferentiableLines
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {r : ℕ} {σ : c.F →+* ℂ}
open Limits GlobalTheory.CxPts Filter Topology
def zOf {T : TorFlag Xo c} (y : GlobalTheory.CxPts (flagStr T.X) σ) : Sp (CAt σ) ⟶ T.X.YY := y.1
end DifferentiableLines


