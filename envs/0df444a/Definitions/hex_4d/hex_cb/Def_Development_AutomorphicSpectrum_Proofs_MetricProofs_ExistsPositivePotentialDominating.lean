-- Prove2me | Definitions.hex_4d.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPositivePotentialDominating
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPositivePotentialDominating
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T16:07:23.073252+00:00
-- url     : https://prove2.me/theorems/4dcb96e3-e779-5c80-bca7-cf7cbe95dae5
-- title:
--   Exists Positive Potential Dominating
-- statement:
--   Definitions and structural lemmas for Exists Positive Potential Dominating, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsPositivePotentialDominating.lean

import Mathlib
import Definitions.hex_45.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PositionPot
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_5c.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionOfPotentialOnModelStatement
import Definitions.hex_a2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalHolomorphicSectionOfPotentialStatement
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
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
open ReciprocityTheory.AnForm (levi)
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cusp
section PosDom
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
variable {e : ℕ} {X : Type} [TopologicalSpace X]
end PosDom
end GlobalTheory.CompanionTheory.Ar.Cusp


