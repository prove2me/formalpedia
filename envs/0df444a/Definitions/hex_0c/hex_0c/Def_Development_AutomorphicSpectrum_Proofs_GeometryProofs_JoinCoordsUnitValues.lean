-- Prove2me | Definitions.hex_0c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinCoordsUnitValues
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinCoordsUnitValues
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T23:01:52.248797+00:00
-- url     : https://prove2.me/theorems/0c0ca42f-e2a6-5fc2-b4f0-1c895ae83883
-- title:
--   Join Coords Unit Values
-- statement:
--   Definitions and structural lemmas for Join Coords Unit Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/JoinCoordsUnitValues.lean

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_a2.hex_02.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplierLine
import Definitions.hex_1f.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProjectStatement
import Definitions.hex_91.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsDenseNonvanishingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open Filter Topology
namespace GlobalTheory.CompanionTheory.Ar.OrArch.Ext
section General
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end General
end GlobalTheory.CompanionTheory.Ar.OrArch.Ext


