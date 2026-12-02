-- Prove2me | Definitions.hex_44.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameInverseProperties
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_AdaptedFrameInverseProperties
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T17:28:41.092823+00:00
-- url     : https://prove2.me/theorems/44bdae45-a2a4-5b64-b6dc-ac2fe4f2dad1
-- title:
--   Adapted Frame Inverse Properties
-- statement:
--   Definitions and structural lemmas for Adapted Frame Inverse Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/AdaptedFrameInverseProperties.lean

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Adapted
variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
end GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Adapted
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Dict
end GlobalTheory.CompanionTheory.Ar.Cusp.Dict


