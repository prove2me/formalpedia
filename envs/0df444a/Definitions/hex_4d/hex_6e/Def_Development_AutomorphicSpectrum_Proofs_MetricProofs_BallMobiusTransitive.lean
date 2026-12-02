-- Prove2me | Definitions.hex_4d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusTransitive
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusTransitive
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T17:28:32.290938+00:00
-- url     : https://prove2.me/theorems/4d6e60f0-3d76-5319-b8ad-d13d9034a6a3
-- title:
--   Ball Mobius Transitive
-- statement:
--   Definitions and structural lemmas for Ball Mobius Transitive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BallMobiusTransitive.lean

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
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Boost
section Blocks
open scoped MatrixOrder
variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
end Blocks
end GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Boost
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Dict
end GlobalTheory.CompanionTheory.Ar.Cusp.Dict


