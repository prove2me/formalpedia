-- Prove2me | Definitions.hex_fa.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricFrameProjection
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricFrameProjection
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:31:31.628744+00:00
-- url     : https://prove2.me/theorems/fa48a4f9-d232-5c1e-bba8-8db58b6cb4f8
-- title:
--   Lie Metric Frame Projection
-- statement:
--   Definitions and structural lemmas for Lie Metric Frame Projection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieMetricFrameProjection.lean

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_1c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeRegularAtLocalPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
namespace GlobalTheory.CompanionTheory.Ar.RootHt.ArchB
end GlobalTheory.CompanionTheory.Ar.RootHt.ArchB


