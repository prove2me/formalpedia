-- Prove2me | Definitions.hex_1e.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtGenIndependentChoiceStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtGenIndependentChoiceStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:42:03.331527+00:00
-- url     : https://prove2.me/theorems/1e8b183d-ef5d-5df1-8b40-d18509ff8c4f
-- title:
--   Val At Gen Independent Choice Statement
-- statement:
--   Definitions and structural lemmas for Val At Gen Independent Choice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValAtGenIndependentChoiceStatement.lean

import Mathlib
import Definitions.hex_eb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtGenIndependentChoice
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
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


