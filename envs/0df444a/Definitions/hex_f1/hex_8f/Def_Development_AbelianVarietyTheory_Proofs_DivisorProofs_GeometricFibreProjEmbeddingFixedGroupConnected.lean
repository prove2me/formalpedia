-- Prove2me | Definitions.hex_f1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFibreProjEmbeddingFixedGroupConnected
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFibreProjEmbeddingFixedGroupConnected
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:56:17.339114+00:00
-- url     : https://prove2.me/theorems/f18f813f-969e-5620-bf27-ce5c9784dcc2
-- title:
--   Geometric Fibre Proj Embedding Fixed Group Connected
-- statement:
--   Definitions and structural lemmas for Geometric Fibre Proj Embedding Fixed Group Connected, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeometricFibreProjEmbeddingFixedGroupConnected.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_e2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackIsoBaseChangeOverReducedClosedFibreStatement
import Definitions.hex_d6.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointRangeEqFixedGroupImage
import Definitions.hex_61.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedSpecialFibreGlobalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum.FibConn
end GlobalTheory.Mum.FibConn


