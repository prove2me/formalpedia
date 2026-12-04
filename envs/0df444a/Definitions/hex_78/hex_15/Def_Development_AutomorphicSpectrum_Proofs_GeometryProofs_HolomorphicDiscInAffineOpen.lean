-- Prove2me | Definitions.hex_78.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicDiscInAffineOpen
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicDiscInAffineOpen
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:00:42.675421+00:00
-- url     : https://prove2.me/theorems/78159cf2-fa8a-5bd5-b5a3-cc09487b2ee5
-- title:
--   Holomorphic Disc In Affine Open
-- statement:
--   Definitions and structural lemmas for Holomorphic Disc In Affine Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HolomorphicDiscInAffineOpen.lean

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_82.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModelOfIsLieBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.HolFac
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexOrder
end GlobalTheory.CompanionTheory.Ar.HolFac


