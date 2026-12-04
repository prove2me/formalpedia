-- Prove2me | Definitions.hex_0e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConjugatePointSameCentre
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConjugatePointSameCentre
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:44:13.015513+00:00
-- url     : https://prove2.me/theorems/0e34304c-2be6-5d3c-a643-f76a97866501
-- title:
--   Conjugate Point Same Centre
-- statement:
--   Definitions and structural lemmas for Conjugate Point Same Centre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ConjugatePointSameCentre.lean

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_a1.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFlagXdeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.CoordConj
end GlobalTheory.CompanionTheory.Ar.CoordConj


