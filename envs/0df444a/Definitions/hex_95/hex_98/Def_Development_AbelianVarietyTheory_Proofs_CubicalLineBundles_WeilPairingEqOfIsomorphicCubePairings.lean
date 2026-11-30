-- Prove2me | Definitions.hex_95.hex_98.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilPairingEqOfIsomorphicCubePairings
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilPairingEqOfIsomorphicCubePairings
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T10:42:39.446786+00:00
-- url     : https://prove2.me/theorems/95987092-9e3b-5d2c-ad6a-03c98ff968f7
-- title:
--   Weil Pairing Eq Of Isomorphic Cube Pairings
-- statement:
--   Definitions and structural lemmas for Weil Pairing Eq Of Isomorphic Cube Pairings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/WeilPairingEqOfIsomorphicCubePairings.lean

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_5f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilIsOfLbIsoCubeLB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
namespace GlobalTheory.CM
open ReciprocityTheory.ChartRestriction.G.Out DescentPairing AdjointOfPairing
variable {S : Scheme.{0}} {A B X Y : Over S} [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B]
  [GrpObj Y] [IsCommMonObj Y]
end GlobalTheory.CM


