-- Prove2me | Definitions.hex_b6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentInvariantMorphismFlatExistsUniqueStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentInvariantMorphismFlatExistsUniqueStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:52:43.071484+00:00
-- url     : https://prove2.me/theorems/b6394b00-90b2-50a7-b0c2-1fc04dcfc357
-- title:
--   Galois Descent Invariant Morphism Flat Exists Unique Statement
-- statement:
--   Definitions and structural lemmas for Galois Descent Invariant Morphism Flat Exists Unique Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisDescentInvariantMorphismFlatExistsUniqueStatement.lean

import Mathlib
import Definitions.hex_5e.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentInvariantMorphismFlatExistsUnique
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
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


