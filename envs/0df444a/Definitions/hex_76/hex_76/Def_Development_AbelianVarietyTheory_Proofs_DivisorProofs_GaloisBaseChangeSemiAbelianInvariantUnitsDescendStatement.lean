-- Prove2me | Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisBaseChangeSemiAbelianInvariantUnitsDescendStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisBaseChangeSemiAbelianInvariantUnitsDescendStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:32:50.991899+00:00
-- url     : https://prove2.me/theorems/7676fcd4-10e1-5de0-9c9c-6d72625375b0
-- title:
--   Galois Base Change Semi Abelian Invariant Units Descend Statement
-- statement:
--   Definitions and structural lemmas for Galois Base Change Semi Abelian Invariant Units Descend Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisBaseChangeSemiAbelianInvariantUnitsDescendStatement.lean

import Mathlib
import Definitions.hex_49.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisBaseChangeSemiAbelianInvariantUnitsDescend
import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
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


