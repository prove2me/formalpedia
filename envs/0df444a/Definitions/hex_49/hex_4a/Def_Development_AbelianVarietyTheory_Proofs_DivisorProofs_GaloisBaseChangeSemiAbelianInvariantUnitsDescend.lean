-- Prove2me | Definitions.hex_49.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisBaseChangeSemiAbelianInvariantUnitsDescend
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisBaseChangeSemiAbelianInvariantUnitsDescend
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:41:41.723106+00:00
-- url     : https://prove2.me/theorems/494a6f62-2a3c-5a9f-b51d-cbd6fe0a38ff
-- title:
--   Galois Base Change Semi Abelian Invariant Units Descend
-- statement:
--   Definitions and structural lemmas for Galois Base Change Semi Abelian Invariant Units Descend, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisBaseChangeSemiAbelianInvariantUnitsDescend.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_43.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisInvariantFunctionsFlatBaseChangeStatement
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
namespace GlobalTheory.Mum.InvUnit
end GlobalTheory.Mum.InvUnit


