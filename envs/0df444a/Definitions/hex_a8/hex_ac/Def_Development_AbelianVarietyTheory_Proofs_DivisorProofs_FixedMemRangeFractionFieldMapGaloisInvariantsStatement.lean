-- Prove2me | Definitions.hex_a8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedMemRangeFractionFieldMapGaloisInvariantsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedMemRangeFractionFieldMapGaloisInvariantsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:30:41.92461+00:00
-- url     : https://prove2.me/theorems/a8acb928-eac0-59c5-bb27-ce28dd635276
-- title:
--   Fixed Mem Range Fraction Field Map Galois Invariants Statement
-- statement:
--   Definitions and structural lemmas for Fixed Mem Range Fraction Field Map Galois Invariants Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FixedMemRangeFractionFieldMapGaloisInvariantsStatement.lean

import Mathlib
import Definitions.hex_72.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedMemRangeFractionFieldMapGaloisInvariants
import Definitions.hex_d2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracMapAlgebraMap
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
open GlobalTheory.Mum GlobalTheory.Mum.GenDesc


