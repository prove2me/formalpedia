-- Prove2me | Definitions.hex_88.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorizationThroughFiniteModificationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorizationThroughFiniteModificationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:30:42.020046+00:00
-- url     : https://prove2.me/theorems/88fa8940-d777-5c11-a33a-eb77a846652f
-- title:
--   Factorization Through Finite Modification Statement
-- statement:
--   Definitions and structural lemmas for Factorization Through Finite Modification Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorizationThroughFiniteModificationStatement.lean

import Mathlib
import Definitions.hex_a7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorizationThroughFiniteModification
import Definitions.hex_dd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtLIPreimageMono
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


