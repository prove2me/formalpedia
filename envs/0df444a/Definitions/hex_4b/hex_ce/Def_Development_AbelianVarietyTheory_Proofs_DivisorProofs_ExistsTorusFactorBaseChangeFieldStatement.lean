-- Prove2me | Definitions.hex_4b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusFactorBaseChangeFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusFactorBaseChangeFieldStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:59:51.436469+00:00
-- url     : https://prove2.me/theorems/4bce43cf-9a3c-5728-bb93-90c88c0f66d0
-- title:
--   Exists Torus Factor Base Change Field Statement
-- statement:
--   Definitions and structural lemmas for Exists Torus Factor Base Change Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorusFactorBaseChangeFieldStatement.lean

import Mathlib
import Definitions.hex_91.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusFactorBaseChangeField
import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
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


