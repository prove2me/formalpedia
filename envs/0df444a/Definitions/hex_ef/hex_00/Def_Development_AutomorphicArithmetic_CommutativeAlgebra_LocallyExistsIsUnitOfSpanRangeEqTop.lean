-- Prove2me | Definitions.hex_ef.hex_00.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LocallyExistsIsUnitOfSpanRangeEqTop
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_LocallyExistsIsUnitOfSpanRangeEqTop
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:47:46.939213+00:00
-- url     : https://prove2.me/theorems/ef0084d0-f22c-5039-bcb9-b747c94b4a4d
-- title:
--   Locally Exists Is Unit Of Span Range Eq Top
-- statement:
--   Definitions and structural lemmas for Locally Exists Is Unit Of Span Range Eq Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LocallyExistsIsUnitOfSpanRangeEqTop.lean

import Definitions.hex_33.hex_c3.Def_Development_AutomorphicArithmetic_BlowupCategories_SpanScale
import Definitions.hex_1e.hex_ec.Def_Development_AutomorphicArithmetic_BlowupCategories_AffC
import Definitions.hex_9a.hex_e1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsIsoOfBijectiveOnSimplices
import Definitions.hex_8e.hex_da.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MonoOfInjectiveOnSimplices
import Definitions.hex_47.hex_b9.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsPullbackOfUniqueSimplicesPullback
import Definitions.hex_e2.hex_02.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_SimplicesPullbackExistsUniqueOfMapEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf UpperTheory.Blow


