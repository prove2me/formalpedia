-- Prove2me | Definitions.hex_9d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OverSchemeGrpObjOfMonoFactor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OverSchemeGrpObjOfMonoFactor
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T12:09:11.233447+00:00
-- url     : https://prove2.me/theorems/9d1bbd60-290f-45d7-87dd-f5803d996f61
-- title:
--   Over Scheme Grp Obj Of Mono Factor
-- statement:
--   Definitions and structural lemmas for Over Scheme Grp Obj Of Mono Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OverSchemeGrpObjOfMonoFactor.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
end GlobalTheory


