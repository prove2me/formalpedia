-- Prove2me | Definitions.hex_b8.hex_cb.Def_SharpMordellConjecture_Least
-- name    : SharpMordellConjecture_Least
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:30.751569+00:00
-- url     : https://prove2.me/theorems/b8cb5716-652f-59dd-805a-3afe2ad4d80c
-- title:
--   Discriminant height is least
-- statement:
--   A statement that the discriminant height is the greatest lower bound of all discriminant height bounds for a pair.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:759

import Mathlib
import Definitions.hex_b4.hex_66.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_degree
import Definitions.hex_e5.hex_c9.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_discHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture

def Least : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Arithmetic.SmoothCurve.Pair F),
  2 < 2 * P.C.genus + P.degree → IsGLB {h | P.DiscLe h} (Arithmetic.SmoothCurve.discHeight F P)


