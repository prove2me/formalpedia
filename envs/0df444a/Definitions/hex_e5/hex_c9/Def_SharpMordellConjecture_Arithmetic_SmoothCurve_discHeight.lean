-- Prove2me | Definitions.hex_e5.hex_c9.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_discHeight
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_discHeight
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:22.078248+00:00
-- url     : https://prove2.me/theorems/e5c980b8-927e-505c-8958-e1a05f2b7312
-- title:
--   Discriminant height
-- statement:
--   The function sending a pair to the infimum of real numbers that are discriminant height bounds for it.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:727

import Mathlib
import Definitions.hex_0d.hex_72.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PairFunction
import Definitions.hex_85.hex_39.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_DiscLe

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open Module NumberField

def discHeight : PairFunction := fun _ _ _ P => sInf {h | P.DiscLe h}


