-- Prove2me | Definitions.hex_ea.hex_fd.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Point_value
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Point_value
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:50.872177+00:00
-- url     : https://prove2.me/theorems/eafd2555-b001-591b-b5ca-5d2ca02667f2
-- title:
--   Value of a function at a point
-- statement:
--   The value of a rational function at a point, extending the evaluation map and set to 0 where undefined.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:126

import Mathlib
import Definitions.hex_6f.hex_4a.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Point

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
section
noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter
namespace Variety
variable {k : Type} [Field k] (V : Variety k)
variable {V}

def Point.value {F : Type} [Field F] [Algebra k F] (P : V.Point F) : V.K → F :=
  Function.extend (algebraMap (V.X.presheaf.stalk P.pt) V.K) P.eval 0


