-- Prove2me | Definitions.hex_6f.hex_4a.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Point
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Point
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:33.957356+00:00
-- url     : https://prove2.me/theorems/6f4aaa66-0949-5fbd-9748-f07b2bc9639e
-- title:
--   Point of a variety with values in a field
-- statement:
--   A structure giving a scheme point together with a local ring homomorphism from its stalk to a field $F$, compatible with constants.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:118

import Mathlib
import Definitions.hex_6c.hex_18.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_K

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

structure Point (F : Type) [Field F] [Algebra k F] where
  pt : V.X
  eval : V.X.presheaf.stalk pt →+* F
  isLocalHom : IsLocalHom eval
  eval_const : ∀ c a, algebraMap _ V.K a = algebraMap k V.K c → eval a = algebraMap k F c


