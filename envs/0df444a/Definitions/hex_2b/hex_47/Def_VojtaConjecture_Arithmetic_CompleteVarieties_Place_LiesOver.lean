-- Prove2me | Definitions.hex_2b.hex_47.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Place_LiesOver
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Place_LiesOver
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:15.947657+00:00
-- url     : https://prove2.me/theorems/2b478297-b9a7-5fb8-9802-bc059e022a24
-- title:
--   Place lying over another
-- statement:
--   A predicate saying a place $w$ of an extension lies over a place $v$ of a subfield, meaning the norms are less than one for the same elements.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:85

import Mathlib
import Definitions.hex_b5.hex_69.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Place_norm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
section
noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter
namespace Place
variable {F : Type} [Field F] [NumberField F]

def LiesOver {k : Type} [Field k] [NumberField k] [Algebra k F] (w : Place F) (v : Place k) : Prop :=
  ∀ c : k, w.norm (algebraMap k F c) < 1 ↔ v.norm c < 1


