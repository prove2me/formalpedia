-- Prove2me | Definitions.hex_b5.hex_9d.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Place
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Place
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:08.705552+00:00
-- url     : https://prove2.me/theorems/b59d7554-a525-5e18-a240-eb0478c12809
-- title:
--   Place of a number field
-- statement:
--   A place of a number field, either infinite or finite.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:69

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
section
noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter

abbrev Place (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F ⊕ FinitePlace F


