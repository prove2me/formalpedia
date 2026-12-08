-- Prove2me | Definitions.hex_6c.hex_18.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_K
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_K
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:47.922514+00:00
-- url     : https://prove2.me/theorems/6c18ed8e-7ea3-5e3a-9470-3396793ecb21
-- title:
--   Function field of a variety
-- statement:
--   The function field of the underlying scheme of a variety.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:116

import Mathlib
import Definitions.hex_f1.hex_41.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety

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

abbrev K : Type := V.X.functionField


