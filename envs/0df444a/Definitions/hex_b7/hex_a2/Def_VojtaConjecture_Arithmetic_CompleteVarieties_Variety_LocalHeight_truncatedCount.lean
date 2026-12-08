-- Prove2me | Definitions.hex_b7.hex_a2.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_LocalHeight_truncatedCount
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_LocalHeight_truncatedCount
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:49:13.273114+00:00
-- url     : https://prove2.me/theorems/b7a24282-c15e-51ba-bbad-ce5d479f3e6f
-- title:
--   Truncated counting function
-- statement:
--   A truncated counting term for a point: the sum over places outside a finite set of the local height capped by the log norm, divided by the field degree.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:186

import Mathlib
import Definitions.hex_2b.hex_47.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Place_LiesOver
import Definitions.hex_bc.hex_8b.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Place_logNorm
import Definitions.hex_ad.hex_8b.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_LocalHeight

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
namespace LocalHeight
variable (l : V.LocalHeight) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.Point F)
variable [NumberField k] (S : Finset (Place k))

def truncatedCount : ℝ := (∑ᶠ (w : Place F) (_ : ∀ v ∈ S, ¬ w.LiesOver v), min (l F P w) w.logNorm) / finrank k F


