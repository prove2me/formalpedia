-- Prove2me | Definitions.hex_76.hex_fd.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Place_bound
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Place_bound
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:13.016428+00:00
-- url     : https://prove2.me/theorems/76fdb0e3-39ea-5789-842c-b04a70292c9e
-- title:
--   Place bound
-- statement:
--   The larger of the norm of $N$ and its reciprocal at a place.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:83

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

def bound (w : Place F) (N : ℕ+) : ℝ := max (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹


