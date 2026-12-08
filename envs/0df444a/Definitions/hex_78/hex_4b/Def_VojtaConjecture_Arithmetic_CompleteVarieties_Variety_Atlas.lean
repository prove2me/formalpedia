-- Prove2me | Definitions.hex_78.hex_4b.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Atlas
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Atlas
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:00.261727+00:00
-- url     : https://prove2.me/theorems/784bb31a-8f3d-5943-818f-d97c69826877
-- title:
--   Atlas of affine charts with coordinates
-- statement:
--   A structure bundling finitely many affine open charts of a variety, coordinate tuples on each, a transcendence basis chosen from the first chart, and conditions that the charts cover the variety and the coordinates are nonzero and generate the function field.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:218

import Mathlib
import Definitions.hex_45.hex_67.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_IsCoordinates
import Definitions.hex_0e.hex_10.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_instCharZeroK
import Definitions.hex_bb.hex_34.Def_VojtaConjecture_Arithmetic_VojtaInequality_EffectiveForm_generatedField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
section
noncomputable section
namespace Arithmetic.CompleteVarieties
open NumberField Module Arithmetic.VojtaInequality.EffectiveForm
namespace Variety
variable {k : Type} [Field k] [NumberField k] (V : Variety k)

structure Atlas (q s : ℕ) where
  U : Fin (q + 1) → V.X.affineOpens
  t : Fin (q + 1) → Fin s → V.K
  base : Fin V.dim → Fin s
  covers : ∀ x, ∃ i, x ∈ (U i).1
  coordinates : ∀ i, IsCoordinates (U i) (t i)
  ne_zero : ∀ i j, t i j ≠ 0
  generates : generatedField (t 0) = ⊤
  independent : AlgebraicIndependent ℚ (t 0 ∘ base)


