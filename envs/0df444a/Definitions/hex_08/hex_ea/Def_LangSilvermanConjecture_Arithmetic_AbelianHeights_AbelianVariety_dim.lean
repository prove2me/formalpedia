-- Prove2me | Definitions.hex_08.hex_ea.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_dim
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_dim
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:51.555293+00:00
-- url     : https://prove2.me/theorems/08eacec8-85ef-5150-b564-731dd5317039
-- title:
--   Dimension of an abelian variety
-- statement:
--   The dimension of an abelian variety, taken as the topological Krull dimension of its underlying scheme as a natural number.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:139

import Mathlib
import Definitions.hex_90.hex_e5.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]

def dim (A : AbelianVariety F) : ℕ := ((topologicalKrullDim A.toOver.left).unbotD 0).toNat


