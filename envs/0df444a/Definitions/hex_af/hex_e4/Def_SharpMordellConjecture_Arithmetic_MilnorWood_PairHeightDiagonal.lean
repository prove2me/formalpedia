-- Prove2me | Definitions.hex_af.hex_e4.Def_SharpMordellConjecture_Arithmetic_MilnorWood_PairHeightDiagonal
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_PairHeightDiagonal
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:41.302375+00:00
-- url     : https://prove2.me/theorems/afe48288-300e-5b98-9577-779ce11fbc92
-- title:
--   Diagonal pair height bound
-- statement:
--   The pair-height statement for the nested bound with parameter 23: that bound is computable and satisfies the pair-height property.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:203

import Mathlib
import Definitions.hex_07.hex_7e.Def_SharpMordellConjecture_Arithmetic_MilnorWood_PairHeightWith
import Definitions.hex_c5.hex_6f.Def_SharpMordellConjecture_Arithmetic_MilnorWood_nestedBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
open NumberField Module
open scoped LaurentSeries
namespace Arithmetic.MilnorWood
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

def PairHeightDiagonal : Prop := Computable (nestedBound 23) ∧ PairHeightWith (nestedBound 23)


