-- Prove2me | Definitions.hex_23.hex_85.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_ForSplits
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_ForSplits
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:22.78212+00:00
-- url     : https://prove2.me/theorems/2385970d-1f43-59cc-8d0b-be7dc5b9c832
-- title:
--   Property over all split pairs
-- statement:
--   A predicate that a property of split pairs and prime sets holds for all genus $g$ curves over number fields of degree at most $d$ with good reduction outside $S$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:552

import Mathlib
import Definitions.hex_83.hex_b2.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_IsGoodOutside
import Definitions.hex_1e.hex_f4.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_Split
import Definitions.hex_0a.hex_64.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_genus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height

def ForSplits (g n d : ℕ) (Q : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {P : Pair F}, P.Split E n → Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) → Prop) : Prop := ∀ (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (P : Pair F) (σ : P.Split E n) S,
    finrank ℚ F ≤ d → P.C.genus = g → P.IsGoodOutside S → Q σ S


