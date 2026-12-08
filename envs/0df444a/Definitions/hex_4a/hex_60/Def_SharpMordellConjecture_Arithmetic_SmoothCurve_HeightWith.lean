-- Prove2me | Definitions.hex_4a.hex_60.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_HeightWith
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_HeightWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:49.77502+00:00
-- url     : https://prove2.me/theorems/4a608515-4192-52cf-8adc-41bf61206664
-- title:
--   Height bound for smooth curves
-- statement:
--   A statement that, for all curves of genus $g$ over number fields of degree at most $r$ with good reduction outside $S$, a family of form-height bounds holds with an explicit bound in $a$, $b$, $B$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:306

import Mathlib
import Definitions.hex_4b.hex_c4.Def_SharpMordellConjecture_Arithmetic_MilnorWood_FormsLe
import Definitions.hex_21.hex_d2.Def_SharpMordellConjecture_Arithmetic_MilnorWood_extend
import Definitions.hex_52.hex_db.Def_SharpMordellConjecture_Arithmetic_MilnorWood_regularOff
import Definitions.hex_e4.hex_1e.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsExpansion
import Definitions.hex_6d.hex_85.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsGoodOutside
import Definitions.hex_0a.hex_64.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_genus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open MilnorWood Module NumberField IsDedekindDomain
open scoped LaurentSeries

def HeightWith (g r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : SmoothCurve F) (x : C.Point) (j : C.field →ₐ[F] F⸨X⸩) (S : Finset (HeightOneSpectrum (𝓞 F))),
  finrank ℚ F ≤ r → C.genus = g → IsExpansion x j → C.IsGoodOutside S → ∀ m : ℕ, 0 < m →
    FormsLe m (extend (regularOff j) E) (m * finrank F E *
      (a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B))


