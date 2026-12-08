-- Prove2me | Definitions.hex_87.hex_60.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_DivisorFormsAt
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_DivisorFormsAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:07.906483+00:00
-- url     : https://prove2.me/theorems/8760519c-f996-5437-9887-f232b5209e79
-- title:
--   Divisor forms bound
-- statement:
--   A predicate bounding canonical-form heights for splits of genus $g$ curves with $n$ points, for each positive $m$, by a bound with constants $1+\epsilon$ and $B$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:582

import Mathlib
import Definitions.hex_0d.hex_da.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_CanonicalLe
import Definitions.hex_23.hex_85.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_ForSplits
import Definitions.hex_3d.hex_78.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_bound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height

def DivisorFormsAt (g n d : ℕ) (ε B : ℝ) : Prop := ForSplits g n d fun {F E} _ _ _ _ _ {P} σ S => ∀ m : ℕ, 0 < m →
  CanonicalLe σ.x (σ.p ⁻¹' P.Δ) m (m * finrank F E * bound S (1 + ε) (1 + ε) B)


