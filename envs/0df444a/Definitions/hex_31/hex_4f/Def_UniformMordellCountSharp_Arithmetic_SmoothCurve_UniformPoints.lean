-- Prove2me | Definitions.hex_31.hex_4f.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_UniformPoints
-- name    : UniformMordellCountSharp_Arithmetic_SmoothCurve_UniformPoints
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:40.320606+00:00
-- url     : https://prove2.me/theorems/314fcc1c-0e76-54bc-ad1c-a08264bc510a
-- title:
--   Uniform bound on rational points of curves
-- statement:
--   A predicate saying that for every curve of genus at least 2 over a number field, the number of rational points is at most $G$ of the genus plus the degree of the field.
-- source:
--   alpo.ge/statements_only, UniformMordellCountSharp.lean:90

import Mathlib
import Definitions.hex_8c.hex_78.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_Point
import Definitions.hex_dc.hex_49.Def_UniformMordellCountSharp_Arithmetic_SmoothCurve_genus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCountSharp
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)
open NumberField IsDedekindDomain

def UniformPoints (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ C.genus →
  ENat.card C.Point ≤ G (C.genus + finrank ℚ F)


