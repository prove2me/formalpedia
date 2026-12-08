-- Prove2me | Definitions.hex_f1.hex_e2.Def_UniformMordellCount_Arithmetic_SmoothCurve_UniformPoints
-- name    : UniformMordellCount_Arithmetic_SmoothCurve_UniformPoints
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:02.0917+00:00
-- url     : https://prove2.me/theorems/f1e2d33d-3307-59c9-a82b-42a410e66db4
-- title:
--   Uniform bound on rational points of curves
-- statement:
--   A predicate saying that for every curve of genus at least 2 over a number field, the number of rational points is at most $G$ of the genus plus the degree of the field.
-- source:
--   alpo.ge/statements_only, UniformMordellCount.lean:62

import Mathlib
import Definitions.hex_4f.hex_96.Def_UniformMordellCount_Arithmetic_SmoothCurve_Point_v2
import Definitions.hex_1c.hex_81.Def_UniformMordellCount_Arithmetic_SmoothCurve_genus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformMordellCount
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module
namespace SmoothCurve
variable {F : Type} [Field F] (C : SmoothCurve F)
open NumberField IsDedekindDomain

def UniformPoints (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ C.genus →
  ENat.card C.Point ≤ G (C.genus + finrank ℚ F)


