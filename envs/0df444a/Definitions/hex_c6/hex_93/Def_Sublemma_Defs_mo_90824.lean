-- Prove2me | Definitions.hex_c6.hex_93.Def_Sublemma_Defs_mo_90824
-- name    : Sublemma_Defs_mo_90824
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:20:01.713281+00:00
-- url     : https://prove2.me/theorems/c6934548-ee32-57a1-8c69-60a29f1eb425
-- title:
--   Definitions for Largest vertex triangle in a convex quadrilateral
-- statement:
--   Supporting definitions for Largest vertex triangle in a convex quadrilateral.
-- source:
--   https://mathoverflow.net/questions/90824

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.Defs.mo_90824
namespace Problem

def cross (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def IsConvexQuad (p : Fin 4 → ℝ × ℝ) : Prop :=
  0 < cross (p 0) (p 1) (p 2) ∧ 0 < cross (p 1) (p 2) (p 3) ∧
    0 < cross (p 2) (p 3) (p 0) ∧ 0 < cross (p 3) (p 0) (p 1)

noncomputable def area4 (p : Fin 4 → ℝ × ℝ) : ℝ :=
  ((p 0).1 * (p 1).2 - (p 1).1 * (p 0).2 + ((p 1).1 * (p 2).2 - (p 2).1 * (p 1).2) +
    ((p 2).1 * (p 3).2 - (p 3).1 * (p 2).2) + ((p 3).1 * (p 0).2 - (p 0).1 * (p 3).2)) / 2

noncomputable def triArea (a b c : ℝ × ℝ) : ℝ := |cross a b c| / 2

noncomputable def maxTri (p : Fin 4 → ℝ × ℝ) : ℝ :=
  max (max (triArea (p 0) (p 1) (p 2)) (triArea (p 0) (p 1) (p 3)))
    (max (triArea (p 0) (p 2) (p 3)) (triArea (p 1) (p 2) (p 3)))

noncomputable def Phi4 : ℝ :=
  sInf {r : ℝ | ∃ p : Fin 4 → ℝ × ℝ, IsConvexQuad p ∧ r = maxTri p / area4 p}

end Problem

open Problem
end Sublemma.Defs.mo_90824


