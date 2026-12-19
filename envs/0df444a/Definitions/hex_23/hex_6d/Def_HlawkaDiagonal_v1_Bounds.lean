-- Prove2me | Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
-- name    : HlawkaDiagonal_v1_Bounds
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-14T22:55:43.368943+00:00
-- url     : https://prove2.me/theorems/236de46a-6464-5de5-9b87-5d17218c4696
-- title:
--   Rational bounds and elementary interval arithmetic
-- statement:
--   A rational interval has lower and upper endpoints. Point, sum, difference and product bounds are defined by exact rational arithmetic; multiplication uses the minimum and maximum of the four corner products. No validity or containment result is asserted in this definition bundle.
-- source:
--   Ezzeri Esa, unpublished Hlawka diagonal source at commit a44077beaa7eaa4529303f6802523f7c8b4b4755; port target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Source path HlawkaSchatten/BelowExponent/Vertex/RadicalCheck.lean; Git blob 8870b99c37dc6e0cc44faadc764fa66935e32081; SHA-256 3d98fb9597b6b777b602a8ba238cece3918ee73e6936dd7a436d44c341a096c5. Source declarations: HlawkaSchatten.BelowExponent.Vertex.RatBounds, HlawkaSchatten.BelowExponent.Vertex.RatBounds.point, HlawkaSchatten.BelowExponent.Vertex.RatBounds.add, HlawkaSchatten.BelowExponent.Vertex.RatBounds.sub, HlawkaSchatten.BelowExponent.Vertex.RatBounds.mul. Namespace added under HlawkaDiagonal_v1; source types and arithmetic/proof retained.

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fin.VecNotation

namespace HlawkaDiagonal_v1
namespace HlawkaSchatten.BelowExponent.Vertex

structure RatBounds where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

def RatBounds.point (q : ℚ) : RatBounds := ⟨q,q⟩

def RatBounds.add (a b : RatBounds) : RatBounds := ⟨a.lo+b.lo,a.hi+b.hi⟩

def RatBounds.sub (a b : RatBounds) : RatBounds := ⟨a.lo-b.hi,a.hi-b.lo⟩

def RatBounds.mul (a b : RatBounds) : RatBounds :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

end HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1


