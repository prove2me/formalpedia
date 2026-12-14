-- Prove2me | Definitions.hex_e8.hex_95.Def_Kakeya_Strip_Defs
-- name    : Kakeya_Strip_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:36:35.554004+00:00
-- url     : https://prove2.me/theorems/e895f9ba-8cbd-54a3-9f43-7614357e5675
-- title:
--   Strip — Kakeya definitions
-- statement:
--   Define a horizontal strip of prescribed half-width and an oblique strip determined by a normal direction and normal half-width. These are the geometric domains used for tube-intersection area estimates.
-- source:
--   Supplied local Lean development `Kakeya/Strip.lean`. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

/-
Kakeya/Strip.lean

The planar two-strip area estimate.  Two strips of half-width `h` whose normals meet at
angle `ψ` intersect in a set of measure at most `2h · 2(h + |b| h)/|a|`, where `(a,b)` is the
normal of the second strip in coordinates where the first is horizontal.  This is the
geometric input to the tube-intersection bound (`Kakeya/Tube.lean`).
-/
import Mathlib

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

namespace Kakeya

/-- The horizontal strip `{|p 1 - t| ≤ h}` in `ℝ²`. -/
def hstrip (h t : ℝ) : Set (Fin 2 → ℝ) := {p | |p 1 - t| ≤ h}

/-- The strip `{|a * p 0 + b * p 1 - u| ≤ h}` in `ℝ²`. -/
def astrip (a b h u : ℝ) : Set (Fin 2 → ℝ) := {p | |a * p 0 + b * p 1 - u| ≤ h}

end Kakeya


