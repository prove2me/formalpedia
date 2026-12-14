-- Prove2me | Definitions.hex_7c.hex_bf.Def_Kakeya_Basic_Defs
-- name    : Kakeya_Basic_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:35:59.144074+00:00
-- url     : https://prove2.me/theorems/7cbf31d3-dfa9-5179-bc7d-29467b2ee85e
-- title:
--   Basic — Kakeya definitions
-- statement:
--   Define the Euclidean plane, direction vectors, closed unit segments, Kakeya sets, and thin rectangular tubes. A Kakeya set contains a translate of a unit segment in every direction; no measurability or boundedness assumption is built into the predicate.
-- source:
--   Supplied local Lean development `Kakeya/Basic.lean`. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

/-
Kakeya/Basic.lean

Basic definitions for the planar Kakeya problem: direction vectors, unit segments,
Kakeya (Besicovitch) sets and the thin tubes used in the quantitative theory.
-/
import Mathlib

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

namespace Kakeya

/-- The plane, as a Euclidean space over `ℝ`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The unit vector making angle `θ` with the first coordinate axis. -/
noncomputable def dir (θ : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos θ, Real.sin θ]

/-- The closed unit segment of direction `θ`, centred at `a`. -/
def cseg (θ : ℝ) (a : Plane) : Set Plane :=
  {x | ∃ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), x = a + t • dir θ}

/-- A set is a Kakeya (Besicovitch) set if it contains a translate of the unit segment in
every direction. -/
def IsKakeyaSet (E : Set Plane) : Prop := ∀ θ : ℝ, ∃ a : Plane, cseg θ a ⊆ E

end Kakeya


