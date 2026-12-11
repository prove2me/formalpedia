-- Prove2me | Definitions.hex_0d.hex_fa.Def_Def_MOP_ConvexCodes
-- name    : Def_MOP_ConvexCodes
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:31:32.89256+00:00
-- url     : https://prove2.me/theorems/0dfa4ebc-b804-5b4b-8b41-ccbb4471c970

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Nat.Factorial.Basic

noncomputable section

namespace MindUploadOpen.ConvexCodes

abbrev Space (d : ℕ) := Fin d → ℝ
abbrev Code (n : ℕ) := Set (Finset (Fin n))

def codeOf {n d : ℕ} (U : Fin n → Set (Space d)) : Code n :=
  {s | ∃ x : Space d, ∀ i : Fin n, x ∈ U i ↔ i ∈ s}

def OpenConvexIn (n d : ℕ) (C : Code n) : Prop :=
  ∃ U : Fin n → Set (Space d),
    (∀ i, IsOpen (U i) ∧ Convex ℝ (U i)) ∧ codeOf U = C

def polygonalFamily {n d : ℕ} (V : Fin n → Finset (Space d)) :
    Fin n → Set (Space d) :=
  fun i => interior (convexHull ℝ (V i : Set (Space d)))

def PolytopeIn (n d : ℕ) (C : Code n) : Prop :=
  ∃ V : Fin n → Finset (Space d), codeOf (polygonalFamily V) = C

def OpenConvex (n : ℕ) (C : Code n) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ OpenConvexIn n d C

def OpenPolytope (n : ℕ) (C : Code n) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ PolytopeIn n d C

end MindUploadOpen.ConvexCodes


