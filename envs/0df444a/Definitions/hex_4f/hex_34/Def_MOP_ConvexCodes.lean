-- Prove2me | Definitions.hex_4f.hex_34.Def_MOP_ConvexCodes
-- name    : MOP_ConvexCodes
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:34:31.563732+00:00
-- url     : https://prove2.me/theorems/4f3493b3-35db-56a8-a576-61c67ac41aaf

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


