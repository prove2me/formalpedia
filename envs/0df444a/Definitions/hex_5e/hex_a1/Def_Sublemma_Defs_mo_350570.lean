-- Prove2me | Definitions.hex_5e.hex_a1.Def_Sublemma_Defs_mo_350570
-- name    : Sublemma_Defs_mo_350570
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:46.148286+00:00
-- url     : https://prove2.me/theorems/5ea15d7d-047d-5861-a93b-62c1b303b4e6
-- title:
--   Definitions for First-order optimality for a quadratic program
-- statement:
--   Supporting definitions for First-order optimality for a quadratic program.
-- source:
--   https://mathoverflow.net/questions/350570

import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

namespace Sublemma.Defs.mo_350570
open Matrix

namespace Problem

def Feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i, b i ≤ (A *ᵥ x) i) ∧ ∀ j, 0 ≤ x j

noncomputable def Q {n : ℕ} (c : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  c ⬝ᵥ x + (1 / 2) * (x ⬝ᵥ (D *ᵥ x))

end Problem

open Problem
end Sublemma.Defs.mo_350570


