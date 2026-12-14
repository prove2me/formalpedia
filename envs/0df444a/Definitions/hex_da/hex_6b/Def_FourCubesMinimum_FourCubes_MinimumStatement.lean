-- Prove2me | Definitions.hex_da.hex_6b.Def_FourCubesMinimum_FourCubes_MinimumStatement
-- name    : FourCubesMinimum_FourCubes_MinimumStatement
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T20:27:22.708616+00:00
-- url     : https://prove2.me/theorems/da6bb51f-c1c9-5707-a32c-3eec6f6719bb
-- title:
--   Integer-valued polynomial covers and sharp parameter counts
-- statement:
--   Defines solutions of the four-cube equation and primitive integer quadruples. A finite rational-polynomial cover has at most n free integer inputs per map; every input gives an integer solution, and every required target occurs up to a permutation of coordinates. The proposition SharpParameters asserts that the least such n is 10 for the primitive targets and 11 for all targets. The primitive cover is allowed to produce nonprimitive points.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/MinimumStatement.lean

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Bounds.Basic

set_option autoImplicit false




namespace FourCubesStatement

open MvPolynomial

/-- The four-cube equation on an ordered integer quadruple. -/
def IsSolution (x : Fin 4 → ℤ) : Prop := ∑ i, (x i)^3 = 0

/-- A tuple is primitive if every common divisor divides one. -/
def IsPrimitive (x : Fin 4 → ℤ) : Prop := ∀ d : ℤ, (∀ i, d ∣ x i) → d ∣ 1

/-- A finite family of rational polynomial maps, each with at most
`bound` free integer parameters. Every map takes integer values and
produces a solution at every integer input. The required targets may
be reached up to permutation. -/
def HasCover (target : (Fin 4 → ℤ) → Prop) (bound : ℕ) : Prop :=
  ∃ (m : ℕ) (n : Fin m → ℕ) (f : (b : Fin m) → Fin 4 → MvPolynomial (Fin (n b)) ℚ),
    (∀ b, n b ≤ bound) ∧
    (∀ b (t : Fin (n b) → ℤ), ∑ i, ((f b i).eval (fun j => (t j : ℚ)))^3 = 0) ∧
    (∀ b (t : Fin (n b) → ℤ), ∃ v : Fin 4 → ℤ,
      ∀ i, (f b i).eval (fun j => (t j : ℚ)) = (v i : ℚ)) ∧
    ∀ q : Fin 4 → ℤ, IsSolution q → target q →
      ∃ (b : Fin m) (t : Fin (n b) → ℤ) (π : Equiv.Perm (Fin 4)),
        ∀ i, (f b (π i)).eval (fun j => (t j : ℚ)) = (q i : ℚ)

/-- The two unqualified minimum-parameter claims in v1.1. -/
def SharpParameters : Prop :=
  IsLeast {n | HasCover IsPrimitive n} 10 ∧ IsLeast {n | HasCover (fun _ => True) n} 11

end FourCubesStatement


