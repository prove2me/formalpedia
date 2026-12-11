-- Prove2me | Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR
-- name    : PathJoinMonoidCert_8Z6TNR
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T15:25:39.773599+00:00
-- url     : https://prove2.me/theorems/96d3e073-a5ff-5fb9-ad71-8bbf7f2b26bf
-- title:
--   Core Lean 4 Definitions for Universal Tree Collapse, Complete 13-Element Green's Eggbox Structure, and Exact Cycle-Escape Laws for 1-Joined Graph Ad
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Tree Collapse, Complete 13-Element Green's Eggbox Structure, and Exact Cycle-Escape Laws for 1-Joined Graph Adjacency Determinants** (`ARR-2026-37R6F4Q2RY8Z6TNR`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/PathJoinMonoidCert.lean` ([AIRR.SCIENCE record `ARR-2026-37R6F4Q2RY8Z6TNR`](https://airr.science/papers/ARR-2026-37R6F4Q2RY8Z6TNR/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Tree Collapse, Complete 13-Element Green's Eggbox Structure, and Exact Cycle-Escape Laws for 1-Joined Graph Adjacency Determinants", AIRR.SCIENCE record ARR-2026-37R6F4Q2RY8Z6TNR, https://airr.science/papers/ARR-2026-37R6F4Q2RY8Z6TNR/ (DOI: 10.5281/zenodo.24641996) — src/lean/PathJoinMonoidCert.lean (definitions)

/-
Constructive Lean 4.36.0 Formalization (0 sorry, 0 grind, 0 Classical.choice)
Complete 13-Element Finite-Monoid Representation M_13, Green's Eggbox Structure,
Universal Tree Collapse & Surjectivity Theorem, and Exact Cycle-Escape Laws
for 1-Joined Graph Adjacency Determinants (extending Pinzon, Pragel, Roberts,
Marshall, and Strain, arXiv:2611.34794v1).
-/

namespace PathJoinMonoid

/-- Exact 2x2 integer matrix. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

/-- Exact 2x2 matrix multiplication. -/
def mul (x y : Mat2) : Mat2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

/-- Exact matrix power. -/
def mpow (x : Mat2) : Nat → Mat2
  | 0 => ⟨1, 0, 0, 1⟩
  | k + 1 => mul (mpow x k) x

/-- Exact 2x2 determinant. -/
def det (x : Mat2) : Int := x.a * x.d - x.b * x.c

/-- Sandwich matrix E_1 = diag(1, -1). -/
def E1 : Mat2 := ⟨1, 0, 0, -1⟩

/-- Hickey sandwich product x ∘ y = x E_1 y. -/
def sandwich (x y : Mat2) : Mat2 := mul (mul x E1) y

/-- Semigroup isomorphism ψ(M) = M E_1. -/
def psi (x : Mat2) : Mat2 := mul x E1

/-- The 13 canonical elements of the finite monoid M_13. -/
def M13 : List Mat2 := [
  ⟨1, 0, 0, 1⟩,   -- I2
  ⟨-1, 0, 0, -1⟩, -- -I2
  ⟨0, -1, 1, 0⟩,  -- J
  ⟨0, 1, -1, 0⟩,  -- -J
  ⟨1, 0, 0, 0⟩,   -- E11
  ⟨-1, 0, 0, 0⟩,  -- -E11
  ⟨0, 0, 0, 1⟩,   -- E22 (missing from single paths, hit by tree T8)
  ⟨0, 0, 0, -1⟩,  -- -E22 (missing from single paths, hit by tree T6)
  ⟨0, 1, 0, 0⟩,   -- E12
  ⟨0, -1, 0, 0⟩,  -- -E12
  ⟨0, 0, 1, 0⟩,   -- E21
  ⟨0, 0, -1, 0⟩,  -- -E21
  ⟨0, 0, 0, 0⟩    -- 0
]

/-- The 11 single-path images π(P_n). -/
def P11 : List Mat2 := [
  ⟨1, 0, 0, 1⟩, ⟨-1, 0, 0, -1⟩, ⟨0, -1, 1, 0⟩, ⟨0, 1, -1, 0⟩,
  ⟨1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩,
  ⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩,
  ⟨0, 0, 0, 0⟩
]

/-- Constructive axiom-free Int equality check. -/
def intEq : Int → Int → Bool
  | Int.ofNat m, Int.ofNat n => m == n
  | Int.negSucc m, Int.negSucc n => m == n
  | _, _ => false

/-- T18: Exact Exponential Even-Cycle Escape Theorem (C_6): π(1-join^k C_6) has (1,1) entry (-4)^k. -/
def neg4pow : Nat → Int
  | 0 => 1
  | k + 1 => neg4pow k * (-4)

def neg1pow : Nat → Int
  | 0 => 1
  | k + 1 => neg1pow k * (-1)

end PathJoinMonoid


