-- Prove2me | Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD
-- name    : ForgottenOrderV2_9T4RBD
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T02:27:22.376324+00:00
-- url     : https://prove2.me/theorems/fe76c41c-4435-5c4f-92d7-a3c88f6574cc
-- title:
--   Core Lean 4 Definitions for Sharp Costs and Exact Semigroups from Forgotten Quantum Order
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Sharp Costs and Exact Semigroups from Forgotten Quantum Order** (`ARR-2026-1PT4297HNX9T4RBD`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/ForgottenOrderV2.lean` ([AIRR.SCIENCE record `ARR-2026-1PT4297HNX9T4RBD`](https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean (definitions)

/-
  ForgottenOrderV2.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization accompanying:
    Lluis Eriksson, "Sharp Costs and Exact Semigroups from Forgotten Quantum Order" (v2)
    AIRR Record: ARR-2026-1PT4297HNX9T4RBD

  Design:
  - Zero external imports (pure Lean 4 core only).
  - Zero `sorry`, zero `axiom`, zero `native_decide`, zero warnings under `-DwarningAsError=true`.
  - Exact integer/rational arithmetic and symbolic algebraic proofs covering:
    1. Qutrit inverse-commutator algebraic equivalence, Weyl adjacent-gap step,
       exact middle-eigenvalue tax range [1, 3/2] and equality characterizations,
       both weighted-shift attainment branches, and equilateral 3-kick loop algebra.
    2. Four-kick qubit Cauchy-Binet frame identity (symbolic over all Int^3),
       eigenvalue gap maximization <= 64 r^4 / 27 with equality characterization,
       exact S_4 orbit multiplicity (4 each for ±4X, ±4Y, ±4Z),
       and tetrahedral Bloch dissipation matrix G = (64/3) I_3.
    3. Uniform permutation adjacent-pair expectation (2/6 = 1/3) and -1/24 Laplacian prefactor.
    4. Exact two-block central-action counterexamples (diag(1,0) -> 1/3, sigma_z -> 4/3)
       demonstrating necessity of S_full = sum dist(h_j, R*1) in Theorem 8.1.
    5. Exact rational constants in Theorem 7.2 (32/45) and Theorem 8.1 (64, 128/3, 32/3),
       and exact two-block critical spectrum {0, -16, -64/3, -112/3} with multiplicities (1,1,3,3).
-/

namespace ForgottenOrderV2

/-! ## Section 1: Exact Rational Helpers (Scaled Integer Formalization) -/

/-- Absolute value on `Int` returning `Int`. -/
def iabs (x : Int) : Int := if x < 0 then -x else x

/-- Maximum of two integers. -/
def imax (a b : Int) : Int := if a ≤ b then b else a

/-! ## Section 2: Exact Qutrit Inverse-Commutator Cost & Middle-Eigenvalue Tax -/

/-! ## Section 3: Four-Kick Qubit Cauchy-Binet & Tetrahedral Uniqueness -/

/-- A 3-vector over `Int`. -/
structure Vec3 where
  x : Int
  y : Int
  z : Int
deriving DecidableEq, Repr

/-- Cross product in `Int^3`. -/
def cross (u v : Vec3) : Vec3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

/-- Dot product in `Int^3`. -/
def dot (u v : Vec3) : Int :=
  u.x * v.x + u.y * v.y + u.z * v.z

/-- Component `(r, c)` of `u v^T`. -/
def outerEntry (u v : Vec3) : Fin 3 → Fin 3 → Int
  | 0, 0 => u.x * v.x
  | 0, 1 => u.x * v.y
  | 0, 2 => u.x * v.z
  | 1, 0 => u.y * v.x
  | 1, 1 => u.y * v.y
  | 1, 2 => u.y * v.z
  | 2, 0 => u.z * v.x
  | 2, 1 => u.z * v.y
  | 2, 2 => u.z * v.z

/-- Cofactor matrix entries of a `3 x 3` matrix `M : Fin 3 -> Fin 3 -> Int`. -/
def cofEntry (M : Fin 3 → Fin 3 → Int) : Fin 3 → Fin 3 → Int
  | 0, 0 => M 1 1 * M 2 2 - M 1 2 * M 2 1
  | 0, 1 => -(M 1 0 * M 2 2 - M 1 2 * M 2 0)
  | 0, 2 => M 1 0 * M 2 1 - M 1 1 * M 2 0
  | 1, 0 => -(M 0 1 * M 2 2 - M 0 2 * M 2 1)
  | 1, 1 => M 0 0 * M 2 2 - M 0 2 * M 2 0
  | 1, 2 => -(M 0 0 * M 2 1 - M 0 1 * M 2 0)
  | 2, 0 => M 0 1 * M 1 2 - M 0 2 * M 1 1
  | 2, 1 => -(M 0 0 * M 1 2 - M 0 2 * M 1 0)
  | 2, 2 => M 0 0 * M 1 1 - M 0 1 * M 1 0

/-! ## Section 4: Exact Tetrahedral S_4 Holonomy Orbit (Proposition 6.1) -/

/-- The four unnormalized regular tetrahedral Bloch vectors `(20)`. -/
def tetVec : Fin 4 → Vec3
  | 0 => ⟨1, 1, 1⟩
  | 1 => ⟨1, -1, -1⟩
  | 2 => ⟨-1, 1, -1⟩
  | 3 => ⟨-1, -1, 1⟩

/--
For Pauli vectors `h_j = v_j . sigma`, `C_{jk} = i [h_j, h_k] = -2 (v_j x v_k) . sigma`,
and `H_sigma = -(i/2) sum_{s>r} [h_{sigma_s}, h_{sigma_r}] = (1/2) sum_{s>r} C_{sigma_r, sigma_s}`
has Bloch vector `- sum_{r < s} (v_{sigma_r} x v_{sigma_s})`.
-/
def addVec (u v : Vec3) : Vec3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def negVec (u : Vec3) : Vec3 := ⟨-u.x, -u.y, -u.z⟩

def holonomyBloch (p : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Vec3 :=
  let (a, b, c, d) := p
  let va := tetVec a; let vb := tetVec b; let vc := tetVec c; let vd := tetVec d
  negVec (addVec (addVec (cross va vb) (cross va vc))
         (addVec (addVec (cross va vd) (cross vb vc))
                 (addVec (cross vb vd) (cross vc vd))))

/-- Explicit list of all 24 permutations of `Fin 4`. -/
def allPerms4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [ (0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
    (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
    (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0),
    (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0) ]

def countVec (target : Vec3) (xs : List Vec3) : Nat :=
  (xs.filter (· == target)).length

/-! ## Section 5: Uniform Permutation Cross-Term Cancellation & Constants -/

/-- Exact `S_3` adjacent-pair sign expectation: sum over all 6 permutations of `sgn(0,1)*sgn(0,2)` is `2` (mean `1/3`). -/
def allPerms3 : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]

def posOf3 (x : Fin 3) (p : Fin 3 × Fin 3 × Fin 3) : Nat :=
  let (a, b, c) := p
  if x == a then 0 else if x == b then 1 else if x == c then 2 else 3

def sgn3 (i j : Fin 3) (p : Fin 3 × Fin 3 × Fin 3) : Int :=
  if posOf3 i p < posOf3 j p then 1 else -1

/-! ## Section 6: Two-Block Central-Action Counterexample (Proposition 8.2) -/

end ForgottenOrderV2


