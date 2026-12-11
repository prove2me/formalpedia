-- Prove2me | Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9
-- name    : HeisenbergDavenport_8MG8J9
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T14:59:05.21788+00:00
-- url     : https://prove2.me/theorems/db700262-2f52-5284-8836-c135e9082b7d
-- title:
--   Core Lean 4 Definitions for On the Large Davenport Constant of the Finite Heisenberg Group
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/HeisenbergDavenport.lean` ([AIRR.SCIENCE record `ARR-2026-39K6N8BVAF8MG8J9`](https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean (definitions)

/-
HeisenbergDavenport.lean
Formalization of the algebraic, geometric, and extremal foundations for the
Large Davenport Constant of the finite Heisenberg group H_{p^3} = UT_3(F_p)
for every odd prime (indeed every odd modulus p = 2*k + 1 >= 3).

Author: Lluis Eriksson (ORCID: 0009-0006-7494-9040)
License: MIT
Constraints: 0 imports, 0 sorry, 0 grind, 0 native_decide, 0 Classical.choice.
-/

namespace HeisenbergDavenport

/-- Odd modulus `p = 2*k + 1` as an integer. For `k ≥ 1`, `p ≥ 3`. -/
def pInt (k : Nat) : Int := 2 * (k : Int) + 1

/-- Multiplicative inverse of `2` modulo `2*k + 1`: namely `k + 1`. -/
def inv2 (k : Nat) : Int := (k : Int) + 1

/-- Elements of the Heisenberg group in exponential coordinates `(x, y, a)`.
    Arithmetic in `hmul` is kept exact over `Int`, with equivalence modulo `pInt k`
    expressed via `hmod` and `HEqMod`. -/
structure HElem where
  x : Int
  y : Int
  a : Int
  deriving DecidableEq, Repr

/-- Symplectic determinant on `Z^2`. -/
def det2 (u v : HElem) : Int := u.x * v.y - u.y * v.x

/-- Exponential group law: `(u, a) * (v, b) = (u + v, a + b + inv2 * det(u, v))`. -/
def hmul (k : Nat) (u v : HElem) : HElem :=
  ⟨u.x + v.x, u.y + v.y, u.a + v.a + inv2 k * det2 u v⟩

def hone : HElem := ⟨0, 0, 0⟩

def hinv (u : HElem) : HElem := ⟨-u.x, -u.y, -u.a⟩

def hmod (k : Nat) (u : HElem) : HElem :=
  ⟨u.x % pInt k, u.y % pInt k, u.a % pInt k⟩

def HEqMod (k : Nat) (u v : HElem) : Prop := hmod k u = hmod k v

def hprod (k : Nat) : List HElem → HElem
  | [] => hone
  | g :: gs => hmul k g (hprod k gs)

def hpow (k : Nat) (g : HElem) : Nat → HElem
  | 0 => hone
  | n + 1 => hmul k g (hpow k g n)

/-! ## 1. Exact Exponential Group Law & Heisenberg Axioms -/

/-! ## 2. Commutator-Area Product Identity & Lemma 1 Contraction Law -/

def vecXSum : List HElem → Int
  | [] => 0
  | g :: gs => g.x + vecXSum gs

def vecYSum : List HElem → Int
  | [] => 0
  | g :: gs => g.y + vecYSum gs

def centralSum : List HElem → Int
  | [] => 0
  | g :: gs => g.a + centralSum gs

/-- Alternating determinant (signed area) functional `∑_{i < j} det(g_i, g_j)`. -/
def areaSum : List HElem → Int
  | [] => 0
  | g :: gs => areaSum gs + (g.x * vecYSum gs - g.y * vecXSum gs)

/-! ## 3. Arithmetic Pairing & Constructive Three-Set Pigeonhole -/

/-- Constructive boolean counting over `0 .. n-1`: if three subsets of `{0, ..., n-1}`
    have total indicator sum `> 2 * n`, then some index lies in all three subsets. -/
def countPred (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countPred P n + if P n then 1 else 0

/-! ## 4. Uniform All-Prime Product-One Proofs for S^(1), S^(2) and Short-Subsequence Exclusion for T_eta, T_s -/

def hxElem : HElem := ⟨1, 0, 0⟩
def hyElem : HElem := ⟨0, 1, 0⟩
def hzElem : HElem := ⟨0, 0, 1⟩
def hxzElem : HElem := ⟨1, 0, 1⟩
def hyzElem : HElem := ⟨0, 1, 1⟩
def hx2zElem : HElem := ⟨2, 0, 1⟩

/-- Explicit product-one ordering of `S^(1)` of length `3p - 1 = 6k + 2` for every odd modulus `p = 2k + 1` (`k ≥ 1`). -/
def s1Word (k : Nat) : List HElem :=
  List.replicate (2 * k) hxElem ++ [hyElem] ++ [hxzElem] ++
  List.replicate (2 * k - 1) hyElem ++ [hyzElem] ++ List.replicate (2 * k) hzElem

/-- Explicit product-one ordering of `S^(2)` of length `3p - 1 = 6k + 2` for every odd modulus `p = 2k + 1` (`k ≥ 1`). -/
def s2Word (k : Nat) : List HElem :=
  [hyElem] ++ List.replicate (2 * k) hxzElem ++ [hx2zElem] ++
  List.replicate (2 * k - 1) hyElem ++ [hyzElem] ++ List.replicate (2 * k) hxElem

end HeisenbergDavenport


