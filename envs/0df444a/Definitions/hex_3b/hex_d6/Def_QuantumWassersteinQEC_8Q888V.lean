-- Prove2me | Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V
-- name    : QuantumWassersteinQEC_8Q888V
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T02:45:17.198089+00:00
-- url     : https://prove2.me/theorems/3bd6d5f5-c378-5a7e-80ec-da8d0d3256b1
-- title:
--   Core Lean 4 Definitions for Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws, Stabilizer Krylov Equalities, Schmidt-Entangl
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws, Stabilizer Krylov Equalities, Schmidt-Entanglement Formulas, and Entanglement-Assisted Channel Contraction** (`ARR-2026-3GCNVM2FFH8Q888V`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/QuantumWassersteinQEC.lean` ([AIRR.SCIENCE record `ARR-2026-3GCNVM2FFH8Q888V`](https://airr.science/papers/ARR-2026-3GCNVM2FFH8Q888V/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws, Stabilizer Krylov Equalities, Schmidt-Entanglement Formulas, and Entanglement-Assiste", AIRR.SCIENCE record ARR-2026-3GCNVM2FFH8Q888V, https://airr.science/papers/ARR-2026-3GCNVM2FFH8Q888V/ — src/lean/QuantumWassersteinQEC.lean (definitions)

/-
  QuantumWassersteinQEC.lean
  Standalone zero-Mathlib Lean 4.36.0 algebraic and combinatorial kernel
  certificates for:
    "Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws,
     Stabilizer Krylov Equalities, Schmidt-Entanglement Formulas, and
     Entanglement-Assisted Channel Contraction"

  Exported theorems: 24 (all audited in AuditAxioms.lean; zero sorry; core axioms only).
-/

namespace QuantumWassersteinQEC

/-! ### Exact Quadratic-Field Arithmetic Helpers (`ℤ[√D]`) -/

/-- Element `a + b√D` of the quadratic ring `ℤ[√D]`. -/
structure QuadInt (D : Int) where
  a : Int
  b : Int
deriving DecidableEq, Repr

def QuadInt.add {D : Int} (x y : QuadInt D) : QuadInt D :=
  ⟨x.a + y.a, x.b + y.b⟩

def QuadInt.sub {D : Int} (x y : QuadInt D) : QuadInt D :=
  ⟨x.a - y.a, x.b - y.b⟩

def QuadInt.mul {D : Int} (x y : QuadInt D) : QuadInt D :=
  ⟨x.a * y.a + D * x.b * y.b, x.a * y.b + x.b * y.a⟩

def QuadInt.scale {D : Int} (k : Int) (x : QuadInt D) : QuadInt D :=
  ⟨k * x.a, k * x.b⟩

/-- Strict positivity predicate `a + b√D > 0` for `D > 0` via exact integer inequalities. -/
def QuadInt.isPos {D : Int} (x : QuadInt D) : Prop :=
  (x.a > 0 ∧ x.b ≥ 0) ∨
  (x.a ≥ 0 ∧ x.b > 0) ∨
  (x.a > 0 ∧ x.b < 0 ∧ x.a * x.a > D * x.b * x.b) ∨
  (x.a < 0 ∧ x.b > 0 ∧ D * x.b * x.b > x.a * x.a)

/-! ### Section 2: Universal QEC Code `W₁`-Distance Law Certificates -/

/-! ### Exact `𝔽₂`-Symplectic Verification of `[[4,2,2]]` and `[[5,1,3]]` Codes -/

/-- Binary symplectic inner product `(x₁ · z₂ + z₁ · x₂) mod 2` for `n`-qubit Paulis. -/
def sympInner (n : Nat) (x1 z1 x2 z2 : Nat) : Nat :=
  let rec go (i acc : Nat) : Nat :=
    match i with
    | 0 => acc % 2
    | k + 1 =>
      let bit := (((x1 >>> k) &&& 1) * ((z2 >>> k) &&& 1) +
                  ((z1 >>> k) &&& 1) * ((x2 >>> k) &&& 1))
      go k (acc + bit)
  go n 0

/-- Hamming weight of an `n`-qubit Pauli `(x, z)` (number of sites with `x_i = 1` or `z_i = 1`). -/
def pauliWeight (n : Nat) (x z : Nat) : Nat :=
  let rec go (i acc : Nat) : Nat :=
    match i with
    | 0 => acc
    | k + 1 =>
      let w := if (((x >>> k) &&& 1) == 1) || (((z >>> k) &&& 1) == 1) then 1 else 0
      go k (acc + w)
  go n 0

/-- The four cyclic stabilizer generators of the perfect `[[5,1,3]]` code:
    `XZZXI`, `IXZZX`, `XIXZZ`, `ZXIXZ` encoded as `(x, z)` bitmasks on 5 qubits. -/
def gens513 : List (Nat × Nat) :=
  [(18, 12), (9, 6), (20, 3), (10, 17)]

/-! ### Section 3: Universal Krylov Bound, Stabilizer Equalities, `AME(4,3)`, and `|W₃⟩` -/

/-! ### Section 4: Exact All-`n`, All-`d` `GHZ_{n,d}` Coherence Surplus -/

/-- Exact binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Classical majority-mismatch sum `∑_{x ∈ {0,1}^n} (n - max(wt(x), n - wt(x)))`
    computed directly over all `2^n` bitstrings. -/
def ghzQubitMismatchSum (n : Nat) : Nat :=
  let rec popcount (k x acc : Nat) : Nat :=
    match k with
    | 0 => acc
    | m + 1 => popcount m (x >>> 1) (acc + (x &&& 1))
  (List.range (2 ^ n)).foldl (fun acc x =>
    let w := popcount n x 0
    let maj := if w ≥ n - w then w else n - w
    acc + (n - maj)) 0

/-- Binomial-weighted classical mismatch sum `∑_{k=0}^n C(n,k) · min(k, n-k)`. -/
def ghzQubitBinomMismatch (n : Nat) : Nat :=
  (List.range (n + 1)).foldl (fun acc k =>
    let m := if k ≤ n - k then k else n - k
    acc + binom n k * m) 0

/-- Classical majority-mismatch sum over `ℤ₃^n` computed directly over all `3^n` strings. -/
def ghzQutritMismatchSum (n : Nat) : Nat :=
  let rec count3 (k x c0 c1 c2 : Nat) : Nat :=
    match k with
    | 0 =>
      let m01 := if c0 ≥ c1 then c0 else c1
      let maj := if m01 ≥ c2 then m01 else c2
      n - maj
    | m + 1 =>
      let dig := x % 3
      if dig == 0 then count3 m (x / 3) (c0 + 1) c1 c2
      else if dig == 1 then count3 m (x / 3) c0 (c1 + 1) c2
      else count3 m (x / 3) c0 c1 (c2 + 1)
  (List.range (3 ^ n)).foldl (fun acc x => acc + count3 n x 0 0 0) 0

/-! ### Section 5: Exact All-`d` Schmidt-to-Product Geometry & Fidelity-`W₁` Inversion -/

/-! ### Section 6: Werner-Holevo Entanglement Amplification & Partial-Transpose Certificates -/

end QuantumWassersteinQEC


