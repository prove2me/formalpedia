-- Prove2me | Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH
-- name    : MobiusLadderKPowerCore_9X0TCH
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T13:21:10.614711+00:00
-- url     : https://prove2.me/theorems/722f55b8-d2d0-50d0-896c-7e7741a22494
-- title:
--   Core Lean 4 Definitions for Exact Distance Spectrum, Universal Graham-Pollak Impossibility, Pell-Lucas Smith Normal Form, and 2-Adic Cyclotomic Pseu
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Distance Spectrum, Universal Graham-Pollak Impossibility, Pell-Lucas Smith Normal Form, and 2-Adic Cyclotomic Pseudodeterminant Laws of Generalized k-Power Mobius Ladders M_{2n}^{(k)}** (`ARR-2026-3FRAF1JZN79X0TCH`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/MobiusLadderKPowerCore.lean` ([AIRR.SCIENCE record `ARR-2026-3FRAF1JZN79X0TCH`](https://airr.science/papers/ARR-2026-3FRAF1JZN79X0TCH/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distance Spectrum, Universal Graham-Pollak Impossibility, Pell-Lucas Smith Normal Form, and 2-Adic Cyclotomic Pseudodeterminant Laws of Generalized k-Powe", AIRR.SCIENCE record ARR-2026-3FRAF1JZN79X0TCH, https://airr.science/papers/ARR-2026-3FRAF1JZN79X0TCH/ â€” src/lean/MobiusLadderKPowerCore.lean (definitions)

/-
  MobiusLadderKPowerCore.lean
  Standalone Mathlib-free Lean 4.36.0 constructive core for Frontier F89
  (ARR-2026-3FRAF1JZN79X0TCH):
  "Exact Distance Spectrum, Universal Graham-Pollak Impossibility,
   Pell-Lucas Smith Normal Form, and 2-Adic Cyclotomic Pseudodeterminant
   Laws of Generalized k-Power Mobius Ladders M_{2n}^{(k)}".

  Strictly constructive:
    * Zero Mathlib imports, zero Classical.choice, zero sorryAx, zero ofReduceBool.
    * Compiles cleanly with `-DwarningAsError=true`.

  Verified exact algebraic cores:
    1. Exact 2x2 transfer-matrix Pell-Lucas factorization for ALL m >= 1:
         M_6^m + I_2 = (-1)^(m-1) * H_m * (P_m * M_6 + P_{m-2} * I_2),
       together with det(P_m * M_6 + P_{m-2} * I_2) = (-1)^m * 4 and H_m odd.
    2. Universal non-complete layer-cake parameter bounds (3 <= M <= 2n - 3, M odd)
       for all k >= 1, n >= k + 2, and unconditional oddness of both classical
       Mobius ladder Perron eigenvalues lambda_0(2m, 1) and lambda_0(2m+1, 1).
    3. Zero-axiom finite integer certificates for Pell-Lucas SNF invariant factors
       (including gcd(H_10, lambda_0(20, 1)) = gcd(3363, 219) = 3) and singular
       Theorem 4 cyclotomic pseudodeterminants.
-/

namespace MobiusLadderKPowerCore

/-- 2x2 integer matrices for the exact transfer-matrix recurrence M_6. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def Mat2.id : Mat2 := ⟨1, 0, 0, 1⟩

def Mat2.mul (X Y : Mat2) : Mat2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def Mat2.add (X Y : Mat2) : Mat2 :=
  ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩

def Mat2.smul (s : Int) (X : Mat2) : Mat2 :=
  ⟨s * X.a, s * X.b, s * X.c, s * X.d⟩

def Mat2.det (X : Mat2) : Int :=
  X.a * X.d - X.b * X.c

def Mat2.pow (X : Mat2) : Nat → Mat2
  | 0 => Mat2.id
  | m + 1 => Mat2.mul X (Mat2.pow X m)

/-- The Pell-Lucas transfer matrix M_6 = [[0, 1], [-1, -6]] arising from
    T_m(6) = S^{-1} + 6I + S mod (S^m + I). -/
def M6 : Mat2 := ⟨0, 1, -1, -6⟩

/-- Pell numbers P_m (P_0 = 0, P_1 = 1, P_{m+2} = 2 P_{m+1} + P_m). -/
def pell : Nat → Int
  | 0 => 0
  | 1 => 1
  | m + 2 => 2 * pell (m + 1) + pell m

/-- Shifted Pell sequence P_{m-2} for m >= 1 (P_{-1} = 1, P_0 = 0, P_1 = 1, ...). -/
def pellShift : Nat → Int
  | 0 => -2
  | 1 => 1
  | m + 2 => pell m

/-- Half Pell-Lucas numbers H_m (H_0 = 1, H_1 = 1, H_{m+2} = 2 H_{m+1} + H_m). -/
def pellLucas : Nat → Int
  | 0 => 1
  | 1 => 1
  | m + 2 => 2 * pellLucas (m + 1) + pellLucas m

/-- Alternating sign (-1)^m in Int. -/
def altSign : Nat → Int
  | 0 => 1
  | m + 1 => -(altSign m)

/-- Auxiliary transfer-matrix sequence U_m: U_0 = 0, U_1 = 1, U_{m+2} = -6 U_{m+1} - U_m. -/
def uSeq : Nat → Int
  | 0 => 0
  | 1 => 1
  | m + 2 => -6 * uSeq (m + 1) - uSeq m

end MobiusLadderKPowerCore


