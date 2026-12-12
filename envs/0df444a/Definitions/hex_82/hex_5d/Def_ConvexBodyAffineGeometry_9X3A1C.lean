-- Prove2me | Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
-- name    : ConvexBodyAffineGeometry_9X3A1C
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T16:39:05.446145+00:00
-- url     : https://prove2.me/theorems/825deb43-49d0-5b19-b21a-fd04d851dacb
-- title:
--   Core Lean 4 Definitions for Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Py
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitney-Szasz Ratios, and Isotropic-Constant Hierarchies** (`ARR-2026-3TRW19RFPG9X3A1C`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/ConvexBodyAffineGeometry.lean` ([AIRR.SCIENCE record `ARR-2026-3TRW19RFPG9X3A1C`](https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits, l_p^d Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws, Loomis-Whitn", AIRR.SCIENCE record ARR-2026-3TRW19RFPG9X3A1C, https://airr.science/papers/ARR-2026-3TRW19RFPG9X3A1C/ — src/lean/ConvexBodyAffineGeometry.lean (definitions)

/-
  ConvexBodyAffineGeometry.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization of all 26 algebraic,
  matrix-coordinate, and structural list/Nat-inductive certificates for:
  "Exact Affine-Invariant Convex-Body Geometry: John-Frame Containment Deficits,
   l_p Mahler-Volume Stability, Iterated-Pyramid Rogers-Shephard Laws,
   Loomis-Whitney-Szasz Ratios, and Isotropic-Constant Hierarchies"
  Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
  Zero sorry, -DwarningAsError=true, core axioms only.
-/

namespace ConvexBodyAffineGeometry

/-! ### Private Algebraic Helpers -/

/-! ### Section 2: John-Decomposition Contact-Frame & Containment Deficit Geometry -/

/-- Weighted list accumulator for Int-scaled John contact frames. -/
def wsum (xs : List (Int × Int)) (f : Int × Int → Int) : Int :=
  match xs with
  | [] => 0
  | p :: ps => p.1 * f p + wsum ps f

/-- Sum and sum-of-squares helpers for Int lists. -/
def sumL : List Int → Int
  | [] => 0
  | x :: xs => x + sumL xs

def sumSqL : List Int → Int
  | [] => 0
  | x :: xs => x ^ 2 + sumSqL xs

/-! ### Section 3: Exact l_p^d Mahler-Volume Log-Concavity & Blaschke-Santalo Stability -/

/-! ### Section 4: Exact Iterated-Pyramid Rogers–Shephard Central Binomial Band Law -/

/-- Exact binomial coefficient C(n, k) defined structurally on Nat. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Prefix sum sum_{r=0}^{m} choose n r. -/
def binomPrefix (n : Nat) : Nat → Nat
  | 0 => choose n 0
  | m + 1 => binomPrefix n m + choose n (m + 1)

/-- Exact central binomial band R_{n, k} = sum_{j=0}^{n - k} C(n + k, k + j)
    giving the Rogers-Shephard volume ratio of the k-fold pyramid P^{(k)}(K) over any
    centrally symmetric convex body K in R^{n - k}. -/
def rsBand (n k : Nat) : Nat :=
  if k = 0 then
    binomPrefix n n
  else
    binomPrefix (n + k) n - binomPrefix (n + k) (k - 1)

/-! ### Section 5: Exact Loomis–Whitney Efficiency & Ellipsoidal Szász–Hadamard Law -/

/-- Factorial helper on Nat. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-! ### Section 6: Ellipsoidal Section-Projection Duality, Isotropic Constant Hierarchy & Cube Sections -/

/-- Exact integer numerator and denominator of the simplex step ratio g(d+1)/g(d)
    = ((d+2)^2 * (d+3) * (d+3)^d) / (12 * (d+1)^(d+3)). -/
def simplexStepNum (d : Nat) : Nat := (d + 2) ^ 2 * (d + 3) * (d + 3) ^ d
def simplexStepDen (d : Nat) : Nat := 12 * (d + 1) ^ (d + 3)

/-- Exact Polya-Ball alternating sum sum_{j=0}^{m} (-1)^j * C(k, j) * (k - 2*j)^(k - 1)
    evaluated directly from our inductive choose and fact definitions. -/
def polyaBallAltSum (k : Nat) : Nat → Int
  | 0 => (choose k 0 : Int) * ((k : Int) ^ (k - 1))
  | j + 1 =>
    let sgn : Int := if (j + 1) % 2 = 0 then 1 else -1
    polyaBallAltSum k j + sgn * (choose k (j + 1) : Int) * (((k : Int) - 2 * ((j + 1 : Nat) : Int)) ^ (k - 1))

def cubeSecSqNum (k : Nat) : Int :=
  let s := polyaBallAltSum k (k / 2)
  (k : Int) * s ^ 2

def cubeSecSqDen (k : Nat) : Int :=
  ((2 ^ (k - 1) * fact (k - 1) : Nat) : Int) ^ 2

end ConvexBodyAffineGeometry


