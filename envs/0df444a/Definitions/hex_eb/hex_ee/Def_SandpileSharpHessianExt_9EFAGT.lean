-- Prove2me | Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT
-- name    : SandpileSharpHessianExt_9EFAGT
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T06:11:01.30456+00:00
-- url     : https://prove2.me/theorems/ebee1aa2-a276-5677-bfdf-d4f715c34a5e
-- title:
--   Core Lean 4 Definitions for Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, a
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for Abelian Sandpiles** (`ARR-2026-72B3PH7T2B9EFAGT`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/SandpileSharpHessianExt.lean` ([AIRR.SCIENCE record `ARR-2026-72B3PH7T2B9EFAGT`](https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Local Anisotropic Hessian Sharpness, Extended Asymmetric Obstruction Polytope, Quantitative Straight-Segment Criteria, and Higher-Dimensional Wedge Transfer for", AIRR.SCIENCE record ARR-2026-72B3PH7T2B9EFAGT, https://airr.science/papers/ARR-2026-72B3PH7T2B9EFAGT/ — lean/SandpileSharpHessianExt.lean (definitions)

/-
Zero-dependency Lean 4.36.0 formalization for ARR-2026-72B3PH7T2B9EFAGT (v2):
  1. Section 2 (Theorem 2.1): Local 13-site anisotropic Hessian obstruction on P_2 (16x barrier / 8x barrier-ray
     spectral floor), exact discrete 2D Laplacian `discLap2D` on grid functions `Int x Int -> Int`,
     universal Ring-1 obstruction on `{alpha + gamma > 0}`, exact sharpness of the isotropic `lambda < 1/2`
     threshold for membership in P_2 (both sufficiency and explicit counterexample at `lambda = 1/2`),
     and explicit witness in P_2 with `lambda_min < -1`.
  2. Section 3 (Theorem 3.1): Extended asymmetric obstruction polytope `P_2^ext` pushing strictly below
     `alpha = -1/2` to `alpha > -1`, automatic trace bound `alpha + gamma > -1`, semi-closed facet inclusion,
     redundancy of `alpha > -1` and `gamma > -1/2` (for `alpha <= -1/2`) on `{alpha + gamma <= 0}`,
     literally 0-axiom kernel certificate of ALL FIVE individual boundary/facet witnesses `W1`-`W5`,
     and universal verification of the continuous family `W5(delta)`.
  3. Section 4 (Theorem 4.1): Exact squared/integer algebraic core of the quantitative non-asymptotic
     straight-segment criterion for both the sharp threshold `M(r) < r^2` (nonempty triangle `T_r`) and the
     half-triangle corollary `M(r) < r^2 / 4`.
  4. Section 5 (Theorem 5.1): General d-dimensional anisotropic Lemma 2 impossibility directly on `Z^d`
     (`Fin d -> Int`) for all `d >= 2`, universal cylindrical Laplacian transfer `discLapD (cylLift i j f) x =
     discLap2D f (x i, x j)` for ALL `d >= 2`, universal d-dimensional cylindrical sharpness of `W1` at `c = 1/4`,
     all-coordinate symmetric barrier impossibility under `8c + 2 eps < 1`, and exact `d`-dimensional axial
     barrier identity `discLapD V x = 2d - 1 - h` for ALL `d >= 2`, `h <= 2d - 2`, and `x in Z^d`.

Compiles under `lean -DwarningAsError=true` with ZERO `sorry`, ZERO warnings, and ZERO external imports.
-/

namespace SandpileSharpHessianExt

/-! ## Section 2: Local 2D Anisotropic Obstruction, `discLap2D`, and Sharp Isotropic Threshold -/

/-- Exact 2D discrete lattice Laplacian `(Delta g)(x, y)` on grid functions `Int x Int -> Int`. -/
def discLap2D (g : Int × Int → Int) (p : Int × Int) : Int :=
  g (p.1 + 1, p.2) + g (p.1 - 1, p.2) + g (p.1, p.2 + 1) + g (p.1, p.2 - 1) - 4 * g p

/-- Scaled 2D quadratic obstacle `2 * S * q_{B,b}(x, y) = alpha x^2 + 2 beta x y + gamma y^2 + 2 b1 x + 2 b2 y`. -/
def quadForm2D (α β γ b1 b2 : Int) (p : Int × Int) : Int :=
  α * p.1 * p.1 + 2 * β * p.1 * p.2 + γ * p.2 * p.2 + 2 * b1 * p.1 + 2 * b2 * p.2

/-! ## Section 3: Extended Asymmetric Obstruction Polytope `P_2^ext` and Five-Facet Unimprovability -/

/-- Exact pure-`Int` verifier for a superharmonic counterexample witness on the 13 sites of `|z| <= 2`. -/
def ball2Sites : List (Int × Int) :=
  [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1),
   (1, -1), (-1, 1), (1, 1), (-1, -1),
   (2, 0), (-2, 0), (0, 2), (0, -2)]

def ball1Sites : List (Int × Int) :=
  [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]

def intLe (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def intEq (a b : Int) : Bool :=
  intLe a b && intLe b a

def checkWitness2D (S α β γ b1 b2 : Int) (g : Int → Int → Int) : Bool :=
  intLe 1 S &&
  intLe (-S) (2 * b1) && intLe (2 * b1) S &&
  intLe (-S) (2 * b2) && intLe (2 * b2) S &&
  intEq (g 0 0) 0 &&
  ball1Sites.all (fun (x, y) =>
    intLe (g (x + 1) y + g (x - 1) y + g x (y + 1) + g x (y - 1)) (4 * g x y)) &&
  ball2Sites.all (fun (x, y) =>
    intLe (α * x * x + 2 * β * x * y + γ * y * y + 2 * b1 * x + 2 * b2 * y) (2 * S * g x y))

-- W1: Kalinin barrier critical point c = 1/4, eps = 1/8 (S = 8, alpha = gamma = -4, beta = -5, b = (0, 0))
def gW1 (x y : Int) : Int :=
  if (intEq x 1 && intEq y (-1)) || (intEq x (-1) && intEq y 1) then 1
  else if (intEq x 1 && intEq y 1) || (intEq x (-1) && intEq y (-1)) ||
          (intEq x 2 && intEq y 0) || (intEq x (-2) && intEq y 0) ||
          (intEq x 0 && intEq y 2) || (intEq x 0 && intEq y (-2)) then -1
  else 0

-- W2: Facet alpha + gamma + 2 beta = -2 ONLY fails (S = 4, alpha = gamma = -1, beta = -3, b = (0, 0))
-- Literally discrete HARMONIC (Delta g == 0 on all 5 sites of |z| <= 1)!
def gW2 (x y : Int) : Int :=
  if (intEq x 1 && intEq y (-1)) || (intEq x (-1) && intEq y 1) then 1
  else if (intEq x 1 && intEq y 1) || (intEq x (-1) && intEq y (-1)) then -1
  else 0

-- W3: Facet alpha + gamma - 2 beta = 0 ONLY fails (S = 4, alpha = beta = gamma = -1, b = (0, 0))
def gW3 (_ _ : Int) : Int := 0

-- W4: Facet 3 alpha + gamma - 2 beta = -1 ONLY fails
-- (S = 8, alpha = -5, beta = -4, gamma = -1, b = (1, 0))
def gW4 (x y : Int) : Int :=
  if intEq x 1 && intEq y (-1) then 1
  else if (intEq x 2 && intEq y 0) || (intEq x (-2) && intEq y 0) || (intEq x (-1) && intEq y (-1)) then -1
  else 0

-- W5: Facet 3 alpha + gamma + 2 beta >= -3 ONLY fails
-- (S = 16, alpha = -10, beta = -9, gamma = -3, b = (2, -1))
def gW5 (x y : Int) : Int :=
  if intEq x 1 && intEq y (-1) then 1
  else if (intEq x 2 && intEq y 0) || (intEq x (-2) && intEq y 0) || (intEq x (-1) && intEq y (-1)) then -1
  else 0

def checkAllFiveFacetWitnesses : Bool :=
  -- W1: c = 1/4, eps = 1/8
  checkWitness2D 8 (-4) (-5) (-4) 0 0 gW1 &&
  -- W2: alpha + gamma + 2 beta = -2 (all other 5 inequalities of P_2^ext strictly satisfied + Delta g == 0)
  checkWitness2D 4 (-1) (-3) (-1) 0 0 gW2 &&
  ball1Sites.all (fun (x, y) =>
    intEq (gW2 (x + 1) y + gW2 (x - 1) y + gW2 x (y + 1) + gW2 x (y - 1)) (4 * gW2 x y)) &&
  -- W3: alpha + gamma - 2 beta = 0 (all other 5 inequalities strictly satisfied)
  checkWitness2D 4 (-1) (-1) (-1) 0 0 gW3 &&
  -- W4: 3 alpha + gamma - 2 beta = -1 (all other 5 inequalities satisfied)
  checkWitness2D 8 (-5) (-4) (-1) 1 0 gW4 &&
  -- W5: 3 alpha + gamma + 2 beta = -51/16 < -3 (all other 5 inequalities strictly satisfied)
  checkWitness2D 16 (-10) (-9) (-3) 2 (-1) gW5

/-! ## Section 4: Exact Algebraic Core of Theorem 4.1 (`M(r) < r^2` & `M(r) < r^2 / 4`) -/

/-! ## Section 5: General `d`-Dimensional Anisotropic Transfer & Axial Barriers on `Z^d` (`d >= 2`) -/

/-- Recursive sum of an integer-valued function over `Fin n` (zero imports, zero `Classical.choice`). -/
def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- Coordinate basis update `x + c * e_k` on `Z^d = Fin d -> Int`. -/
def addBasis {d : Nat} (x : Fin d → Int) (k : Fin d) (c : Int) : Fin d → Int :=
  fun m => if m = k then x m + c else x m

/-- Exact discrete neighbor sum `sum_{k=0}^{d-1} (g(x + e_k) + g(x - e_k))` on `Z^d`. -/
def neighborSum {d : Nat} (g : (Fin d → Int) → Int) (x : Fin d → Int) : Int :=
  sumFin d (fun k => g (addBasis x k 1) + g (addBasis x k (-1)))

/-- Exact `d`-dimensional discrete lattice Laplacian `Delta_{Z^d} g(x) = neighborSum g x - 2 d g(x)`. -/
def discLapD {d : Nat} (g : (Fin d → Int) → Int) (x : Fin d → Int) : Int :=
  neighborSum g x - 2 * (d : Int) * g x

/-- Cylindrical lift of a 2D function `f : Int x Int -> Int` into `Z^d` along coordinates `(i, j)`. -/
def cylLift {d : Nat} (i j : Fin d) (f : Int × Int → Int) (x : Fin d → Int) : Int :=
  f (x i, x j)

/-- Zero vector in `Z^d`. -/
def zeroVec (d : Nat) : Fin d → Int := fun _ => 0

/-! ## Section 5 (cont.): Exact `d`-Dimensional Axial Barrier Identity (`d >= 2`, `h <= 2d - 2`) -/

/-- Pure-`Nat` triangular number `T(k) = k * (k + 1) / 2` defined recursively. -/
def tri : Nat → Nat
  | 0 => 0
  | k + 1 => tri k + (k + 1)

/-- Signed-integer binomial coefficient `m * (m - 1) / 2` for all `m in Z` (exact integer, zero division). -/
def triInt (m : Int) : Int :=
  match m with
  | Int.ofNat 0 => 0
  | Int.ofNat (k + 1) => (tri k : Int)
  | Int.negSucc k => (tri (k + 1) : Int)

end SandpileSharpHessianExt


