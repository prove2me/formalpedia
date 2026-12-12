-- Prove2me | Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD
-- name    : ApollonianDescartesCaseyGeometry_8DB8CD
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T20:08:58.64325+00:00
-- url     : https://prove2.me/theorems/01b2ff26-4f60-5edd-8aa9-925c9872f7b9
-- title:
--   Core Lean 4 Definitions for Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circ
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry** (`ARR-2026-5FR549HK5X8DB8CD`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/ApollonianDescartesCaseyGeometry.lean` ([AIRR.SCIENCE record `ARR-2026-5FR549HK5X8DB8CD`](https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean (definitions)

/-!
# Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones,
# and Ptolemy-Casey-Pappus-Fuss Circle Geometry

Standalone zero-Mathlib Lean 4.36.0 formalization (`-DwarningAsError=true`, `0 sorry`,
core axioms only) of 26 exact division-free algebraic theorems across five classical pillars:

- Section 2 (Theorems 1-6): Descartes d=2 Vieta involution and discriminant, Complex Descartes
  and mixed bilinear invariance, Soddy d=3 sphere involution and discriminant, universal all-d
  Soddy-Gosset cleared involution, fundamental Apollonian gasket (-1,2,2,3) closed mod-12 / mod-24
  congruence obstruction, and Apollonian O(3,1;Z) matrix isometry + all-N Coxeter-Wilker Gram inverse.
- Section 3 (Theorems 7-11): All-d Darboux polyspherical Minkowski isometry O(d+1,1), all-d Lie
  sphere oriented-contact null quadric O(d+1,2), all-d sphere inversion distance and cross-ratio
  invariance, Mobius complex cross-ratio invariance, and all-d Apollonius orthogonal sphere pencil.
- Section 4 (Theorems 12-16): Complex Ptolemy-Euler SOS and concyclic-order biconditional,
  4x4 concyclic determinant = Im(cross-ratio), Casey 4x4 Heron tangent-length determinant,
  rational stereographic Casey theorem, and Miquel 4-circle cross-ratio product identity.
- Section 5 (Theorems 17-21): All-n Pappus arbelos chain tangency and height law, Archimedes twin
  circles equal-radius and altitude laws, Soddy 1936 hexlet period-6 and opposite-sum conservation,
  Steiner porism rational inversive closures (n=3, 4, 6), and Ford-Farey tangency + mediant Descartes.
- Section 6 (Theorems 22-26): Euler-Chapple (n=3) and Fuss (n=4) bicentric SOS, Fuss (n=6)
  bicentric hexagon normal form and sharp bound 4*r^2 <= 3*R^2, Monge radical axis concurrence and
  coaxal power pencil, all-d power-of-a-point + Stewart-Apollonius midpoint identity, and 4-point
  planar Cayley-Menger determinant vanishing identically over Z^2.
-/

namespace ApollonianDescartesCaseyGeometry

-- ============================================================================
-- SECTION 1: Core Exact Integer, Finite-Sum, Complex, and Determinant Primitives
-- ============================================================================

/-- 1-indexed finite sum `f 1 + f 2 + ... + f n` on `Int`. -/
def sum1 (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum1 f n + f (n + 1)

/-- Exact Gaussian-integer complex arithmetic on `Int × Int`. -/
def cadd (z w : Int × Int) : Int × Int := (z.1 + w.1, z.2 + w.2)
def csub (z w : Int × Int) : Int × Int := (z.1 - w.1, z.2 - w.2)
def cmul (z w : Int × Int) : Int × Int := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def cconj (z : Int × Int) : Int × Int := (z.1, -z.2)
def cnorm2 (z : Int × Int) : Int := z.1 ^ 2 + z.2 ^ 2

/-- Explicit 3×3 integer determinant. -/
def det3 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) : Int :=
  a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)

/-- Explicit 4×4 integer determinant via first-row cofactor expansion. -/
def det4
    (a11 a12 a13 a14
     a21 a22 a23 a24
     a31 a32 a33 a34
     a41 a42 a43 a44 : Int) : Int :=
    a11 * det3 a22 a23 a24 a32 a33 a34 a42 a43 a44
  - a12 * det3 a21 a23 a24 a31 a33 a34 a41 a43 a44
  + a13 * det3 a21 a22 a24 a31 a32 a34 a41 a42 a44
  - a14 * det3 a21 a22 a23 a31 a32 a33 a41 a42 a43

/-- Explicit 5×5 Cayley-Menger determinant for 6 squared edge lengths `(d12,d13,d14,d23,d24,d34)`
    (first row `[0, 1, 1, 1, 1]` cofactor expansion). -/
def detCM4 (d12 d13 d14 d23 d24 d34 : Int) : Int :=
  - det4 1 d12 d13 d14 1 0 d23 d24 1 d23 0 d34 1 d24 d34 0
  + det4 1 0 d13 d14 1 d12 d23 d24 1 d13 0 d34 1 d14 d34 0
  - det4 1 0 d12 d14 1 d12 0 d24 1 d13 d23 d34 1 d14 d24 0
  + det4 1 0 d12 d13 1 d12 0 d23 1 d13 d23 0 1 d14 d24 d34

/-- Descartes 2D quadratic form `Q₂(b₁,b₂,b₃,b₄) = 2*(b₁^2+b₂^2+b₃^2+b₄^2) - (b₁+b₂+b₃+b₄)^2`. -/
def descartesQ2 (b1 b2 b3 b4 : Int) : Int :=
  2 * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) - (b1 + b2 + b3 + b4) ^ 2

/-- Soddy-Gosset 3D quadratic form `Q₃(b₁..b₅) = 3*(∑ b_i^2) - (∑ b_i)^2`. -/
def soddyQ3 (b1 b2 b3 b4 b5 : Int) : Int :=
  3 * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 + b5 ^ 2) - (b1 + b2 + b3 + b4 + b5) ^ 2

/-- Closed finite-state modular invariant characterizing the fundamental integral Apollonian
    gasket `(-1, 2, 2, 3)` mod 4 and mod 3 (hence mod 12 and mod 24). -/
def isApollonianFundState (a b c d : Int) : Prop :=
  (a % 4 = 2 ∨ a % 4 = 3) ∧ (b % 4 = 2 ∨ b % 4 = 3) ∧
  (c % 4 = 2 ∨ c % 4 = 3) ∧ (d % 4 = 2 ∨ d % 4 = 3) ∧
  a % 4 + b % 4 + c % 4 + d % 4 = 10 ∧
  (a % 3 = 0 ∨ a % 3 = 2) ∧ (b % 3 = 0 ∨ b % 3 = 2) ∧
  (c % 3 = 0 ∨ c % 3 = 2) ∧ (d % 3 = 0 ∨ d % 3 = 2) ∧
  (a % 3 + b % 3 + c % 3 + d % 3 = 4 ∨ a % 3 + b % 3 + c % 3 + d % 3 = 6)

-- ============================================================================
-- SECTION 2: Descartes-Soddy-Gosset Packings, Apollonian O(3,1;Z), and
-- Mod-12/Mod-24 Congruence Obstructions (Theorems 1-6)
-- ============================================================================

-- ============================================================================
-- SECTION 3: Darboux-Lie Polyspherical Cones O(d+1,1) & O(d+1,2),
-- All-d Sphere Inversion, Mobius Cross-Ratio, and Apollonius Pencil (Theorems 7-11)
-- ============================================================================

-- ============================================================================
-- SECTION 4: Ptolemy's Inequality, Concyclic Determinant, Casey's 4-Circle
-- Theorem, and Miquel's 4-Circle Theorem (Theorems 12-16)
-- ============================================================================

-- ============================================================================
-- SECTION 5: Pappus Arbelos Chain, Archimedes Twin Circles, Soddy Hexlet,
-- Steiner Porism, and Ford-Farey Circles (Theorems 17-21)
-- ============================================================================

-- ============================================================================
-- SECTION 6: Poncelet-Fuss Bicentric Closure (n=3, 4, 6), Monge Radical Axis,
-- All-d Power-of-a-Point & Stewart-Apollonius, and Planar Cayley-Menger (Theorems 22-26)
-- ============================================================================

end ApollonianDescartesCaseyGeometry


