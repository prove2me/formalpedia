-- Prove2me | Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S
-- name    : YangMillsClassGapCore_8BM80S
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T20:26:19.495136+00:00
-- url     : https://prove2.me/theorems/b1613e7c-c063-5d0c-94dd-2622a01473e6
-- title:
--   Core Lean 4 Definitions for Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills** (`ARR-2026-7D2BBEC8MJ8BM80S`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/YangMillsClassGapCore.lean` ([AIRR.SCIENCE record `ARR-2026-7D2BBEC8MJ8BM80S`](https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean (definitions)

/-!
# YangMillsClassGapCore — Standalone Lean 4.36.0 Verification Kernel
Record: ARR-2026-7D2BBEC8MJ8BM80S (Version 2)

Zero-import, warning-free (`lean -DwarningAsError=true`), axiom-clean formalization of:
1. Abstract group gauge-conjugation, arbitrary-length radial-cut path gauge fixing,
   and exact Lemma 3.7 prefix-shift conjugacy over any group `GroupOps G`.
2. Universal Parseval reflection positivity (nonnegativity and strict positivity for
   nonzero character polynomials) and mean-zero spectral norm bounds over `Fin n`.
3. Exact SU(2) and SO(3) Casimir spectrum (`4 c_n = n (n + 2)`), uniqueness of the
   sharp gaps `c_*(SU(2)) = 3/4` and `c_*(SO(3)) = 2`, exact quotient elevation ratio
   `8/3`, and universal product / central-quotient gap calculus (Proposition 5.4).
4. Direct non-abelian `S_3` character orthogonality, Lemma 2.1 orbital character
   product, universal-area Migdal convolution, and exact multi-edge annular
   cellulation disintegration (both a strictly regular zero-pinched-vertex
   2-quadrilateral annulus and a subdivided cut-length-2 annulus) matching the
   Lemma 3.7 orbital integral and Theorem 3.9 class transfer kernel for all areas
   `(a1, a2) : Nat × Nat` and all `(g, h) : S3 × S3`.
-/

namespace YangMillsClassGapCore

/-! ## Section 1: Abstract Group Operations and Lemma 3.7 Gauge-Shift Algebra -/

/-- Minimal algebraic signature of a group (zero external imports). -/
structure GroupOps (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

/-- Conjugation `u⁻¹ · q · u` in an abstract group `grp`. -/
def conj {G : Type} (grp : GroupOps G) (u q : G) : G :=
  grp.mul (grp.mul (grp.inv u) q) u

/-- Annular cut-disk exterior holonomy word `g · x · h⁻¹ · x⁻¹`. -/
def annularWord {G : Type} (grp : GroupOps G) (g h x : G) : G :=
  grp.mul (grp.mul (grp.mul g x) (grp.inv h)) (grp.inv x)

/-- Ordered product of edge variables along a directed path. -/
def pathProd {G : Type} (grp : GroupOps G) : List G → G
  | [] => grp.one
  | e :: es => grp.mul e (pathProd grp es)

/-- Vertex gauge transformation of a path `e_1, ..., e_m` with endpoint potentials
`kStart, kEnd` and interior vertex potentials `ks` (length `m - 1`). -/
def gaugePath {G : Type} (grp : GroupOps G) :
    G → List G → List G → G → List G
  | _, _, [], _ => []
  | kStart, [], [e], kEnd => [grp.mul (grp.mul (grp.inv kStart) e) kEnd]
  | kStart, k :: ks, e :: e' :: es, kEnd =>
      grp.mul (grp.mul (grp.inv kStart) e) k :: gaugePath grp k ks (e' :: es) kEnd
  | _, _, _ :: _ :: _, _ => []
  | _, _ :: _, [_], _ => []

/-- Explicit boundary-fixed interior potentials along a radial cut path
`α = (e_1, ..., e_m)` (`m ≥ 1`) with `k_{w_1} = 1` and `k_{w_2} = 1`:
sets `k_{u_j} = (e_1 · ... · e_j)⁻¹`, driving the first `m - 1` links to `1`
and concentrating the entire transport `x = e_1 · ... · e_m` on the final link `e_m`. -/
def cutFixPotentialsAux {G : Type} (grp : GroupOps G) : G → List G → List G
  | _, [] => []
  | _, [_] => []
  | acc, e :: e' :: es =>
      let acc' := grp.mul acc e
      grp.inv acc' :: cutFixPotentialsAux grp acc' (e' :: es)

def cutFixPotentials {G : Type} (grp : GroupOps G) (es : List G) : List G :=
  cutFixPotentialsAux grp grp.one es

/-! ## Section 2: Universal Parseval Reflection Positivity and Spectral Norm Bounds -/

/-- Exact finite sum over `Fin n` in `Int`. -/
def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

/-! ## Section 3: Exact SU(2) and SO(3) Casimir Spectrum and Gap Calculus -/

/-- Exact scaled SU(2) Casimir `4 c_n = n (n + 2)` in `Nat` (so `c_n = n(n+2)/4`). -/
def su2Casimir4 (n : Nat) : Nat := n * (n + 2)

/-! ## Section 4: Direct Non-Abelian `S_3` Multi-Edge Annular Integration and Projection -/

/-- The non-abelian symmetric group `S_3 ≅ D_3` of order 6. -/
inductive S3
  | e | r | r2 | s | sr | sr2
  deriving DecidableEq, Repr

/-- Group multiplication on `S_3` (`r^3 = e`, `s^2 = e`, `s r = r^2 s`). -/
def s3Mul : S3 → S3 → S3
  | .e, x => x
  | x, .e => x
  | .r, .r => .r2
  | .r, .r2 => .e
  | .r, .s => .sr2
  | .r, .sr => .s
  | .r, .sr2 => .sr
  | .r2, .r => .e
  | .r2, .r2 => .r
  | .r2, .s => .sr
  | .r2, .sr => .sr2
  | .r2, .sr2 => .s
  | .s, .r => .sr
  | .s, .r2 => .sr2
  | .s, .s => .e
  | .s, .sr => .r
  | .s, .sr2 => .r2
  | .sr, .r => .sr2
  | .sr, .r2 => .s
  | .sr, .s => .r2
  | .sr, .sr => .e
  | .sr, .sr2 => .r
  | .sr2, .r => .s
  | .sr2, .r2 => .sr
  | .sr2, .s => .r
  | .sr2, .sr => .r2
  | .sr2, .sr2 => .e

/-- Group inversion on `S_3`. -/
def s3Inv : S3 → S3
  | .e => .e
  | .r => .r2
  | .r2 => .r
  | .s => .s
  | .sr => .sr
  | .sr2 => .sr2

/-- Exact `GroupOps S3` instance (all 5 group axioms proved by finite case analysis). -/
def s3Group : GroupOps S3 where
  one := .e
  mul := s3Mul
  inv := s3Inv
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  mul_left_inv := by intro a; cases a <;> rfl
  mul_right_inv := by intro a; cases a <;> rfl

/-- Exact sum over all 6 elements of `S_3`. -/
def sumS3 (f : S3 → Int) : Int :=
  f .e + f .r + f .r2 + f .s + f .sr + f .sr2

/-- Irreducible representations of `S_3`: trivial (`d=1`), sign (`d=1`), and
2D standard (`d=2`). -/
inductive S3Irrep
  | triv | sgn | std
  deriving DecidableEq, Repr

/-- Irreducible characters of `S_3`. All values are exact integers. -/
def s3Chi : S3Irrep → S3 → Int
  | .triv, _ => 1
  | .sgn, .e => 1
  | .sgn, .r => 1
  | .sgn, .r2 => 1
  | .sgn, .s => -1
  | .sgn, .sr => -1
  | .sgn, .sr2 => -1
  | .std, .e => 2
  | .std, .r => -1
  | .std, .r2 => -1
  | .std, .s => 0
  | .std, .sr => 0
  | .std, .sr2 => 0

def s3Dim : S3Irrep → Int
  | .triv => 1
  | .sgn => 1
  | .std => 2

/-- Exact integer-scaled central heat-kernel semigroup on `S_3` at integer area `a`:
corresponds to rational multipliers `μ_triv = 1, μ_sgn = 1/2, μ_std = 1/3` scaled by `6^a`,
i.e. `K_a(u) = 6^a χ_triv(u) + 3^a χ_sgn(u) + 2 · 2^a χ_std(u)`. -/
def s3Kernel (a : Nat) (u : S3) : Int :=
  (6 : Int) ^ a * s3Chi .triv u
  + (3 : Int) ^ a * s3Chi .sgn u
  + 2 * (2 : Int) ^ a * s3Chi .std u

/-- Exact scaled class transfer kernel on `S_3` at total area `t`:
`Z_t^{S_3}(g, h) = 6^t χ_triv(g) χ_triv(h) + 3^t χ_sgn(g) χ_sgn(h) + 2^t χ_std(g) χ_std(h)`
(note the exact cancellation of the dimension factor `d_std = 2`!). -/
def s3ClassTransfer (t : Nat) (g h : S3) : Int :=
  (6 : Int) ^ t * s3Chi .triv g * s3Chi .triv h
  + (3 : Int) ^ t * s3Chi .sgn g * s3Chi .sgn h
  + (2 : Int) ^ t * s3Chi .std g * s3Chi .std h

/-- Direct raw multi-edge annular cellulation sum on non-abelian `S_3` with:
- subdivided boundary `∂₁A = (a1p, a1p⁻¹ g)` (shifted basepoint `w1 ≠ v1`),
- subdivided boundary `∂₂A = (b1p, b1p⁻¹ h)` (shifted basepoint `w2 ≠ v2`),
- length-2 radial cut path `α = (e1, e2)` (`x_α = e1 · e2`),
- 2 faces of arbitrary integer areas `(a1, a2)` separated by an internal chord `u_int`
  inside the cut disk `D` (face 1 word `(a1p⁻¹ g a1p) · (e1 e2) · u_int`,
  face 2 word `u_int⁻¹ · (b1p⁻¹ h⁻¹ b1p) · (e1 e2)⁻¹`).
Summing over all 5 free group edges `(a1p, b1p, e1, e2, u_int) ∈ S_3^5` gives the
exact unnormalized annular partition function. -/
def s3RawAnnulusTwoFaceCut2 (a1 a2 : Nat) (g h : S3) : Int :=
  sumS3 fun a1p =>
  sumS3 fun b1p =>
  sumS3 fun e1 =>
  sumS3 fun e2 =>
  sumS3 fun u_int =>
    s3Kernel a1 (s3Mul (s3Mul (conj s3Group a1p g) (s3Mul e1 e2)) u_int)
    * s3Kernel a2 (s3Mul (s3Mul (s3Inv u_int) (conj s3Group b1p (s3Inv h))) (s3Inv (s3Mul e1 e2)))

/-- Strictly regular PL annular cellulation on `S_3` with ZERO pinched vertices
(satisfying Definition 3.1(b) strictly on the annulus `A` itself):
4 vertices `{v1, w1} ⊂ ∂₁A`, `{v2, w2} ⊂ ∂₂A`;
2 outer edges `(b1, b1⁻¹ g)`, 2 inner edges `(c1, c1⁻¹ h)`, and 2 distinct radial
spokes `r1 : v1 → v2`, `r2 : w1 → w2`, bounding 2 quadrilateral faces of areas
`(a1, a2)`, each with 4 distinct boundary vertices and 4 distinct edges:
- Face 1: `b1 · r2 · c1⁻¹ · r1⁻¹`
- Face 2: `(b1⁻¹ g) · r1 · (h⁻¹ c1) · r2⁻¹`. -/
def s3RegularQuadAnnulus (a1 a2 : Nat) (g h : S3) : Int :=
  sumS3 fun b1 =>
  sumS3 fun c1 =>
  sumS3 fun q1 =>
  sumS3 fun q2 =>
    s3Kernel a1 (s3Mul (s3Mul (s3Mul b1 q2) (s3Inv c1)) (s3Inv q1))
    * s3Kernel a2 (s3Mul (s3Mul (s3Mul (s3Mul (s3Inv b1) g) q1) (s3Mul (s3Inv h) c1)) (s3Inv q2))

end YangMillsClassGapCore


