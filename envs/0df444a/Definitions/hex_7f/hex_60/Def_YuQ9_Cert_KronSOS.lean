-- Prove2me | Definitions.hex_7f.hex_60.Def_YuQ9_Cert_KronSOS
-- name    : YuQ9_Cert_KronSOS
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:41:19.468817+00:00
-- url     : https://prove2.me/theorems/7f600cf2-26c2-5bb5-9711-ec42750c504d
-- title:
--   YuQ9.Cert.KronSOS: verbatim lift of upstream YuQ9/Cert/KronSOS.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/KronSOS.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 97 public constants, 0 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 898-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_00.hex_18.Def_YuQ9_Cert_Part3DEval
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.KronSOS`: Pure-`Init` GMP `LDL^T`, Kronecker Packing, Barycentric Bernstein & Putinar SOS Engine

Pure Lean 4 core (`Init` + `YuQ9.Cert.Part3DEval` only — **ZERO Mathlib imports**) so that all
exact polynomial-identity, matrix-PSD, barycentric triangle/prism Bernstein, and Putinar SOS
certificates compile and execute under `decide +kernel` at full GMP speed.

Four core capabilities (proved sound over `ℝ` in `YuQ9.Cert.KronSOSPolySound` and
`YuQ9.Cert.KronSOSSound`):
1. **Exact Integer `LDL^T` Positive-Semidefiniteness (`checkLDLt`, `checkLDLtLower`):**
   verifies `sQ * Q = L * diag(ds) * L^T` with `0 < sQ` and `∀ d ∈ ds, 0 ≤ d`.
2. **Exact Multivariate Polynomial Identity & Nonnegativity via Single-GMP-Integer Kronecker
   Packing (`checkPolyEqKron`, `checkNonnegKron`, `checkPosKron` + `*Auto` variants):**
   packs arbitrary `k`-variable integer polynomial expressions (`k = 1, 2, 3, 4, ...`) at
   `x_i = 2^{B · stride_i}` using O(1) GMP bit-shifts for sparse terms, checking equality in a
   single integer comparison and all-coefficients-nonneg in a single `Nat.land` bitmask op.
3. **Barycentric Affine Triangle & Prism Bernstein Positivity + Triangle-by-Line Splitting
   (`checkTriBernstein`, `checkPrismNonneg`, `checkPrismBernstein`, `checkTriTree`):**
   uses exact homogeneity dehomogenization (`w = 1`, `s = 1`) to reduce triangles to 2 Kronecker
   variables and prisms `T × [yLo, yHi]` / `T × [0, ∞)` to 3 Kronecker variables (zero loss of
   exactness on boundary edges/corners!), plus exact 2/3-triangle line-cutting and 2/4-way
   subdivision trees.
4. **Putinar / Preordering SOS Positivity (`checkPutinarSOS`, `checkPutinarFactoredSOS`):**
   combines `checkLDLt` + `checkPolyEqKron` (or direct factored weighted squares + `checkPolyEqKron`)
   to certify `d0 * P(x) = ∑_t (∏_{j ∈ idxs_t} g_j(x)) * σ_t(x)` on any semialgebraic set
   `K = {x : ∀ j, g_j(x) ≥ 0}`.
-/

set_option autoImplicit false

namespace YuQ9.Cert

/-! ## Part (a): Exact Integer `LDL^T` Positive-Semidefiniteness -/

/-- Check that every integer in a list is nonnegative (`≥ 0`). -/
def allNonneg : List Int → Bool
  | [] => true
  | d :: ds => band (intBle (Int.ofNat 0) d) (allNonneg ds)

/-- Tail-recursive weighted dot product `acc + ∑_k d_k * a_k * b_k`. -/
def weightedDotAux : List Int → List Int → List Int → Int → Int
  | d :: ds, a :: as, b :: bs, acc =>
    weightedDotAux ds as bs (Int.add acc (Int.mul d (Int.mul a b)))
  | _, _, _, acc => acc

/-- Weighted dot product `∑_k d_k * a_k * b_k`. -/
def weightedDot (ds a b : List Int) : Int :=
  weightedDotAux ds a b (Int.ofNat 0)

/-- Check one full row `qRow` of `sQ * Q` against `weightedDot ds lRow l2` for every `l2 ∈ Lall`. -/
def checkLDLtRow (sQ : Int) (ds lRow : List Int) : List Int → List (List Int) → Bool
  | [], [] => true
  | q :: qs, l2 :: ls =>
    band (intBeq (Int.mul sQ q) (weightedDot ds lRow l2))
      (checkLDLtRow sQ ds lRow qs ls)
  | _, _ => false

/-- Check all rows of `sQ * Q = L * diag(ds) * L^T` in lockstep (also enforces `Q` is `m × m`). -/
def checkLDLtRows (sQ : Int) (ds : List Int) (Lall : List (List Int)) :
    List (List Int) → List (List Int) → Bool
  | [], [] => true
  | qRow :: qRows, lRow :: lRows =>
    band (checkLDLtRow sQ ds lRow qRow Lall)
      (checkLDLtRows sQ ds Lall qRows lRows)
  | _, _ => false

/-- **Exact Integer `LDL^T` Positive-Semidefiniteness Checker (`checkLDLt`):**
given positive scale `sQ > 0`, `m × m` integer matrix `Q`, `m`-row factor matrix `L`
(lower-triangular rows `[L_{i,0}, ..., L_{i,i}]` or full `m × r` rows), and nonnegative weights
`ds` (`∀ d ∈ ds, 0 ≤ d`), verifies `sQ * Q = L * diag(ds) * L^T` (which simultaneously proves
symmetry and positive semidefiniteness of `Q`). -/
def checkLDLt (sQ : Nat) (Q L : List (List Int)) (ds : List Int) : Bool :=
  band (Nat.blt 0 sQ)
    (band (allNonneg ds)
      (checkLDLtRows (Int.ofNat sQ) ds L Q L))

/-- Lower-triangular row checker: checks the first `cnt` entries `q_0, ..., q_{cnt-1}` of row `i`
against `L[0], ..., L[cnt-1]`. -/
def checkLDLtLowerRow (sQ : Int) (ds lRow : List Int) : Nat → List Int → List (List Int) → Bool
  | 0, [], _ => true
  | Nat.succ k, q :: qs, l2 :: ls =>
    band (intBeq (Int.mul sQ q) (weightedDot ds lRow l2))
      (checkLDLtLowerRow sQ ds lRow k qs ls)
  | _, _, _ => false

/-- Lower-triangular matrix checker (row `idx` of `QLower` has length `idx + 1`). -/
def checkLDLtLowerRows (sQ : Int) (ds : List Int) (Lall : List (List Int)) :
    Nat → List (List Int) → List (List Int) → Bool
  | _, [], [] => true
  | idx, qRow :: qRows, lRow :: lRows =>
    band (checkLDLtLowerRow sQ ds lRow (Nat.add idx 1) qRow Lall)
      (checkLDLtLowerRows sQ ds Lall (Nat.add idx 1) qRows lRows)
  | _, _, _ => false

/-- **Lower-Triangular `LDL^T` Checker (`checkLDLtLower`, 2× fewer dot products):**
verifies `sQ * QLower[i][j] = ∑_k ds[k] * L[i][k] * L[j][k]` for all `0 ≤ j ≤ i < m`. -/
def checkLDLtLower (sQ : Nat) (QLower L : List (List Int)) (ds : List Int) : Bool :=
  band (Nat.blt 0 sQ)
    (band (allNonneg ds)
      (checkLDLtLowerRows (Int.ofNat sQ) ds L 0 QLower L))

/-! ## Part (b): Multivariate Polynomial Expressions & Single-GMP-Integer Kronecker Packing -/

/-- Multivariate integer polynomial expression AST supporting arbitrary `k` variables and
fast sparse monomial tables. -/
inductive PolyExpr
  | const (c : Int)
  | var (idx : Nat)
  | neg (e : PolyExpr)
  | add (e1 e2 : PolyExpr)
  | sub (e1 e2 : PolyExpr)
  | mul (e1 e2 : PolyExpr)
  | pow (e : PolyExpr) (n : Nat)
  | sparse (terms : List (Int × List Nat))
  deriving Repr

/-- Check that every term in a sparse polynomial has exponent list length `≤ k`. -/
def sparseInRange (k : Nat) : List (Int × List Nat) → Bool
  | [] => true
  | (_, exps) :: ts => band (Nat.ble exps.length k) (sparseInRange k ts)

/-- Check that all variable indices in `e` are `< k` (and sparse exponent lists have length `≤ k`). -/
def varsInRange (k : Nat) : PolyExpr → Bool
  | .const _ => true
  | .var idx => Nat.blt idx k
  | .neg e => varsInRange k e
  | .add e1 e2 => band (varsInRange k e1) (varsInRange k e2)
  | .sub e1 e2 => band (varsInRange k e1) (varsInRange k e2)
  | .mul e1 e2 => band (varsInRange k e1) (varsInRange k e2)
  | .pow e _ => varsInRange k e
  | .sparse ts => sparseInRange k ts

/-- Vector of `k` zeros. -/
def zerosN : Nat → List Nat
  | 0 => []
  | Nat.succ k => 0 :: zerosN k

/-- Unit vector of length `k` with `1` at position `idx` and `0` elsewhere. -/
def unitDeg : Nat → Nat → List Nat
  | 0, _ => []
  | Nat.succ k, 0 => 1 :: zerosN k
  | Nat.succ k, Nat.succ i => 0 :: unitDeg k i

/-- Pointwise `max` of two degree vectors. -/
def vecMax : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => Nat.max x y :: vecMax xs ys

/-- Pointwise `+` of two degree vectors. -/
def vecAdd : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => Nat.add x y :: vecAdd xs ys

/-- Pointwise scaling `n * v` of a degree vector. -/
def vecScale (n : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => Nat.mul n x :: vecScale n xs

/-- Pad/truncate an exponent list to exact length `k` (padding with `0`). -/
def padExps : Nat → List Nat → List Nat
  | 0, _ => []
  | Nat.succ k, [] => 0 :: padExps k []
  | Nat.succ k, e :: es => e :: padExps k es

/-- Partial degree bounds for a sparse monomial list (exact length `k`). -/
def sparseDegBounds (k : Nat) : List (Int × List Nat) → List Nat → List Nat
  | [], acc => acc
  | (_, exps) :: ts, acc => sparseDegBounds k ts (vecMax acc (padExps k exps))

/-- Syntactic partial degree bounds `[d_0, ..., d_{k-1}]` for `e : PolyExpr` (always length `k`). -/
def degBounds (k : Nat) : PolyExpr → List Nat
  | .const _ => zerosN k
  | .var idx => unitDeg k idx
  | .neg e => degBounds k e
  | .add e1 e2 => vecMax (degBounds k e1) (degBounds k e2)
  | .sub e1 e2 => vecMax (degBounds k e1) (degBounds k e2)
  | .mul e1 e2 => vecAdd (degBounds k e1) (degBounds k e2)
  | .pow e n => vecScale n (degBounds k e)
  | .sparse ts => sparseDegBounds k ts (zerosN k)

/-- Compute Kronecker strides `[1, d_0 + 1, (d_0 + 1)(d_1 + 1), ...]` from partial degree bounds. -/
def mkStridesAux (stride : Nat) : List Nat → List Nat
  | [] => []
  | d :: ds => stride :: mkStridesAux (Nat.mul stride (Nat.add d 1)) ds

def mkStrides (dims : List Nat) : List Nat :=
  mkStridesAux 1 dims

/-- Total number of Kronecker slots `∏ (d_i + 1)`. -/
def prodDims : List Nat → Nat
  | [] => 1
  | d :: ds => Nat.mul (Nat.add d 1) (prodDims ds)

/-- Dot product `∑ e_i * stride_i` computing the slot index of a monomial. -/
def dotSlot : List Nat → List Nat → Nat
  | e :: es, s :: ss => Nat.add (Nat.mul e s) (dotSlot es ss)
  | _, _ => 0

/-- `L_1`-norm majorant accumulator for sparse monomial tables. -/
def sparseMajAux : List (Int × List Nat) → Nat → Nat
  | [], acc => acc
  | (c, _) :: ts, acc => sparseMajAux ts (Nat.add acc c.natAbs)

/-- Exact `L_1`-norm upper bound (`maj`) on every coefficient of `e`. -/
def evalMaj : PolyExpr → Nat
  | .const c => c.natAbs
  | .var _ => 1
  | .neg e => evalMaj e
  | .add e1 e2 => Nat.add (evalMaj e1) (evalMaj e2)
  | .sub e1 e2 => Nat.add (evalMaj e1) (evalMaj e2)
  | .mul e1 e2 => Nat.mul (evalMaj e1) (evalMaj e2)
  | .pow e n => Nat.pow (evalMaj e) n
  | .sparse ts => sparseMajAux ts 0

/-- Fast integer power with specialized `0, 1, 2` fast paths (for SOS squares `q^2`). -/
def intPowFast (a : Int) : Nat → Int
  | 0 => Int.ofNat 1
  | 1 => a
  | 2 => Int.mul a a
  | Nat.succ (Nat.succ k) => intPowAux (Nat.succ k) a a

/-- Lookup `idx`-th element of `List Nat` with default `0` (pure structural recursion). -/
def getNatD : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, Nat.succ i => getNatD xs i

/-- Tail-recursive Kronecker evaluation of a sparse polynomial using O(1) GMP bit-shifts. -/
def evalSparseKronAux (B : Nat) (strides : List Nat) : List (Int × List Nat) → Int → Int
  | [], acc => acc
  | (c, exps) :: ts, acc =>
    evalSparseKronAux B strides ts
      (Int.add acc (intShiftLeft c (Nat.mul B (dotSlot exps strides))))

/-- **Kronecker Packed Evaluator (`evalKronInt`):**
evaluates `e : PolyExpr` at `x_i = 2^{B · strides[i]}` using GMP bit-shifts for variables and
sparse monomials and GMP `Int.mul` for composite products. -/
def evalKronInt (B : Nat) (strides : List Nat) : PolyExpr → Int
  | .const c => c
  | .var idx => Int.ofNat (Nat.shiftLeft 1 (Nat.mul B (getNatD strides idx)))
  | .neg e => Int.neg (evalKronInt B strides e)
  | .add e1 e2 => Int.add (evalKronInt B strides e1) (evalKronInt B strides e2)
  | .sub e1 e2 => Int.sub (evalKronInt B strides e1) (evalKronInt B strides e2)
  | .mul e1 e2 => Int.mul (evalKronInt B strides e1) (evalKronInt B strides e2)
  | .pow e n => intPowFast (evalKronInt B strides e) n
  | .sparse ts => evalSparseKronAux B strides ts (Int.ofNat 0)

/-- All-ones base-`2^B` mask `ONE = ∑_{j < K} 2^{B j} = (2^{B K} - 1) / (2^B - 1)`. -/
def onesMask (B K : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul B K)) 1) (Nat.sub (Nat.shiftLeft 1 B) 1)

/-- Top-bit mask `TOP = ONE * 2^{B - 1}` testing bit `B - 1` of every base-`2^B` digit below `K`. -/
def topMask (B K : Nat) : Nat :=
  Nat.shiftLeft (onesMask B K) (Nat.sub B 1)

/-- Automatic slot bit-width heuristic for equality (`2 * maj < 2^B`). -/
def autoBitsEq (maj : Nat) : Nat :=
  Nat.add (Nat.log2 (Nat.mul 2 maj)) 2

/-- Automatic slot bit-width heuristic for sign/nonneg (`4 * maj < 2^B`, `1 ≤ B`). -/
def autoBitsSign (maj : Nat) : Nat :=
  Nat.add (Nat.log2 (Nat.mul 4 maj)) 2

/-- **Exact Multivariate Polynomial Identity Checker via Single-GMP-Integer Kronecker Packing
(`checkPolyEqKron`):**
checks `2 * (maj p + maj q) < 2^B` and `evalKronInt B strides p = evalKronInt B strides q`.
Soundness (`checkPolyEqKron_sound`): proves `p` and `q` are identical as formal polynomials in
`ℤ[X_0, ..., X_{k-1}]`, hence `∀ x : Fin k → ℝ, evalReal k p x = evalReal k q x`. -/
def checkPolyEqKron (k B : Nat) (p q : PolyExpr) : Bool :=
  band (varsInRange k p)
    (band (varsInRange k q)
      (let dims := vecMax (degBounds k p) (degBounds k q)
       let strides := mkStrides dims
       let maj := Nat.add (evalMaj p) (evalMaj q)
       band (Nat.blt (Nat.mul 2 maj) (Nat.shiftLeft 1 B))
         (intBeq (evalKronInt B strides p) (evalKronInt B strides q))))

/-- Automatic-`B` polynomial identity checker. -/
def checkPolyEqKronAuto (k : Nat) (p q : PolyExpr) : Bool :=
  let B := autoBitsEq (Nat.add (evalMaj p) (evalMaj q))
  checkPolyEqKron k B p q

/-- **Kronecker All-Coefficients-Nonneg Checker (`checkNonnegKron`):**
checks `1 ≤ B`, `4 * maj < 2^B`, `Z ≥ 0`, and `Nat.land Z.toNat TOP = 0` in ONE GMP bitmask op.
Soundness (`checkNonnegKron_sound`): proves EVERY coefficient `c_α ≥ 0` in `ℤ[X_0, ..., X_{k-1}]`,
hence `∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ evalReal k e x`. -/
def checkNonnegKron (k B : Nat) (e : PolyExpr) : Bool :=
  band (varsInRange k e)
    (band (Nat.ble 1 B)
      (let dims := degBounds k e
       let strides := mkStrides dims
       let totalSlots := prodDims dims
       let maj := evalMaj e
       band (Nat.blt (Nat.mul 4 maj) (Nat.shiftLeft 1 B))
         (match evalKronInt B strides e with
          | Int.ofNat z => Nat.beq (Nat.land z (topMask B totalSlots)) 0
          | Int.negSucc _ => false)))

/-- Automatic-`B` all-coefficients-nonneg checker. -/
def checkNonnegKronAuto (k : Nat) (e : PolyExpr) : Bool :=
  let B := autoBitsSign (evalMaj e)
  checkNonnegKron k B e

/-- **Kronecker All-Coefficients-Strictly-Positive Checker (`checkPosKron`):**
checks `Z - ONE ≥ 0` and `Nat.land (Z - ONE).toNat TOP = 0`, proving every slot coefficient `c_α ≥ 1`
for all multi-indices `α ≤ degBounds k e`. -/
def checkPosKron (k B : Nat) (e : PolyExpr) : Bool :=
  band (varsInRange k e)
    (band (Nat.ble 1 B)
      (let dims := degBounds k e
       let strides := mkStrides dims
       let totalSlots := prodDims dims
       let maj := evalMaj e
       let one := onesMask B totalSlots
       band (Nat.blt (Nat.mul 4 maj) (Nat.shiftLeft 1 B))
         (match Int.sub (evalKronInt B strides e) (Int.ofNat one) with
          | Int.ofNat z => Nat.beq (Nat.land z (topMask B totalSlots)) 0
          | Int.negSucc _ => false)))

/-- Automatic-`B` all-coefficients-strictly-positive checker. -/
def checkPosKronAuto (k : Nat) (e : PolyExpr) : Bool :=
  let B := autoBitsSign (evalMaj e)
  checkPosKron k B e

/-! ## Part (c): Barycentric Affine Triangle & Prism Bernstein + Triangle-by-Line Splitting -/

/-- Exact rational 2D point `(a, b)`. -/
structure Pt2Q where
  a : QInt
  b : QInt
  deriving Repr, DecidableEq

/-- Exact rational 2D triangle `conv(v0, v1, v2)`. -/
structure Tri2Q where
  v0 : Pt2Q
  v1 : Pt2Q
  v2 : Pt2Q
  deriving Repr, DecidableEq

/-- Exact rational affine line `ca * a + cb * b + c0 = 0`. -/
structure Line2Q where
  ca : QInt
  cb : QInt
  c0 : QInt
  deriving Repr, DecidableEq

/-- Fundamental domain triangle `{(a, b) : |a| + b ≤ 1, b ≥ 0}` with vertices `(-1, 0), (1, 0), (0, 1)`. -/
def fundTri : Tri2Q :=
  ⟨⟨⟨Int.negSucc 0, 1⟩, ⟨Int.ofNat 0, 1⟩⟩,
   ⟨⟨Int.ofNat 1, 1⟩, ⟨Int.ofNat 0, 1⟩⟩,
   ⟨⟨Int.ofNat 0, 1⟩, ⟨Int.ofNat 1, 1⟩⟩⟩

def ptValid (p : Pt2Q) : Bool := band p.a.valid p.b.valid
def triValid (T : Tri2Q) : Bool := band (ptValid T.v0) (band (ptValid T.v1) (ptValid T.v2))
def lineValid (L : Line2Q) : Bool := band L.ca.valid (band L.cb.valid L.c0.valid)

/-- Evaluate affine functional `L(p) = ca * p.a + cb * p.b + c0`. -/
def lineEvalQ (L : Line2Q) (p : Pt2Q) : QInt :=
  qAdd (qAdd (qMul L.ca p.a) (qMul L.cb p.b)) L.c0

/-- Check `L(a, b) ≥ 0` on all of triangle `T` by verifying `L(v_i) ≥ 0` at all 3 vertices. -/
def checkTriLineSignGe (L : Line2Q) (T : Tri2Q) : Bool :=
  band (lineValid L)
    (band (triValid T)
      (band (qLe QInt.zero (lineEvalQ L T.v0))
        (band (qLe QInt.zero (lineEvalQ L T.v1))
              (qLe QInt.zero (lineEvalQ L T.v2)))))

/-- Check `L(a, b) ≤ 0` on all of triangle `T` by verifying `L(v_i) ≤ 0` at all 3 vertices. -/
def checkTriLineSignLe (L : Line2Q) (T : Tri2Q) : Bool :=
  band (lineValid L)
    (band (triValid T)
      (band (qLe (lineEvalQ L T.v0) QInt.zero)
        (band (qLe (lineEvalQ L T.v1) QInt.zero)
              (qLe (lineEvalQ L T.v2) QInt.zero))))

/-- Common positive denominator `M` of the 6 vertex coordinates of `T`. -/
def triDenom (T : Tri2Q) : Nat :=
  natLcm (natLcm T.v0.a.d T.v0.b.d)
    (natLcm (natLcm T.v1.a.d T.v1.b.d) (natLcm T.v2.a.d T.v2.b.d))

/-- Integer numerator `M * q` when `q.d ∣ M`. -/
def scaleCoord (M : Nat) (q : QInt) : Int :=
  Int.mul q.n (Int.ofNat (Nat.div M q.d))

/-- Align two homogeneous expressions of degrees `d1, d2` using scale factor `S` (degree 1). -/
def alignHomog (S : PolyExpr) (d1 : Nat) (h1 : PolyExpr) (d2 : Nat) (h2 : PolyExpr)
    (comb : PolyExpr → PolyExpr → PolyExpr) : Nat × PolyExpr :=
  bsel (Nat.ble d1 d2)
    (bsel (Nat.beq d1 d2) (d1, comb h1 h2)
      (d2, comb (.mul h1 (.pow S (Nat.sub d2 d1))) h2))
    (d1, comb h1 (.mul h2 (.pow S (Nat.sub d1 d2))))

/-- Max `(a, b)` total degree `e_0 + e_1` across a sparse monomial list. -/
def sparseMaxDegAB : List (Int × List Nat) → Nat → Nat
  | [], acc => acc
  | (_, exps) :: ts, acc =>
    sparseMaxDegAB ts (Nat.max acc (Nat.add (getNatD exps 0) (getNatD exps 1)))

/-- Homogenize a sparse 2-var `(a, b)` polynomial to exact degree `D` using `Ua, Ub, S`. -/
def homogSparseTri (Ua Ub S : PolyExpr) (D : Nat) : List (Int × List Nat) → PolyExpr
  | [] => .const (Int.ofNat 0)
  | (c, exps) :: ts =>
    let ea := getNatD exps 0
    let eb := getNatD exps 1
    let rem := Nat.sub D (Nat.add ea eb)
    let term := .mul (.const c) (.mul (.pow Ua ea) (.mul (.pow Ub eb) (.pow S rem)))
    match ts with
    | [] => term
    | _ => .add term (homogSparseTri Ua Ub S D ts)

/-- Homogenize a 2-var `(a, b)` `PolyExpr` into `(deg, H(u, v))` (dehomogenized at `w = 1`). -/
def homogTriAux (Ua Ub S : PolyExpr) : PolyExpr → Nat × PolyExpr
  | .const c => (0, .const c)
  | .var 0 => (1, Ua)
  | .var 1 => (1, Ub)
  | .var _ => (0, .const (Int.ofNat 0))
  | .neg e =>
    let p := homogTriAux Ua Ub S e
    (p.1, .neg p.2)
  | .add e1 e2 =>
    let p1 := homogTriAux Ua Ub S e1
    let p2 := homogTriAux Ua Ub S e2
    alignHomog S p1.1 p1.2 p2.1 p2.2 PolyExpr.add
  | .sub e1 e2 =>
    let p1 := homogTriAux Ua Ub S e1
    let p2 := homogTriAux Ua Ub S e2
    alignHomog S p1.1 p1.2 p2.1 p2.2 PolyExpr.sub
  | .mul e1 e2 =>
    let p1 := homogTriAux Ua Ub S e1
    let p2 := homogTriAux Ua Ub S e2
    (Nat.add p1.1 p2.1, .mul p1.2 p2.2)
  | .pow e n =>
    let p := homogTriAux Ua Ub S e
    (Nat.mul p.1 n, .pow p.2 n)
  | .sparse ts =>
    let D := sparseMaxDegAB ts 0
    (D, homogSparseTri Ua Ub S D ts)

/-- Build the degree-`(D + elev)` barycentric Bernstein polynomial `H(u, v)` (at `w = 1`)
for `e(a, b)` on triangle `T`. -/
def homogTriExpr (T : Tri2Q) (elev : Nat) (e : PolyExpr) : PolyExpr :=
  let M := triDenom T
  let Ua := PolyExpr.sparse [(scaleCoord M T.v0.a, [1, 0]), (scaleCoord M T.v1.a, [0, 1]), (scaleCoord M T.v2.a, [0, 0])]
  let Ub := PolyExpr.sparse [(scaleCoord M T.v0.b, [1, 0]), (scaleCoord M T.v1.b, [0, 1]), (scaleCoord M T.v2.b, [0, 0])]
  let S  := PolyExpr.sparse [(Int.ofNat M, [1, 0]), (Int.ofNat M, [0, 1]), (Int.ofNat M, [0, 0])]
  let H  := (homogTriAux Ua Ub S e).2
  match elev with
  | 0 => H
  | _ =>
    let S1 := PolyExpr.sparse [(Int.ofNat 1, [1, 0]), (Int.ofNat 1, [0, 1]), (Int.ofNat 1, [0, 0])]
    .mul H (.pow S1 elev)

/-- **Barycentric Affine Triangle Bernstein Positivity Checker (`checkTriBernstein`):**
verifies `e(a, b) ≥ 0` on all of `conv(v0, v1, v2)` via 2-variable Kronecker all-nonneg check
on the exact homogenized Bézier polynomial (with optional degree elevation `elev`). -/
def checkTriBernstein (B elev : Nat) (T : Tri2Q) (e : PolyExpr) : Bool :=
  band (triValid T)
    (band (varsInRange 2 e)
      (checkNonnegKron 2 B (homogTriExpr T elev e)))

/-- Automatic-`B` barycentric triangle Bernstein checker. -/
def checkTriBernsteinAuto (elev : Nat) (T : Tri2Q) (e : PolyExpr) : Bool :=
  band (triValid T)
    (band (varsInRange 2 e)
      (checkNonnegKronAuto 2 (homogTriExpr T elev e)))

/-- Homogenize a sparse 3-var `(a, b, y)` polynomial for unbounded prism `T × [0, ∞)` (keeps `y` as var `2`). -/
def homogSparsePrismUnb (Ua Ub S : PolyExpr) (D : Nat) : List (Int × List Nat) → PolyExpr
  | [] => .const (Int.ofNat 0)
  | (c, exps) :: ts =>
    let ea := getNatD exps 0
    let eb := getNatD exps 1
    let ey := getNatD exps 2
    let rem := Nat.sub D (Nat.add ea eb)
    let term := .mul (.const c)
      (.mul (.pow Ua ea) (.mul (.pow Ub eb) (.mul (.pow S rem) (.pow (.var 2) ey))))
    match ts with
    | [] => term
    | _ => .add term (homogSparsePrismUnb Ua Ub S D ts)

/-- Homogenize a 3-var `(a, b, y)` `PolyExpr` on `T × [0, ∞)` into `(degAB, H(u, v, y))` (at `w = 1`). -/
def homogPrismUnbAux (Ua Ub S : PolyExpr) : PolyExpr → Nat × PolyExpr
  | .const c => (0, .const c)
  | .var 0 => (1, Ua)
  | .var 1 => (1, Ub)
  | .var 2 => (0, .var 2)
  | .var _ => (0, .const (Int.ofNat 0))
  | .neg e =>
    let p := homogPrismUnbAux Ua Ub S e
    (p.1, .neg p.2)
  | .add e1 e2 =>
    let p1 := homogPrismUnbAux Ua Ub S e1
    let p2 := homogPrismUnbAux Ua Ub S e2
    alignHomog S p1.1 p1.2 p2.1 p2.2 PolyExpr.add
  | .sub e1 e2 =>
    let p1 := homogPrismUnbAux Ua Ub S e1
    let p2 := homogPrismUnbAux Ua Ub S e2
    alignHomog S p1.1 p1.2 p2.1 p2.2 PolyExpr.sub
  | .mul e1 e2 =>
    let p1 := homogPrismUnbAux Ua Ub S e1
    let p2 := homogPrismUnbAux Ua Ub S e2
    (Nat.add p1.1 p2.1, .mul p1.2 p2.2)
  | .pow e n =>
    let p := homogPrismUnbAux Ua Ub S e
    (Nat.mul p.1 n, .pow p.2 n)
  | .sparse ts =>
    let D := sparseMaxDegAB ts 0
    (D, homogSparsePrismUnb Ua Ub S D ts)

/-- Build the 3-var `(u, v, y)` barycentric-power polynomial for `e(a, b, y)` on `T × [0, ∞)`. -/
def homogPrismNonnegExpr (T : Tri2Q) (elev : Nat) (e : PolyExpr) : PolyExpr :=
  let M := triDenom T
  let Ua := PolyExpr.sparse [(scaleCoord M T.v0.a, [1, 0, 0]), (scaleCoord M T.v1.a, [0, 1, 0]), (scaleCoord M T.v2.a, [0, 0, 0])]
  let Ub := PolyExpr.sparse [(scaleCoord M T.v0.b, [1, 0, 0]), (scaleCoord M T.v1.b, [0, 1, 0]), (scaleCoord M T.v2.b, [0, 0, 0])]
  let S  := PolyExpr.sparse [(Int.ofNat M, [1, 0, 0]), (Int.ofNat M, [0, 1, 0]), (Int.ofNat M, [0, 0, 0])]
  let H  := (homogPrismUnbAux Ua Ub S e).2
  match elev with
  | 0 => H
  | _ =>
    let S1 := PolyExpr.sparse [(Int.ofNat 1, [1, 0, 0]), (Int.ofNat 1, [0, 1, 0]), (Int.ofNat 1, [0, 0, 0])]
    .mul H (.pow S1 elev)

/-- **Unbounded Triangular Prism Positivity Checker (`checkPrismNonneg`):**
verifies `e(a, b, y) ≥ 0` for all `(a, b) ∈ T` and all `y ≥ 0` via 3-variable Kronecker check. -/
def checkPrismNonneg (B elev : Nat) (T : Tri2Q) (e : PolyExpr) : Bool :=
  band (triValid T)
    (band (varsInRange 3 e)
      (checkNonnegKron 3 B (homogPrismNonnegExpr T elev e)))

/-- Automatic-`B` unbounded prism positivity checker. -/
def checkPrismNonnegAuto (elev : Nat) (T : Tri2Q) (e : PolyExpr) : Bool :=
  band (triValid T)
    (band (varsInRange 3 e)
      (checkNonnegKronAuto 3 (homogPrismNonnegExpr T elev e)))

/-- Max `y`-degree `e_2` across a sparse monomial list. -/
def sparseMaxDegY : List (Int × List Nat) → Nat → Nat
  | [], acc => acc
  | (_, exps) :: ts, acc => sparseMaxDegY ts (Nat.max acc (getNatD exps 2))

/-- Align two bi-homogeneous expressions of bi-degrees `(da1, dy1)` and `(da2, dy2)`. -/
def alignBiHomog (Sab Sy : PolyExpr) (da1 dy1 : Nat) (h1 : PolyExpr)
    (da2 dy2 : Nat) (h2 : PolyExpr) (comb : PolyExpr → PolyExpr → PolyExpr) :
    Nat × Nat × PolyExpr :=
  let da := Nat.max da1 da2
  let dy := Nat.max dy1 dy2
  let h1a := bsel (Nat.beq da1 da) h1 (.mul h1 (.pow Sab (Nat.sub da da1)))
  let h1b := bsel (Nat.beq dy1 dy) h1a (.mul h1a (.pow Sy (Nat.sub dy dy1)))
  let h2a := bsel (Nat.beq da2 da) h2 (.mul h2 (.pow Sab (Nat.sub da da2)))
  let h2b := bsel (Nat.beq dy2 dy) h2a (.mul h2a (.pow Sy (Nat.sub dy dy2)))
  (da, dy, comb h1b h2b)

/-- Bi-homogenize a sparse 3-var `(a, b, y)` polynomial for compact prism `T × [yLo, yHi]`. -/
def homogSparsePrism (Ua Ub Sab Uy Sy : PolyExpr) (Dab Dy : Nat) : List (Int × List Nat) → PolyExpr
  | [] => .const (Int.ofNat 0)
  | (c, exps) :: ts =>
    let ea := getNatD exps 0
    let eb := getNatD exps 1
    let ey := getNatD exps 2
    let remAB := Nat.sub Dab (Nat.add ea eb)
    let remY := Nat.sub Dy ey
    let term := .mul (.const c)
      (.mul (.pow Ua ea) (.mul (.pow Ub eb) (.mul (.pow Sab remAB)
        (.mul (.pow Uy ey) (.pow Sy remY)))))
    match ts with
    | [] => term
    | _ => .add term (homogSparsePrism Ua Ub Sab Uy Sy Dab Dy ts)

/-- Bi-homogenize a 3-var `(a, b, y)` `PolyExpr` into `(dab, dy, H(u, v, t))` (at `w = 1, s = 1`). -/
def homogPrismAux (Ua Ub Sab Uy Sy : PolyExpr) : PolyExpr → Nat × Nat × PolyExpr
  | .const c => (0, 0, .const c)
  | .var 0 => (1, 0, Ua)
  | .var 1 => (1, 0, Ub)
  | .var 2 => (0, 1, Uy)
  | .var _ => (0, 0, .const (Int.ofNat 0))
  | .neg e =>
    let p := homogPrismAux Ua Ub Sab Uy Sy e
    (p.1, p.2.1, .neg p.2.2)
  | .add e1 e2 =>
    let p1 := homogPrismAux Ua Ub Sab Uy Sy e1
    let p2 := homogPrismAux Ua Ub Sab Uy Sy e2
    alignBiHomog Sab Sy p1.1 p1.2.1 p1.2.2 p2.1 p2.2.1 p2.2.2 PolyExpr.add
  | .sub e1 e2 =>
    let p1 := homogPrismAux Ua Ub Sab Uy Sy e1
    let p2 := homogPrismAux Ua Ub Sab Uy Sy e2
    alignBiHomog Sab Sy p1.1 p1.2.1 p1.2.2 p2.1 p2.2.1 p2.2.2 PolyExpr.sub
  | .mul e1 e2 =>
    let p1 := homogPrismAux Ua Ub Sab Uy Sy e1
    let p2 := homogPrismAux Ua Ub Sab Uy Sy e2
    (Nat.add p1.1 p2.1, Nat.add p1.2.1 p2.2.1, .mul p1.2.2 p2.2.2)
  | .pow e n =>
    let p := homogPrismAux Ua Ub Sab Uy Sy e
    (Nat.mul p.1 n, Nat.mul p.2.1 n, .pow p.2.2 n)
  | .sparse ts =>
    let Dab := sparseMaxDegAB ts 0
    let Dy := sparseMaxDegY ts 0
    (Dab, Dy, homogSparsePrism Ua Ub Sab Uy Sy Dab Dy ts)

/-- Build the 3-var `(u, v, t)` bi-homogeneous Bernstein polynomial (at `w = 1, s = 1`) for
`e(a, b, y)` on compact prism `T × [yLo, yHi]`. -/
def homogPrismExpr (T : Tri2Q) (yLo yHi : QInt) (elevAB elevY : Nat) (e : PolyExpr) : PolyExpr :=
  let Mab := triDenom T
  let My := natLcm yLo.d yHi.d
  let Ua  := PolyExpr.sparse [(scaleCoord Mab T.v0.a, [1, 0, 0]), (scaleCoord Mab T.v1.a, [0, 1, 0]), (scaleCoord Mab T.v2.a, [0, 0, 0])]
  let Ub  := PolyExpr.sparse [(scaleCoord Mab T.v0.b, [1, 0, 0]), (scaleCoord Mab T.v1.b, [0, 1, 0]), (scaleCoord Mab T.v2.b, [0, 0, 0])]
  let Sab := PolyExpr.sparse [(Int.ofNat Mab, [1, 0, 0]), (Int.ofNat Mab, [0, 1, 0]), (Int.ofNat Mab, [0, 0, 0])]
  let Uy  := PolyExpr.sparse [(scaleCoord My yLo, [0, 0, 0]), (scaleCoord My yHi, [0, 0, 1])]
  let Sy  := PolyExpr.sparse [(Int.ofNat My, [0, 0, 0]), (Int.ofNat My, [0, 0, 1])]
  let H0  := (homogPrismAux Ua Ub Sab Uy Sy e).2.2
  let H1  := match elevAB with
    | 0 => H0
    | _ =>
      let S1ab := PolyExpr.sparse [(Int.ofNat 1, [1, 0, 0]), (Int.ofNat 1, [0, 1, 0]), (Int.ofNat 1, [0, 0, 0])]
      .mul H0 (.pow S1ab elevAB)
  match elevY with
  | 0 => H1
  | _ =>
    let S1y := PolyExpr.sparse [(Int.ofNat 1, [0, 0, 0]), (Int.ofNat 1, [0, 0, 1])]
    .mul H1 (.pow S1y elevY)

/-- **Compact Triangular Prism Bernstein Positivity Checker (`checkPrismBernstein`):**
verifies `e(a, b, y) ≥ 0` on `conv(v0, v1, v2) × [yLo, yHi]` via 3-variable Kronecker check
(zero boundary loss on `w = 0` or `y = yHi`). -/
def checkPrismBernstein (B elevAB elevY : Nat) (T : Tri2Q) (yLo yHi : QInt) (e : PolyExpr) : Bool :=
  band (triValid T)
    (band (qLe yLo yHi)
      (band (varsInRange 3 e)
        (checkNonnegKron 3 B (homogPrismExpr T yLo yHi elevAB elevY e))))

/-- Automatic-`B` compact prism Bernstein checker. -/
def checkPrismBernsteinAuto (elevAB elevY : Nat) (T : Tri2Q) (yLo yHi : QInt) (e : PolyExpr) : Bool :=
  band (triValid T)
    (band (qLe yLo yHi)
      (band (varsInRange 3 e)
        (checkNonnegKronAuto 3 (homogPrismExpr T yLo yHi elevAB elevY e))))

/-! ### Triangle Subdivision & Triangle-by-Line Splitting Trees -/

/-- Edge selector for a triangle `Δ(v0, v1, v2)`. -/
inductive EdgeIdx
  | e01
  | e12
  | e20
  deriving Repr, DecidableEq

/-- Recursive triangle subdivision & exact line-cutting tree (zero convex-hull machinery needed!).
Every internal node partitions `Δ(v0, v1, v2)` into 2, 3, or 4 exact rational sub-triangles:
* `splitEdge edge t lo hi`: cuts edge at `(1 - t) v_a + t v_b` (`0 ≤ t ≤ 1`, e.g. `t = 1/2` midpoint).
* `splitMid4 t0 t1 t2 tMid`: 4-way congruent midpoint subdivision.
* `splitLine2 line t1 t2`: exact 2-triangle cut by `line = 0` when 1 vertex lies on `line` and 2 on opposite sides.
* `splitLine3 line tAlone tQuad1 tQuad2`: exact 3-triangle cut by `line = 0` (1 triangle on the lone-vertex side
  + 2 triangles triangulating the quadrilateral on the opposite side). -/
inductive TriTree (α : Type)
  | leaf (payload : α)
  | splitEdge (edge : EdgeIdx) (t : QInt) (tLo tHi : TriTree α)
  | splitMid4 (t0 t1 t2 tMid : TriTree α)
  | splitLine2 (line : Line2Q) (t1 t2 : TriTree α)
  | splitLine3 (line : Line2Q) (tAlone tQuad1 tQuad2 : TriTree α)
  deriving Repr

/-- Midpoint of two rational points (reduced). -/
def midPtQ (p q : Pt2Q) : Pt2Q :=
  ⟨qMid p.a q.a, qMid p.b q.b⟩

/-- Convex interpolation `(1 - t) p + t q` (reduced). -/
def interpEdgePt (p q : Pt2Q) (t : QInt) : Pt2Q :=
  let omt := qSubN QInt.one t
  ⟨qAddN (qMulN omt p.a) (qMulN t q.a), qAddN (qMulN omt p.b) (qMulN t q.b)⟩

/-- Exact rational intersection `(sq * p - sp * q) / (sq - sp)` of line `L = 0` with segment `pq`. -/
def interpLinePt (p q : Pt2Q) (sp sq : QInt) : Pt2Q :=
  let den := qSubN sq sp
  ⟨qDivN (qSubN (qMulN sq p.a) (qMulN sp q.a)) den,
   qDivN (qSubN (qMulN sq p.b) (qMulN sp q.b)) den⟩

/-- Check whether `x` and `y` have strictly opposite signs. -/
def oppSigns (x y : QInt) : Bool :=
  bor (band (qLt x QInt.zero) (qLt QInt.zero y))
      (band (qLt QInt.zero x) (qLt y QInt.zero))

/-- Pure-`Init` checker for a `TriTree`: verifies all split conditions, computes exact child
triangles, and checks `leafOK` at every leaf triangle. -/
def checkTriTree {α : Type} (leafOK : Tri2Q → α → Bool) : Tri2Q → TriTree α → Bool
  | T, .leaf payload => band (triValid T) (leafOK T payload)
  | T, .splitEdge edge t tLo tHi =>
    band (triValid T)
      (band (band (qLe QInt.zero t) (qLe t QInt.one))
        (match edge with
         | .e01 =>
           let m := interpEdgePt T.v0 T.v1 t
           band (checkTriTree leafOK ⟨T.v0, m, T.v2⟩ tLo)
                (checkTriTree leafOK ⟨m, T.v1, T.v2⟩ tHi)
         | .e12 =>
           let m := interpEdgePt T.v1 T.v2 t
           band (checkTriTree leafOK ⟨T.v0, T.v1, m⟩ tLo)
                (checkTriTree leafOK ⟨T.v0, m, T.v2⟩ tHi)
         | .e20 =>
           let m := interpEdgePt T.v2 T.v0 t
           band (checkTriTree leafOK ⟨T.v1, T.v2, m⟩ tLo)
                (checkTriTree leafOK ⟨T.v1, m, T.v0⟩ tHi)))
  | T, .splitMid4 t0 t1 t2 tMid =>
    band (triValid T)
      (let m01 := midPtQ T.v0 T.v1
       let m12 := midPtQ T.v1 T.v2
       let m20 := midPtQ T.v2 T.v0
       band (checkTriTree leafOK ⟨T.v0, m01, m20⟩ t0)
         (band (checkTriTree leafOK ⟨T.v1, m12, m01⟩ t1)
           (band (checkTriTree leafOK ⟨T.v2, m20, m12⟩ t2)
                 (checkTriTree leafOK ⟨m01, m12, m20⟩ tMid))))
  | T, .splitLine2 L t1 t2 =>
    band (triValid T)
      (band (lineValid L)
        (let s0 := lineEvalQ L T.v0
         let s1 := lineEvalQ L T.v1
         let s2 := lineEvalQ L T.v2
         bsel (band (qEq s0 QInt.zero) (oppSigns s1 s2))
           (let m := interpLinePt T.v1 T.v2 s1 s2
            band (checkTriTree leafOK ⟨T.v0, T.v1, m⟩ t1)
                 (checkTriTree leafOK ⟨T.v0, m, T.v2⟩ t2))
           (bsel (band (qEq s1 QInt.zero) (oppSigns s2 s0))
             (let m := interpLinePt T.v2 T.v0 s2 s0
              band (checkTriTree leafOK ⟨T.v1, T.v2, m⟩ t1)
                   (checkTriTree leafOK ⟨T.v1, m, T.v0⟩ t2))
             (bsel (band (qEq s2 QInt.zero) (oppSigns s0 s1))
               (let m := interpLinePt T.v0 T.v1 s0 s1
                band (checkTriTree leafOK ⟨T.v2, T.v0, m⟩ t1)
                     (checkTriTree leafOK ⟨T.v2, m, T.v1⟩ t2))
               false))))
  | T, .splitLine3 L tAlone tQuad1 tQuad2 =>
    band (triValid T)
      (band (lineValid L)
        (let s0 := lineEvalQ L T.v0
         let s1 := lineEvalQ L T.v1
         let s2 := lineEvalQ L T.v2
         bsel (band (oppSigns s0 s1) (oppSigns s0 s2))
           (let m1 := interpLinePt T.v0 T.v1 s0 s1
            let m2 := interpLinePt T.v0 T.v2 s0 s2
            band (checkTriTree leafOK ⟨T.v0, m1, m2⟩ tAlone)
              (band (checkTriTree leafOK ⟨m1, T.v1, T.v2⟩ tQuad1)
                    (checkTriTree leafOK ⟨m1, T.v2, m2⟩ tQuad2)))
           (bsel (band (oppSigns s1 s2) (oppSigns s1 s0))
             (let m1 := interpLinePt T.v1 T.v2 s1 s2
              let m2 := interpLinePt T.v1 T.v0 s1 s0
              band (checkTriTree leafOK ⟨T.v1, m1, m2⟩ tAlone)
                (band (checkTriTree leafOK ⟨m1, T.v2, T.v0⟩ tQuad1)
                      (checkTriTree leafOK ⟨m1, T.v0, m2⟩ tQuad2)))
             (bsel (band (oppSigns s2 s0) (oppSigns s2 s1))
               (let m1 := interpLinePt T.v2 T.v0 s2 s0
                let m2 := interpLinePt T.v2 T.v1 s2 s1
                band (checkTriTree leafOK ⟨T.v2, m1, m2⟩ tAlone)
                  (band (checkTriTree leafOK ⟨m1, T.v0, T.v1⟩ tQuad1)
                        (checkTriTree leafOK ⟨m1, T.v1, m2⟩ tQuad2)))
               false))))

/-! ## Part (d): Putinar / Preordering SOS Positivity on Semialgebraic Sets -/

/-- A Gram-matrix SOS witness `v(x)^T Q v(x)` certified PSD via `sQ * Q = L * diag(ds) * L^T`. -/
structure GramSOSCert where
  basis : List PolyExpr
  Q : List (List Int)
  sQ : Nat
  L : List (List Int)
  ds : List Int
  deriving Repr

/-- One term `(∏_{j ∈ gIdxs} g_j(x)) * (v(x)^T Q v(x))` of a Putinar/preordering certificate. -/
structure PutinarTerm where
  gIdxs : List Nat
  gram : GramSOSCert
  deriving Repr

/-- Complete Putinar/preordering SOS certificate for `d0 * P(x) = ∑_t (∏ g_j) * (v_t^T Q_t v_t)`.
Set `B = 0` for automatic Kronecker bit-width selection, or explicit `B ≥ 1`. -/
structure PutinarCert where
  d0 : Nat
  B : Nat
  terms : List PutinarTerm
  deriving Repr

/-- Lookup `idx`-th element of `List PolyExpr` with default `const 0`. -/
def getExprD : List PolyExpr → Nat → PolyExpr
  | [], _ => .const (Int.ofNat 0)
  | e :: _, 0 => e
  | _ :: es, Nat.succ i => getExprD es i

/-- Check that every index in `idxs` is `< bound`. -/
def allLt (bound : Nat) : List Nat → Bool
  | [] => true
  | i :: is => band (Nat.blt i bound) (allLt bound is)

/-- Product `∏_{j ∈ idxs} gs[j]` as a `PolyExpr` (`[]` gives `const 1`). -/
def prodConstraints (gs : List PolyExpr) : List Nat → PolyExpr
  | [] => .const (Int.ofNat 1)
  | [j] => getExprD gs j
  | j :: js => .mul (getExprD gs j) (prodConstraints gs js)

/-- Build `∑_j q_j * v_j` for one row `qRow` and basis `vs`. -/
def linFormExpr : List Int → List PolyExpr → PolyExpr
  | [], _ => .const (Int.ofNat 0)
  | _, [] => .const (Int.ofNat 0)
  | [q], v :: _ => .mul (.const q) v
  | q :: qs, v :: vs => .add (.mul (.const q) v) (linFormExpr qs vs)

/-- Build the quadratic form `v^T Q v = ∑_i v_i * (∑_j Q_{i,j} v_j)` as a `PolyExpr`. -/
def quadFormExprAux (vsAll : List PolyExpr) : List (List Int) → List PolyExpr → PolyExpr
  | [], _ => .const (Int.ofNat 0)
  | _, [] => .const (Int.ofNat 0)
  | [qRow], v :: _ => .mul v (linFormExpr qRow vsAll)
  | qRow :: qRows, v :: vs =>
    .add (.mul v (linFormExpr qRow vsAll)) (quadFormExprAux vsAll qRows vs)

def quadFormExpr (Q : List (List Int)) (vs : List PolyExpr) : PolyExpr :=
  quadFormExprAux vs Q vs

/-- Check all Gram-matrix `LDL^T` certificates and index bounds in a Putinar term list. -/
def checkPutinarTerms (gsLen : Nat) : List PutinarTerm → Bool
  | [] => true
  | t :: ts =>
    band (allLt gsLen t.gIdxs)
      (band (Nat.beq t.gram.basis.length t.gram.L.length)
        (band (checkLDLt t.gram.sQ t.gram.Q t.gram.L t.gram.ds)
              (checkPutinarTerms gsLen ts)))

/-- Build the RHS polynomial `∑_t (∏_{j ∈ t.gIdxs} g_j) * (v_t^T Q_t v_t)`. -/
def buildPutinarRHS (gs : List PolyExpr) : List PutinarTerm → PolyExpr
  | [] => .const (Int.ofNat 0)
  | [t] => .mul (prodConstraints gs t.gIdxs) (quadFormExpr t.gram.Q t.gram.basis)
  | t :: ts =>
    .add (.mul (prodConstraints gs t.gIdxs) (quadFormExpr t.gram.Q t.gram.basis))
         (buildPutinarRHS gs ts)

/-- **Putinar / Preordering Gram-SOS Positivity Checker (`checkPutinarSOS`):**
combines `checkLDLt` (verifying every Gram matrix `Q_t` is PSD via `LDL^T`) and `checkPolyEqKron`
(verifying `d0 * P(x) = ∑_t (∏_{j ∈ idxs_t} g_j(x)) * (v_t(x)^T Q_t v_t(x))`), proving
`∀ x ∈ {x : ∀ g ∈ gs, g(x) ≥ 0}, P(x) ≥ 0`. -/
def checkPutinarSOS (k : Nat) (P : PolyExpr) (gs : List PolyExpr) (cert : PutinarCert) : Bool :=
  band (Nat.blt 0 cert.d0)
    (band (checkPutinarTerms gs.length cert.terms)
      (let lhs := PolyExpr.mul (.const (Int.ofNat cert.d0)) P
       let rhs := buildPutinarRHS gs cert.terms
       bsel (Nat.beq cert.B 0)
         (checkPolyEqKronAuto k lhs rhs)
         (checkPolyEqKron k cert.B lhs rhs)))

/-- Factored weighted-SOS term `(∏_{j ∈ gIdxs} g_j) * (∑ (d, q) ∈ squares, d * q^2)` (`d ≥ 0`).
Directly encodes the `LDL^T`-factored form `∑_r d_r * (L^T v)_r^2` without materializing `Q`,
giving an `O(m)` speedup in Kronecker evaluation! -/
structure WeightedSOSTerm where
  gIdxs : List Nat
  squares : List (Int × PolyExpr)
  deriving Repr

/-- Complete factored Putinar SOS certificate. -/
structure FactoredPutinarCert where
  d0 : Nat
  B : Nat
  terms : List WeightedSOSTerm
  deriving Repr

/-- Check all weights `d ≥ 0` in a list of weighted squares. -/
def checkSquaresNonneg : List (Int × PolyExpr) → Bool
  | [] => true
  | (d, _) :: ss => band (intBle (Int.ofNat 0) d) (checkSquaresNonneg ss)

/-- Build `∑ (d, q) ∈ squares, d * q^2` as a `PolyExpr`. -/
def buildSquaresExpr : List (Int × PolyExpr) → PolyExpr
  | [] => .const (Int.ofNat 0)
  | [(d, q)] => .mul (.const d) (.pow q 2)
  | (d, q) :: ss => .add (.mul (.const d) (.pow q 2)) (buildSquaresExpr ss)

/-- Check all factored terms have valid constraint indices and nonnegative weights. -/
def checkFactoredTerms (gsLen : Nat) : List WeightedSOSTerm → Bool
  | [] => true
  | t :: ts =>
    band (allLt gsLen t.gIdxs)
      (band (checkSquaresNonneg t.squares)
            (checkFactoredTerms gsLen ts))

/-- Build RHS `∑_t (∏ g_j) * (∑ d_r * q_r^2)` for factored Putinar SOS. -/
def buildFactoredRHS (gs : List PolyExpr) : List WeightedSOSTerm → PolyExpr
  | [] => .const (Int.ofNat 0)
  | [t] => .mul (prodConstraints gs t.gIdxs) (buildSquaresExpr t.squares)
  | t :: ts =>
    .add (.mul (prodConstraints gs t.gIdxs) (buildSquaresExpr t.squares))
         (buildFactoredRHS gs ts)

/-- **Factored Putinar SOS Positivity Checker (`checkPutinarFactoredSOS`):**
verifies `d0 * P(x) = ∑_t (∏_{j ∈ idxs_t} g_j(x)) * (∑_r d_{t,r} * q_{t,r}(x)^2)` (`0 < d0`,
`d_{t,r} ≥ 0`) in a single Kronecker evaluation. -/
def checkPutinarFactoredSOS (k : Nat) (P : PolyExpr) (gs : List PolyExpr)
    (cert : FactoredPutinarCert) : Bool :=
  band (Nat.blt 0 cert.d0)
    (band (checkFactoredTerms gs.length cert.terms)
      (let lhs := PolyExpr.mul (.const (Int.ofNat cert.d0)) P
       let rhs := buildFactoredRHS gs cert.terms
       bsel (Nat.beq cert.B 0)
         (checkPolyEqKronAuto k lhs rhs)
         (checkPolyEqKron k cert.B lhs rhs)))

end YuQ9.Cert


