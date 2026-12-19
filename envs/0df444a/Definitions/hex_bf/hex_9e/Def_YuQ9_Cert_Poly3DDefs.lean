-- Prove2me | Definitions.hex_bf.hex_9e.Def_YuQ9_Cert_Poly3DDefs
-- name    : YuQ9_Cert_Poly3DDefs
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T13:05:11.648141+00:00
-- url     : https://prove2.me/theorems/bf9e80c2-2643-54b7-b420-c17185409889
-- title:
--   YuQ9.Cert.Poly3DDefs: verbatim lift of upstream YuQ9/Cert/Poly3DDefs.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/Poly3DDefs.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 28 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Definitions.hex_0a.hex_3d.Def_OAIQ852BL006

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-!
# `YuQ9.Cert.Poly3DDefs`: Pure-`Init` Data Structures for 3D Separable Affine Positivity Certificates

Pure Lean 4 core (**ZERO Mathlib imports**) so every computational certificate checked via
`decide +kernel` runs at full GMP speed without loading Mathlib `.olean`s.

Certifies pointwise nonnegativity on `T₀ × [0, ∞)` where
`T₀ = { (a, b) ∈ ℝ² : |a| + b ≤ 1, 0 ≤ b } = conv((-1, 0), (1, 0), (0, 1))`
of separable affine-coupled functions:
`P(a, b, y) = F(a, b) + a · A(y) + b · B(y) + C(y)`
`            + ∑_h w_h · max(0, L_h(a, b))`
`            + ∑_q w_q · max(0, y - t_q)^3`
`            - ∑_r w_r · √(R_r(a, b))`
with `deg_ab(F) ≤ 8`, `deg_y(A) ≤ 5`, `deg_y(B) ≤ 4`, `deg_y(C) ≤ 12`.

Key speed features (matching Track B1 `SOS_3D_BENCHMARK.md`):
* `Ctx2D`: precomputed Kronecker packing context (`B = 160`, `9 × 9 = 81` 2D homogeneous
  barycentric slots per GMP `Int`, `TOP` sign-bit mask).
* `Vec13`: flat 13-slot `Int` structure (zero `Array` overhead in kernel reduction).
* Base-`2^W` packed integer square vectors (`Q0Sq`, `QsSq`, `Q2DSq`) for compact Lean ASTs
  (1 `Nat` literal per square instead of 25 AST nodes).
* Binary `SplitTree` (`cutLine`, `cutY`, `triNode`) + triangle subtree `TriTree`
  (`triCutY`, `triBisect`, `triLeafBern`, `triLeafSOS`).
-/

namespace YuQ9.Cert.Poly3D

/-! ## Exact Rational & Integer Geometry Primitives -/

/-- Exact rational `num / den` (kernel checks `0 < den`). -/
structure RatQ where
  num : Int
  den : Nat
  deriving Repr, DecidableEq

/-- Integer affine line `L(a, b) = c0 + ca · a + cb · b`. -/
structure LineI where
  c0 : Int
  ca : Int
  cb : Int
  deriving Repr, DecidableEq

/-- Exact rational triangle `conv((a0/den, b0/den), (a1/den, b1/den), (a2/den, b2/den))`
with shared positive denominator `den > 0`. -/
structure TriI where
  a0  : Int
  b0  : Int
  a1  : Int
  b1  : Int
  a2  : Int
  b2  : Int
  den : Nat
  deriving Repr, DecidableEq

/-! ## Separable Affine-Coupled Function Specification -/

/-- Linear hinge term `(wNum / wDen) · max(0, L(a, b))` with `wNum ≥ 0`, `wDen > 0`. -/
structure HingeSpec where
  line : LineI
  wNum : Nat
  wDen : Nat
  deriving Repr, DecidableEq

/-- Cubic `ep3` hinge term `(wNum / wDen) · max(0, y - t)^3` with `wNum ≥ 0`, `wDen > 0`. -/
structure Ep3Spec where
  t    : RatQ
  wNum : Nat
  wDen : Nat
  deriving Repr, DecidableEq

/-- Radical `rhc` term `-(wNum / wDen) · √(L(a, b) / rDen)` with `wNum ≥ 0`, `wDen > 0`, `rDen > 0`. -/
structure RhcSpec where
  line : LineI
  rDen : Nat
  wNum : Nat
  wDen : Nat
  deriving Repr, DecidableEq

/-- Full exact separable affine-coupled specification on `T₀ × [0, ∞)` with cutoff `K`.
* `fTerms`: sparse `(ia, ib, coeff)` with `ia + ib ≤ 8`
* `aTerms`: sparse `(iy, coeff)` with `iy ≤ 5`
* `bTerms`: sparse `(iy, coeff)` with `iy ≤ 4`
* `cTerms`: sparse `(iy, coeff)` with `iy ≤ 12`
All polynomial terms share positive common denominator `denP > 0`. -/
structure Poly3DSpec where
  denP   : Nat
  fTerms : List (Nat × Nat × Int)
  aTerms : List (Nat × Int)
  bTerms : List (Nat × Int)
  cTerms : List (Nat × Int)
  hinges : List HingeSpec
  ep3s   : List Ep3Spec
  rhcs   : List RhcSpec
  K      : RatQ
  deriving Repr, DecidableEq

/-! ## Kronecker 2D Packing Context & Flat `Vec13` -/

/-- Precomputed 2D Kronecker packing context for degree-8 homogeneous `(u, v, w)` polynomials
packed at `(u, v, w) = (1, 2^B, 2^(9B))` into `9 × 9 = 81` base-`2^B` slots. -/
structure Ctx2D where
  B    : Nat
  B9   : Nat    -- 9 * B
  Xnat : Nat    -- 2^B
  TOP  : Nat    -- ((2^(81*B) - 1) / (2^B - 1)) * 2^(B - 1)
  deriving Repr, DecidableEq

/-- Flat 13-element `Int` vector for `s^0..s^12` or homogeneous `(t, sp)` degree-12 slices.
Avoids `Array.get!` kernel overhead completely. -/
structure Vec13 where
  v0  : Int
  v1  : Int
  v2  : Int
  v3  : Int
  v4  : Int
  v5  : Int
  v6  : Int
  v7  : Int
  v8  : Int
  v9  : Int
  v10 : Int
  v11 : Int
  v12 : Int
  deriving Repr, DecidableEq

/-- Flat 2D polynomial of total degree `≤ 8` in `(v, w)`, stored as 9 rows `r0..r8` where
`r_iw` holds the univariate polynomial in `v` multiplying `w^iw` (length `≤ 9 - iw`). -/
abbrev Poly2DInt := List (List Int)

/-- Univariate integer polynomial in `s` or `y`, lowest degree first `[c0, c1, ...]`. -/
abbrev Poly1DInt := List Int

/-! ## Packed 5-Block Putinar/SOS Square Descriptors -/

/-- One weighted square in block `Q₀` (multiplier `1`, 25 basis monomials in `(v, w, s)`),
packed as biased `pBits`-bit lanes in `packed` with weight `d : Nat`.
Basis ordering (exact match to `sos3d_exact_sos.ExactSOS3DEngine.b0`):
* lanes `0..14`: 2D deg `≤ 4` in `(v, w)`:
  `(0,0), (0,1), (1,0), (0,2), (1,1), (2,0), (0,3), (1,2), (2,1), (3,0),`
  `(0,4), (1,3), (2,2), (3,1), (4,0)`
* lanes `15..20`: `s^1, s^2, s^3, s^4, s^5, s^6`
* lanes `21..24`: `v·s, w·s, v·s^2, w·s^2`. -/
structure Q0Sq where
  d      : Nat
  packed : Nat
  deriving Repr, DecidableEq

/-- One weighted square in block `Q_s` (multiplier `1 - s^2`, 13 basis monomials in `(v, w, s)`),
packed as biased `pBits`-bit lanes in `packed` with weight `d : Nat`.
Basis ordering (exact match to `sos3d_exact_sos.ExactSOS3DEngine.bs`):
* lanes `0..5`: `(0,0), (1,0), (0,1), (2,0), (1,1), (0,2)`
* lanes `6..10`: `s^1, s^2, s^3, s^4, s^5`
* lanes `11..12`: `v·s, w·s`. -/
structure QsSq where
  d      : Nat
  packed : Nat
  deriving Repr, DecidableEq

/-- One weighted square in block `Q_{uv}`, `Q_{vw}`, or `Q_{wu}` (pure 2D deg `≤ 3`, 10 monomials),
packed as biased `pBits`-bit lanes in `packed` with weight `d : Nat`.
Basis ordering (exact match to `sos3d_exact_sos.ExactSOS3DEngine.buv`):
* lanes `0..9`: `(0,0), (0,1), (1,0), (0,2), (1,1), (2,0), (0,3), (1,2), (2,1), (3,0)`. -/
structure Q2DSq where
  d      : Nat
  packed : Nat
  deriving Repr, DecidableEq

/-! ## Leaf Certificates, Triangle Subtrees, and Binary `SplitTree` -/

/-- Exact rational minorant weights for hinges, `ep3` cubics, and `rhc` radicals on a triangle node:
* `thetaDen > 0`: shared denominator for `thetaH` and `thetaE` (`0 ≤ th ≤ thetaDen`)
* `thetaH`: one numerator per hinge in `spec.hinges`
* `thetaE`: one numerator per `ep3` in `spec.ep3s`
* `rhcS`: one tangent point `s_r ≥ 0` per `rhc` in `spec.rhcs` (`s_r = 0` drops when `R ≤ 0`). -/
structure LeafMinorant where
  thetaDen : Nat
  thetaH   : List Nat
  thetaE   : List Nat
  rhcS     : List RatQ
  deriving Repr, DecidableEq

/-- 0-split 3D homogeneous barycentric Bernstein certificate after outward `2^(-truncBits)` truncation. -/
structure BernCert where
  truncBits : Nat
  ctxBits   : Nat
  deriving Repr, DecidableEq

/-- 5-block Newton-polytope 3D Putinar/SOS certificate on `P_trunc` (`2^(-truncBits)` outward truncation):
certifies `2^dShift · P_trunc - SOS(q0, qs, quv, qvw, qwu)` has all homogeneous 3D Bernstein
coefficients `≥ 0` at Kronecker slot width `ctxBits`. -/
structure SOSCert where
  truncBits : Nat
  ctxBits   : Nat
  dShift    : Nat
  pBits     : Nat
  q0        : List Q0Sq
  qs        : List QsSq
  quv       : List Q2DSq
  qvw       : List Q2DSq
  qwu       : List Q2DSq
  deriving Repr, DecidableEq

/-- Triangle-level subdivision tree under a fixed `LeafMinorant`:
* `triCutY ym lo hi`: splits `[ya, yb]` at `ym` (`ya ≤ ym ≤ yb`)
* `triBisect edge l r`: bisects edge `0` (`v0-v1`), `1` (`v1-v2`), or `2` (`v2-v0`) at exact midpoint
* `triLeafBern cert`: certifies current sub-triangle × `[ya, yb]` by 3D homogeneous Bernstein
* `triLeafSOS cert`: certifies current sub-triangle × `[ya, yb]` by 5-block 3D Putinar/SOS. -/
inductive TriTree where
  | triCutY     (ym : RatQ) (lo hi : TriTree)
  | triBisect   (edge : Nat) (l r : TriTree)
  | triLeafBern (cert : BernCert)
  | triLeafSOS  (cert : SOSCert)
  deriving Repr, DecidableEq

/-- Binary space partition tree on `T₀ × [ya, yb]`:
* `cutLine L pos neg`: splits by half-plane `L(a, b) ≥ 0` (`pos`) vs `-L(a, b) ≥ 0` (`neg`)
* `cutY t lo hi`: splits `[ya, yb]` into `[ya, t]` and `[t, yb]` (`ya ≤ t ≤ yb`)
* `triNode tri i0 i1 i2 minor sub`: certifies that `tri` contains the active H-rep region (via
  inward edge witness indices `i0, i1, i2` into the ancestor half-plane stack `H`), applies
  `minor`, and verifies `sub` on `tri × [ya, yb]`. -/
inductive SplitTree where
  | cutLine (L : LineI) (pos neg : SplitTree)
  | cutY    (t : RatQ) (lo hi : SplitTree)
  | triNode (tri : TriI) (i0 i1 i2 : Nat) (minor : LeafMinorant) (sub : TriTree)
  deriving Repr, DecidableEq

/-- Complete 3D positivity certificate for `spec` on `T₀ × [0, ∞)`:
* `specT`: optional state-level pre-truncated lower-bound specification (use `spec` itself for exact)
* `tree`: `SplitTree` certifying `specT` on `T₀ × [0, K]`
* Tail `y ≥ K` (`j = 1..12`) is verified directly on exact `spec` via 3-vertex affine check! -/
structure Poly3DCert where
  specT : Poly3DSpec
  tree  : SplitTree
  deriving Repr, DecidableEq

/-- One `y`-panel certificate on `T₀ × [ya, yb]` (used for smooth `low_beta` Taylor-(5,9) panels
and for the 2D `y = K` `tail0` slice with `ya = yb = K`). -/
structure PanelCert3D where
  ya    : RatQ
  yb    : RatQ
  specT : Poly3DSpec
  tree  : SplitTree
  deriving Repr, DecidableEq

/-! ## Low-Level Shift & `sAB` Helpers (Shared by `Poly3DSOS` and `Poly3DKernel`) -/

/-- Exact `Int` left bit-shift `z * 2^k`. -/
def intShiftL (z : Int) (k : Nat) : Int :=
  match z with
  | Int.ofNat n   => Int.ofNat (Nat.shiftLeft n k)
  | Int.negSucc n => Int.negOfNat (Nat.shiftLeft (Nat.add n 1) k)

/-- Multiply a 2D Kronecker-packed `Int` by `sAB = 1 + 2^B + 2^(9B)` using pure shifts & adds. -/
def mulSAB (ctx : Ctx2D) (z : Int) : Int :=
  Int.add (Int.add z (intShiftL z ctx.B)) (intShiftL z ctx.B9)

def mulSAB2 (ctx : Ctx2D) (z : Int) : Int := mulSAB ctx (mulSAB ctx z)
def mulSAB3 (ctx : Ctx2D) (z : Int) : Int := mulSAB ctx (mulSAB2 ctx z)
def mulSAB4 (ctx : Ctx2D) (z : Int) : Int := mulSAB2 ctx (mulSAB2 ctx z)
def mulSAB7 (ctx : Ctx2D) (z : Int) : Int := mulSAB3 ctx (mulSAB4 ctx z)
def mulSAB8 (ctx : Ctx2D) (z : Int) : Int := mulSAB4 ctx (mulSAB4 ctx z)

end YuQ9.Cert.Poly3D


