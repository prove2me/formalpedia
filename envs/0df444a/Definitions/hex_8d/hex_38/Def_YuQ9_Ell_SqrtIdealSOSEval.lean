-- Prove2me | Definitions.hex_8d.hex_38.Def_YuQ9_Ell_SqrtIdealSOSEval
-- name    : YuQ9_Ell_SqrtIdealSOSEval
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T18:49:59.402475+00:00
-- url     : https://prove2.me/theorems/8d38c322-54e0-53a1-af2c-00c33aa8e967
-- title:
--   YuQ9.Ell.SqrtIdealSOSEval: verbatim lift of upstream YuQ9/Ell/SqrtIdealSOSEval.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Ell/SqrtIdealSOSEval.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 77 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Definitions.hex_47.hex_39.Def_YuQ9_Ell_PolySOSEval

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Ell.SqrtIdealSOSEval`: Pure-Kernel Exact 4D Mod-Ideal SOS Checker for `P(√a, √b)`

Pure Lean 4 `Init` only (imports only `YuQ9.Ell.PolySOSEval`, ZERO Mathlib imports) so all
certificate checks execute under `decide +kernel` at GMP speed.

Variables on `a ± h, b ± k ∈ [0, 1]`:
* `u_p = √(a + h)`, `u_m = √(a - h)`, `u = √a`, `s_u = (u_p + u_m)/2`, `d_u = (u_p - u_m)/2`,
  `w_u = u - s_u ≥ 0`,
* `v_p = √(b + k)`, `v_m = √(b - k)`, `v = √b`, `s_v = (v_p + v_m)/2`, `d_v = (v_p - v_m)/2`,
  `w_v = v - s_v ≥ 0`.

Exact quadratic ideal:
  `w_u² = d_u² - 2 s_u w_u`,   `w_v² = d_v² - 2 s_v w_v`
(equivalently `u² = s_u² + d_u²` and `v² = s_v² + d_v²`, vanishing identically by `Real.sq_sqrt`).
Reducing modulo this ideal leaves every monomial with `deg(w_u) ≤ 1, deg(w_v) ≤ 1` without
degree blowup, and makes the zero-step locus `{d_u = d_v = w_u = w_v = 0}` strictly monomial so
every Gram block is strictly positive definite (`C_k C_k^T + R_k` with diagonally dominant `R_k`).
-/

namespace YuQ9.Ell.SqrtIdealSOSEval

open YuQ9.Ell.PolySOSEval

/-! ## 1. Canonical 6-Variable Monomials & Ideal Reduction -/

/-- A 6-variable monomial `s_u^su d_u^du s_v^sv d_v^dv w_u^wu w_v^wv` (canonical when `wu, wv ≤ 1`). -/
abbrev Mon6 := Nat × Nat × Nat × Nat × Nat × Nat

/-- Injective encoding of canonical `Mon6` (`wu, wv ∈ {0, 1}`) into `Nat`.
Maps total degree `≤ 6` into `< 840 < 2^10`, `≤ 8` into `< 1980 < 2^11`, `≤ 10` into `< 4004 < 2^12`. -/
def encode6 (m : Mon6) : Nat :=
  4 * encode4 m.1 m.2.1 m.2.2.1 m.2.2.2.1 + 2 * m.2.2.2.2.1 + m.2.2.2.2.2

/-- Product of two `Mon6` exponent tuples (before ideal reduction). -/
def mulMon6Raw (m1 m2 : Mon6) : Mon6 :=
  (m1.1 + m2.1, m1.2.1 + m2.2.1, m1.2.2.1 + m2.2.2.1,
   m1.2.2.2.1 + m2.2.2.2.1, m1.2.2.2.2.1 + m2.2.2.2.2.1, m1.2.2.2.2.2 + m2.2.2.2.2.2)

/-- Reduce `c · s_u^su d_u^du s_v^sv d_v^dv w_u^wu w_v^wv` in `w_u` via `w_u² = d_u² - 2 s_u w_u`. -/
def reduceWu (su du sv dv : Nat) : Nat → Nat → Int → List (Mon6 × Int)
  | 0, wv, c => [((su, du, sv, dv, 0, wv), c)]
  | 1, wv, c => [((su, du, sv, dv, 1, wv), c)]
  | wu + 2, wv, c =>
    reduceWu su (du + 2) sv dv wu wv c ++
    reduceWu (su + 1) du sv dv (wu + 1) wv (-2 * c)

/-- Reduce `c · s_u^su d_u^du s_v^sv d_v^dv w_u^wu w_v^wv` in `w_v` via `w_v² = d_v² - 2 s_v w_v`. -/
def reduceWv (su du sv dv wu : Nat) : Nat → Int → List (Mon6 × Int)
  | 0, c => [((su, du, sv, dv, wu, 0), c)]
  | 1, c => [((su, du, sv, dv, wu, 1), c)]
  | wv + 2, c =>
    reduceWv su du sv (dv + 2) wu wv c ++
    reduceWv su du (sv + 1) dv wu (wv + 1) (-2 * c)

/-- Reduce a single `(Mon6, Int)` term to canonical form (`wu ≤ 1, wv ≤ 1`). -/
def reduceTerm6 (m : Mon6) (c : Int) : List (Mon6 × Int) :=
  let step1 := reduceWu m.1 m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2.1 m.2.2.2.2.2 c
  step1.foldr (fun (m', c') acc =>
    reduceWv m'.1 m'.2.1 m'.2.2.1 m'.2.2.2.1 m'.2.2.2.2.1 m'.2.2.2.2.2 c' ++ acc) []

/-- Insert/merge a canonical `(Mon6, Int)` term into a sparse polynomial, dropping zeros. -/
def addTermSparse6 (m : Mon6) (c : Int) : List (Mon6 × Int) → List (Mon6 × Int)
  | [] => if intEq c 0 then [] else [(m, c)]
  | (m', c') :: rest =>
    if m == m' then
      let s := c + c'
      if intEq s 0 then rest else (m', s) :: rest
    else (m', c') :: addTermSparse6 m c rest

/-- Multiply two canonical sparse 6-var polynomials modulo `I` and merge like terms. -/
def mulSparse6Mod (p q : List (Mon6 × Int)) : List (Mon6 × Int) :=
  p.foldl (fun acc (m1, c1) =>
    q.foldl (fun acc2 (m2, c2) =>
      let red := reduceTerm6 (mulMon6Raw m1 m2) (c1 * c2)
      red.foldl (fun acc3 (mr, cr) => addTermSparse6 mr cr acc3) acc2) acc) []

/-! ## 2. The 14 Nonnegative Domain Linear Forms `Lin6` -/

/-- The 14 linear forms nonnegative on `a ± h, b ± k ∈ [0, 1]`. -/
inductive Lin6 where
  | up    -- s_u + d_u = √(a + h) >= 0
  | omuP  -- 1 - s_u - d_u = 1 - √(a + h) >= 0
  | um    -- s_u - d_u = √(a - h) >= 0
  | omuM  -- 1 - s_u + d_u = 1 - √(a - h) >= 0
  | vp    -- s_v + d_v = √(b + k) >= 0
  | omvP  -- 1 - s_v - d_v = 1 - √(b + k) >= 0
  | vm    -- s_v - d_v = √(b - k) >= 0
  | omvM  -- 1 - s_v + d_v = 1 - √(b - k) >= 0
  | wu    -- w_u = √a - s_u >= 0
  | wv    -- w_v = √b - s_v >= 0
  | u     -- s_u + w_u = √a >= 0
  | omu   -- 1 - s_u - w_u = 1 - √a >= 0
  | v     -- s_v + w_v = √b >= 0
  | omv   -- 1 - s_v - w_v = 1 - √b >= 0
  deriving Repr, DecidableEq

/-- Sparse canonical representation of each `Lin6` form. -/
def lin6Terms : Lin6 → List (Mon6 × Int)
  | .up   => [((1, 0, 0, 0, 0, 0),  1), ((0, 1, 0, 0, 0, 0),  1)]
  | .omuP => [((0, 0, 0, 0, 0, 0),  1), ((1, 0, 0, 0, 0, 0), -1), ((0, 1, 0, 0, 0, 0), -1)]
  | .um   => [((1, 0, 0, 0, 0, 0),  1), ((0, 1, 0, 0, 0, 0), -1)]
  | .omuM => [((0, 0, 0, 0, 0, 0),  1), ((1, 0, 0, 0, 0, 0), -1), ((0, 1, 0, 0, 0, 0),  1)]
  | .vp   => [((0, 0, 1, 0, 0, 0),  1), ((0, 0, 0, 1, 0, 0),  1)]
  | .omvP => [((0, 0, 0, 0, 0, 0),  1), ((0, 0, 1, 0, 0, 0), -1), ((0, 0, 0, 1, 0, 0), -1)]
  | .vm   => [((0, 0, 1, 0, 0, 0),  1), ((0, 0, 0, 1, 0, 0), -1)]
  | .omvM => [((0, 0, 0, 0, 0, 0),  1), ((0, 0, 1, 0, 0, 0), -1), ((0, 0, 0, 1, 0, 0),  1)]
  | .wu   => [((0, 0, 0, 0, 1, 0),  1)]
  | .wv   => [((0, 0, 0, 0, 0, 1),  1)]
  | .u    => [((1, 0, 0, 0, 0, 0),  1), ((0, 0, 0, 0, 1, 0),  1)]
  | .omu  => [((0, 0, 0, 0, 0, 0),  1), ((1, 0, 0, 0, 0, 0), -1), ((0, 0, 0, 0, 1, 0), -1)]
  | .v    => [((0, 0, 1, 0, 0, 0),  1), ((0, 0, 0, 0, 0, 1),  1)]
  | .omv  => [((0, 0, 0, 0, 0, 0),  1), ((0, 0, 1, 0, 0, 0), -1), ((0, 0, 0, 0, 0, 1), -1)]

/-- Expand a product of `Lin6` factors into a canonical reduced sparse polynomial. -/
def expandLin6Prod : List Lin6 → List (Mon6 × Int)
  | [] => [((0, 0, 0, 0, 0, 0), 1)]
  | l :: ls => mulSparse6Mod (lin6Terms l) (expandLin6Prod ls)

/-! ## 3. Exact 4D Mod-Ideal SOS Certificate & Checker (`SqrtSOSCert`) -/

/-- One SOS Gram block `g_k · (cScale · v_k^T (C_k C_k^T) v_k + rScale · v_k^T R_k v_k)`
averaged over `(d_u, d_v) ↦ (-d_u, -d_v)` and reduced modulo `I`. -/
structure SqrtSOSBlock where
  mult : List Lin6
  basis : List Mon6
  cScale : Int
  cRows : List (List Int)
  rScale : Int
  rDiag : List Int
  rOff : List (Nat × Nat × Int)
  deriving Repr

/-- Complete exact 4D Mod-Ideal SOS certificate for `P(u, v) = (1 / pDen) ∑ c u^i v^j`
applied to `(√a, √b)`. -/
structure SqrtSOSCert where
  depth : Nat
  rNum : Int
  rDen : Nat
  pDen : Nat
  lhsScale : Nat
  pTerms : List (Nat × Nat × Int)
  blocks : List SqrtSOSBlock
  deriving Repr

/-- Add a canonical reduced term list (only keeping even `du + dv`) into `IntTree d`. -/
def addEvenReducedList {d : Nat} (scale : Int) (terms : List (Mon6 × Int))
    (st : IntTree d × Bool) : IntTree d × Bool :=
  terms.foldl (fun acc (m, c) =>
    if Nat.beq (Nat.mod (m.2.1 + m.2.2.2.1) 2) 0 then
      IntTree.addChecked (encode6 m) (scale * c) acc
    else acc) st

/-- Add `coeff * EvenPart(reduce(multPoly * monRaw))` into `IntTree d`. -/
def addEvenMultMon6 {d : Nat} (multPoly : List (Mon6 × Int)) (monRaw : Mon6) (coeff : Int)
    (st : IntTree d × Bool) : IntTree d × Bool :=
  if intEq coeff 0 then st
  else
    withInt coeff fun c =>
      let redBase := reduceTerm6 monRaw 1
      redBase.foldl (fun acc1 (mb, cb) =>
        multPoly.foldl (fun acc2 (mm, cm) =>
          let redProd := reduceTerm6 (mulMon6Raw mb mm) (cb * cm)
          addEvenReducedList c redProd acc2) acc1) st

/-! ### Accumulating `lhsScale * rDen * pDen * Δ_r[P(√a, √b)]` mod `I` -/

/-- Positive average part of `c_scaled * rDen * Δ_r`:
`c_scaled * (rDen * ∑_{p,q even} C(i,p) C(j,q) s_u^{i-p} d_u^p s_v^{j-q} d_v^q
           + rNum * ∑_{p,q odd}  C(i,p) C(j,q) s_u^{i-p} d_u^p s_v^{j-q} d_v^q)`. -/
def addSqrtPosQ {d : Nat} (rNum rDen c_scaled : Int) (i j p : Nat) :
    Nat → IntTree d × Bool → IntTree d × Bool
  | 0, st =>
    if Nat.beq (Nat.mod p 2) 0 then
      let w := c_scaled * rDen * Int.ofNat (chooseNat i p)
      IntTree.addChecked (encode6 (i - p, p, j, 0, 0, 0)) w st
    else st
  | q + 1, st =>
    let q' := q + 1
    let st1 := addSqrtPosQ rNum rDen c_scaled i j p q st
    let pOdd := Nat.beq (Nat.mod p 2) 1
    let qOdd := Nat.beq (Nat.mod q' 2) 1
    if Bool.and (!pOdd) (!qOdd) then
      let w := c_scaled * rDen * Int.ofNat (chooseNat i p * chooseNat j q')
      IntTree.addChecked (encode6 (i - p, p, j - q', q', 0, 0)) w st1
    else if Bool.and pOdd qOdd then
      let w := c_scaled * rNum * Int.ofNat (chooseNat i p * chooseNat j q')
      IntTree.addChecked (encode6 (i - p, p, j - q', q', 0, 0)) w st1
    else st1

def addSqrtPosP {d : Nat} (rNum rDen c_scaled : Int) (i j : Nat) :
    Nat → IntTree d × Bool → IntTree d × Bool
  | 0, st => addSqrtPosQ rNum rDen c_scaled i j 0 j st
  | p + 1, st =>
    let st1 := addSqrtPosP rNum rDen c_scaled i j p st
    addSqrtPosQ rNum rDen c_scaled i j (p + 1) j st1

/-- Subtract `c_scaled * rDen * u^i v^j` in exact canonical reduced form:
writing `i = 2*nu + eu`, `j = 2*nv + ev` (`eu, ev ∈ {0, 1}`),
`u^i v^j = (s_u² + d_u²)^nu (s_v² + d_v²)^nv (s_u + w_u)^eu (s_v + w_v)^ev`. -/
def addSqrtNegLeaf {d : Nat} (w : Int) (su du sv dv eu ev : Nat)
    (st : IntTree d × Bool) : IntTree d × Bool :=
  match eu, ev with
  | 0, 0 =>
    IntTree.addChecked (encode6 (su, du, sv, dv, 0, 0)) w st
  | 1, 0 =>
    let st1 := IntTree.addChecked (encode6 (su + 1, du, sv, dv, 0, 0)) w st
    IntTree.addChecked (encode6 (su, du, sv, dv, 1, 0)) w st1
  | 0, 1 =>
    let st1 := IntTree.addChecked (encode6 (su, du, sv + 1, dv, 0, 0)) w st
    IntTree.addChecked (encode6 (su, du, sv, dv, 0, 1)) w st1
  | _, _ =>
    let st1 := IntTree.addChecked (encode6 (su + 1, du, sv + 1, dv, 0, 0)) w st
    let st2 := IntTree.addChecked (encode6 (su + 1, du, sv, dv, 0, 1)) w st1
    let st3 := IntTree.addChecked (encode6 (su, du, sv + 1, dv, 1, 0)) w st2
    IntTree.addChecked (encode6 (su, du, sv, dv, 1, 1)) w st3

def addSqrtNegKv {d : Nat} (neg_c_rDen : Int) (nu nv eu ev ku : Nat) :
    Nat → IntTree d × Bool → IntTree d × Bool
  | 0, st =>
    let w := neg_c_rDen * Int.ofNat (chooseNat nu ku)
    addSqrtNegLeaf w (2 * (nu - ku)) (2 * ku) (2 * nv) 0 eu ev st
  | kv + 1, st =>
    let kv' := kv + 1
    let st1 := addSqrtNegKv neg_c_rDen nu nv eu ev ku kv st
    let w := neg_c_rDen * Int.ofNat (chooseNat nu ku * chooseNat nv kv')
    addSqrtNegLeaf w (2 * (nu - ku)) (2 * ku) (2 * (nv - kv')) (2 * kv') eu ev st1

def addSqrtNegKu {d : Nat} (neg_c_rDen : Int) (nu nv eu ev : Nat) :
    Nat → IntTree d × Bool → IntTree d × Bool
  | 0, st => addSqrtNegKv neg_c_rDen nu nv eu ev 0 nv st
  | ku + 1, st =>
    let st1 := addSqrtNegKu neg_c_rDen nu nv eu ev ku st
    addSqrtNegKv neg_c_rDen nu nv eu ev (ku + 1) nv st1

def addSqrtLhsDelta {d : Nat} (rNum : Int) (rDen lhsScale : Nat)
    (pTerms : List (Nat × Nat × Int)) (st : IntTree d × Bool) : IntTree d × Bool :=
  let rDenI := Int.ofNat rDen
  let scaleI := Int.ofNat lhsScale
  pTerms.foldl (fun acc (i, j, c) =>
    withInt (scaleI * c) fun cs =>
      let st1 := addSqrtPosP rNum rDenI cs i j i acc
      withInt (-(cs * rDenI)) fun ncr =>
        addSqrtNegKu ncr (i / 2) (j / 2) (i % 2) (j % 2) (i / 2) st1) st

/-! ### Subtracting SOS Blocks Mod `I` -/

def subSqrtCCTInner {d : Nat} (multPoly : List (Mon6 × Int)) (cScale : Int)
    (rowI : List Int) (monI : Mon6) :
    List (List Int) → List Mon6 → IntTree d × Bool → IntTree d × Bool
  | rowJ :: rs, monJ :: ms, st =>
    let prod := withInt (dot rowI rowJ) fun dp =>
      withInt (-(2 * cScale * dp)) id
    let st1 := addEvenMultMon6 multPoly (mulMon6Raw monI monJ) prod st
    subSqrtCCTInner multPoly cScale rowI monI rs ms st1
  | _, _, st => st

def subSqrtCCTAndDiag {d : Nat} (multPoly : List (Mon6 × Int)) (cScale rScale : Int) :
    List (List Int) → List Int → List Mon6 → IntTree d × Bool → IntTree d × Bool
  | rowI :: rs, dI :: ds, monI :: ms, st =>
    let diagCoeff := withInt (dot rowI rowI) fun dp =>
      withInt (-(cScale * dp + rScale * dI)) id
    let st1 := addEvenMultMon6 multPoly (mulMon6Raw monI monI) diagCoeff st
    let st2 := subSqrtCCTInner multPoly cScale rowI monI rs ms st1
    subSqrtCCTAndDiag multPoly cScale rScale rs ds ms st2
  | _, _, _, st => st

def getMon6D (basis : List Mon6) (idx : Nat) : Mon6 :=
  basis.getD idx (0, 0, 0, 0, 0, 0)

def subSqrtROff {d : Nat} (multPoly : List (Mon6 × Int)) (rScale : Int) (basis : List Mon6)
    (rOff : List (Nat × Nat × Int)) (st : IntTree d × Bool) : IntTree d × Bool :=
  rOff.foldl (fun acc (i, j, v) =>
    let coeff := withInt (-(2 * rScale * v)) id
    addEvenMultMon6 multPoly (mulMon6Raw (getMon6D basis i) (getMon6D basis j)) coeff acc) st

def checkSqrtBlockStruct (blk : SqrtSOSBlock) : Bool :=
  band (intNonneg blk.cScale)
    (band (intNonneg blk.rScale)
      (band (Nat.beq blk.cRows.length blk.basis.length)
        (band (Nat.beq blk.rDiag.length blk.basis.length)
          (checkDiagDom blk.rDiag blk.rOff))))

def subSqrtSOSBlock {d : Nat} (blk : SqrtSOSBlock) (st : IntTree d × Bool) : IntTree d × Bool :=
  if !st.2 then st
  else if !checkSqrtBlockStruct blk then (st.1, false)
  else
    let multPoly := expandLin6Prod blk.mult
    let st1 := subSqrtCCTAndDiag multPoly blk.cScale blk.rScale blk.cRows blk.rDiag blk.basis st
    subSqrtROff multPoly blk.rScale blk.basis blk.rOff st1

/-! ### 4 Corner Checks & Complete `checkSqrtSOSCert` -/

/-- Evaluate `pDen * P(cu, cv)` at a corner `(cu, cv) ∈ {0, 1}²`. -/
def evalCornerSqrt (pTerms : List (Nat × Nat × Int)) (cu cv : Int) : Int :=
  pTerms.foldl (fun acc (i, j, c) =>
    withInt (acc + c * intPow cu i * intPow cv j) id) 0

def checkSqrtCorners (pDen : Nat) (pTerms : List (Nat × Nat × Int)) : Bool :=
  band (intLe (evalCornerSqrt pTerms 0 0) 0)
    (band (intLe (evalCornerSqrt pTerms 0 1) 0)
      (band (intLe (evalCornerSqrt pTerms 1 0) 0)
        (intLe (evalCornerSqrt pTerms 1 1) (Int.ofNat pDen))))

/-- Complete pure-kernel verifier for a 4D mod-ideal `SqrtSOSCert`. -/
def checkSqrtSOSCert (cert : SqrtSOSCert) : Bool :=
  let okParams :=
    band (Nat.blt 0 cert.rDen)
      (band (intNonneg cert.rNum)
        (band (intLe cert.rNum (Int.ofNat cert.rDen))
          (band (Nat.blt 0 cert.pDen)
            (band (Nat.blt 0 cert.lhsScale)
              (checkSqrtCorners cert.pDen cert.pTerms)))))
  if !okParams then false
  else
    let st0 : IntTree cert.depth × Bool := (IntTree.zero cert.depth, true)
    let st1 := addSqrtLhsDelta cert.rNum cert.rDen cert.lhsScale cert.pTerms st0
    let st2 := cert.blocks.foldl (fun acc blk => subSqrtSOSBlock blk acc) st1
    band st2.2 (IntTree.allZero st2.1)

/-! ## 4. Exact 1D Legendre-Dual Upper Bound Check `checkSqrtU1D` -/

/-- Certificate proving `∀ α ∈ [0, 1], (1 - τ) α - P(√(1 - μ), √α) ≤ U_cert` for a `SqrtSOSCert`,
using an exact rational enclosure `0 ≤ cLoNum / cDen ≤ √(1 - μ) ≤ cHiNum / cDen` and 1D Bernstein
certification in `v = √α ∈ [0, 1]`. -/
structure SqrtU1DCert where
  muNum : Int
  muDen : Nat
  cLoNum : Int
  cHiNum : Int
  cDen : Nat
  tauNum : Int
  tauDen : Nat
  uNum : Int
  uDen : Nat
  deg : Nat
  tree : BTree
  deriving Repr

/-- Check `0 ≤ cLo ≤ cHi` and `cLo² ≤ 1 - μ ≤ cHi²` in exact integers. -/
def checkSqrtMuBounds (u : SqrtU1DCert) : Bool :=
  let muDenI := Int.ofNat u.muDen
  let cDenI := Int.ofNat u.cDen
  let cDen2 := cDenI * cDenI
  let oneSubMuNum := muDenI - u.muNum
  band (intNonneg u.cLoNum)
    (band (intLe u.cLoNum u.cHiNum)
      (band (intLe (u.cLoNum * u.cLoNum * muDenI) (oneSubMuNum * cDen2))
        (intLe (oneSubMuNum * cDen2) (u.cHiNum * u.cHiNum * muDenI))))

/-- Build exact integer lower-bound polynomial `cDen^deg * pDen * P_lo(v)` in `v = √α ∈ [0, 1]`,
replacing `c^i` by `cLo^i` when `coeff ≥ 0` and by `cHi^i` when `coeff < 0`. -/
def sqrtSliceVLo (cLoNum cHiNum : Int) (cDen deg : Nat) (pTerms : List (Nat × Nat × Int)) :
    List Int × Bool :=
  let cDenI := Int.ofNat cDen
  pTerms.foldl (fun (acc, ok) (i, j, c) =>
    if !ok then (acc, false)
    else if Nat.blt deg i || Nat.blt deg j then (acc, false)
    else
      let base := if intNonneg c then cLoNum else cHiNum
      let term := withInt (c * intPow base i * intPow cDenI (deg - i)) id
      (addAtList j term acc, true)) (zerosList (deg + 1), true)

/-- Complete pure-kernel verifier for `∀ α ∈ [0, 1], (1 - τ) α - P(√(1 - μ), √α) ≤ U_cert`. -/
def checkSqrtU1D (cert : SqrtSOSCert) (u : SqrtU1DCert) : Bool :=
  let okP :=
    band (Nat.blt 0 cert.pDen)
      (band (Nat.blt 0 u.muDen)
        (band (Nat.blt 0 u.cDen)
          (band (Nat.blt 0 u.tauDen)
            (band (Nat.blt 0 u.uDen)
              (band (Nat.blt 1 u.deg)
                (checkSqrtMuBounds u))))))
  if !okP then false
  else
    let (pv, okSlice) := sqrtSliceVLo u.cLoNum u.cHiNum u.cDen u.deg cert.pTerms
    if !okSlice then false
    else
      let cPow := intPow (Int.ofNat u.cDen) u.deg
      let pDenI := Int.ofNat cert.pDen
      let tauDenI := Int.ofNat u.tauDen
      let uDenI := Int.ofNat u.uDen
      let q0 := withInt (cPow * pDenI * tauDenI * u.uNum) id
      let q2 := withInt (-(cPow * pDenI * (tauDenI - u.tauNum) * uDenI)) id
      let qPoly := polyAdd (polyScale (tauDenI * uDenI) pv) [q0, 0, q2]
      checkPolyNonneg01 qPoly u.tree

/-! ## 5. Fast Single-Pass GMP `Quad4` Kronecker Checker (`SqrtSOSCertKron`) -/

/-- Canonical 4-component Kronecker-packed element `q00 + q10 w_u + q01 w_v + q11 w_u w_v`
of `ℤ[s_u, d_u, s_v, d_v][w_u, w_v] / ⟨w_u² - (d_u² - 2 s_u w_u), w_v² - (d_v² - 2 s_v w_v)⟩`. -/
structure Quad4 where
  q00 : Int
  q10 : Int
  q01 : Int
  q11 : Int
  deriving Repr

def q4Zero : Quad4 := ⟨0, 0, 0, 0⟩

def q4Eq (a b : Quad4) : Bool :=
  band (intEq a.q00 b.q00)
    (band (intEq a.q10 b.q10)
      (band (intEq a.q01 b.q01)
        (intEq a.q11 b.q11)))

def q4Add (a b : Quad4) : Quad4 :=
  withInt (Int.add a.q00 b.q00) fun r00 =>
  withInt (Int.add a.q10 b.q10) fun r10 =>
  withInt (Int.add a.q01 b.q01) fun r01 =>
  withInt (Int.add a.q11 b.q11) fun r11 =>
    ⟨r00, r10, r01, r11⟩

def q4Scale (c : Int) (a : Quad4) : Quad4 :=
  withInt (Int.mul c a.q00) fun r00 =>
  withInt (Int.mul c a.q10) fun r10 =>
  withInt (Int.mul c a.q01) fun r01 =>
  withInt (Int.mul c a.q11) fun r11 =>
    ⟨r00, r10, r01, r11⟩

def mon6TotDeg (m : Mon6) : Nat :=
  m.1 + m.2.1 + m.2.2.1 + m.2.2.2.1 + m.2.2.2.2.1 + m.2.2.2.2.2

def mon6IsCanon (m : Mon6) : Bool :=
  band (Nat.ble m.2.2.2.2.1 1) (Nat.ble m.2.2.2.2.2 1)

def mon6OddD (m : Mon6) : Bool :=
  Nat.beq (Nat.mod (m.2.1 + m.2.2.2.1) 2) 1

def slot6Base (s1 s2 s3 : Nat) (m : Mon6) : Nat :=
  slot4 s1 s2 s3 (m.1, m.2.1, m.2.2.1, m.2.2.2.1)

/-- Add a canonical (`wu, wv ≤ 1`) monomial `c * m` into a `Quad4`. -/
def q4AddCanonMon (B s1 s2 s3 : Nat) (m : Mon6) (c : Int) (q : Quad4) : Quad4 :=
  if intEq c 0 then q
  else
    let t := intShiftLeft c (Nat.mul B (slot6Base s1 s2 s3 m))
    match m.2.2.2.2.1, m.2.2.2.2.2 with
    | 0, 0 => withInt (Int.add q.q00 t) fun v => ⟨v, q.q10, q.q01, q.q11⟩
    | 1, 0 => withInt (Int.add q.q10 t) fun v => ⟨q.q00, v, q.q01, q.q11⟩
    | 0, 1 => withInt (Int.add q.q01 t) fun v => ⟨q.q00, q.q10, v, q.q11⟩
    | _, _ => withInt (Int.add q.q11 t) fun v => ⟨q.q00, q.q10, q.q01, v⟩

/-- Add a canonical monomial `c * m` into BOTH `(qPos, qNeg)` (negating `(d_u, d_v)` in `qNeg`). -/
def q4AddCanonMonBoth (B s1 s2 s3 : Nat) (m : Mon6) (c : Int) (qp qn : Quad4) : Quad4 × Quad4 :=
  if intEq c 0 then (qp, qn)
  else
    let t := intShiftLeft c (Nat.mul B (slot6Base s1 s2 s3 m))
    let tn := if mon6OddD m then Int.neg t else t
    match m.2.2.2.2.1, m.2.2.2.2.2 with
    | 0, 0 =>
      withInt (Int.add qp.q00 t) fun vp =>
      withInt (Int.add qn.q00 tn) fun vn =>
        (⟨vp, qp.q10, qp.q01, qp.q11⟩, ⟨vn, qn.q10, qn.q01, qn.q11⟩)
    | 1, 0 =>
      withInt (Int.add qp.q10 t) fun vp =>
      withInt (Int.add qn.q10 tn) fun vn =>
        (⟨qp.q00, vp, qp.q01, qp.q11⟩, ⟨qn.q00, vn, qn.q01, qn.q11⟩)
    | 0, 1 =>
      withInt (Int.add qp.q01 t) fun vp =>
      withInt (Int.add qn.q01 tn) fun vn =>
        (⟨qp.q00, qp.q10, vp, qp.q11⟩, ⟨qn.q00, qn.q10, vn, qn.q11⟩)
    | _, _ =>
      withInt (Int.add qp.q11 t) fun vp =>
      withInt (Int.add qn.q11 tn) fun vn =>
        (⟨qp.q00, qp.q10, qp.q01, vp⟩, ⟨qn.q00, qn.q10, qn.q01, vn⟩)

/-- Multiply `(a0 + a1 w_u)(b0 + b1 w_u)` modulo `w_u² = d_u² - 2 s_u w_u`. -/
def mulWuKron (B s1 : Nat) (a0 a1 b0 b1 : Int) : Int × Int :=
  withInt (Int.mul a1 b1) fun p11 =>
  withInt (Int.add (Int.mul a0 b0) (intShiftLeft p11 (Nat.mul (Nat.mul 2 B) s1))) fun r0 =>
  withInt (Int.sub (Int.add (Int.mul a0 b1) (Int.mul a1 b0)) (intShiftLeft (Int.mul 2 p11) B)) fun r1 =>
    (r0, r1)

/-- Multiply two `Quad4` elements modulo `⟨w_u² - (d_u² - 2 s_u w_u), w_v² - (d_v² - 2 s_v w_v)⟩`. -/
def q4Mul (B s1 s2 s3 : Nat) (a b : Quad4) : Quad4 :=
  let (p00_0, p00_1) := mulWuKron B s1 a.q00 a.q10 b.q00 b.q10
  let (p11_0, p11_1) := mulWuKron B s1 a.q01 a.q11 b.q01 b.q11
  let (p01_0, p01_1) := mulWuKron B s1 a.q00 a.q10 b.q01 b.q11
  let (p10_0, p10_1) := mulWuKron B s1 a.q01 a.q11 b.q00 b.q10
  let sdv2 := Nat.mul (Nat.mul 2 B) s3
  let ssv := Nat.mul B s2
  withInt (Int.add p00_0 (intShiftLeft p11_0 sdv2)) fun r00 =>
  withInt (Int.add p00_1 (intShiftLeft p11_1 sdv2)) fun r10 =>
  withInt (Int.sub (Int.add p01_0 p10_0) (intShiftLeft (Int.mul 2 p11_0) ssv)) fun r01 =>
  withInt (Int.sub (Int.add p01_1 p10_1) (intShiftLeft (Int.mul 2 p11_1) ssv)) fun r11 =>
    ⟨r00, r10, r01, r11⟩

/-- Square a `Quad4` element modulo `I` (uses only 3 `mulWuKron` calls = 9 GMP muls!). -/
def q4Sq (B s1 s2 s3 : Nat) (a : Quad4) : Quad4 :=
  let (p00_0, p00_1) := mulWuKron B s1 a.q00 a.q10 a.q00 a.q10
  let (p11_0, p11_1) := mulWuKron B s1 a.q01 a.q11 a.q01 a.q11
  let (p01_0, p01_1) := mulWuKron B s1 a.q00 a.q10 a.q01 a.q11
  let sdv2 := Nat.mul (Nat.mul 2 B) s3
  let ssv := Nat.mul B s2
  withInt (Int.add p00_0 (intShiftLeft p11_0 sdv2)) fun r00 =>
  withInt (Int.add p00_1 (intShiftLeft p11_1 sdv2)) fun r10 =>
  withInt (Int.sub (Int.mul 2 p01_0) (intShiftLeft (Int.mul 2 p11_0) ssv)) fun r01 =>
  withInt (Int.sub (Int.mul 2 p01_1) (intShiftLeft (Int.mul 2 p11_1) ssv)) fun r11 =>
    ⟨r00, r10, r01, r11⟩

/-- Fast Kronecker `SqrtSOS` block storing pre-transposed columns `cCols` and invariance flag `inv`. -/
structure SqrtSOSBlockKron where
  mult : List Lin6
  basis : List Mon6
  inv : Bool
  cScale : Int
  cCols : List (List Int)
  rScale : Int
  rDiag : List Int
  rOff : List (Nat × Nat × Int)
  deriving Repr

/-- Complete fast GMP `Quad4` Kronecker 4D mod-ideal SOS certificate. -/
structure SqrtSOSCertKron where
  deg : Nat
  bits : Nat
  rNum : Int
  rDen : Nat
  pDen : Nat
  lhsScale : Nat
  pTerms : List (Nat × Nat × Int)
  blocks : List SqrtSOSBlockKron
  deriving Repr

def sparse6L1Aux : List (Mon6 × Int) → Nat → Nat
  | [], acc => acc
  | (_, c) :: rest, acc => withNat (acc + c.natAbs) (sparse6L1Aux rest)

def allBasis6Ok (D multLen : Nat) : List Mon6 → Bool
  | [] => true
  | m :: ms =>
    band (mon6IsCanon m)
      (band (Nat.ble (2 * mon6TotDeg m + multLen) D)
        (allBasis6Ok D multLen ms))

def allEvenDMult6 : List (Mon6 × Int) → Bool
  | [] => true
  | (m, _) :: rest => band (!mon6OddD m) (allEvenDMult6 rest)

def allSameParity6 (par : Bool) : List Mon6 → Bool
  | [] => true
  | m :: ms => band (mon6OddD m == par) (allSameParity6 par ms)

def checkSqrtBlockInvOk (multTerms : List (Mon6 × Int)) (basis : List Mon6) : Bool :=
  band (allEvenDMult6 multTerms)
    (match basis with
     | [] => true
     | m0 :: ms => allSameParity6 (mon6OddD m0) ms)

def checkSqrtBlockStructKron (D : Nat) (blk : SqrtSOSBlockKron) (multTerms : List (Mon6 × Int)) : Bool :=
  let m := blk.basis.length
  band (intNonneg blk.cScale)
    (band (intNonneg blk.rScale)
      (band (allColsLen m blk.cCols)
        (band (Nat.beq blk.rDiag.length m)
          (band (checkDiagDom blk.rDiag blk.rOff)
            (band (allBasis6Ok D blk.mult.length blk.basis)
              (if blk.inv then checkSqrtBlockInvOk multTerms blk.basis else true))))))

/-- Conservative `L_1` majorant for `2 * lhsScale * rDen * pDen * Δ_r[P(√a, √b)]` mod `I`. -/
def lhsSqrtL1Aux (scale2RDen : Nat) : List (Nat × Nat × Int) → Nat → Nat
  | [], acc => acc
  | (i, j, c) :: rest, acc =>
    -- Pos part ≤ 2^(i+j), Neg part ≤ 4 * 2^(i/2 + j/2) ≤ 4 * 2^(i+j) -> total ≤ 5 * 2^(i+j)!
    let term := 5 * scale2RDen * c.natAbs * Nat.shiftLeft 1 (i + j)
    withNat (acc + term) (lhsSqrtL1Aux scale2RDen rest)

/-- Conservative `L_1` majorant for one `SqrtSOSBlockKron` (`g(+) Q(+) + g(-) Q(-)` mod `I`). -/
def sqrtBlockKronL1 (multTerms : List (Mon6 × Int)) (blk : SqrtSOSBlockKron) : Nat :=
  let gMaj := sparse6L1Aux multTerms 0
  let cMaj := 9 * blk.cScale.natAbs * sumColL1SqAux blk.cCols 0
  let rMaj := 9 * blk.rScale.natAbs * (listIntL1 blk.rDiag + 2 * rOffL1Aux blk.rOff 0)
  18 * gMaj * (cMaj + rMaj)

/-! ### Evaluating `2 * lhsScale * rDen * pDen * Δ_r[P(√a, √b)]` in `Quad4` -/

def evalSqrtPosKronQ (B s1 s2 s3 : Nat) (rNum rDen c2 : Int) (i j p : Nat) : Nat → Quad4 → Quad4
  | 0, acc =>
    if Nat.beq (Nat.mod p 2) 0 then
      let w := c2 * rDen * Int.ofNat (chooseNat i p)
      q4AddCanonMon B s1 s2 s3 (i - p, p, j, 0, 0, 0) w acc
    else acc
  | q + 1, acc =>
    let q' := q + 1
    let acc1 := evalSqrtPosKronQ B s1 s2 s3 rNum rDen c2 i j p q acc
    let pOdd := Nat.beq (Nat.mod p 2) 1
    let qOdd := Nat.beq (Nat.mod q' 2) 1
    if Bool.and (!pOdd) (!qOdd) then
      let w := c2 * rDen * Int.ofNat (chooseNat i p * chooseNat j q')
      q4AddCanonMon B s1 s2 s3 (i - p, p, j - q', q', 0, 0) w acc1
    else if Bool.and pOdd qOdd then
      let w := c2 * rNum * Int.ofNat (chooseNat i p * chooseNat j q')
      q4AddCanonMon B s1 s2 s3 (i - p, p, j - q', q', 0, 0) w acc1
    else acc1

def evalSqrtPosKronP (B s1 s2 s3 : Nat) (rNum rDen c2 : Int) (i j : Nat) : Nat → Quad4 → Quad4
  | 0, acc => evalSqrtPosKronQ B s1 s2 s3 rNum rDen c2 i j 0 j acc
  | p + 1, acc =>
    let acc1 := evalSqrtPosKronP B s1 s2 s3 rNum rDen c2 i j p acc
    evalSqrtPosKronQ B s1 s2 s3 rNum rDen c2 i j (p + 1) j acc1

def evalSqrtNegKronLeaf (B s1 s2 s3 : Nat) (w : Int) (su du sv dv eu ev : Nat) (acc : Quad4) : Quad4 :=
  match eu, ev with
  | 0, 0 =>
    q4AddCanonMon B s1 s2 s3 (su, du, sv, dv, 0, 0) w acc
  | 1, 0 =>
    let a1 := q4AddCanonMon B s1 s2 s3 (su + 1, du, sv, dv, 0, 0) w acc
    q4AddCanonMon B s1 s2 s3 (su, du, sv, dv, 1, 0) w a1
  | 0, 1 =>
    let a1 := q4AddCanonMon B s1 s2 s3 (su, du, sv + 1, dv, 0, 0) w acc
    q4AddCanonMon B s1 s2 s3 (su, du, sv, dv, 0, 1) w a1
  | _, _ =>
    let a1 := q4AddCanonMon B s1 s2 s3 (su + 1, du, sv + 1, dv, 0, 0) w acc
    let a2 := q4AddCanonMon B s1 s2 s3 (su + 1, du, sv, dv, 0, 1) w a1
    let a3 := q4AddCanonMon B s1 s2 s3 (su, du, sv + 1, dv, 1, 0) w a2
    q4AddCanonMon B s1 s2 s3 (su, du, sv, dv, 1, 1) w a3

def evalSqrtNegKronKv (B s1 s2 s3 : Nat) (neg_c2_rDen : Int) (nu nv eu ev ku : Nat) :
    Nat → Quad4 → Quad4
  | 0, acc =>
    let w := neg_c2_rDen * Int.ofNat (chooseNat nu ku)
    evalSqrtNegKronLeaf B s1 s2 s3 w (2 * (nu - ku)) (2 * ku) (2 * nv) 0 eu ev acc
  | kv + 1, acc =>
    let kv' := kv + 1
    let acc1 := evalSqrtNegKronKv B s1 s2 s3 neg_c2_rDen nu nv eu ev ku kv acc
    let w := neg_c2_rDen * Int.ofNat (chooseNat nu ku * chooseNat nv kv')
    evalSqrtNegKronLeaf B s1 s2 s3 w (2 * (nu - ku)) (2 * ku) (2 * (nv - kv')) (2 * kv') eu ev acc1

def evalSqrtNegKronKu (B s1 s2 s3 : Nat) (neg_c2_rDen : Int) (nu nv eu ev : Nat) :
    Nat → Quad4 → Quad4
  | 0, acc => evalSqrtNegKronKv B s1 s2 s3 neg_c2_rDen nu nv eu ev 0 nv acc
  | ku + 1, acc =>
    let acc1 := evalSqrtNegKronKu B s1 s2 s3 neg_c2_rDen nu nv eu ev ku acc
    evalSqrtNegKronKv B s1 s2 s3 neg_c2_rDen nu nv eu ev (ku + 1) nv acc1

def evalSqrtLhsKron (B s1 s2 s3 : Nat) (rNum : Int) (rDen lhsScale : Nat)
    (pTerms : List (Nat × Nat × Int)) : Quad4 :=
  let rDenI := Int.ofNat rDen
  let scale2 := Int.ofNat (2 * lhsScale)
  pTerms.foldl (fun acc (i, j, c) =>
    withInt (scale2 * c) fun c2 =>
      let a1 := evalSqrtPosKronP B s1 s2 s3 rNum rDenI c2 i j i acc
      withInt (-(c2 * rDenI)) fun ncr =>
        evalSqrtNegKronKu B s1 s2 s3 ncr (i / 2) (j / 2) (i % 2) (j % 2) (i / 2) a1) q4Zero

/-! ### Evaluating `SqrtSOSBlockKron` in `Quad4` -/

def evalSqrtColPosAux (B s1 s2 s3 : Nat) : List Int → List Mon6 → Quad4 → Quad4
  | c :: cs, m :: ms, acc =>
    evalSqrtColPosAux B s1 s2 s3 cs ms (q4AddCanonMon B s1 s2 s3 m c acc)
  | _, _, acc => acc

def sumSqrtColsPosAux (B s1 s2 s3 : Nat) (basis : List Mon6) : List (List Int) → Quad4 → Quad4
  | [], acc => acc
  | col :: cols, acc =>
    let v := evalSqrtColPosAux B s1 s2 s3 col basis q4Zero
    sumSqrtColsPosAux B s1 s2 s3 basis cols (q4Add acc (q4Sq B s1 s2 s3 v))

def evalSqrtColBothAux (B s1 s2 s3 : Nat) : List Int → List Mon6 → Quad4 → Quad4 → Quad4 × Quad4
  | c :: cs, m :: ms, ap, an =>
    let (ap', an') := q4AddCanonMonBoth B s1 s2 s3 m c ap an
    evalSqrtColBothAux B s1 s2 s3 cs ms ap' an'
  | _, _, ap, an => (ap, an)

def sumSqrtColsBothAux (B s1 s2 s3 : Nat) (basis : List Mon6) :
    List (List Int) → Quad4 → Quad4 → Quad4 × Quad4
  | [], sp, sn => (sp, sn)
  | col :: cols, sp, sn =>
    let (vp, vn) := evalSqrtColBothAux B s1 s2 s3 col basis q4Zero q4Zero
    sumSqrtColsBothAux B s1 s2 s3 basis cols
      (q4Add sp (q4Sq B s1 s2 s3 vp)) (q4Add sn (q4Sq B s1 s2 s3 vn))

/-- Add a reduced list `reduceTerm6 mRaw c` into `Quad4` (`pos` only). -/
def q4AddReducedPos (B s1 s2 s3 : Nat) (terms : List (Mon6 × Int)) (acc : Quad4) : Quad4 :=
  terms.foldl (fun a (m, c) => q4AddCanonMon B s1 s2 s3 m c a) acc

/-- Add a reduced list `reduceTerm6 mRaw c` into `(qPos, qNeg)`. -/
def q4AddReducedBoth (B s1 s2 s3 : Nat) (terms : List (Mon6 × Int)) (ap an : Quad4) : Quad4 × Quad4 :=
  terms.foldl (fun (p, n) (m, c) => q4AddCanonMonBoth B s1 s2 s3 m c p n) (ap, an)

def evalSqrtRDiagPosAux (B s1 s2 s3 : Nat) : List Int → List Mon6 → Quad4 → Quad4
  | d :: ds, m :: ms, acc =>
    if intEq d 0 then evalSqrtRDiagPosAux B s1 s2 s3 ds ms acc
    else
      let acc' := q4AddReducedPos B s1 s2 s3 (reduceTerm6 (mulMon6Raw m m) d) acc
      evalSqrtRDiagPosAux B s1 s2 s3 ds ms acc'
  | _, _, acc => acc

def evalSqrtROffPosAux (B s1 s2 s3 : Nat) (basis : List Mon6) :
    List (Nat × Nat × Int) → Quad4 → Quad4
  | [], acc => acc
  | (i, j, v) :: rest, acc =>
    if intEq v 0 then evalSqrtROffPosAux B s1 s2 s3 basis rest acc
    else
      let mRaw := mulMon6Raw (getMon6D basis i) (getMon6D basis j)
      let acc' := q4AddReducedPos B s1 s2 s3 (reduceTerm6 mRaw (Int.mul 2 v)) acc
      evalSqrtROffPosAux B s1 s2 s3 basis rest acc'

def evalSqrtROffBothAux (B s1 s2 s3 : Nat) (basis : List Mon6) :
    List (Nat × Nat × Int) → Quad4 → Quad4 → Quad4 × Quad4
  | [], ap, an => (ap, an)
  | (i, j, v) :: rest, ap, an =>
    if intEq v 0 then evalSqrtROffBothAux B s1 s2 s3 basis rest ap an
    else
      let mRaw := mulMon6Raw (getMon6D basis i) (getMon6D basis j)
      let (ap', an') := q4AddReducedBoth B s1 s2 s3 (reduceTerm6 mRaw (Int.mul 2 v)) ap an
      evalSqrtROffBothAux B s1 s2 s3 basis rest ap' an'

def evalSqrtBlockKron (B s1 s2 s3 : Nat) (multTerms : List (Mon6 × Int)) (blk : SqrtSOSBlockKron) :
    Quad4 :=
  if blk.inv then
    let gp := q4AddReducedPos B s1 s2 s3 multTerms q4Zero
    let cp := sumSqrtColsPosAux B s1 s2 s3 blk.basis blk.cCols q4Zero
    let rd := evalSqrtRDiagPosAux B s1 s2 s3 blk.rDiag blk.basis q4Zero
    let ro := evalSqrtROffPosAux B s1 s2 s3 blk.basis blk.rOff q4Zero
    let qp := q4Add (q4Scale blk.cScale cp) (q4Scale blk.rScale (q4Add rd ro))
    q4Scale 2 (q4Mul B s1 s2 s3 gp qp)
  else
    let (gp, gn) := q4AddReducedBoth B s1 s2 s3 multTerms q4Zero q4Zero
    let (cp, cn) := sumSqrtColsBothAux B s1 s2 s3 blk.basis blk.cCols q4Zero q4Zero
    let rd := evalSqrtRDiagPosAux B s1 s2 s3 blk.rDiag blk.basis q4Zero
    let (rop, ron) := evalSqrtROffBothAux B s1 s2 s3 blk.basis blk.rOff q4Zero q4Zero
    let qp := q4Add (q4Scale blk.cScale cp) (q4Scale blk.rScale (q4Add rd rop))
    let qn := q4Add (q4Scale blk.cScale cn) (q4Scale blk.rScale (q4Add rd ron))
    q4Add (q4Mul B s1 s2 s3 gp qp) (q4Mul B s1 s2 s3 gn qn)

def checkAndEvalSqrtBlocksKron (D B s1 s2 s3 : Nat) :
    List SqrtSOSBlockKron → Quad4 → Nat → Quad4 × Nat × Bool
  | [], accVal, accMaj => (accVal, accMaj, true)
  | blk :: rest, accVal, accMaj =>
    let multTerms := expandLin6Prod blk.mult
    if !checkSqrtBlockStructKron D blk multTerms then (accVal, accMaj, false)
    else
      let bv := evalSqrtBlockKron B s1 s2 s3 multTerms blk
      let bm := sqrtBlockKronL1 multTerms blk
      let v' := q4Add accVal bv
      withNat (accMaj + bm) fun m' =>
        checkAndEvalSqrtBlocksKron D B s1 s2 s3 rest v' m'

/-- Complete pure-kernel fast GMP `Quad4` Kronecker verifier for a 4D mod-ideal `SqrtSOSCertKron`. -/
def checkSqrtSOSCertKron (cert : SqrtSOSCertKron) : Bool :=
  let okParams :=
    band (Nat.blt 0 cert.rDen)
      (band (intNonneg cert.rNum)
        (band (intLe cert.rNum (Int.ofNat cert.rDen))
          (band (Nat.blt 0 cert.pDen)
            (band (Nat.blt 0 cert.lhsScale)
              (band (Nat.blt 0 cert.bits)
                (band (allPTermsDegOk cert.deg cert.pTerms)
                  (checkSqrtCorners cert.pDen cert.pTerms)))))))
  if !okParams then false
  else
    let base := cert.deg + 1
    let s1 := base
    let s2 := s1 * base
    let s3 := s2 * base
    let (rhsVal, rhsMaj, okBlks) := checkAndEvalSqrtBlocksKron cert.deg cert.bits s1 s2 s3 cert.blocks q4Zero 0
    if !okBlks then false
    else
      let lhsMaj := lhsSqrtL1Aux (2 * cert.lhsScale * cert.rDen) cert.pTerms 0
      if !Nat.blt (lhsMaj + rhsMaj) (Nat.shiftLeft 1 cert.bits) then false
      else
        let lhsVal := evalSqrtLhsKron cert.bits s1 s2 s3 cert.rNum cert.rDen cert.lhsScale cert.pTerms
        q4Eq lhsVal rhsVal

/-- Exact 1D Legendre-dual upper bound verifier for a `SqrtSOSCertKron`. -/
def checkSqrtU1DKron (cert : SqrtSOSCertKron) (u : SqrtU1DCert) : Bool :=
  let okP :=
    band (Nat.blt 0 cert.pDen)
      (band (Nat.blt 0 u.muDen)
        (band (Nat.blt 0 u.cDen)
          (band (Nat.blt 0 u.tauDen)
            (band (Nat.blt 0 u.uDen)
              (band (Nat.blt 1 u.deg)
                (checkSqrtMuBounds u))))))
  if !okP then false
  else
    let (pv, okSlice) := sqrtSliceVLo u.cLoNum u.cHiNum u.cDen u.deg cert.pTerms
    if !okSlice then false
    else
      let cPow := intPow (Int.ofNat u.cDen) u.deg
      let pDenI := Int.ofNat cert.pDen
      let tauDenI := Int.ofNat u.tauDen
      let uDenI := Int.ofNat u.uDen
      let q0 := withInt (cPow * pDenI * tauDenI * u.uNum) id
      let q2 := withInt (-(cPow * pDenI * (tauDenI - u.tauNum) * uDenI)) id
      let qPoly := polyAdd (polyScale (tauDenI * uDenI) pv) [q0, 0, q2]
      checkPolyNonneg01 qPoly u.tree

end YuQ9.Ell.SqrtIdealSOSEval


