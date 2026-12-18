-- Prove2me | Definitions.hex_47.hex_39.Def_YuQ9_Ell_PolySOSEval
-- name    : YuQ9_Ell_PolySOSEval
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:22:06.773659+00:00
-- url     : https://prove2.me/theorems/47394dc4-9253-5dd2-a927-d654e86a1bb8
-- title:
--   YuQ9.Ell.PolySOSEval: verbatim lift of upstream YuQ9/Ell/PolySOSEval.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Ell/PolySOSEval.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 113 public constants, 0 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 560-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-!
# `YuQ9.Ell.PolySOSEval`: Pure-Kernel Exact 4D Polynomial SOS & 1D Bernstein Checker

Pure Lean 4 `Init` only (ZERO Mathlib imports) so all certificate checks run at full GMP speed
under `decide +kernel`.

Provides:
1. Strict call-by-value helpers (`withNat`, `withInt`, `withIntTree`) and fixed-depth binary trie
   `IntTree d` (`2^d` `Int` leaves, `O(d)` eager updates, zero thunk accumulation).
2. Exact Macaulay simplex encoding `encode4 : Nat → Nat → Nat → Nat → Nat` and `chooseNat`.
3. Generic arbitrary-degree 1D exact integer Bernstein nonnegativity checker (`BTree`, `monToBern`,
   `dcLeft`, `dcRight`, `polySubAffine`, `checkPolyNonneg01`, `checkPolyNonnegIcc`), reused by
   `SqrtIdealSOSEval` and `Claim4ScalarEval`.
4. Exact 4D polynomial SOS kernel verifier `checkPolySOSCert`:
   - verifies 4 corner bounds `P(0,0) ≤ 0, P(0,1) ≤ 0, P(1,0) ≤ 0, P(1,1) ≤ 1`,
   - verifies exact diagonally-dominant residual blocks `R_k` and `C_k C_k^T` Gram decompositions,
   - verifies the exact integer polynomial identity
     `lhsScale * rDen * pDen * Δ_r P = ∑_k EvenPart(g_k * (cScale * C_k C_k^T + rScale * R_k))`
     across all monomials via `IntTree`.
5. Exact 1D Legendre-dual upper bound verifier `checkPolyU1D`:
   certifies `∀ α ∈ [0, 1], (1 - τ) α - P(1 - μ, α) ≤ U_cert`.
-/

namespace YuQ9.Ell.PolySOSEval

/-! ## 1. Strict Call-by-Value Helpers and Exact Integer Predicates -/

/-- Force Lean's kernel reducer to evaluate `n : Nat` to a GMP literal before passing it to `k`. -/
def withNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

theorem withNat_eq {α : Type} (n : Nat) (k : Nat → α) : withNat n k = k n := by
  cases n <;> rfl

/-- Force Lean's kernel reducer to evaluate `z : Int` to a GMP literal before passing it to `k`. -/
def withInt {α : Type} (z : Int) (k : Int → α) : α :=
  match z with
  | Int.ofNat n => withNat n fun m => k (Int.ofNat m)
  | Int.negSucc n => withNat n fun m => k (Int.negSucc m)

theorem withInt_eq {α : Type} (z : Int) (k : Int → α) : withInt z k = k z := by
  cases z with
  | ofNat n => exact withNat_eq n (fun m => k (Int.ofNat m))
  | negSucc n => exact withNat_eq n (fun m => k (Int.negSucc m))

/-- Short-circuiting Boolean conjunction. -/
def band (a b : Bool) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) a false (Bool.casesOn (motive := fun _ => Bool) b false true)

/-- Exact integer nonnegativity test (`0 ≤ z`). -/
def intNonneg (z : Int) : Bool :=
  match z with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

/-- Exact integer positivity test (`0 < z`). -/
def intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat (_ + 1) => true
  | _ => false

/-- Exact integer `a ≤ b`. -/
def intLe (a b : Int) : Bool := intNonneg (b - a)

/-- Exact integer `a < b`. -/
def intLt (a b : Int) : Bool := intPos (b - a)

/-- Exact integer equality. -/
def intEq (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.beq m n
  | Int.negSucc m, Int.negSucc n => Nat.beq m n
  | _, _ => false

/-- Exact integer absolute value (as `Int`). -/
def intAbs (z : Int) : Int :=
  match z with
  | Int.ofNat n => Int.ofNat n
  | Int.negSucc n => Int.ofNat (n + 1)

/-- Exact `2^k` as `Int`. -/
def pow2Int (k : Nat) : Int :=
  Int.ofNat (Nat.shiftLeft 1 k)

/-- Exact integer power `x ^ k` with strict accumulation. -/
def intPowAux (x : Int) : Nat → Int → Int
  | 0, acc => acc
  | k + 1, acc => withInt (acc * x) (intPowAux x k)

def intPow (x : Int) (k : Nat) : Int :=
  intPowAux x k 1

/-- Exact binomial coefficient `C(n, k)` for small `n`. -/
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

/-- Strict integer dot product of two lists (stops at the shorter list, treating missing tail entries as `0`). -/
def dotAux : List Int → List Int → Int → Int
  | x :: xs, y :: ys, acc => withInt (acc + x * y) (dotAux xs ys)
  | _, _, acc => acc

def dot (a b : List Int) : Int :=
  dotAux a b 0

/-! ## 2. Fixed-Depth Binary Trie `IntTree d` -/

/-- Complete binary tree of depth `d` storing `2^d` `Int` leaves (O(d) exact coefficient accumulator). -/
inductive IntTree : Nat → Type where
  | leaf : Int → IntTree 0
  | node : {d : Nat} → IntTree d → IntTree d → IntTree (d + 1)

/-- Force WHNF on the top constructor (and leaf integer) of an `IntTree`. -/
def withIntTree {d : Nat} {α : Type} (t : IntTree d) (k : IntTree d → α) : α :=
  match d, t with
  | 0, .leaf v => withInt v fun v' => k (.leaf v')
  | _ + 1, .node l r => k (.node l r)

theorem withIntTree_eq {d : Nat} {α : Type} (t : IntTree d) (k : IntTree d → α) :
    withIntTree t k = k t := by
  cases t with
  | leaf v => exact withInt_eq v (fun v' => k (.leaf v'))
  | node l r => rfl

/-- All-zero `IntTree` of depth `d`. -/
def IntTree.zero : (d : Nat) → IntTree d
  | 0 => .leaf 0
  | d + 1 =>
    let z := IntTree.zero d
    .node z z

/-- Eagerly add `delta` to leaf `idx` (bits read LSB-first). -/
def IntTree.addAtAux : {d : Nat} → Nat → Int → IntTree d → IntTree d
  | 0, _, delta, .leaf v => withInt (v + delta) .leaf
  | _ + 1, idx, delta, .node l r =>
    if Nat.beq (Nat.mod idx 2) 0 then
      withIntTree (IntTree.addAtAux (Nat.div idx 2) delta l) fun l' => .node l' r
    else
      withIntTree (IntTree.addAtAux (Nat.div idx 2) delta r) fun r' => .node l r'

/-- Bounds-checked update `(t, ok) ↦ (t + delta · e_idx, ok ∧ idx < 2^d)`. -/
def IntTree.addChecked {d : Nat} (idx : Nat) (delta : Int) (st : IntTree d × Bool) :
    IntTree d × Bool :=
  if !st.2 then st
  else if intEq delta 0 then st
  else
    withNat idx fun i =>
    withInt delta fun dv =>
      if Nat.blt i (Nat.shiftLeft 1 d) then
        withIntTree (IntTree.addAtAux i dv st.1) fun t' => (t', true)
      else
        (st.1, false)

/-- Check that every leaf of `t` equals `0`. -/
def IntTree.allZero : {d : Nat} → IntTree d → Bool
  | 0, .leaf v => intEq v 0
  | _ + 1, .node l r => band (IntTree.allZero l) (IntTree.allZero r)

/-! ## 3. Exact Macaulay Simplex Encoding `encode4` -/

/-- Exact injective Macaulay encoding `ℕ⁴ ↪ ℕ`:
`C(a+b+c+d+3, 4) + C(b+c+d+2, 3) + C(c+d+1, 2) + d`.
Maps total degree `≤ 8` into `< 495 < 2^9`, `≤ 10` into `< 1001 < 2^10`, `≤ 12` into `< 1820 < 2^11`. -/
def encode4 (a b c d : Nat) : Nat :=
  let s1 := d
  let s2 := c + s1
  let s3 := b + s2
  let s4 := a + s3
  (s4 * (s4 + 1) * (s4 + 2) * (s4 + 3)) / 24 +
  (s3 * (s3 + 1) * (s3 + 2)) / 6 +
  (s2 * (s2 + 1)) / 2 + s1

/-! ## 4. Generic 1D Exact Integer Polynomial & Bernstein Checker -/

/-- Binary subdivision tree for 1D de Casteljau Bernstein certification on `[0, 1]`. -/
inductive BTree where
  | leaf : BTree
  | split : BTree → BTree → BTree
  deriving Repr, DecidableEq

/-- Add two univariate integer polynomials (LSB-first: `[a₀, a₁, ...]`). -/
def polyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => withInt (x + y) fun s => s :: polyAdd xs ys

/-- Scale a univariate integer polynomial by `c`. -/
def polyScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => withInt (c * x) fun s => s :: polyScale c xs

/-- Multiply a univariate integer polynomial `p(t)` by `(c0 + c1 * t)`. -/
def polyMulLin (c0 c1 : Int) (p : List Int) : List Int :=
  polyAdd (polyScale c0 p) (0 :: polyScale c1 p)

/-- Exact affine substitution `x = (lo + span * t) / den` scaled by `den^(p.length - 1)`:
returns the integer monomial coefficients of `den^(p.length - 1) * p((lo + span * t) / den)`. -/
def polySubAffine (lo span den : Int) : List Int → List Int
  | [] => []
  | [c] => [c]
  | c :: rest =>
    polyAdd [withInt (intPow den rest.length * c) id]
      (polyMulLin lo span (polySubAffine lo span den rest))

/-- `lcm_{0 ≤ k ≤ d} C(d, k)`. -/
def lcmChooseAux (d : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => lcmChooseAux d k (Nat.lcm acc (chooseNat d (k + 1)))

def lcmChoose (d : Nat) : Nat :=
  lcmChooseAux d d 1

/-- Compute `∑_{k=0}^j C(j, k) * w_k` where `w` holds `[(L / C(d, k)) * a_k]`. -/
def bernEntryAux (j : Nat) : Nat → List Int → Int → Int
  | _, [], acc => acc
  | k, wk :: rest, acc =>
    if Nat.blt j k then acc
    else withInt (acc + Int.ofNat (chooseNat j k) * wk) (bernEntryAux j (k + 1) rest)

/-- Scale monomial coefficients `a_k ↦ (L / C(d, k)) * a_k`. -/
def scaleMonForBern (d L : Nat) : Nat → List Int → List Int
  | _, [] => []
  | k, ak :: rest =>
    withInt (Int.ofNat (L / chooseNat d k) * ak) fun wk =>
      wk :: scaleMonForBern d L (k + 1) rest

def monToBernRows (w : List Int) : Nat → Nat → List Int
  | _, 0 => []
  | j, n + 1 => bernEntryAux j 0 w 0 :: monToBernRows w (j + 1) n

/-- Exact degree-`d` (`d = a.length - 1`) monomial-to-Bernstein conversion scaled by `lcmChoose d`. -/
def monToBern (a : List Int) : List Int :=
  match a with
  | [] => []
  | _ :: rest =>
    let d := rest.length
    let L := lcmChoose d
    let w := scaleMonForBern d L 0 a
    monToBernRows w 0 (d + 1)

/-- One de Casteljau pairwise sum step: `[b₀, b₁, ..., b_n] ↦ [b₀+b₁, b₁+b₂, ..., b_{n-1}+b_n]`. -/
def dcStep : List Int → List Int
  | a :: b :: rest => withInt (a + b) fun s => s :: dcStep (b :: rest)
  | _ => []

/-- Left-half de Casteljau Bernstein vector scaled by `2^d`. -/
def dcLeftGo : Nat → List Int → List Int
  | 0, b => match b with | a :: _ => [a] | [] => []
  | k + 1, b =>
    match b with
    | a :: _ => withInt (pow2Int (k + 1) * a) fun h => h :: dcLeftGo k (dcStep b)
    | [] => []

def dcLeft (b : List Int) : List Int :=
  match b with
  | [] => []
  | _ :: rest => dcLeftGo rest.length b

/-- Right-half de Casteljau Bernstein vector scaled by `2^d`. -/
def dcRight (b : List Int) : List Int :=
  (dcLeft b.reverse).reverse

/-- Check that all integers in a list are nonnegative. -/
def allIntNonneg : List Int → Bool
  | [] => true
  | x :: xs => band (intNonneg x) (allIntNonneg xs)

/-- Force WHNF on every integer element of a list. -/
def withIntList {α : Type} : List Int → (List Int → α) → α
  | [], k => k []
  | x :: xs, k => withInt x fun x' => withIntList xs fun xs' => k (x' :: xs')

theorem withIntList_eq {α : Type} (xs : List Int) (k : List Int → α) :
    withIntList xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [withIntList, withInt_eq]
    exact ih (fun xs' => k (x :: xs'))

/-- Check that a Bernstein coefficient list `b` is nonnegative on `[0, 1]` using subdivision tree `tr`. -/
def checkBTree (b : List Int) : BTree → Bool
  | .leaf => allIntNonneg b
  | .split l r =>
    withIntList (dcLeft b) fun bl =>
      band (checkBTree bl l) (withIntList (dcRight b) fun br => checkBTree br r)

/-- Certify `∑ a_k t^k ≥ 0` for all `t ∈ [0, 1]` via `monToBern` + `BTree`. -/
def checkPolyNonneg01 (a : List Int) (tr : BTree) : Bool :=
  withIntList (monToBern a) fun b => checkBTree b tr

/-- Certify `∑ a_k x^k ≥ 0` for all `x ∈ [lo / den, hi / den]` (`den > 0`). -/
def checkPolyNonnegIcc (lo hi : Int) (den : Nat) (a : List Int) (tr : BTree) : Bool :=
  band (Nat.blt 0 den)
    (withIntList (polySubAffine lo (hi - lo) (Int.ofNat den) a) fun sub =>
      checkPolyNonneg01 sub tr)

/-! ## 5. Exact 4D Polynomial SOS Checker (`PolySOSCert`) -/

/-- A 4D monomial `x^ix y^iy H^iH K^iK` in centered coordinates `x = 2a-1, y = 2b-1, H = 2h, K = 2k`. -/
abbrev Mon4 := Nat × Nat × Nat × Nat

/-- The 8 nonnegative linear domain forms on `a ± h, b ± k ∈ [0, 1]`. -/
inductive Lin4 where
  | xpH   -- 1 + x + H = 2(a + h) >= 0
  | xmH   -- 1 - x - H = 2(1 - a - h) >= 0
  | xpNH  -- 1 + x - H = 2(a - h) >= 0
  | xmNH  -- 1 - x + H = 2(1 - a + h) >= 0
  | ypK   -- 1 + y + K = 2(b + k) >= 0
  | ymK   -- 1 - y - K = 2(1 - b - k) >= 0
  | ypNK  -- 1 + y - K = 2(b - k) >= 0
  | ymNK  -- 1 - y + K = 2(1 - b + k) >= 0
  deriving Repr, DecidableEq

/-- Sparse representation of a `Lin4` form as `(Mon4, Int)` terms. -/
def lin4Terms : Lin4 → List (Mon4 × Int)
  | .xpH  => [((0, 0, 0, 0), 1), ((1, 0, 0, 0),  1), ((0, 0, 1, 0),  1)]
  | .xmH  => [((0, 0, 0, 0), 1), ((1, 0, 0, 0), -1), ((0, 0, 1, 0), -1)]
  | .xpNH => [((0, 0, 0, 0), 1), ((1, 0, 0, 0),  1), ((0, 0, 1, 0), -1)]
  | .xmNH => [((0, 0, 0, 0), 1), ((1, 0, 0, 0), -1), ((0, 0, 1, 0),  1)]
  | .ypK  => [((0, 0, 0, 0), 1), ((0, 1, 0, 0),  1), ((0, 0, 0, 1),  1)]
  | .ymK  => [((0, 0, 0, 0), 1), ((0, 1, 0, 0), -1), ((0, 0, 0, 1), -1)]
  | .ypNK => [((0, 0, 0, 0), 1), ((0, 1, 0, 0),  1), ((0, 0, 0, 1), -1)]
  | .ymNK => [((0, 0, 0, 0), 1), ((0, 1, 0, 0), -1), ((0, 0, 0, 1),  1)]

/-- Multiply two sparse 4D integer polynomials (without merging; multipliers have ≤ 9 terms). -/
def mulMon4 (m1 m2 : Mon4) : Mon4 :=
  (m1.1 + m2.1, m1.2.1 + m2.2.1, m1.2.2.1 + m2.2.2.1, m1.2.2.2 + m2.2.2.2)

/-- Insert/merge a single `(Mon4, Int)` term into a sparse 4D polynomial, dropping exact zeros. -/
def addTermSparse4 (m : Mon4) (c : Int) : List (Mon4 × Int) → List (Mon4 × Int)
  | [] => if intEq c 0 then [] else [(m, c)]
  | (m', c') :: rest =>
    if m == m' then
      let s := c + c'
      if intEq s 0 then rest else (m', s) :: rest
    else (m', c') :: addTermSparse4 m c rest

def mulSparse4 (p q : List (Mon4 × Int)) : List (Mon4 × Int) :=
  p.foldl (fun acc (m1, c1) =>
    q.foldl (fun acc2 (m2, c2) =>
      addTermSparse4 (mulMon4 m1 m2) (c1 * c2) acc2) acc) []

/-- Expand a list of `Lin4` factors into a sparse 4D polynomial. -/
def expandLin4Prod : List Lin4 → List (Mon4 × Int)
  | [] => [((0, 0, 0, 0), 1)]
  | l :: ls => mulSparse4 (lin4Terms l) (expandLin4Prod ls)

/-- One SOS Gram block `g_k · (cScale · v_k^T (C_k C_k^T) v_k + rScale · v_k^T R_k v_k)`
averaged over `(H, K) ↦ (-H, -K)` (keeping only even `iH + iK` monomials). -/
structure PolySOSBlock where
  mult : List Lin4
  basis : List Mon4
  cScale : Int
  cRows : List (List Int)
  rScale : Int
  rDiag : List Int
  rOff : List (Nat × Nat × Int)
  deriving Repr

/-- Complete exact 4D Polynomial SOS certificate for `P(a, b) = (1 / pDen) ∑ c (2a-1)^i (2b-1)^j`. -/
structure PolySOSCert where
  depth : Nat
  rNum : Int
  rDen : Nat
  pDen : Nat
  lhsScale : Nat
  pTerms : List (Nat × Nat × Int)
  blocks : List PolySOSBlock
  deriving Repr

/-! ### Diagonal Dominance Check for Sparse Symmetric `R` -/

def rowAbsSum (i : Nat) : List (Nat × Nat × Int) → Int → Int
  | [], acc => acc
  | (a, b, v) :: rest, acc =>
    if Bool.or (Nat.beq a i) (Nat.beq b i) then
      withInt (acc + intAbs v) (rowAbsSum i rest)
    else
      rowAbsSum i rest acc

def checkOffBounds (m : Nat) : List (Nat × Nat × Int) → Bool
  | [] => true
  | (i, j, _) :: rest =>
    band (band (Nat.blt i j) (Nat.blt j m)) (checkOffBounds m rest)

def checkDiagDomRows (rOff : List (Nat × Nat × Int)) : Nat → List Int → Bool
  | _, [] => true
  | i, d :: ds =>
    band (intLe (rowAbsSum i rOff 0) d) (checkDiagDomRows rOff (i + 1) ds)

def checkDiagDom (rDiag : List Int) (rOff : List (Nat × Nat × Int)) : Bool :=
  band (checkOffBounds rDiag.length rOff) (checkDiagDomRows rOff 0 rDiag)

/-! ### Accumulating `lhsScale * rDen * pDen * Δ_r P` into `IntTree` -/

/-- Add `coeff * EvenPart(multPoly * mon)` into `IntTree d` (with sign `+1` or `-1` baked into `coeff`). -/
def addEvenMultMon {d : Nat} (multPoly : List (Mon4 × Int)) (mon : Mon4) (coeff : Int)
    (st : IntTree d × Bool) : IntTree d × Bool :=
  if intEq coeff 0 then st
  else
    withInt coeff fun c =>
      multPoly.foldl (fun acc (mm, mc) =>
        let m := mulMon4 mon mm
        if Nat.beq (Nat.mod (m.2.2.1 + m.2.2.2) 2) 0 then
          IntTree.addChecked (encode4 m.1 m.2.1 m.2.2.1 m.2.2.2) (c * mc) acc
        else acc) st

/-- Accumulate `lhsScale * rDen * pDen * Δ_r (c * x^i y^j)` into `IntTree d` using the exact
even/odd binomial expansion (where `(p, q) = (0, 0)` cancels identically!). -/
def addDeltaTermQ {d : Nat} (rNum rDen c_scaled : Int) (i j p : Nat) :
    Nat → IntTree d × Bool → IntTree d × Bool
  | 0, st =>
    -- q = 0: only if p is even and p >= 2
    if Bool.and (Nat.beq (Nat.mod p 2) 0) (Nat.blt 0 p) then
      let w := c_scaled * rDen * Int.ofNat (chooseNat i p)
      IntTree.addChecked (encode4 (i - p) j p 0) w st
    else st
  | q + 1, st =>
    let q' := q + 1
    let st1 := addDeltaTermQ rNum rDen c_scaled i j p q st
    let pOdd := Nat.beq (Nat.mod p 2) 1
    let qOdd := Nat.beq (Nat.mod q' 2) 1
    if Bool.and (!pOdd) (!qOdd) then
      let w := c_scaled * rDen * Int.ofNat (chooseNat i p * chooseNat j q')
      IntTree.addChecked (encode4 (i - p) (j - q') p q') w st1
    else if Bool.and pOdd qOdd then
      let w := c_scaled * rNum * Int.ofNat (chooseNat i p * chooseNat j q')
      IntTree.addChecked (encode4 (i - p) (j - q') p q') w st1
    else st1

def addDeltaTermP {d : Nat} (rNum rDen c_scaled : Int) (i j : Nat) :
    Nat → IntTree d × Bool → IntTree d × Bool
  | 0, st => addDeltaTermQ rNum rDen c_scaled i j 0 j st
  | p + 1, st =>
    let st1 := addDeltaTermP rNum rDen c_scaled i j p st
    addDeltaTermQ rNum rDen c_scaled i j (p + 1) j st1

def addLhsDelta {d : Nat} (rNum : Int) (rDen lhsScale : Nat) (pTerms : List (Nat × Nat × Int))
    (st : IntTree d × Bool) : IntTree d × Bool :=
  let rDenI := Int.ofNat rDen
  let scaleI := Int.ofNat lhsScale
  pTerms.foldl (fun acc (i, j, c) =>
    withInt (scaleI * c) fun cs => addDeltaTermP rNum rDenI cs i j i acc) st

/-! ### Subtracting SOS Blocks `EvenPart(g_k * (cScale * C C^T + rScale * R))` -/

def subCCTInner {d : Nat} (multPoly : List (Mon4 × Int)) (cScale : Int)
    (rowI : List Int) (monI : Mon4) :
    List (List Int) → List Mon4 → IntTree d × Bool → IntTree d × Bool
  | rowJ :: rs, monJ :: ms, st =>
    let prod := withInt (dot rowI rowJ) fun dp =>
      withInt (-(2 * cScale * dp)) id
    let st1 := addEvenMultMon multPoly (mulMon4 monI monJ) prod st
    subCCTInner multPoly cScale rowI monI rs ms st1
  | _, _, st => st

def subCCTAndDiag {d : Nat} (multPoly : List (Mon4 × Int)) (cScale rScale : Int) :
    List (List Int) → List Int → List Mon4 → IntTree d × Bool → IntTree d × Bool
  | rowI :: rs, dI :: ds, monI :: ms, st =>
    let diagCoeff := withInt (dot rowI rowI) fun dp =>
      withInt (-(cScale * dp + rScale * dI)) id
    let st1 := addEvenMultMon multPoly (mulMon4 monI monI) diagCoeff st
    let st2 := subCCTInner multPoly cScale rowI monI rs ms st1
    subCCTAndDiag multPoly cScale rScale rs ds ms st2
  | _, _, _, st => st

def getMon4D (basis : List Mon4) (idx : Nat) : Mon4 :=
  basis.getD idx (0, 0, 0, 0)

def subROff {d : Nat} (multPoly : List (Mon4 × Int)) (rScale : Int) (basis : List Mon4)
    (rOff : List (Nat × Nat × Int)) (st : IntTree d × Bool) : IntTree d × Bool :=
  rOff.foldl (fun acc (i, j, v) =>
    let coeff := withInt (-(2 * rScale * v)) id
    addEvenMultMon multPoly (mulMon4 (getMon4D basis i) (getMon4D basis j)) coeff acc) st

def checkBlockStruct (blk : PolySOSBlock) : Bool :=
  band (intNonneg blk.cScale)
    (band (intNonneg blk.rScale)
      (band (Nat.beq blk.cRows.length blk.basis.length)
        (band (Nat.beq blk.rDiag.length blk.basis.length)
          (checkDiagDom blk.rDiag blk.rOff))))

def subPolySOSBlock {d : Nat} (blk : PolySOSBlock) (st : IntTree d × Bool) : IntTree d × Bool :=
  if !st.2 then st
  else if !checkBlockStruct blk then (st.1, false)
  else
    let multPoly := expandLin4Prod blk.mult
    let st1 := subCCTAndDiag multPoly blk.cScale blk.rScale blk.cRows blk.rDiag blk.basis st
    subROff multPoly blk.rScale blk.basis blk.rOff st1

/-! ### 4 Corner Checks & Complete `checkPolySOSCert` -/

/-- Evaluate `pDen * P(cx, cy)` at a corner `(cx, cy) ∈ {-1, 1}²`. -/
def evalCornerPoly (pTerms : List (Nat × Nat × Int)) (cx cy : Int) : Int :=
  pTerms.foldl (fun acc (i, j, c) =>
    withInt (acc + c * intPow cx i * intPow cy j) id) 0

def checkPolyCorners (pDen : Nat) (pTerms : List (Nat × Nat × Int)) : Bool :=
  band (intLe (evalCornerPoly pTerms (-1) (-1)) 0)
    (band (intLe (evalCornerPoly pTerms (-1) 1) 0)
      (band (intLe (evalCornerPoly pTerms 1 (-1)) 0)
        (intLe (evalCornerPoly pTerms 1 1) (Int.ofNat pDen))))

/-- Complete pure-kernel verifier for a 4D `PolySOSCert`. -/
def checkPolySOSCert (cert : PolySOSCert) : Bool :=
  let okParams :=
    band (Nat.blt 0 cert.rDen)
      (band (intNonneg cert.rNum)
        (band (intLe cert.rNum (Int.ofNat cert.rDen))
          (band (Nat.blt 0 cert.pDen)
            (band (Nat.blt 0 cert.lhsScale)
              (checkPolyCorners cert.pDen cert.pTerms)))))
  if !okParams then false
  else
    let st0 : IntTree cert.depth × Bool := (IntTree.zero cert.depth, true)
    let st1 := addLhsDelta cert.rNum cert.rDen cert.lhsScale cert.pTerms st0
    let st2 := cert.blocks.foldl (fun acc blk => subPolySOSBlock blk acc) st1
    band st2.2 (IntTree.allZero st2.1)

/-! ## 6. Exact 1D Legendre-Dual Upper Bound Check `checkPolyU1D` -/

/-- Certificate proving `∀ α ∈ [0, 1], (1 - τ) α - P(1 - μ, α) ≤ U_cert` for a `PolySOSCert`. -/
structure PolyU1DCert where
  muNum : Int
  muDen : Nat
  tauNum : Int
  tauDen : Nat
  uNum : Int
  uDen : Nat
  deg : Nat
  tree : BTree
  deriving Repr

/-- Build `(c_0, ..., c_d)` representing `muDen^deg * pDen * P(1 - μ, α)` in `y = 2α - 1`,
i.e., `∑_{j=0}^deg c_j y^j` where `x0 = 1 - 2μ = (muDen - 2*muNum) / muDen`. -/
def addAtList (idx : Nat) (val : Int) : List Int → List Int
  | [] => []
  | x :: xs =>
    match idx with
    | 0 => withInt (x + val) fun s => s :: xs
    | k + 1 => x :: addAtList k val xs

def zerosList : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: zerosList n

def polySliceY (muNum : Int) (muDen deg : Nat) (pTerms : List (Nat × Nat × Int)) :
    List Int × Bool :=
  let x0Num := Int.ofNat muDen - 2 * muNum
  let muDenI := Int.ofNat muDen
  pTerms.foldl (fun (acc, ok) (i, j, c) =>
    if !ok then (acc, false)
    else if Nat.blt deg i || Nat.blt deg j then (acc, false)
    else
      let term := withInt (c * intPow x0Num i * intPow muDenI (deg - i)) id
      (addAtList j term acc, true)) (zerosList (deg + 1), true)

/-- Check `∀ α ∈ [0, 1], (1 - τ) α - P(1 - μ, α) ≤ U_cert`, where `y = 2α - 1 ∈ [-1, 1]`.
Clears denominators by `S = muDen^deg * pDen * tauDen * uDen > 0` and substitutes `y = -1 + 2α`
via `polySubAffine (-1) 2 1`! -/
def checkPolyU1D (cert : PolySOSCert) (u : PolyU1DCert) : Bool :=
  let okP :=
    band (Nat.blt 0 cert.pDen)
      (band (Nat.blt 0 u.muDen)
        (band (Nat.blt 0 u.tauDen)
          (band (Nat.blt 0 u.uDen)
            (Nat.blt 0 u.deg))))
  if !okP then false
  else
    let (py, okSlice) := polySliceY u.muNum u.muDen u.deg cert.pTerms
    if !okSlice then false
    else
      -- In α ∈ [0, 1], y = 2α - 1 = (-1 + 2*α) / 1:
      -- `pa` = coefficients of `muDen^deg * pDen * P(1 - μ, α)` in `α`!
      let pa := polySubAffine (-1) 2 1 py
      -- Scale `pa` by `tauDen * uDen` and add `muDen^deg * pDen * (tauDen * uNum - (tauDen - tauNum) * uDen * α)`:
      let muPow := intPow (Int.ofNat u.muDen) u.deg
      let pDenI := Int.ofNat cert.pDen
      let tauDenI := Int.ofNat u.tauDen
      let uDenI := Int.ofNat u.uDen
      let q0 := withInt (muPow * pDenI * tauDenI * u.uNum) id
      let q1 := withInt (-(muPow * pDenI * (tauDenI - u.tauNum) * uDenI)) id
      let qPoly := polyAdd (polyScale (tauDenI * uDenI) pa) [q0, q1]
      checkPolyNonneg01 qPoly u.tree

/-! ## 7. Fast Single-Pass GMP Kronecker 4D Polynomial SOS Checker (`PolySOSCertKron`) -/

/-- Exact integer bit-shift `c * 2^s` at full GMP speed. -/
def intShiftLeft (c : Int) (s : Nat) : Int :=
  match c with
  | Int.ofNat n => Int.ofNat (Nat.shiftLeft n s)
  | Int.negSucc n => Int.neg (Int.ofNat (Nat.shiftLeft (Nat.add n 1) s))

/-- Total degree of a 4D monomial `Mon4`. -/
def mon4TotDeg (m : Mon4) : Nat :=
  m.1 + m.2.1 + m.2.2.1 + m.2.2.2

/-- Parity of `iH + iK` (`true` iff odd). -/
def mon4OddHK (m : Mon4) : Bool :=
  Nat.beq (Nat.mod (m.2.2.1 + m.2.2.2) 2) 1

/-- Base-`(D + 1)` Kronecker slot index for a 4D monomial `(ix, iy, iH, iK)`. -/
def slot4 (s1 s2 s3 : Nat) (m : Mon4) : Nat :=
  m.1 + s1 * m.2.1 + s2 * m.2.2.1 + s3 * m.2.2.2

/-- Fast Kronecker SOS block storing pre-transposed columns `cCols` (`rank × m`) and an
optional invariance flag `inv` (`true` when `g` is even in `(H, K)` and all basis monomials
share a single `(iH + iK) % 2` parity, halving evaluation work). -/
structure PolySOSBlockKron where
  mult : List Lin4
  basis : List Mon4
  inv : Bool
  cScale : Int
  cCols : List (List Int)
  rScale : Int
  rDiag : List Int
  rOff : List (Nat × Nat × Int)
  deriving Repr

/-- Complete fast GMP Kronecker 4D Polynomial SOS certificate. -/
structure PolySOSCertKron where
  deg : Nat
  bits : Nat
  rNum : Int
  rDen : Nat
  pDen : Nat
  lhsScale : Nat
  pTerms : List (Nat × Nat × Int)
  blocks : List PolySOSBlockKron
  deriving Repr

def listIntL1Aux : List Int → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => withNat (acc + x.natAbs) (listIntL1Aux xs)

def listIntL1 (xs : List Int) : Nat :=
  listIntL1Aux xs 0

def sumColL1SqAux : List (List Int) → Nat → Nat
  | [], acc => acc
  | col :: cols, acc =>
    let l1 := listIntL1 col
    withNat (acc + l1 * l1) (sumColL1SqAux cols)

def rOffL1Aux : List (Nat × Nat × Int) → Nat → Nat
  | [], acc => acc
  | (_, _, v) :: rest, acc => withNat (acc + v.natAbs) (rOffL1Aux rest)

def sparse4L1Aux : List (Mon4 × Int) → Nat → Nat
  | [], acc => acc
  | (_, c) :: rest, acc => withNat (acc + c.natAbs) (sparse4L1Aux rest)

def allColsLen (m : Nat) : List (List Int) → Bool
  | [] => true
  | col :: cols => band (Nat.beq col.length m) (allColsLen m cols)

def allBasisDegOk (D multLen : Nat) : List Mon4 → Bool
  | [] => true
  | m :: ms => band (Nat.ble (2 * mon4TotDeg m + multLen) D) (allBasisDegOk D multLen ms)

def allEvenHKMult : List (Mon4 × Int) → Bool
  | [] => true
  | (m, _) :: rest => band (!mon4OddHK m) (allEvenHKMult rest)

def allSameParity (par : Bool) : List Mon4 → Bool
  | [] => true
  | m :: ms => band (mon4OddHK m == par) (allSameParity par ms)

def checkBlockInvOk (multTerms : List (Mon4 × Int)) (basis : List Mon4) : Bool :=
  band (allEvenHKMult multTerms)
    (match basis with
     | [] => true
     | m0 :: ms => allSameParity (mon4OddHK m0) ms)

def checkBlockStructKron (D : Nat) (blk : PolySOSBlockKron) (multTerms : List (Mon4 × Int)) : Bool :=
  let m := blk.basis.length
  band (intNonneg blk.cScale)
    (band (intNonneg blk.rScale)
      (band (allColsLen m blk.cCols)
        (band (Nat.beq blk.rDiag.length m)
          (band (checkDiagDom blk.rDiag blk.rOff)
            (band (allBasisDegOk D blk.mult.length blk.basis)
              (if blk.inv then checkBlockInvOk multTerms blk.basis else true))))))

def allPTermsDegOk (D : Nat) : List (Nat × Nat × Int) → Bool
  | [] => true
  | (i, j, _) :: rest => band (Nat.ble (i + j) D) (allPTermsDegOk D rest)

/-- `L_1` majorant for `2 * lhsScale * rDen * pDen * Δ_r P`. -/
def lhsDeltaL1Aux (scale2RDen : Nat) : List (Nat × Nat × Int) → Nat → Nat
  | [], acc => acc
  | (i, j, c) :: rest, acc =>
    let term := scale2RDen * c.natAbs * Nat.shiftLeft 1 (i + j)
    withNat (acc + term) (lhsDeltaL1Aux scale2RDen rest)

/-- `L_1` majorant for one Kronecker SOS block (`g(+) Q(+) + g(-) Q(-)`). -/
def blockKronL1 (multTerms : List (Mon4 × Int)) (blk : PolySOSBlockKron) : Nat :=
  let gMaj := sparse4L1Aux multTerms 0
  let cMaj := blk.cScale.natAbs * sumColL1SqAux blk.cCols 0
  let rMaj := blk.rScale.natAbs * (listIntL1 blk.rDiag + 2 * rOffL1Aux blk.rOff 0)
  2 * gMaj * (cMaj + rMaj)

/-- Evaluate `2 * lhsScale * rDen * pDen * Δ_r P` at the 4D Kronecker point via exact binomial sums. -/
def evalDeltaKronQ (B s1 s2 s3 : Nat) (rNum rDen c2 : Int) (i j p : Nat) : Nat → Int → Int
  | 0, acc =>
    if Bool.and (Nat.beq (Nat.mod p 2) 0) (Nat.blt 0 p) then
      let w := c2 * rDen * Int.ofNat (chooseNat i p)
      withInt (Int.add acc (intShiftLeft w (Nat.mul B (slot4 s1 s2 s3 (i - p, j, p, 0))))) id
    else acc
  | q + 1, acc =>
    let q' := q + 1
    let acc1 := evalDeltaKronQ B s1 s2 s3 rNum rDen c2 i j p q acc
    let pOdd := Nat.beq (Nat.mod p 2) 1
    let qOdd := Nat.beq (Nat.mod q' 2) 1
    if Bool.and (!pOdd) (!qOdd) then
      let w := c2 * rDen * Int.ofNat (chooseNat i p * chooseNat j q')
      withInt (Int.add acc1 (intShiftLeft w (Nat.mul B (slot4 s1 s2 s3 (i - p, j - q', p, q'))))) id
    else if Bool.and pOdd qOdd then
      let w := c2 * rNum * Int.ofNat (chooseNat i p * chooseNat j q')
      withInt (Int.add acc1 (intShiftLeft w (Nat.mul B (slot4 s1 s2 s3 (i - p, j - q', p, q'))))) id
    else acc1

def evalDeltaKronP (B s1 s2 s3 : Nat) (rNum rDen c2 : Int) (i j : Nat) : Nat → Int → Int
  | 0, acc => evalDeltaKronQ B s1 s2 s3 rNum rDen c2 i j 0 j acc
  | p + 1, acc =>
    let acc1 := evalDeltaKronP B s1 s2 s3 rNum rDen c2 i j p acc
    evalDeltaKronQ B s1 s2 s3 rNum rDen c2 i j (p + 1) j acc1

def evalLhsDeltaKron (B s1 s2 s3 : Nat) (rNum : Int) (rDen lhsScale : Nat)
    (pTerms : List (Nat × Nat × Int)) : Int :=
  let rDenI := Int.ofNat rDen
  let scale2 := Int.ofNat (2 * lhsScale)
  pTerms.foldl (fun acc (i, j, c) =>
    withInt (scale2 * c) fun c2 => evalDeltaKronP B s1 s2 s3 rNum rDenI c2 i j i acc) 0

/-- Evaluate one column `∑ c_i m_i` at `+` only (used when `blk.inv = true`). -/
def evalColKronPosAux (B s1 s2 s3 : Nat) : List Int → List Mon4 → Int → Int
  | c :: cs, m :: ms, acc =>
    if intEq c 0 then evalColKronPosAux B s1 s2 s3 cs ms acc
    else
      withInt (Int.add acc (intShiftLeft c (Nat.mul B (slot4 s1 s2 s3 m))))
        (evalColKronPosAux B s1 s2 s3 cs ms)
  | _, _, acc => acc

def sumColsKronPosAux (B s1 s2 s3 : Nat) (basis : List Mon4) : List (List Int) → Int → Int
  | [], acc => acc
  | col :: cols, acc =>
    let v := evalColKronPosAux B s1 s2 s3 col basis 0
    withInt (Int.add acc (Int.mul v v)) (sumColsKronPosAux B s1 s2 s3 basis cols)

/-- Evaluate one column `∑ c_i m_i` at BOTH `(+H,+K)` and `(-H,-K)`. -/
def evalColKronBothAux (B s1 s2 s3 : Nat) : List Int → List Mon4 → Int → Int → Int × Int
  | c :: cs, m :: ms, ap, an =>
    if intEq c 0 then evalColKronBothAux B s1 s2 s3 cs ms ap an
    else
      let term := intShiftLeft c (Nat.mul B (slot4 s1 s2 s3 m))
      let ap' := Int.add ap term
      let an' := if mon4OddHK m then Int.sub an term else Int.add an term
      withInt ap' fun ap'' => withInt an' fun an'' =>
        evalColKronBothAux B s1 s2 s3 cs ms ap'' an''
  | _, _, ap, an => (ap, an)

def sumColsKronBothAux (B s1 s2 s3 : Nat) (basis : List Mon4) :
    List (List Int) → Int → Int → Int × Int
  | [], sp, sn => (sp, sn)
  | col :: cols, sp, sn =>
    let (vp, vn) := evalColKronBothAux B s1 s2 s3 col basis 0 0
    withInt (Int.add sp (Int.mul vp vp)) fun sp' =>
    withInt (Int.add sn (Int.mul vn vn)) fun sn' =>
      sumColsKronBothAux B s1 s2 s3 basis cols sp' sn'

def evalRDiagKronAux (B s1 s2 s3 : Nat) : List Int → List Mon4 → Int → Int
  | d :: ds, m :: ms, acc =>
    if intEq d 0 then evalRDiagKronAux B s1 s2 s3 ds ms acc
    else
      withInt (Int.add acc (intShiftLeft d (Nat.mul B (slot4 s1 s2 s3 (mulMon4 m m)))))
        (evalRDiagKronAux B s1 s2 s3 ds ms)
  | _, _, acc => acc

def evalROffKronPosAux (B s1 s2 s3 : Nat) (basis : List Mon4) :
    List (Nat × Nat × Int) → Int → Int
  | [], acc => acc
  | (i, j, v) :: rest, acc =>
    if intEq v 0 then evalROffKronPosAux B s1 s2 s3 basis rest acc
    else
      let m := mulMon4 (getMon4D basis i) (getMon4D basis j)
      withInt (Int.add acc (intShiftLeft (Int.mul 2 v) (Nat.mul B (slot4 s1 s2 s3 m))))
        (evalROffKronPosAux B s1 s2 s3 basis rest)

def evalROffKronBothAux (B s1 s2 s3 : Nat) (basis : List Mon4) :
    List (Nat × Nat × Int) → Int → Int → Int × Int
  | [], ap, an => (ap, an)
  | (i, j, v) :: rest, ap, an =>
    if intEq v 0 then evalROffKronBothAux B s1 s2 s3 basis rest ap an
    else
      let m := mulMon4 (getMon4D basis i) (getMon4D basis j)
      let term := intShiftLeft (Int.mul 2 v) (Nat.mul B (slot4 s1 s2 s3 m))
      let ap' := Int.add ap term
      let an' := if mon4OddHK m then Int.sub an term else Int.add an term
      withInt ap' fun ap'' => withInt an' fun an'' =>
        evalROffKronBothAux B s1 s2 s3 basis rest ap'' an''

def evalMultKronPosAux (B s1 s2 s3 : Nat) : List (Mon4 × Int) → Int → Int
  | [], acc => acc
  | (m, c) :: rest, acc =>
    withInt (Int.add acc (intShiftLeft c (Nat.mul B (slot4 s1 s2 s3 m))))
      (evalMultKronPosAux B s1 s2 s3 rest)

def evalMultKronBothAux (B s1 s2 s3 : Nat) : List (Mon4 × Int) → Int → Int → Int × Int
  | [], ap, an => (ap, an)
  | (m, c) :: rest, ap, an =>
    let term := intShiftLeft c (Nat.mul B (slot4 s1 s2 s3 m))
    let ap' := Int.add ap term
    let an' := if mon4OddHK m then Int.sub an term else Int.add an term
    withInt ap' fun ap'' => withInt an' fun an'' =>
      evalMultKronBothAux B s1 s2 s3 rest ap'' an''

def evalBlockKron (B s1 s2 s3 : Nat) (multTerms : List (Mon4 × Int)) (blk : PolySOSBlockKron) :
    Int :=
  if blk.inv then
    let gp := evalMultKronPosAux B s1 s2 s3 multTerms 0
    let cp := sumColsKronPosAux B s1 s2 s3 blk.basis blk.cCols 0
    let rd := evalRDiagKronAux B s1 s2 s3 blk.rDiag blk.basis 0
    let ro := evalROffKronPosAux B s1 s2 s3 blk.basis blk.rOff 0
    let qp := Int.add (Int.mul blk.cScale cp) (Int.mul blk.rScale (Int.add rd ro))
    Int.mul 2 (Int.mul gp qp)
  else
    let (gp, gn) := evalMultKronBothAux B s1 s2 s3 multTerms 0 0
    let (cp, cn) := sumColsKronBothAux B s1 s2 s3 blk.basis blk.cCols 0 0
    let rd := evalRDiagKronAux B s1 s2 s3 blk.rDiag blk.basis 0
    let (rop, ron) := evalROffKronBothAux B s1 s2 s3 blk.basis blk.rOff 0 0
    let qp := Int.add (Int.mul blk.cScale cp) (Int.mul blk.rScale (Int.add rd rop))
    let qn := Int.add (Int.mul blk.cScale cn) (Int.mul blk.rScale (Int.add rd ron))
    Int.add (Int.mul gp qp) (Int.mul gn qn)

def checkAndEvalBlocksKron (D B s1 s2 s3 : Nat) :
    List PolySOSBlockKron → Int → Nat → Int × Nat × Bool
  | [], accVal, accMaj => (accVal, accMaj, true)
  | blk :: rest, accVal, accMaj =>
    let multTerms := expandLin4Prod blk.mult
    if !checkBlockStructKron D blk multTerms then (accVal, accMaj, false)
    else
      let bv := evalBlockKron B s1 s2 s3 multTerms blk
      let bm := blockKronL1 multTerms blk
      withInt (Int.add accVal bv) fun v' =>
      withNat (accMaj + bm) fun m' =>
        checkAndEvalBlocksKron D B s1 s2 s3 rest v' m'

/-- Complete pure-kernel fast GMP Kronecker verifier for a 4D `PolySOSCertKron`. -/
def checkPolySOSCertKron (cert : PolySOSCertKron) : Bool :=
  let okParams :=
    band (Nat.blt 0 cert.rDen)
      (band (intNonneg cert.rNum)
        (band (intLe cert.rNum (Int.ofNat cert.rDen))
          (band (Nat.blt 0 cert.pDen)
            (band (Nat.blt 0 cert.lhsScale)
              (band (Nat.blt 0 cert.bits)
                (band (allPTermsDegOk cert.deg cert.pTerms)
                  (checkPolyCorners cert.pDen cert.pTerms)))))))
  if !okParams then false
  else
    let base := cert.deg + 1
    let s1 := base
    let s2 := s1 * base
    let s3 := s2 * base
    let (rhsVal, rhsMaj, okBlks) := checkAndEvalBlocksKron cert.deg cert.bits s1 s2 s3 cert.blocks 0 0
    if !okBlks then false
    else
      let lhsMaj := lhsDeltaL1Aux (2 * cert.lhsScale * cert.rDen) cert.pTerms 0
      if !Nat.blt (lhsMaj + rhsMaj) (Nat.shiftLeft 1 cert.bits) then false
      else
        let lhsVal := evalLhsDeltaKron cert.bits s1 s2 s3 cert.rNum cert.rDen cert.lhsScale cert.pTerms
        intEq lhsVal rhsVal

/-- Exact 1D Legendre-dual upper bound verifier for a `PolySOSCertKron`. -/
def checkPolyU1DKron (cert : PolySOSCertKron) (u : PolyU1DCert) : Bool :=
  let okP :=
    band (Nat.blt 0 cert.pDen)
      (band (Nat.blt 0 u.muDen)
        (band (Nat.blt 0 u.tauDen)
          (band (Nat.blt 0 u.uDen)
            (Nat.blt 0 u.deg))))
  if !okP then false
  else
    let (py, okSlice) := polySliceY u.muNum u.muDen u.deg cert.pTerms
    if !okSlice then false
    else
      let pa := polySubAffine (-1) 2 1 py
      let muPow := intPow (Int.ofNat u.muDen) u.deg
      let pDenI := Int.ofNat cert.pDen
      let tauDenI := Int.ofNat u.tauDen
      let uDenI := Int.ofNat u.uDen
      let q0 := withInt (muPow * pDenI * tauDenI * u.uNum) id
      let q1 := withInt (-(muPow * pDenI * (tauDenI - u.tauNum) * uDenI)) id
      let qPoly := polyAdd (polyScale (tauDenI * uDenI) pa) [q0, q1]
      checkPolyNonneg01 qPoly u.tree

end YuQ9.Ell.PolySOSEval


