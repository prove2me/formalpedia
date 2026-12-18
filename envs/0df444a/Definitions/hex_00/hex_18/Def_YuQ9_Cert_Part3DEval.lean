-- Prove2me | Definitions.hex_00.hex_18.Def_YuQ9_Cert_Part3DEval
-- name    : YuQ9_Cert_Part3DEval
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:18:51.454079+00:00
-- url     : https://prove2.me/theorems/0018333d-b70b-56ba-954e-ec5ac18ed752
-- title:
--   YuQ9.Cert.Part3DEval: verbatim lift of upstream YuQ9/Cert/Part3DEval.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/Part3DEval.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 57 public constants, 0 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 557-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-!
# `YuQ9.Cert.Part3DEval`: Universal 3D Partition Engine (Computational Core)

Pure Lean 4 core (`Init` only — **ZERO Mathlib imports**) so that large 3D partition trees,
root grids, and slab covers replayed with `decide +kernel` run at full GMP speed.

Provides:
* Strict zero-lambda Boolean combinators (`band`, `bor`, `bsel`) via `Bool.casesOn` and
  call-by-value WHNF helpers (`withNat`, `withInt`).
* Fast zero-allocation exact `Int` comparisons (`intBle`, `intBlt`, `intBeq`), bit-shift
  (`intShiftLeft`), and binary exponentiation (`intPow`).
* Exact rationals `QInt := (n : Int, d : Nat)` with positivity check `QInt.valid` (`0 < d`),
  exact order (`qLe`, `qLt`, `qEq`), exact arithmetic (`qAdd`, `qSub`, `qMul`, `qDiv`, `qNeg`,
  `qMid`, `qNorm`).
* 3D rational boxes `Box3D`, binary axis split trees `PartTree3D`, Cartesian root grids
  `RootGrid3D` (matching `exterior_w1_mid_cover.json`, `exterior_high_rho_cover.json`, and
  `q9_cover.json.gz`), contiguous `r`-slab forests `Slab3D`, and lightweight 1D interval lists
  `Interval1Q` for sharded cover assembly.

Real-number semantics and soundness theorems live in `YuQ9.Cert.Part3D`.
-/

set_option autoImplicit false

namespace YuQ9.Cert

/-! ## Strict Combinators and Fast GMP `Int` Primitives -/

/-- Short-circuiting Boolean conjunction via `Bool.casesOn` (kernel-friendly, zero lambdas). -/
def band (x y : Bool) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) x false
    (Bool.casesOn (motive := fun _ => Bool) y false true)

/-- Short-circuiting Boolean disjunction via `Bool.casesOn`. -/
def bor (x y : Bool) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) x
    (Bool.casesOn (motive := fun _ => Bool) y false true) true

/-- Conditional `if c then t else e` via `Bool.casesOn`. -/
def bsel {α : Type} (c : Bool) (t e : α) : α :=
  Bool.casesOn (motive := fun _ => α) c e t

/-- Force call-by-value WHNF reduction of `n : Nat` before calling `k`. -/
def withNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | Nat.succ m => k (Nat.succ m)

/-- Force call-by-value WHNF reduction of `z : Int` before calling `k`. -/
def withInt {α : Type} (z : Int) (k : Int → α) : α :=
  match z with
  | Int.ofNat n => withNat n fun m => k (Int.ofNat m)
  | Int.negSucc n => withNat n fun m => k (Int.negSucc m)

/-- Exact `a ≤ b` on `Int` using only kernel `Nat.ble` (zero allocation). -/
def intBle (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.ble m n
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc m, Int.negSucc n => Nat.ble n m

/-- Exact `a < b` on `Int` using only kernel `Nat.blt` (zero allocation). -/
def intBlt (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.blt m n
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc m, Int.negSucc n => Nat.blt n m

/-- Exact `a = b` on `Int` using only kernel `Nat.beq` (zero allocation). -/
def intBeq (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.beq m n
  | Int.negSucc m, Int.negSucc n => Nat.beq m n
  | _, _ => false

/-- Exact `z * 2 ^ s` on `Int` using a single GMP `Nat.shiftLeft`. -/
def intShiftLeft (z : Int) (s : Nat) : Int :=
  match z with
  | Int.ofNat n => Int.ofNat (Nat.shiftLeft n s)
  | Int.negSucc n => Int.negSucc (Nat.sub (Nat.shiftLeft (Nat.add n 1) s) 1)

/-- Exact division of `z : Int` by `g : Nat` when `0 < g` and `g ∣ z.natAbs`. -/
def intDivExact (z : Int) (g : Nat) : Int :=
  match z with
  | Int.ofNat a => Int.ofNat (Nat.div a g)
  | Int.negSucc a =>
    let q := Nat.div (Nat.add a 1) g
    bsel (Nat.beq q 0) (Int.ofNat 0) (Int.negSucc (Nat.sub q 1))

/-- Binary exponentiation `a ^ n` on `Int` via structural recursion on `n`?
Uses fuel-free squaring on `Nat` power of `2`? For pure structural recursion without `wf`,
we use a simple tail-recursive loop over the bits of `n` bounded by `n`, or direct structural
recursion for small exponents `n ≤ 20` (typical polynomial degrees). -/
def intPowAux : Nat → Int → Int → Int
  | 0, _, acc => acc
  | Nat.succ k, a, acc => intPowAux k a (Int.mul acc a)

/-- Exact integer power `a ^ n` (structural, tail-recursive, fast for polynomial degrees). -/
def intPow (a : Int) (n : Nat) : Int :=
  intPowAux n a (Int.ofNat 1)

/-- Least common multiple on `Nat` (pure `Init`, zero when either input is `0`). -/
def natLcm (a b : Nat) : Nat :=
  bsel (Nat.beq a 0) 0 (Nat.mul (Nat.div a (Nat.gcd a b)) b)

/-! ## Exact Rationals `QInt` -/

/-- Exact rational `n / d` (valid when `0 < d`). -/
structure QInt where
  n : Int
  d : Nat
  deriving Repr, DecidableEq

namespace QInt

/-- Denominator positivity check `0 < q.d`. -/
def valid (q : QInt) : Bool := Nat.blt 0 q.d

/-- Embed an integer `z` as `z / 1`. -/
def ofInt (z : Int) : QInt := ⟨z, 1⟩

/-- Embed a natural number `k` as `k / 1`. -/
def ofNat (k : Nat) : QInt := ⟨Int.ofNat k, 1⟩

/-- Rational `0`. -/
def zero : QInt := ⟨Int.ofNat 0, 1⟩

/-- Rational `1`. -/
def one : QInt := ⟨Int.ofNat 1, 1⟩

/-- Rational `1 / 2`. -/
def half : QInt := ⟨Int.ofNat 1, 2⟩

end QInt

/-- Reduce `q : QInt` by `gcd(|n|, d)` to prevent denominator growth across recursive splits. -/
def qNorm (q : QInt) : QInt :=
  let g := Nat.gcd q.n.natAbs q.d
  bsel (Nat.beq g 0) q ⟨intDivExact q.n g, Nat.div q.d g⟩

/-- Exact order `x ≤ y` (also checks `0 < x.d` and `0 < y.d`). -/
def qLe (x y : QInt) : Bool :=
  band x.valid (band y.valid (intBle (Int.mul x.n (Int.ofNat y.d)) (Int.mul y.n (Int.ofNat x.d))))

/-- Exact strict order `x < y` (also checks `0 < x.d` and `0 < y.d`). -/
def qLt (x y : QInt) : Bool :=
  band x.valid (band y.valid (intBlt (Int.mul x.n (Int.ofNat y.d)) (Int.mul y.n (Int.ofNat x.d))))

/-- Exact rational equality `x = y` (also checks `0 < x.d` and `0 < y.d`). -/
def qEq (x y : QInt) : Bool :=
  band x.valid (band y.valid (intBeq (Int.mul x.n (Int.ofNat y.d)) (Int.mul y.n (Int.ofNat x.d))))

/-- Negation `-x`. -/
def qNeg (x : QInt) : QInt := ⟨Int.neg x.n, x.d⟩

/-- Exact rational sum `x + y`. -/
def qAdd (x y : QInt) : QInt :=
  ⟨Int.add (Int.mul x.n (Int.ofNat y.d)) (Int.mul y.n (Int.ofNat x.d)), Nat.mul x.d y.d⟩

/-- Exact rational difference `x - y`. -/
def qSub (x y : QInt) : QInt :=
  ⟨Int.sub (Int.mul x.n (Int.ofNat y.d)) (Int.mul y.n (Int.ofNat x.d)), Nat.mul x.d y.d⟩

/-- Exact rational product `x * y`. -/
def qMul (x y : QInt) : QInt :=
  ⟨Int.mul x.n y.n, Nat.mul x.d y.d⟩

/-- Exact rational quotient `x / y` (normalized sign so denominator is `> 0` whenever `y.n ≠ 0` and `x.d > 0`). -/
def qDiv (x y : QInt) : QInt :=
  match y.n with
  | Int.ofNat 0 => ⟨Int.ofNat 0, 0⟩
  | Int.ofNat (Nat.succ k) => ⟨Int.mul x.n (Int.ofNat y.d), Nat.mul x.d (Nat.succ k)⟩
  | Int.negSucc k => ⟨Int.neg (Int.mul x.n (Int.ofNat y.d)), Nat.mul x.d (Nat.add k 1)⟩

/-- Exact midpoint `(x + y) / 2` (reduced by `qNorm`). -/
def qMid (x y : QInt) : QInt :=
  qNorm ⟨Int.add (Int.mul x.n (Int.ofNat y.d)) (Int.mul y.n (Int.ofNat x.d)),
    Nat.mul 2 (Nat.mul x.d y.d)⟩

/-- Normalized sum / difference / product / quotient (for repeated geometric splits). -/
def qAddN (x y : QInt) : QInt := qNorm (qAdd x y)
def qSubN (x y : QInt) : QInt := qNorm (qSub x y)
def qMulN (x y : QInt) : QInt := qNorm (qMul x y)
def qDivN (x y : QInt) : QInt := qNorm (qDiv x y)

/-! ## 3D Boxes and Binary Split Trees -/

/-- Exact rational 3D box `[rLo, rHi] × [bLo, bHi] × [vLo, vHi]`. -/
structure Box3D where
  rLo : QInt
  rHi : QInt
  bLo : QInt
  bHi : QInt
  vLo : QInt
  vHi : QInt
  deriving Repr, DecidableEq

/-- Check that all 6 endpoints have positive denominators and `lo ≤ hi` on every axis. -/
def boxValid (b : Box3D) : Bool :=
  band (qLe b.rLo b.rHi) (band (qLe b.bLo b.bHi) (qLe b.vLo b.vHi))

/-- Axis of a binary split on a 3D box. -/
inductive SplitAxis
  | axisR
  | axisB
  | axisV
  deriving Repr, DecidableEq

/-- Recursive binary split tree over a 3D box with leaf payload `α`. -/
inductive PartTree3D (α : Type)
  | leaf (payload : α)
  | split (axis : SplitAxis) (mid : QInt) (lo hi : PartTree3D α)
  deriving Repr

/-- Lower half of `box` when splitting along `axis` at `mid`. -/
def splitBoxLo (axis : SplitAxis) (mid : QInt) (box : Box3D) : Box3D :=
  match axis with
  | .axisR => ⟨box.rLo, mid, box.bLo, box.bHi, box.vLo, box.vHi⟩
  | .axisB => ⟨box.rLo, box.rHi, box.bLo, mid, box.vLo, box.vHi⟩
  | .axisV => ⟨box.rLo, box.rHi, box.bLo, box.bHi, box.vLo, mid⟩

/-- Upper half of `box` when splitting along `axis` at `mid`. -/
def splitBoxHi (axis : SplitAxis) (mid : QInt) (box : Box3D) : Box3D :=
  match axis with
  | .axisR => ⟨mid, box.rHi, box.bLo, box.bHi, box.vLo, box.vHi⟩
  | .axisB => ⟨box.rLo, box.rHi, mid, box.bHi, box.vLo, box.vHi⟩
  | .axisV => ⟨box.rLo, box.rHi, box.bLo, box.bHi, mid, box.vHi⟩

/-- Check that `mid` lies in `[lo, hi]` along `axis` (and has positive denominator). -/
def splitMidInBox (axis : SplitAxis) (mid : QInt) (box : Box3D) : Bool :=
  match axis with
  | .axisR => band (qLe box.rLo mid) (qLe mid box.rHi)
  | .axisB => band (qLe box.bLo mid) (qLe mid box.bHi)
  | .axisV => band (qLe box.vLo mid) (qLe mid box.vHi)

/-- Pure-`Init` structural checker for a binary 3D split tree.
Checks `splitMidInBox` at every internal split node and `leafOK` at every leaf. -/
def checkTree3D {α : Type} (leafOK : Box3D → α → Bool) : Box3D → PartTree3D α → Bool
  | box, .leaf payload => leafOK box payload
  | box, .split axis mid lo hi =>
    band (splitMidInBox axis mid box)
      (band (checkTree3D leafOK (splitBoxLo axis mid box) lo)
            (checkTree3D leafOK (splitBoxHi axis mid box) hi))

/-- Count leaves of a `PartTree3D` (utility for diagnostics/statistics). -/
def PartTree3D.leafCount {α : Type} : PartTree3D α → Nat
  | .leaf _ => 1
  | .split _ _ lo hi => Nat.add lo.leafCount hi.leafCount

/-! ## Root Grids, Contiguous Slab Forests, and Sharded Cover Checks -/

/-- A single root cell with explicit box and split tree. -/
structure RootCell3D (α : Type) where
  box : Box3D
  tree : PartTree3D α
  deriving Repr

/-- A 3D Cartesian grid of root cells specified by `R`-, `B`-, and `V`-breakpoint lists
`rPart`, `bPart`, `vPart` (each of length `≥ 2`), together with `(len rPart - 1) * (len bPart - 1) * (len vPart - 1)`
split trees in row-major `(R, B, V)` order (`R` outermost, `V` innermost).
Matches `exterior_w1_mid_cover.json`, `exterior_high_rho_cover.json`, and every slab of `q9_cover.json.gz`. -/
structure RootGrid3D (α : Type) where
  rPart : List QInt
  bPart : List QInt
  vPart : List QInt
  trees : List (PartTree3D α)
  deriving Repr

/-- Last element of a non-empty list of `QInt` (or `QInt.zero` if empty). -/
def lastQ : List QInt → QInt
  | [] => QInt.zero
  | [x] => x
  | _ :: xs => lastQ xs

/-- Check that a breakpoint list `ps` has length `≥ 2` and covers `[lo, hi]` (`p_0 ≤ lo` and `hi ≤ p_last`). -/
def checkPartEndpoints (lo hi : QInt) : List QInt → Bool
  | p0 :: p1 :: rest => band (qLe p0 lo) (qLe hi (lastQ (p1 :: rest)))
  | _ => false

/-- Linear lockstep checker over the `V`-breakpoints, consuming one tree per `V`-interval. -/
def checkGridV {α : Type} (leafOK : Box3D → α → Bool) (rLo rHi bLo bHi : QInt) :
    List QInt → List (PartTree3D α) → Option (List (PartTree3D α))
  | [_], ts => some ts
  | vLo :: vHi :: vs, t :: ts =>
    bsel (band (qLe vLo vHi) (checkTree3D leafOK ⟨rLo, rHi, bLo, bHi, vLo, vHi⟩ t))
      (checkGridV leafOK rLo rHi bLo bHi (vHi :: vs) ts)
      none
  | _, _ => none

/-- Linear lockstep checker over the `B`-breakpoints. -/
def checkGridB {α : Type} (leafOK : Box3D → α → Bool) (rLo rHi : QInt) (vPart : List QInt) :
    List QInt → List (PartTree3D α) → Option (List (PartTree3D α))
  | [_], ts => some ts
  | bLo :: bHi :: bs, ts =>
    bsel (qLe bLo bHi)
      (match checkGridV leafOK rLo rHi bLo bHi vPart ts with
       | some ts' => checkGridB leafOK rLo rHi vPart (bHi :: bs) ts'
       | none => none)
      none
  | _, _ => none

/-- Linear lockstep checker over the `R`-breakpoints. -/
def checkGridR {α : Type} (leafOK : Box3D → α → Bool) (bPart vPart : List QInt) :
    List QInt → List (PartTree3D α) → Option (List (PartTree3D α))
  | [_], ts => some ts
  | rLo :: rHi :: rs, ts =>
    bsel (qLe rLo rHi)
      (match checkGridB leafOK rLo rHi vPart bPart ts with
       | some ts' => checkGridR leafOK bPart vPart (rHi :: rs) ts'
       | none => none)
      none
  | _, _ => none

/-- Pure-`Init` checker for a Cartesian `RootGrid3D`:
verifies that `rPart`, `bPart`, `vPart` each cover the respective axis of `box`, every consecutive
breakpoint pair is nondecreasing, every grid cell's `PartTree3D` passes `checkTree3D leafOK`,
and `grid.trees` has the exact expected length (zero leftover trees). -/
def checkRootGrid3D {α : Type} (leafOK : Box3D → α → Bool) (box : Box3D) (grid : RootGrid3D α) : Bool :=
  band (checkPartEndpoints box.rLo box.rHi grid.rPart)
    (band (checkPartEndpoints box.bLo box.bHi grid.bPart)
      (band (checkPartEndpoints box.vLo box.vHi grid.vPart)
        (match checkGridR leafOK grid.bPart grid.vPart grid.rPart grid.trees with
         | some [] => true
         | _ => false)))

/-- A single `r`-slab covering `[rLo, rHi] × [bLo, bHi] × [vLo, vHi]` via a `RootGrid3D`. -/
structure Slab3D (α : Type) where
  rLo : QInt
  rHi : QInt
  grid : RootGrid3D α
  deriving Repr

/-- Helper checking that a list of slabs starts at or before `cur`, chains contiguously
(`s.rLo ≤ cur`, advancing `cur := s.rHi`), ends at or past `rEnd`, and certifies every slab grid. -/
def checkSlabChain {α : Type} (leafOK : Box3D → α → Bool) (bLo bHi vLo vHi : QInt) :
    QInt → QInt → List (Slab3D α) → Bool
  | cur, rEnd, [] => qLe rEnd cur
  | cur, rEnd, s :: rest =>
    band (qLe s.rLo cur)
      (band (qLe s.rLo s.rHi)
        (band (checkRootGrid3D leafOK ⟨s.rLo, s.rHi, bLo, bHi, vLo, vHi⟩ s.grid)
          (checkSlabChain leafOK bLo bHi vLo vHi s.rHi rEnd rest)))

/-- Pure-`Init` checker for a contiguous `r`-slab forest covering `domain : Box3D`. -/
def checkSlabCover3D {α : Type} (leafOK : Box3D → α → Bool) (domain : Box3D)
    (slabs : List (Slab3D α)) : Bool :=
  match slabs with
  | [] => false
  | s :: rest =>
    band (qLe s.rLo domain.rLo)
      (band (qLe s.rLo s.rHi)
        (band (checkRootGrid3D leafOK ⟨s.rLo, s.rHi, domain.bLo, domain.bHi, domain.vLo, domain.vHi⟩ s.grid)
          (checkSlabChain leafOK domain.bLo domain.bHi domain.vLo domain.vHi s.rHi domain.rHi rest)))

/-- Lightweight 1D rational interval `[lo, hi]` for sharded cover assembly. -/
structure Interval1Q where
  lo : QInt
  hi : QInt
  deriving Repr, DecidableEq

/-- Helper checking a contiguous chain of 1D intervals from `cur` to `hiEnd`. -/
def checkIntervals1DChain : QInt → QInt → List Interval1Q → Bool
  | cur, hiEnd, [] => qLe hiEnd cur
  | cur, hiEnd, iv :: rest =>
    band (qLe iv.lo cur) (band (qLe iv.lo iv.hi) (checkIntervals1DChain iv.hi hiEnd rest))

/-- Pure-`Init` checker that a non-empty list of 1D intervals covers `[loStart, hiEnd]` with zero gaps.
Used by `slabCover3D_sharded` so a master assembly file verifies contiguity of `S` independent
shards in milliseconds with zero re-evaluation of leaf payloads. -/
def checkIntervals1D (loStart hiEnd : QInt) : List Interval1Q → Bool
  | [] => false
  | iv :: rest =>
    band (qLe iv.lo loStart) (band (qLe iv.lo iv.hi) (checkIntervals1DChain iv.hi hiEnd rest))

end YuQ9.Cert


