-- Prove2me | Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B
-- name    : ZeroFreeCerts_89WV1B
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T00:56:54.336893+00:00
-- url     : https://prove2.me/theorems/41535d04-829f-51cd-b8a9-645f8ec0006a
-- title:
--   Core Lean 4 Definitions for One-Factorization Polymer Bounds and Sharp Complex Zero-Free Discs for d-Dimensional SU(N) Wilson Lattice Yang-Mills The
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **One-Factorization Polymer Bounds and Sharp Complex Zero-Free Discs for d-Dimensional SU(N) Wilson Lattice Yang-Mills Theory** (`ARR-2026-6B99M5B5GM89WV1B`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/ZeroFreeCerts.lean` ([AIRR.SCIENCE record `ARR-2026-6B99M5B5GM89WV1B`](https://airr.science/papers/ARR-2026-6B99M5B5GM89WV1B/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "One-Factorization Polymer Bounds and Sharp Complex Zero-Free Discs for d-Dimensional SU(N) Wilson Lattice Yang-Mills Theory", AIRR.SCIENCE record ARR-2026-6B99M5B5GM89WV1B, https://airr.science/papers/ARR-2026-6B99M5B5GM89WV1B/ (DOI: 10.5281/zenodo.24646459) — src/lean/ZeroFreeCerts.lean (definitions)

/-!
# ZeroFreeCerts — Standalone Lean 4.36.0 Kernel Certificates

Zero imports, zero `sorry`, zero `Classical.choice`, zero non-standard axioms.
Uses directed-rounding fixed-point `Nat` arithmetic with scale `S = 10^9`,
accompanied by mechanized soundness proofs `mulUp_sound` and `divUp_sound`.

Verifies:
1. Soundness of upward-rounded fixed-point multiplication and division.
2. Exact 1-factorizations of K_4 (p_4 = 3) and K_6 (p_6 = 5).
3. Exact unit-cube counts 4 * C(d-1, 2) and link-multiplicity bound |E| <= 2|P|.
4. Exact rational Taylor exponential enclosures e^a, e^delta, e^(-K*delta).
5. All 9 peeling + Fernandez-Procacci certificates (3D..6D SU(2) and 4D SU(3)).
6. Exact complex disc area (> 3.61x) and Borel-Caratheodory 4th-power gain (> 13x).
-/

namespace YangMillsZeroFree

set_option maxRecDepth 8192

def S : Nat := 1000000000

/-- Upward-rounded fixed-point multiplication: `mulUp a b / S >= (a / S) * (b / S)`. -/
def mulUp (a b : Nat) : Nat := (a * b + S - 1) / S

/-- Upward-rounded fixed-point division: `divUp a b / S >= a / b` for `b > 0`. -/
def divUp (a b : Nat) : Nat := (a * S + b - 1) / b

/-- Downward-rounded fixed-point multiplication: `mulDn a b / S <= (a / S) * (b / S)`. -/
def mulDn (a b : Nat) : Nat := (a * b) / S

/-- Downward-rounded fixed-point division: `divDn a b / S <= a / b` for `b > 0`. -/
def divDn (a b : Nat) : Nat := (a * S) / b

def powUp (a : Nat) : Nat → Nat
  | 0 => S
  | n + 1 => mulUp a (powUp a n)

def powDn (a : Nat) : Nat → Nat
  | 0 => S
  | n + 1 => mulDn a (powDn a n)

def maxN (a b : Nat) : Nat := if a ≤ b then b else a

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

def natChoose (n k : Nat) : Nat :=
  if k > n then 0 else natFact n / (natFact k * natFact (n - k))

/-- Sound upward-rounded upper bound on `exp(x/S)` for `0 <= x/S < 1/2` via 8th-order Taylor + tail. -/
def expUp (x : Nat) : Nat :=
  let rec go (k : Nat) (acc : Nat) : Nat :=
    match k with
    | 0 => acc + S
    | m + 1 => go m (acc + divUp (powUp x (m + 1)) (natFact (m + 1) * S))
  let tail := divUp (2 * powUp x 9) (natFact 9 * S)
  go 8 0 + tail

/-- Sound downward-rounded lower bound on `exp(x/S) - 1` via 5th-order Taylor truncation. -/
def expm1Dn (x : Nat) : Nat :=
  let rec go (k : Nat) (acc : Nat) : Nat :=
    match k with
    | 0 => acc
    | m + 1 => go m (acc + divDn (powDn x (m + 1)) (natFact (m + 1) * S))
  go 5 0

/-- Sound upward-rounded upper bound on `exp(-x/S) = 1 / exp(x/S)` using 10th-order lower bound on `exp(x/S)`. -/
def expNegUp (x : Nat) : Nat :=
  let rec goDn (k : Nat) (acc : Nat) : Nat :=
    match k with
    | 0 => acc + S
    | m + 1 => goDn m (acc + divDn (powDn x (m + 1)) (natFact (m + 1) * S))
  divUp S (goDn 10 0)

-- =========================================================================
-- 1. EXACT K_4 AND K_6 ONE-FACTORIZATION PROOFS (THEOREM 1 COMBINATORICS)
-- =========================================================================

def isMatching (edges : List (Nat × Nat)) (n : Nat) : Bool :=
  let verts := edges.foldl (fun acc e => acc ++ [e.1, e.2]) []
  edges.all (fun e => e.1 < e.2 && e.2 < n) &&
  verts.length == n &&
  (List.range n).all (fun v => verts.contains v)

def allPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).foldl (fun acc i =>
    acc ++ ((List.range n).filter (fun j => i < j)).map (fun j => (i, j))) []

def isOneFactorization (matchings : List (List (Nat × Nat))) (n : Nat) : Bool :=
  let flat := matchings.foldl (fun acc m => acc ++ m) []
  let target := allPairs n
  matchings.all (fun m => isMatching m n) &&
  flat.length == target.length &&
  target.all (fun e => flat.contains e)

def k4Factorization : List (List (Nat × Nat)) :=
  [[(0, 1), (2, 3)], [(0, 2), (1, 3)], [(0, 3), (1, 2)]]

def k6Factorization : List (List (Nat × Nat)) :=
  [[(0, 5), (1, 4), (2, 3)],
   [(1, 5), (0, 2), (3, 4)],
   [(2, 5), (1, 3), (0, 4)],
   [(3, 5), (2, 4), (0, 1)],
   [(4, 5), (0, 3), (1, 2)]]

-- =========================================================================
-- 2. EXACT UNIT-CUBE COUNTS & LINK-MULTIPLICITY BOUND (THEOREM 2)
-- =========================================================================

-- =========================================================================
-- 3. Z_2 (SU(2)) AND Z_3 (SU(3)) PEELING + FERNANDEZ-PROCACCI VERIFIERS
-- =========================================================================

def sumZ2Up (N : Nat) (wH wI : Nat) (pred : Nat → Nat → Bool) : Nat :=
  (List.range (N + 1)).foldl (fun acc h =>
    (List.range (N + 1 - h)).foldl (fun acc2 i =>
      if pred h i then
        let c := natChoose N h * natChoose (N - h) i
        acc2 + c * mulUp (powUp wH h) (powUp wI i)
      else acc2) acc) 0

def checkSU2Cert (D nCubes minP : Nat) (useCubeSep : Bool)
    (effH effI cubeHi a delta x y v : Nat) : Bool :=
  let ea := expUp a
  let ed := expUp delta
  let cH := mulUp ed effH
  let cI := mulUp ed effI
  let mh := maxN (maxN (mulUp ea x) (divUp y x)) (maxN (divUp x v) (divUp x y))
  let mi := maxN (maxN (mulUp ea v) S) (divUp y v)
  let wH := mulUp cH (powUp mh 3)
  let wI := mulUp cI (powUp mi 3)
  let sOdd  := sumZ2Up (D - 1) wH wI (fun h _ => h % 2 == 1)
  let sSing := sumZ2Up (D - 1) wH wI (fun h i => h % 2 == 0 && 1 ≤ h + i)
  let sEven := sumZ2Up (D - 2) wH wI (fun h _ => h % 2 == 0)
  let rH := mulUp cH (powUp (mulUp ea x) 3)
  let rI := mulUp cI (powUp (mulUp ea v) 3)
  let rSum := sumZ2Up D rH rI (fun h i => h % 2 == 0 && 2 ≤ h + i)
  let emd := expNegUp (minP * delta)
  let rRem := mulUp ea (mulUp emd rSum)
  let rCube := if useCubeSep then nCubes * mulUp cubeHi (powUp ea 12) else 0
  let rTot := rCube + rRem
  let budget := expm1Dn a
  (sOdd < x) && (sSing < v) && (sEven < y) && (rTot < budget)

def multinom3 (N a b c : Nat) : Nat :=
  natFact N / (natFact a * natFact b * natFact c * natFact (N - a - b - c))

def sumZ3Up (N : Nat) (w1 w0 : Nat) (pred : Nat → Nat → Nat → Bool) : Nat :=
  (List.range (N + 1)).foldl (fun acc np =>
    (List.range (N + 1 - np)).foldl (fun acc2 nm =>
      (List.range (N + 1 - np - nm)).foldl (fun acc3 n0 =>
        if pred np nm n0 then
          let c := multinom3 N np nm n0
          acc3 + c * mulUp (powUp w1 (np + nm)) (powUp w0 n0)
        else acc3) acc2) acc) 0

def mod3Eq (pos neg target : Nat) : Bool :=
  (pos + 2 * neg) % 3 == target % 3

def checkSU3Cert (minP : Nat) (useCubeSep : Bool)
    (eff1 eff0 cubeHi a delta x y v : Nat) : Bool :=
  let ea := expUp a
  let ed := expUp delta
  let c1 := mulUp ed eff1
  let c0 := mulUp ed eff0
  let m1 := maxN (maxN (mulUp ea x) S)
              (maxN (divUp y x) (maxN (divUp x v) (divUp x y)))
  let m0 := maxN (maxN (mulUp ea v) S) (divUp y v)
  let w1 := mulUp c1 (powUp m1 3)
  let w0 := mulUp c0 (powUp m0 3)
  let sChg  := sumZ3Up 5 w1 w0 (fun np nm _ => mod3Eq (np + 1) nm 0)
  let sSing := sumZ3Up 5 w1 w0 (fun np nm n0 => mod3Eq np nm 0 && 1 ≤ np + nm + n0)
  let sNeu  := sumZ3Up 4 w1 w0 (fun np nm _ => mod3Eq np nm 0)
  let r1 := mulUp c1 (powUp (mulUp ea x) 3)
  let r0 := mulUp c0 (powUp (mulUp ea v) 3)
  let rSum := sumZ3Up 6 r1 r0 (fun np nm n0 => mod3Eq np nm 0 && 2 ≤ np + nm + n0)
  let emd := expNegUp (minP * delta)
  let rRem := mulUp ea (mulUp emd rSum)
  let rCube := if useCubeSep then 12 * mulUp cubeHi (powUp ea 12) else 0
  let rTot := rCube + rRem
  let budget := expm1Dn a
  (sChg < x) && (sSing < v) && (sNeu < y) && (rTot < budget)

-- =========================================================================
-- 4. ALL 9 CERTIFIED ZERO-FREE DISC THEOREMS (KERNEL-VERIFIED)
-- =========================================================================

-- =========================================================================
-- 5. EXACT BOREL-CARATHEODORY CONTRACTION SPEEDUP (0.171 vs 0.090)
-- =========================================================================

end YangMillsZeroFree


