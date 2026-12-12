-- Prove2me | Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W
-- name    : MacWilliamsChi2CodingCore_9Y783W
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T19:29:48.723509+00:00
-- url     : https://prove2.me/theorems/380ce95b-67bf-55b0-8473-bc12e6348bcf
-- title:
--   Core Lean 4 Definitions for A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classificat
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC Sandwiches for Linear Codes** (`ARR-2026-1KNKW23FZ89Y783W`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/MacWilliamsChi2CodingCore.lean` ([AIRR.SCIENCE record `ARR-2026-1KNKW23FZ89Y783W`](https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean (definitions)

/-
  MacWilliamsChi2CodingCore.lean
  Standalone zero-import Lean 4.36.0 formalization for AIRR.SCIENCE record:
    ARR-2026-1KNKW23FZ89Y783W v2
    "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors,
     Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC
     Sandwiches for Linear Codes"

  Scope:
    - Zero external imports (pure Lean 4.36.0 Init kernel).
    - Zero sorry, zero custom axioms, zero Classical.choice.
    - Part 1: Universal non-singular Bhatia--Davis--Plotkin quadratic inequality,
              exact two-weight equality characterization, and Popoviciu variance bound
              for arbitrary finite nonnegative weight distributions.
    - Part 2: Universal discrete-convexity dual-pair packing floor, exact excess over
              Cauchy--Schwarz, all-length a priori variance floor, Bonisoli equidistance
              necessity, and the a priori variance-sharpened Plotkin master identity.
    - Part 3: Krawtchouk polynomials (K_0, K_1, K_2), exact Pless moment identities,
              Hamming sphere log-concavity, exact chi^2 dual-ratio law and half-rate
              equidivergence, and the algebraic core of the KL--chi^2 classification.
    - Part 4: Universal nonnegative primal--dual hybrid q-SC undetected-error sandwiches,
              strict positivity on (0, 1 - 1/q], and exact equidistance collapse.
    - Part 5: Generator-level finite-field linear code verification over F_2 and F_3
              (Hamming [7,4,3]_2, Simplex [7,3,4]_2, Extended Hamming [8,4,4]_2,
               non-formally-self-dual half-rate [6,3,1]_2 with A != A^perp yet equal chi^2,
               ternary tetracode [4,2,3]_3, k=0 edge case [5,0]_2, full space [5,5,1]_2,
               even-weight E_6 [6,5,2]_2, repetition [6,1,6]_2, plus exact MacWilliams,
               Pless, and chi^2 Parseval checks for Golay [24,12,8]_2 and [12,6,6]_3).
-/

namespace MacWilliamsChi2Coding

/-! ## Helper Arithmetic Lemmas (Constructive, Zero Classical.choice) -/

/-! ## Part 1: Universal Non-Singular Bhatia--Davis--Plotkin and Popoviciu Theorems -/

/-- Weighted count sum N = sum c_i over weight-multiplicity pairs (w_i, c_i). -/
def wCount : List (Nat × Nat) → Int
  | [] => 0
  | (_, c) :: rest => (c : Int) + wCount rest

/-- First weight moment S1 = sum w_i * c_i. -/
def wSum1 : List (Nat × Nat) → Int
  | [] => 0
  | (w, c) :: rest => (c : Int) * (w : Int) + wSum1 rest

/-- Second weight moment S2 = sum w_i^2 * c_i. -/
def wSum2 : List (Nat × Nat) → Int
  | [] => 0
  | (w, c) :: rest => (c : Int) * ((w : Int) * (w : Int)) + wSum2 rest

/-- Bhatia--Davis defect sum: sum c_i * (wmax - w_i) * (w_i - d). -/
def bdDefect (d wmax : Int) : List (Nat × Nat) → Int
  | [] => 0
  | (w, c) :: rest => (c : Int) * ((wmax - (w : Int)) * ((w : Int) - d)) + bdDefect d wmax rest

/-! ## Part 2: Discrete-Convexity Dual-Pair Packing, All-Length Variance Floor,
              Bonisoli Equidistance, and A Priori Variance-Sharpened Plotkin Bound -/

/-- Sum of list of Nat as Int. -/
def sumNatInt : List Nat → Int
  | [] => 0
  | m :: rest => (m : Int) + sumNatInt rest

/-- Sum of m * (m - 1) over list of Nat as Int. -/
def sumPairsInt : List Nat → Int
  | [] => 0
  | m :: rest => (m : Int) * ((m : Int) - 1) + sumPairsInt rest

/-- Excess sum of (m - a) * (m - a - 1) over list of Nat as Int. -/
def discreteExcess (a : Int) : List Nat → Int
  | [] => 0
  | m :: rest => ((m : Int) - a) * ((m : Int) - a - 1) + discreteExcess a rest

/-! ## Part 3: Krawtchouk Polynomials, Exact Pless Moments, Sphere Log-Concavity,
              Exact chi^2 Dual-Ratio Law, and KL--chi^2 Classification Core -/

/-- Binomial coefficient C(n, k) defined purely in Init. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Hamming sphere cardinality nu_w = C(n, w) * (q - 1)^w. -/
def hammingSphere (n q w : Nat) : Nat :=
  choose n w * (q - 1) ^ w

/-- Helper: integer power. -/
def intPow (a : Int) : Nat → Int
  | 0 => 1
  | k + 1 => a * intPow a k

/-- Helper: finite sum over r = 0..j. -/
def sumRange (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | j + 1 => sumRange f j + f (j + 1)

/-- q-ary Krawtchouk polynomial K_j(x; n, q). -/
def krawtchouk (n q j x : Nat) : Int :=
  sumRange
    (fun r =>
      intPow (-1) r * intPow ((q : Int) - 1) (j - r)
      * (choose x r : Int) * (choose (n - x) (j - r) : Int))
    j

/-! ## Part 4: Universal Nonnegative Primal--Dual Hybrid q-SC Sandwiches -/

/-- Exact rational arithmetic in pure Init (for universal q-SC inequalities over Q). -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
deriving Repr

def Q.add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def Q.mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def Q.ofNat (n : Nat) : Q := ⟨(n : Int), 1, by omega⟩

def Q.le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def Q.lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

def Q.pow (x : Q) : Nat → Q
  | 0 => Q.ofNat 1
  | k + 1 => Q.mul x (Q.pow x k)

/-- Weighted power sum sum_{(w, c) in ws} c * x^w in exact Q. -/
def qPowerSum (x : Q) : List (Nat × Nat) → Q
  | [] => Q.ofNat 0
  | (w, c) :: rest => Q.add (Q.mul (Q.ofNat c) (Q.pow x w)) (qPowerSum x rest)

/-- Total Nat count of a list of (w, c) pairs. -/
def wCountNat : List (Nat × Nat) → Nat
  | [] => 0
  | (_, c) :: rest => c + wCountNat rest

/-! ## Part 5: Generator-Level Concrete Linear Code Verification in Lean 4 Kernel -/

/-- Dot product mod q of two vectors of length n represented as List Nat. -/
def dotMod (q : Nat) (u v : List Nat) : Nat :=
  (List.zipWith (· * ·) u v).foldl (fun acc x => (acc + x) % q) 0

/-- Hamming weight of a vector. -/
def vecWeight (u : List Nat) : Nat :=
  u.foldl (fun acc x => if x == 0 then acc else acc + 1) 0

/-- Linear combination of generator rows over F_q given message digits. -/
def encodeRows (q n : Nat) (G : List (List Nat)) (msg : List Nat) : List Nat :=
  let zeroVec := List.replicate n 0
  (List.zip G msg).foldl
    (fun acc (row, coeff) =>
      List.zipWith (fun a r => (a + coeff * r) % q) acc row)
    zeroVec

/-- Enumerate all vectors in F_q^k. -/
def allMsgs (q : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 =>
    let rest := allMsgs q k
    (List.range q).flatMap (fun d => rest.map (fun m => d :: m))

/-- Exact weight enumerator [A_0, A_1, ..., A_n] from generator matrix G over F_q. -/
def weightEnumFromGen (q n : Nat) (G : List (List Nat)) : List Nat :=
  let codewords := (allMsgs q G.length).map (encodeRows q n G)
  let weights := codewords.map vecWeight
  (List.range (n + 1)).map (fun w => weights.count w)

/-- MacWilliams transform of weight enumerator A (multiplied by q^k to stay exact Int). -/
def macWilliamsScaled (n q : Nat) (A : List Nat) : List Int :=
  (List.range (n + 1)).map (fun j =>
    (List.range (n + 1)).foldl
      (fun acc (w : Nat) => acc + Int.ofNat (A.getD w 0) * krawtchouk n q j w)
      0)

/-- Verify MacWilliams identity: macWilliamsScaled(A) == q^k * A_perp. -/
def checkMacWilliams (n k q : Nat) (A Aperp : List Nat) : Bool :=
  let qk : Int := Int.ofNat (q ^ k)
  macWilliamsScaled n q A == Aperp.map (fun (aj : Nat) => qk * Int.ofNat aj)

/-- Exact cleared-denominator chi^2 Parseval identity:
    q^n * sum A_w^2 / nu_w == q^(2k) * sum (A_j^perp)^2 / nu_j. -/
def natLcmList (xs : List Nat) : Nat :=
  xs.foldl Nat.lcm 1

def checkChi2Parseval (n k q : Nat) (A Aperp : List Nat) : Bool :=
  let nus := (List.range (n + 1)).map (hammingSphere n q)
  let L := natLcmList nus
  let sumPrimal := (List.range (n + 1)).foldl
    (fun acc (w : Nat) => acc + (A.getD w 0) * (A.getD w 0) * (L / hammingSphere n q w)) 0
  let sumDual := (List.range (n + 1)).foldl
    (fun acc (j : Nat) => acc + (Aperp.getD j 0) * (Aperp.getD j 0) * (L / hammingSphere n q j)) 0
  q ^ n * sumPrimal == q ^ (2 * k) * sumDual

/-- Check exact Pless mean & variance equations against A and Aperp. -/
def checkPlessMoments (n k q : Nat) (A Aperp : List Nat) : Bool :=
  let M : Int := Int.ofNat (q ^ k)
  let S1 : Int := (List.range (n + 1)).foldl
    (fun acc (w : Nat) => acc + Int.ofNat w * Int.ofNat (A.getD w 0)) 0
  let S2 : Int := (List.range (n + 1)).foldl
    (fun acc (w : Nat) => acc + Int.ofNat w * Int.ofNat w * Int.ofNat (A.getD w 0)) 0
  let A1p : Int := Int.ofNat (Aperp.getD 1 0)
  let A2p : Int := Int.ofNat (Aperp.getD 2 0)
  let meanOk : Bool := Int.ofNat q * S1 == M * (Int.ofNat n * (Int.ofNat q - 1) - A1p)
  let varOk : Bool :=
    Int.ofNat q * Int.ofNat q * (M * S2 - S1 * S1) ==
    M * M * (Int.ofNat n * (Int.ofNat q - 1) + 2 * A2p + (Int.ofNat q - 2) * A1p - A1p * A1p)
  meanOk && varOk

-- Concrete canonical generator matrices:
def G_hamming74 : List (List Nat) :=
  [ [1, 0, 0, 0, 1, 1, 0],
    [0, 1, 0, 0, 1, 0, 1],
    [0, 0, 1, 0, 0, 1, 1],
    [0, 0, 0, 1, 1, 1, 1] ]

def G_simplex73 : List (List Nat) :=
  [ [1, 1, 0, 1, 1, 0, 0],
    [1, 0, 1, 1, 0, 1, 0],
    [0, 1, 1, 1, 0, 0, 1] ]

def G_extHamming84 : List (List Nat) :=
  [ [1, 0, 0, 0, 1, 1, 0, 1],
    [0, 1, 0, 0, 1, 0, 1, 1],
    [0, 0, 1, 0, 0, 1, 1, 1],
    [0, 0, 0, 1, 1, 1, 1, 0] ]

-- Non-formally-self-dual half-rate [6, 3, 1]_2 code:
-- A(C) = [1, 1, 1, 2, 1, 1, 1] != [1, 0, 4, 0, 3, 0, 0] = A(C^perp),
-- yet k = n/2 = 3 forces exact chi^2(C) = chi^2(C^perp) = 5/3!
def G_halfRateNonFSD63 : List (List Nat) :=
  [ [1, 1, 1, 1, 1, 1],
    [1, 0, 0, 0, 0, 0],
    [0, 1, 1, 0, 0, 0] ]

def G_halfRateNonFSD63_dual : List (List Nat) :=
  [ [0, 1, 1, 0, 0, 0],
    [0, 0, 0, 1, 1, 0],
    [0, 0, 0, 1, 0, 1] ]

-- Ternary self-dual MDS tetracode [4, 2, 3]_3:
def G_tetracode42 : List (List Nat) :=
  [ [1, 0, 1, 1],
    [0, 1, 1, 2] ]

-- Binary even-weight E_6 = [6, 5, 2]_2 and repetition [6, 1, 6]_2 (KL--chi^2 equality families):
def G_even65 : List (List Nat) :=
  [ [1, 0, 0, 0, 0, 1],
    [0, 1, 0, 0, 0, 1],
    [0, 0, 1, 0, 0, 1],
    [0, 0, 0, 1, 0, 1],
    [0, 0, 0, 0, 1, 1] ]

def G_rep61 : List (List Nat) :=
  [ [1, 1, 1, 1, 1, 1] ]

-- Full space [5, 5, 1]_2 and zero code [5, 0]_2:
def G_full55 : List (List Nat) :=
  [ [1, 0, 0, 0, 0],
    [0, 1, 0, 0, 0],
    [0, 0, 1, 0, 0],
    [0, 0, 0, 1, 0],
    [0, 0, 0, 0, 1] ]

def G_zero50 : List (List Nat) := []

/-- Orthogonality check for two generator matrices G and H over F_q. -/
def checkDualOrthogonal (q : Nat) (G H : List (List Nat)) : Bool :=
  G.all (fun g => H.all (fun h => dotMod q g h == 0))

-- Large-dimension exact Golay weight enumerators:
def A_golay24 : List Nat :=
  [1, 0, 0, 0, 0, 0, 0, 0, 759, 0, 0, 0, 2576, 0, 0, 0, 759, 0, 0, 0, 0, 0, 0, 0, 1]

def A_golay12_3 : List Nat :=
  [1, 0, 0, 0, 0, 0, 264, 0, 0, 440, 0, 0, 24]

end MacWilliamsChi2Coding


