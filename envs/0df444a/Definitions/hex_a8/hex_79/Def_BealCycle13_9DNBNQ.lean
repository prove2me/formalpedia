-- Prove2me | Definitions.hex_a8.hex_79.Def_BealCycle13_9DNBNQ
-- name    : BealCycle13_9DNBNQ
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T14:38:42.628756+00:00
-- url     : https://prove2.me/theorems/a879e178-d65c-5255-8b8c-2a0ef3702d97
-- title:
--   Core Lean 4 Definitions for The Sophie Germain Double-Supersingularity Collapse for Generalized Fermat-Beal Equations x^{3*ell*r} +- y^{4*ell*m} = z
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **The Sophie Germain Double-Supersingularity Collapse for Generalized Fermat-Beal Equations x^{3*ell*r} +- y^{4*ell*m} = z^p: Complete Unconditional Resolution Across All Primes p == 1 (mod 12), Zero-GRH p = 11 & p = 13, and 65/72 (90.278%) All-Prime Dirichlet Coverage** (`ARR-2026-4XDNMHVE589DNBNQ`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/BealCycle13.lean` ([AIRR.SCIENCE record `ARR-2026-4XDNMHVE589DNBNQ`](https://airr.science/papers/ARR-2026-4XDNMHVE589DNBNQ/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Sophie Germain Double-Supersingularity Collapse for Generalized Fermat-Beal Equations x^{3*ell*r} +- y^{4*ell*m} = z^p: Complete Unconditional Resolution Ac", AIRR.SCIENCE record ARR-2026-4XDNMHVE589DNBNQ, https://airr.science/papers/ARR-2026-4XDNMHVE589DNBNQ/ — lean/BealCycle13.lean (definitions)

/-
BealCycle13.lean — Standalone Sorry-Free Zero-Classical.choice Lean 4.36.0 Formalization for Paper #10:
  The Sophie Germain & Auxiliary-Prime Collapse Theorem for Generalized Fermat-Beal Equations
  x^{3*ell*r} +- y^{4*ell*m} = z^p (ell >= 5 prime, r, m >= 1):
    - Universal q = 2*ell + 1 == 11 (mod 12) double-supersingularity collapse to {0, +-a_q(E_{864})}
    - Zero-exception 100% unconditional resolution for ALL primes p == 1 (mod 12), p >= 13 (incl. p = 13!)
      across 11 Sophie Germain primes ell <= 1000 + non-SG primes ell in {7, 13, 17, 29, 37}
    - Zero-GRH 100% unconditional resolution at p = 11 for ell in {7, 11, 23, 37, 41, 53, 131, 179}
    - Exact exhaustive mod-72 pullback census: 65/72 = 90.278% all-prime & 35/36 = 97.222% (p == 1 mod 4)!

Standalone Lean 4.36.0 (zero Mathlib imports, zero `sorry`, zero `Classical.choice`).
Compile: `lean -DwarningAsError=true BealCycle13.lean`
-/

namespace BealCycle13

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-! ### Pure Nat modular arithmetic & elliptic point-counting primitives (zero axioms!) -/

def powMod (base exp mod : Nat) : Nat :=
  let rec go (b e acc : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      if e == 0 then acc
      else
        let acc' := if e % 2 == 1 then (acc * b) % mod else acc
        go ((b * b) % mod) (e / 2) acc' fuel'
  go (base % mod) exp 1 20

def ptsSW (A4 A6 q : Nat) : Nat :=
  let rec go (x : Nat) (pts : Nat) : Nat :=
    match x with
    | 0 => pts
    | x' + 1 =>
      let rhs := (x' * x' * x' + A4 * x' + A6) % q
      let add :=
        if rhs == 0 then 1
        else if powMod rhs ((q - 1) / 2) q == 1 then 2
        else 0
      go x' (pts + add)
  go q 1

def absDiffNat (a b : Nat) : Nat :=
  if a >= b then a - b else b - a

/-- Absolute Frobenius trace |a_q| = |q + 1 - ptsSW(A4, A6, q)|. -/
def absTraceSW (A4 A6 q : Nat) : Nat :=
  absDiffNat (q + 1) (ptsSW A4 A6 q)

def maxPrimeFactor (n : Nat) : Nat :=
  let rec strip (m d best fuel : Nat) : Nat :=
    match fuel with
    | 0 => if m > best then m else best
    | fuel' + 1 =>
      if d * d > m then (if m > best then m else best)
      else if m % d == 0 then strip (m / d) d (if d > best then d else best) fuel'
      else strip m (d + 1) best fuel'
  if n <= 1 then 1 else strip n 2 1 (n + 1)

/-- Check if an integer n > 0 has NO prime divisor p >= 13 with p == 1 (mod 12). -/
def hasNoPrimeDiv1Mod12Ge13 (n : Nat) : Bool :=
  let rec go (m d fuel : Nat) : Bool :=
    match fuel with
    | 0 => !(m >= 13 && m % 12 == 1)
    | fuel' + 1 =>
      if d * d > m then !(m >= 13 && m % 12 == 1)
      else if m % d == 0 then
        if d >= 13 && d % 12 == 1 then false
        else go (m / d) d fuel'
      else go m (d + 1) fuel'
  if n == 0 then false else go n 2 (n + 1)

/-! ### Theorem 1: Universal Sophie Germain Double-Supersingularity Congruence q == 11 (mod 12) -/

/-! ### Theorem 2: Universal Sophie Germain Trace Collapse to {0, +-a_q(E_{864})} -/

/-- Exact check for ell in {5, 11, 23, 41, 53} (q = 2*ell+1 in {11, 23, 47, 83, 107}):
    1. x^ell mod q in {0, 1, q-1} and y^{2*ell} mod q in {0, 1};
    2. Both CM base curves (0,1) and (+-1,0) have trace 0 (supersingular!);
    3. Every good-reduction Frey curve E^{(1)}(x^ell, y^{2*ell}) mod q has |a_q| in {0, |a_q(E_{864})|}. -/
def verifySGTraceCollapse (ell : Nat) : Bool :=
  let q := 2 * ell + 1
  let aE3 := absTraceSW 3 2 q
  let xsOk := (List.range q).all fun v =>
    let r := powMod v ell q
    r == 0 || r == 1 || r == q - 1
  let AsOk := (List.range q).all fun u =>
    let r := powMod u (2 * ell) q
    r == 0 || r == 1
  let cmZero :=
    absTraceSW 0 2 q == 0 &&
    absTraceSW 3 0 q == 0 &&
    absTraceSW (q - 3) 0 q == 0
  let specOk :=
    ([0, 1, q - 1] : List Nat).all fun x =>
      ([0, 1] : List Nat).all fun A =>
        if (x * x * x + A * A) % q == 0 then true
        else
          let t := absTraceSW ((3 * x) % q) ((2 * A) % q) q
          t == 0 || t == aE3
  xsOk && AsOk && cmZero && specOk

/-! ### Theorem 3: Zero-Axiom Certification for ell = 5 (q = 11, x^{15r} +- y^{20m} = z^p) -/

/-- Check a Sophie Germain prime ell (q = 2*ell+1) against ALL 3 FNS2020 Level-864 curves:
    864a1: (-3, 6), 864b1: (-24, 48), 864c1: (24, -16).
    Returns true iff none of the 3 curves matches {0, +-a_q(E_{864})} and NO prime p >= 13
    with p == 1 (mod 12) divides any trace difference (including multiplicative +-(q+1)). -/
def checkSGL864Kill (ell : Nat) (alsoP11 : Bool) : Bool :=
  let q := 2 * ell + 1
  let aE3 := absTraceSW 3 2 q
  let aA := absTraceSW (q - 3 % q) (6 % q) q
  let aB := absTraceSW (q - 24 % q) (48 % q) q
  let aC := absTraceSW (24 % q) (q - 16 % q) q
  let curves : List Nat := [aA, aB, aC]
  curves.all fun aq =>
    let diffs : List Nat :=
      [ aq,
        absDiffNat aq aE3,
        aq + aE3,
        absDiffNat aq (q + 1),
        aq + (q + 1) ]
    let allNonzero := diffs.all fun d => d > 0
    let no1Mod12 := diffs.all hasNoPrimeDiv1Mod12Ge13
    let p11Ok := !alsoP11 || (q != 11 && diffs.all fun d => d % 11 != 0)
    allNonzero && no1Mod12 && p11Ok

/-- Same check restricted to 864a1 and 864b1 (used for p = 11 when 864c1 is independently killed
    by v_2(X^ell) != 1 and the F_1 != F_2 2-adic inertial field separation). -/
def checkSGL864ABKill (ell : Nat) (alsoP11 : Bool) : Bool :=
  let q := 2 * ell + 1
  let aE3 := absTraceSW 3 2 q
  let aA := absTraceSW (q - 3 % q) (6 % q) q
  let aB := absTraceSW (q - 24 % q) (48 % q) q
  let curves : List Nat := [aA, aB]
  curves.all fun aq =>
    let diffs : List Nat :=
      [ aq,
        absDiffNat aq aE3,
        aq + aE3,
        absDiffNat aq (q + 1),
        aq + (q + 1) ]
    let allNonzero := diffs.all fun d => d > 0
    let no1Mod12 := diffs.all hasNoPrimeDiv1Mod12Ge13
    let p11Ok := !alsoP11 || (q != 11 && diffs.all fun d => d % 11 != 0)
    allNonzero && no1Mod12 && p11Ok

/-! ### Theorem 4: Zero-Axiom Certification for ell = 11 (q = 23, x^{33r} +- y^{44m} = z^p, incl. ZERO-GRH p = 11!) -/

/-! ### Theorem 5: Zero-Axiom Certification for ell in {23, 41, 53} (ALL p == 1 mod 12, p >= 13 AND ZERO-GRH p = 11!) -/

/-! ### Theorem 6: Zero-Axiom Certification for Non-SG ell = 7 (x^{21r} +- y^{28m} = z^p) via q = 29, 43 -/

def checkAuxCurveKill (ell q a4m a6m : Nat) (alsoP11 : Bool) : Bool :=
  let xs := ((List.range q).map fun v => powMod v ell q).eraseDups
  let As := ((List.range q).map fun u => powMod u (2 * ell) q).eraseDups
  let goodAbs :=
    xs.foldl (fun acc x =>
      As.foldl (fun acc2 A =>
        if (x * x * x + A * A) % q == 0 then acc2
        else
          let t := absTraceSW ((3 * x) % q) ((2 * A) % q) q
          if acc2.contains t then acc2 else t :: acc2) acc) []
  let aq := absTraceSW a4m a6m q
  let goodDiffs := goodAbs.all fun g =>
    let d1 := absDiffNat aq g
    let d2 := aq + g
    d1 > 0 && hasNoPrimeDiv1Mod12Ge13 d1 && hasNoPrimeDiv1Mod12Ge13 d2 &&
    (!alsoP11 || (d1 % 11 != 0 && d2 % 11 != 0))
  let multDiffs :=
    let m1 := absDiffNat aq (q + 1)
    let m2 := aq + (q + 1)
    m1 > 0 && hasNoPrimeDiv1Mod12Ge13 m1 && hasNoPrimeDiv1Mod12Ge13 m2 &&
    (!alsoP11 || (m1 % 11 != 0 && m2 % 11 != 0))
  (q % 12 != 1) && (q != 11 || !alsoP11) && goodDiffs && multDiffs

/-! ### Theorem 7: Universal Sign Absorption for x^{3*ell*r} +- y^{4*ell*m} = z^{p*k} (ALL r, m >= 1, EVEN OR ODD r!) -/

/-! ### Theorem 8: Exact Exhaustive Mod-72 Pullback Census: 65/72 (90.278%) All-Prime & 35/36 (97.222%) p == 1 (mod 4) -/

/-- Exact exhaustive mod-72 census over all 3456 coprime pairs (x, y) in (Z/72Z)^2 for
    x^{3*ell*r} +- y^{4*ell*m} = z^p (u = sgn * x^{ell*r} mod 72, A = y^{2*ell*m} mod 72).
    Returns (total_coprime, surviving_L27, surviving_L288_F1):
    - gcd(Z, 6) = 1 eliminates 2 | (u^3 + A^2) and 3 | (u^3 + A^2).
    - When 2 | x, ell >= 5 forces 8 | u; Paper #7 Thms 2.1-2.2 eliminate 3 nmid u on Level 27,
      and 9 | (r^3 + 3u r + 2A) for r in {0, 1, -1} (i.e. A == +-4 mod 9) gives Level 9 (dead);
      hence Level 27 survives iff 6 | x and A mod 9 not in {4, 5}.
    - When 2 | y (2 nmid x), 16 | A, and Tate Step 5 at ell = 3 gives f_3 = 2 (Level 288 F_1)
      iff there exists r in {0, 1, -1} with 9 | (r^3 + 3u r + 2A), i.e., A == 0 (mod 9) or
      (1 + 3u + 2A) == 0 (mod 9) or (8 + 6u + 2A) == 0 (mod 9). -/
def censusMod72Pullback (ell r_exp m_exp : Nat) (negSign : Bool) : Nat × Nat × Nat :=
  let rec loopX (x tot l27 l288 : Nat) : Nat × Nat × Nat :=
    match x with
    | 0 => (tot, l27, l288)
    | x' + 1 =>
      let rec loopY (y t2 a27 a288 : Nat) : Nat × Nat × Nat :=
        match y with
        | 0 => (t2, a27, a288)
        | y' + 1 =>
          if Nat.gcd (Nat.gcd x' y') 72 != 1 then
            loopY y' t2 a27 a288
          else
            let u0 := powMod x' (ell * r_exp) 72
            let u := if negSign then (72 - u0) % 72 else u0
            let A := powMod y' (2 * ell * m_exp) 72
            let sum := (u * u * u + A * A) % 72
            if sum % 2 == 0 || sum % 3 == 0 then
              loopY y' (t2 + 1) a27 a288
            else if x' % 2 == 0 then
              let surv27 := (x' % 3 == 0) && (A % 9 != 4) && (A % 9 != 5)
              loopY y' (t2 + 1) (if surv27 then a27 + 1 else a27) a288
            else
              let f3eq2 :=
                (A % 9 == 0) ||
                ((1 + 3 * u + 2 * A) % 9 == 0) ||
                ((8 + 6 * u + 2 * A) % 9 == 0)
              loopY y' (t2 + 1) a27 (if f3eq2 then a288 + 1 else a288)
      let (t2, a27, a288) := loopY 72 tot l27 l288
      loopX x' t2 a27 a288
  loopX 72 0 0 0

/-! ### Theorem 9: Exact Invariants & Non-Isogeny Separation of the Universal Residual Curve E_{864} -/

/-! ### Theorem 10: Zero-Axiom Certification of Larger Sophie Germain Primes ell = 131 & 179 (q = 263, 359, incl. ZERO-GRH p = 11!) -/

end BealCycle13


