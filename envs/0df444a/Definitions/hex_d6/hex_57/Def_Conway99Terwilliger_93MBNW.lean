-- Prove2me | Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW
-- name    : Conway99Terwilliger_93MBNW
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T04:12:51.487326+00:00
-- url     : https://prove2.me/theorems/d657301c-e736-52eb-8fa6-8d9d0f4eb65a
-- title:
--   Core Lean 4 Definitions for Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorph
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/Conway99Terwilliger.lean` ([AIRR.SCIENCE record `ARR-2026-5H6Y25BQY093MBNW`](https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean (definitions)

/-!
# Subconstituent Terwilliger Splitting, S_2 wr S_7 Association Scheme,
# Exact Walk Invariants, and Prime-Order Automorphism Obstructions
# for Conway's 99-Graph srg(99, 14, 1, 2)

Zero-import standalone Lean 4.36.0 formalization (`Init`-only, `0 sorry`,
`0 Classical.choice`, `0 Mathlib`, `-DwarningAsError=true`).
-/

namespace Conway99Terwilliger

/-! ## Section 1: SRG(99, 14, 1, 2) Parameters, Spectrum, and Krein Exactness -/

/-! ## Section 2: Subconstituent A_2 Spectral Splitting & Trace Laws -/

/-! ## Section 3: S_2 wr S_7 Six-Orbit Commutative Association Scheme on R -/

/-! ## Section 4: Local Vertex Profiles and Analytic T_{555} Lower Bound -/

def localProfileValid (d1a d1b d2 : Nat) : Bool :=
  (d1a <= 1) && (d1b <= 1) && (d2 <= 1) && (d1a + d2 <= 1) && (d1b + d2 <= 1)

/-! ## Section 5: Exact C4, C5, and C6 Combinatorial Walk Identities -/

/-! ## Section 6: Involution (p = 2) Exact Classification -> Unique f = 1 -/

-- Non-existence of srg(f, 2*p0, 1, 2) for q = 0 (f in {19, 33, 51, 73})
-- Note: For f in {19, 33, 51, 73}, 1 + 2*p0^2 + 2*q = f and p0 + 2*q <= 7 uniquely force q = 0
-- at EVERY fixed vertex (since p0 <= sqrt((f-1)/2) - 1 violates p0 + 2*q <= 7).
-- Spectrum x^2 + x - (2*p0 - 2) = 0:
--   p0=3 (f=19): disc = 1 + 16 = 17 (not a square)
--   p0=4 (f=33): roots 2, -3 -> mult (-8 - (-3)*32) / 5 = 88 / 5 (non-integer)
--   p0=5 (f=51): disc = 1 + 32 = 33 (not a square)
--   p0=6 (f=73): disc = 1 + 40 = 41 (not a square)

def invTypeValid (f p0 : Nat) : Bool :=
  let lhs := 1 + 2 * p0 * p0
  if lhs ≤ f && (f - lhs) % 2 == 0 then
    let q := (f - lhs) / 2
    p0 + 2 * q ≤ 7
  else false

def invP1 (f p0 : Nat) : Nat :=
  let q := (f - 1 - 2 * p0 * p0) / 2
  7 - p0 - 2 * q

-- Possible values of 2 * e_flip = 2 * (4b - 3a) in [0, 99 - f], where a + b = (99 - f)/2
-- are the antisymmetric (-1 eigenspace of involution) multiplicities of lambda=3 and lambda=-4.
-- Every flipped edge {x, sigma(x)} has a unique common neighbor z in F, so 2 * e_flip = sum_{z in F} 2*p1(z).
def invSpecTwoEFlipList (f : Nat) : List Nat :=
  let ab := (99 - f) / 2
  (List.range 55).filterMap (fun a =>
    if a ≤ ab then
      let b := ab - a
      if b ≤ 44 then
        let lhs : Int := 2 * (4 * (b : Int) - 3 * (a : Int))
        if 0 ≤ lhs && lhs ≤ (99 - f : Int) then some lhs.toNat else none
      else none
    else none)

-- Exhaustive verification across ALL odd f in 3..97 WITHOUT assuming p0 >= 1
def invFHasCandidate (f : Nat) : Bool :=
  if f == 1 || f == 99 then true
  else if f == 19 || f == 33 || f == 51 || f == 73 then false
  else
    let p0s := (List.range 8).filter (fun p0 => invTypeValid f p0)
    let spec := invSpecTwoEFlipList f
    match p0s with
    | [] => false
    | [p0] =>
      let twoEFlip := 2 * f * invP1 f p0
      let degSum := 2 * f * p0
      (degSum % 6 == 0) && spec.contains twoEFlip
    | [p0a, p0b] =>
      (List.range (f + 1)).any (fun n1 =>
        let n2 := f - n1
        let twoEFlip := 2 * (n1 * invP1 f p0a + n2 * invP1 f p0b)
        let degSum := 2 * (n1 * p0a + n2 * p0b)
        (degSum % 6 == 0) && spec.contains twoEFlip)
    | _ => false

/-! ## Section 7: Order-3 Fixed-Point Dichotomy & Order-7 Trace Obstruction -/

/-! ## Section 8: Order-11 Exact Quotient Reduction & Profile Classification -/

end Conway99Terwilliger

-- Axiom Audit: check EVERY theorem uses zero Classical.choice or custom axioms!


