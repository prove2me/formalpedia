-- Prove2me | Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP
-- name    : KSumFreeDilatesSharp_956TRP
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T00:15:12.652652+00:00
-- url     : https://prove2.me/theorems/8254d424-9894-513b-a1b5-5e07ee3efa6b
-- title:
--   Core Lean 4 Definitions for Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sh
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sharp Quantitative L^1 Stability of Continuous 3-Sum-Free Sets, and Machine-Certified Audit of Hegarty-Ognissanti** (`ARR-2026-57BP7YTQM8956TRP`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/KSumFreeDilatesSharp.lean` ([AIRR.SCIENCE record `ARR-2026-57BP7YTQM8956TRP`](https://airr.science/papers/ARR-2026-57BP7YTQM8956TRP/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sharp Quantitative L^1 Stability of Contin", AIRR.SCIENCE record ARR-2026-57BP7YTQM8956TRP, https://airr.science/papers/ARR-2026-57BP7YTQM8956TRP/ (DOI: 10.5281/zenodo.24731715) — lean/KSumFreeDilatesSharp.lean (definitions)

/-
  KSumFreeDilatesSharp.lean (OV-31 / ARR-2026-57BP7YTQM8956TRP)
  Standalone zero-import Lean 4.36.0 formalization (14 headline theorems, 0 sorry, 0 Classical.choice)
  Target: P. Hegarty & D. Ognissanti, "On k-sum-free subsets of {-n,...,n}" (arXiv:2611.41617v1)

  Zero sorry, zero warnings (-DwarningAsError=true), zero Classical.choice.
  Every headline theorem is audited with `#print axioms`.
-/

namespace KSumFreeDilatesSharp

-- ============================================================================
-- Section 1: Universal Two-Set Dilate-Subset Bootstrap (Theorem 1)
-- ============================================================================

/-- Explicit constant recurrence computation for `C_k` (`k = 2, 3, 4`) and
    exact logarithmic crossover witness vs Hegarty-Ognissanti `60*(s+1)^(4/5) - 56`. -/
def bootstrapConstLoop (k : Nat) : Nat → Nat → Nat
  | 0, c => c
  | steps + 1, c =>
      let kk := k * (k - 1)
      let c2 := 2 * c
      let cnext := if c2 < kk then kk else c2
      bootstrapConstLoop k steps cnext

def checkBootstrapAndCrossover : Bool :=
  let c3 := bootstrapConstLoop 3 ((3 - 2) * (3 + 1)) 2
  let c4 := bootstrapConstLoop 4 ((4 - 2) * (4 + 1)) 2
  -- (4/3)^5 = 1024/243 > 4, so every 5 contractions shrink s by > 4x
  let ratioOk := (4 ^ 5) > 4 * (3 ^ 5)
  -- At s = 10^10 - 1: 4^17 > 10^10, so <= 5*17 = 85 contractions;
  -- our bound 4 + 6143 * 86 = 528302 vs HO 60*10^8 - 56 = 5999999944 (> 10000x tighter!)
  let powOk := (4 ^ 17) > (10 ^ 10)
  let ours := 4 + (c4 - 1) * (5 * 17 + 1)
  let ho := 60 * (10 ^ 8) - 56
  (c3 == 48) && (c4 == 6144) && ratioOk && powOk && (ours * 10000 < ho)

-- ============================================================================
-- Section 2: One-Sided Dilates k-Window Contraction & Exact k=2 Closure (Theorem 2)
-- ============================================================================

/-- Constructive proof of exact sharp `d_2(A) <= 2` for ALL finite nonempty sets
    `A` of nonnegative integers with `0 in A`, represented as strictly increasing
    lists `0 :: xs`. Every element `a in xs` gives `2a - a = a in (0, s]`, and
    every `b in init(0 :: xs)` gives `2s - b in (s, 2s]`, yielding `2|A| - 2`
    strictly increasing positive elements of `2A - A`. -/
def strictIncFrom : Nat → List Nat → Prop
  | _, [] => True
  | prev, x :: xs => prev < x ∧ strictIncFrom x xs

def lastWith (d : Nat) : List Nat → Nat
  | [] => d
  | x :: xs => lastWith x xs

def initWith (d : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => d :: initWith x xs

def revMapSub (twoS : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => revMapSub twoS xs ++ [twoS - x]

def listNodup : List Nat → Prop
  | [] => True
  | x :: xs => (¬ (x ∈ xs)) ∧ listNodup xs

-- ============================================================================
-- Section 3: Full-Edge-Interval Resolution & Rigidity of Conjecture 8.6 (Theorem 3)
-- ============================================================================

/-- Pure-Bool zero-axiom integer comparisons (no Classical.choice). -/
def intLeB (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def intLtB (a b : Int) : Bool := intLeB (a + 1) b

def intEqB (a b : Int) : Bool :=
  match a - b with
  | Int.ofNat 0 => true
  | _ => false

/-- Exact rational-interval verification (`[propext]`-only) that `B_1` and `B_2` (scaled by 36)
    are exact 3-sum-free open unions in `[-36, 36]` of total length `28` (`28/36 = 7/9`),
    and that mixing `B_1^+` with `B_2^-` or `B_1^+ U B_2^+` produces exact `3x = y + z` hits. -/
def ivlsDisjoint3SF (ivls : List (Int × Int)) : Bool :=
  ivls.all fun (a1, b1) =>
    intLtB a1 b1 &&
    ivls.all fun (a2, b2) =>
      ivls.all fun (a3, b3) =>
        !(intLtB (3 * a1) (b2 + b3) && intLtB (a2 + a3) (3 * b1))

def ivlsLen (ivls : List (Int × Int)) : Int :=
  ivls.foldl (fun acc (a, b) => acc + (b - a)) 0

def B1_scaled : List (Int × Int) := [(-36, -24), (24, 36), (9, 11), (-11, -9)]
def B2_scaled : List (Int × Int) := [(-36, -24), (24, 36), (4, 6), (-6, -4)]

def checkB1B2AndIncompat : Bool :=
  ivlsDisjoint3SF B1_scaled &&
  ivlsDisjoint3SF B2_scaled &&
  intEqB (ivlsLen B1_scaled) 28 &&
  intEqB (ivlsLen B2_scaled) 28 &&
  -- Mix B1^+ and B2^- collision at scale 36: x = 10 in (9,11), y = 35 in (24,36), z = -5 in (-6,-4)
  (intLtB 9 10 && intLtB 10 11 && intLtB 24 35 && intLtB 35 36 &&
    intLtB (-6) (-5) && intLtB (-5) (-4) && intEqB (3 * 10) (35 + (-5))) &&
  -- Same-side B1^+ U B2^+ collision at scale 216: x = 29 in (24,36), y = 30 in (24,36), z = 57 in (54,66)
  (intLtB 24 29 && intLtB 29 36 && intLtB 24 30 && intLtB 30 36 &&
    intLtB 54 57 && intLtB 57 66 && intEqB (3 * 29) (30 + 57))

-- ============================================================================
-- Section 4: Complete Zero-Axiom Certification of Hegarty-Ognissanti's
--            64 States & 9 AI-Generated LP Certificates (S1)-(S7), (S1)'-(S2)'
-- ============================================================================

def coversCert (cid : Nat) (cP cN : Nat) (p3 n3 : Bool) : Bool :=
  match cid with
  | 1 => (cP == 1) && (1 ≤ cN) && (cN ≤ 4) && p3 && n3
  | 2 => (1 ≤ cP) && (cP ≤ 2) && (1 ≤ cN) && (cN ≤ 3) && (!p3)
  | 3 => (1 ≤ cP) && (cP ≤ 2) && (3 ≤ cN) && (cN ≤ 4) && p3 && (!n3)
  | 4 => (1 ≤ cP) && (cP ≤ 3) && (cN == 3) && p3 && n3
  | 5 => (1 ≤ cP) && (cP ≤ 4) && (cN == 2) && p3 && n3
  | 6 => (1 ≤ cP) && (cP ≤ 4) && (3 ≤ cN) && (cN ≤ 4) && (!p3)
  | 7 => (3 ≤ cP) && (cP ≤ 4) && (cN == 4) && p3 && n3
  | _ => false

def stateCovered (cP cN : Nat) (p3 n3 : Bool) : Bool :=
  [1, 2, 3, 4, 5, 6, 7].any fun cid =>
    coversCert cid cP cN p3 n3 || coversCert cid cN cP n3 p3

def checkAll64States : Bool :=
  [1, 2, 3, 4].all fun cP =>
    [1, 2, 3, 4].all fun cN =>
      [false, true].all fun p3 =>
        [false, true].all fun n3 =>
          stateCovered cP cN p3 n3

-- Exact rational arithmetic (num, den > 0) for zero-axiom LP certificate audit
structure Q where
  n : Int
  d : Nat
  deriving BEq

def qOfInt (x : Int) : Q := ⟨x, 1⟩
def qAdd (a b : Q) : Q := ⟨a.n * b.d + b.n * a.d, a.d * b.d⟩
def qMul (a b : Q) : Q := ⟨a.n * b.n, a.d * b.d⟩
def qGe1 (a : Q) : Bool := intLeB (a.d : Int) a.n
def qLt (a b : Q) : Bool := intLtB (a.n * (b.d : Int)) (b.n * (a.d : Int))
def qEq (a b : Q) : Bool := intEqB (a.n * (b.d : Int)) (b.n * (a.d : Int))

def qSumVec14 (rows : List (Q × List Q × Q × Q × Q)) : List Q × Q × Q × Q :=
  let z14 : List Q := List.replicate 14 (qOfInt 0)
  rows.foldl (fun (accL, an, aa, ab) (w, v, rn, ra, rb) =>
    let nextL := List.zipWith (fun acc x => qAdd acc (qMul w x)) accL v
    (nextL, qAdd an (qMul w rn), qAdd aa (qMul w ra), qAdd ab (qMul w rb))
  ) (z14, qOfInt 0, qOfInt 0, qOfInt 0)

-- Pentagon R vertices (x, y)
def vertsR : List (Q × Q) :=
  [(⟨1, 8⟩, ⟨65, 512⟩),
   (⟨65, 512⟩, ⟨1, 8⟩),
   (⟨1, 6⟩, ⟨1, 8⟩),
   (⟨1, 6⟩, ⟨1, 6⟩),
   (⟨1, 8⟩, ⟨1, 6⟩)]

def targetCase4 : Q := ⟨2111, 2048⟩ -- 33/32 - 1/2048

def checkCase4Cert (rows : List (Q × List Q × Q × Q × Q)) (expRhs : Q × Q × Q) : Bool :=
  let posW := rows.all fun (w, _, _, _, _) => intLtB 0 w.n && (0 < w.d)
  let (lhs, rn, ra, rb) := qSumVec14 rows
  let lhsOk := lhs.all qGe1
  let rhsOk := qEq rn expRhs.1 && qEq ra expRhs.2.1 && qEq rb expRhs.2.2
  let vertsOk := vertsR.all fun (vx, vy) =>
    let val := qAdd rn (qAdd (qMul ra vx) (qMul rb vy))
    qLt val targetCase4
  posW && lhsOk && rhsOk && vertsOk

-- Compact integer-scaled row builder (each row's 14 LHS entries are integers except 1/4, 1/2 -> scale by 4!)
-- Wait: store each row as (w_num, w_den, [14 entries scaled by 4], (rn_n, rn_d), (ra_n, ra_d), (rb_n, rb_d))
def mkRow14 (wn : Int) (wd : Nat) (v4 : List Int) (rn ra rb : Q) : Q × List Q × Q × Q × Q :=
  (⟨wn, wd⟩, v4.map (fun x => ⟨x, 4⟩), rn, ra, rb)

def certS1 : List (Q × List Q × Q × Q × Q) := [
  mkRow14 3 4   [4,0,0,0,0,0,1, 4,0,0,0,0,0,1] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 1   [0,0,0,0,4,4,2, 0,0,0,0,0,0,0] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 16  [0,0,0,0,0,0,4, 4,4,4,4,4,0,0] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 11 48 [4,16,16,16,0,0,4, 0,0,0,0,0,0,0] ⟨5,8⟩ ⟨-3,4⟩ ⟨0,1⟩,
  mkRow14 1 48  [4,4,4,20,0,0,4, 0,0,0,0,0,0,0] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 24  [0,0,0,0,0,0,0, 0,0,0,0,0,4,0] ⟨-1,2⟩ ⟨4,1⟩ ⟨0,1⟩,
  mkRow14 23 24 [0,0,0,0,0,0,0, 0,0,0,0,4,4,2] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 5 48  [0,4,4,4,0,0,0, 0,20,16,0,0,0,4] ⟨1,1⟩ ⟨0,1⟩ ⟨-3,1⟩,
  mkRow14 1 16  [0,0,0,0,0,0,0, 4,16,16,16,0,0,4] ⟨1,1⟩ ⟨0,1⟩ ⟨-3,1⟩,
  mkRow14 1 12  [0,0,0,0,0,0,0, 4,4,16,16,0,0,4] ⟨5,8⟩ ⟨0,1⟩ ⟨-3,4⟩,
  mkRow14 1 12  [0,0,0,0,0,0,0, 4,4,4,20,0,0,4] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩
]

def certS2 : List (Q × List Q × Q × Q × Q) := [
  mkRow14 1 1  [4,0,0,0,0,0,1, 4,0,0,0,0,0,1] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 1  [0,0,0,4,0,0,0, 0,0,0,0,0,0,0] ⟨0,1⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 1  [0,0,0,0,4,4,2, 0,0,0,0,0,0,0] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 3 16 [0,20,16,0,0,0,4, 0,4,4,4,0,0,0] ⟨3,4⟩ ⟨-3,2⟩ ⟨0,1⟩,
  mkRow14 1 16 [0,4,16,0,0,0,4, 0,4,4,4,0,0,0] ⟨5,8⟩ ⟨-3,4⟩ ⟨0,1⟩,
  mkRow14 9 8  [0,0,0,0,0,0,0, 0,0,0,0,4,4,2] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 3 16 [0,0,0,0,0,0,0, 0,16,16,16,0,0,4] ⟨7,8⟩ ⟨0,1⟩ ⟨-9,4⟩
]

def certS3 : List (Q × List Q × Q × Q × Q) := [
  mkRow14 23 24 [4,0,0,0,0,0,1, 4,0,0,0,0,0,1] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 96  [0,0,4,0,0,0,0, 0,0,0,0,0,0,0] ⟨-1,16⟩ ⟨1,2⟩ ⟨1,8⟩,
  mkRow14 1 16  [0,0,0,0,0,4,0, 0,0,0,0,0,0,0] ⟨-1,2⟩ ⟨0,1⟩ ⟨4,1⟩,
  mkRow14 15 16 [0,0,0,0,4,4,2, 0,0,0,0,0,0,0] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 24  [0,0,0,0,0,0,4, 4,4,4,4,4,0,0] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 12  [0,28,16,0,0,0,4, 0,4,4,4,0,0,0] ⟨3,4⟩ ⟨-3,2⟩ ⟨0,1⟩,
  mkRow14 3 32  [4,4,16,16,0,0,4, 0,0,0,0,0,0,0] ⟨5,8⟩ ⟨-3,4⟩ ⟨0,1⟩,
  mkRow14 7 96  [4,4,4,20,0,0,4, 0,0,0,0,0,0,0] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 1   [0,0,0,0,0,0,0, 0,0,0,4,0,0,0] ⟨0,1⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 24  [0,0,0,0,0,0,0, 0,0,0,0,0,4,0] ⟨-1,2⟩ ⟨4,1⟩ ⟨0,1⟩,
  mkRow14 23 24 [0,0,0,0,0,0,0, 0,0,0,0,4,4,2] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 16  [4,4,4,4,4,0,0, 0,0,0,0,0,0,4] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 6   [0,4,4,4,0,0,0, 0,20,16,0,0,0,4] ⟨1,1⟩ ⟨0,1⟩ ⟨-3,1⟩,
  mkRow14 5 96  [0,4,4,4,0,0,0, 0,4,16,0,0,0,4] ⟨5,8⟩ ⟨0,1⟩ ⟨-3,4⟩
]

def certS4 : List (Q × List Q × Q × Q × Q) := [
  mkRow14 23 32 [4,0,0,0,0,0,1, 4,0,0,0,0,0,1] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 3 32  [0,0,0,0,0,4,0, 0,0,0,0,0,0,0] ⟨-1,2⟩ ⟨0,1⟩ ⟨4,1⟩,
  mkRow14 59 64 [0,0,0,0,4,4,2, 0,0,0,0,0,0,0] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 5 64  [0,0,0,0,0,0,4, 4,4,4,4,4,0,0] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 5 64  [0,28,16,0,0,0,4, 0,4,4,4,0,0,0] ⟨7,8⟩ ⟨-9,4⟩ ⟨0,1⟩,
  mkRow14 1 32  [4,16,16,16,0,0,4, 0,0,0,0,0,0,0] ⟨7,8⟩ ⟨-9,4⟩ ⟨0,1⟩,
  mkRow14 7 64  [4,4,16,16,0,0,4, 0,0,0,0,0,0,0] ⟨5,8⟩ ⟨-3,4⟩ ⟨0,1⟩,
  mkRow14 1 16  [4,4,4,20,0,0,4, 0,0,0,0,0,0,0] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 64  [0,0,0,0,0,0,0, 0,4,0,0,0,0,0] ⟨3,32⟩ ⟨0,1⟩ ⟨-9,16⟩,
  mkRow14 5 64  [0,0,0,0,0,0,0, 0,0,0,0,0,4,0] ⟨-1,2⟩ ⟨4,1⟩ ⟨0,1⟩,
  mkRow14 59 64 [0,0,0,0,0,0,0, 0,0,0,0,4,4,2] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 5 64  [4,4,4,4,4,0,0, 0,0,0,0,0,0,4] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 5 64  [0,4,4,4,0,0,0, 0,20,16,0,0,0,4] ⟨7,8⟩ ⟨0,1⟩ ⟨-9,4⟩,
  mkRow14 5 64  [0,0,0,0,0,0,0, 4,16,16,16,0,0,4] ⟨7,8⟩ ⟨0,1⟩ ⟨-9,4⟩,
  mkRow14 1 16  [0,0,0,0,0,0,0, 4,4,16,16,0,0,4] ⟨5,8⟩ ⟨0,1⟩ ⟨-3,4⟩,
  mkRow14 1 16  [0,0,0,0,0,0,0, 4,4,4,20,0,0,4] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩
]

def certS5 : List (Q × List Q × Q × Q × Q) := [
  mkRow14 37 48 [4,0,0,0,0,0,1, 4,0,0,0,0,0,1] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 96  [0,0,4,0,0,0,0, 0,0,0,0,0,0,0] ⟨-1,8⟩ ⟨1,1⟩ ⟨1,4⟩,
  mkRow14 7 96  [0,0,0,0,0,4,0, 0,0,0,0,0,0,0] ⟨-1,2⟩ ⟨0,1⟩ ⟨4,1⟩,
  mkRow14 89 96 [0,0,0,0,4,4,2, 0,0,0,0,0,0,0] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 32  [0,0,0,0,0,0,4, 4,4,4,4,4,0,0] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 11 96 [0,24,16,0,0,0,4, 0,4,4,4,0,0,0] ⟨1,1⟩ ⟨-3,1⟩ ⟨0,1⟩,
  mkRow14 5 48  [4,4,16,16,0,0,4, 0,0,0,0,0,0,0] ⟨5,8⟩ ⟨-3,4⟩ ⟨0,1⟩,
  mkRow14 3 32  [4,4,4,20,0,0,4, 0,0,0,0,0,0,0] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 32  [0,0,0,0,0,0,0, 0,0,0,0,0,4,0] ⟨-1,2⟩ ⟨4,1⟩ ⟨0,1⟩,
  mkRow14 31 32 [0,0,0,0,0,0,0, 0,0,0,0,4,4,2] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 7 96  [4,4,4,4,4,0,0, 0,0,0,0,0,0,4] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 24  [0,4,4,4,0,0,0, 0,20,16,0,0,0,4] ⟨3,4⟩ ⟨0,1⟩ ⟨-3,2⟩,
  mkRow14 7 48  [0,0,0,0,0,0,0, 4,16,16,16,0,0,4] ⟨3,4⟩ ⟨0,1⟩ ⟨-3,2⟩,
  mkRow14 1 32  [0,0,0,0,0,0,0, 4,4,16,16,0,0,4] ⟨5,8⟩ ⟨0,1⟩ ⟨-3,4⟩,
  mkRow14 1 32  [0,0,0,0,0,0,0, 4,4,4,20,0,0,4] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩
]

def certS6 : List (Q × List Q × Q × Q × Q) := [
  mkRow14 11 12 [4,0,0,0,0,0,1, 4,0,0,0,0,0,1] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 1   [0,0,0,4,0,0,0, 0,0,0,0,0,0,0] ⟨0,1⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 8   [0,0,0,0,0,4,0, 0,0,0,0,0,0,0] ⟨-1,2⟩ ⟨0,1⟩ ⟨4,1⟩,
  mkRow14 7 8   [0,0,0,0,4,4,2, 0,0,0,0,0,0,0] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 12  [0,0,0,0,0,0,4, 4,4,4,4,4,0,0] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 32  [0,12,0,0,0,0,4, 0,4,4,4,0,0,0] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 32  [0,28,16,0,0,0,4, 0,4,4,4,0,0,0] ⟨1,1⟩ ⟨-3,1⟩ ⟨0,1⟩,
  mkRow14 3 16  [0,12,16,0,0,0,4, 0,4,4,4,0,0,0] ⟨5,8⟩ ⟨-3,4⟩ ⟨0,1⟩,
  mkRow14 5 96  [0,0,0,0,0,0,0, 0,0,0,0,0,4,0] ⟨-1,2⟩ ⟨4,1⟩ ⟨0,1⟩,
  mkRow14 23 24 [0,0,0,0,0,0,0, 0,0,0,0,4,4,2] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 8   [4,4,4,4,4,0,0, 0,0,0,0,0,0,4] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 1 6   [0,0,0,0,0,0,0, 0,16,16,16,0,0,4] ⟨1,1⟩ ⟨0,1⟩ ⟨-3,1⟩
]

def certS7 : List (Q × List Q × Q × Q × Q) := [
  mkRow14 47 64  [4,0,0,0,0,0,1, 4,0,0,0,0,0,1] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 9 128  [0,0,0,0,0,4,0, 0,0,0,0,0,0,0] ⟨-1,2⟩ ⟨0,1⟩ ⟨4,1⟩,
  mkRow14 119 128 [0,0,0,0,4,4,2, 0,0,0,0,0,0,0] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 9 128  [0,0,0,0,0,0,4, 4,4,4,4,4,0,0] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 11 128 [0,32,16,0,0,0,4, 0,4,4,4,0,0,0] ⟨1,1⟩ ⟨-3,1⟩ ⟨0,1⟩,
  mkRow14 1 8    [4,4,16,16,0,0,4, 0,0,0,0,0,0,0] ⟨5,8⟩ ⟨-3,4⟩ ⟨0,1⟩,
  mkRow14 9 128  [4,4,4,20,0,0,4, 0,0,0,0,0,0,0] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 11 128 [0,0,0,0,0,0,0, 0,0,0,0,0,4,0] ⟨-1,2⟩ ⟨4,1⟩ ⟨0,1⟩,
  mkRow14 119 128 [0,0,0,0,0,0,0, 0,0,0,0,4,4,2] ⟨1,4⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 9 128  [4,4,4,4,4,0,0, 0,0,0,0,0,0,4] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩,
  mkRow14 11 128 [0,4,4,4,0,0,0, 0,28,16,0,0,0,4] ⟨1,1⟩ ⟨0,1⟩ ⟨-3,1⟩,
  mkRow14 1 64   [0,0,0,0,0,0,0, 4,16,16,16,0,0,4] ⟨1,1⟩ ⟨0,1⟩ ⟨-3,1⟩,
  mkRow14 7 64   [0,0,0,0,0,0,0, 4,4,16,16,0,0,4] ⟨5,8⟩ ⟨0,1⟩ ⟨-3,4⟩,
  mkRow14 9 128  [0,0,0,0,0,0,0, 4,4,4,20,0,0,4] ⟨1,2⟩ ⟨0,1⟩ ⟨0,1⟩
]

def mkRow10 (wn : Int) (wd : Nat) (v4 : List Int) (rn ra : Q) : Q × List Q × Q × Q :=
  (⟨wn, wd⟩, v4.map (fun x => ⟨x, 4⟩), rn, ra)

def checkCase2Cert (rows : List (Q × List Q × Q × Q)) (expRn expRa expAtEighth : Q) : Bool :=
  let posW := rows.all fun (w, _, _, _) => intLtB 0 w.n && (0 < w.d)
  let z10 : List Q := List.replicate 10 (qOfInt 0)
  let (lhs, rn, ra) := rows.foldl (fun (accL, an, aa) (w, v, r1, r2) =>
    (List.zipWith (fun acc x => qAdd acc (qMul w x)) accL v, qAdd an (qMul w r1), qAdd aa (qMul w r2))
  ) (z10, qOfInt 0, qOfInt 0)
  let val := qAdd rn (qMul ra ⟨1, 8⟩)
  posW && lhs.all qGe1 && qEq rn expRn && qEq ra expRa && intLtB ra.n 0 && qEq val expAtEighth && qLt val ⟨33, 32⟩

def certS1p : List (Q × List Q × Q × Q) := [
  mkRow10 1 1  [0,0,0,4,0,0, 0,0,0,0] ⟨0,1⟩ ⟨0,1⟩,
  mkRow10 1 1  [0,0,0,0,4,2, 0,0,0,0] ⟨1,4⟩ ⟨0,1⟩,
  mkRow10 1 1  [0,0,0,0,0,0, 0,0,4,2] ⟨1,4⟩ ⟨0,1⟩,
  mkRow10 1 1  [4,0,0,0,0,1, 4,0,0,1] ⟨1,4⟩ ⟨0,1⟩,
  mkRow10 3 16 [0,20,16,0,0,4, 0,4,0,0] ⟨1,1⟩ ⟨-3,1⟩,
  mkRow10 1 16 [0,4,16,0,0,4, 0,4,0,0] ⟨5,8⟩ ⟨-3,4⟩,
  mkRow10 1 4  [0,0,0,0,0,0, 4,16,0,4] ⟨1,2⟩ ⟨0,1⟩
]

def certS2p : List (Q × List Q × Q × Q) := [
  mkRow10 1 1  [0,0,0,0,4,2, 0,0,0,0] ⟨1,4⟩ ⟨0,1⟩,
  mkRow10 1 1  [0,0,0,0,0,0, 0,0,4,2] ⟨1,4⟩ ⟨0,1⟩,
  mkRow10 3 4  [4,0,0,0,0,1, 4,0,0,1] ⟨1,4⟩ ⟨0,1⟩,
  mkRow10 7 16 [0,4,0,0,0,0, 0,0,0,0] ⟨1,8⟩ ⟨-3,4⟩,
  mkRow10 1 16 [0,20,16,0,0,4, 0,4,0,0] ⟨1,1⟩ ⟨-3,1⟩,
  mkRow10 5 16 [0,0,0,0,0,0, 4,16,0,4] ⟨1,2⟩ ⟨0,1⟩,
  mkRow10 3 16 [4,4,16,16,0,4, 0,0,0,0] ⟨5,8⟩ ⟨-3,4⟩,
  mkRow10 1 16 [4,4,4,20,0,4, 0,0,0,0] ⟨1,2⟩ ⟨0,1⟩
]

def checkAll9LPCerts : Bool :=
  checkCase4Cert certS1 (⟨141, 128⟩, ⟨-1, 192⟩, ⟨-9, 16⟩) &&
  checkCase4Cert certS2 (⟨9, 8⟩, ⟨-21, 64⟩, ⟨-27, 64⟩) &&
  checkCase4Cert certS3 (⟨1643, 1536⟩, ⟨-3, 128⟩, ⟨-221, 768⟩) &&
  checkCase4Cert certS4 (⟨2123, 2048⟩, ⟨-1, 64⟩, ⟨-33, 1024⟩) &&
  checkCase4Cert certS5 (⟨205, 192⟩, ⟨-55, 192⟩, ⟨-1, 96⟩) &&
  checkCase4Cert certS6 (⟨397, 384⟩, ⟨-5, 192⟩, ⟨0, 1⟩) &&
  checkCase4Cert certS7 (⟨535, 512⟩, ⟨-1, 128⟩, ⟨-27, 256⟩) &&
  checkCase2Cert certS1p ⟨141, 128⟩ ⟨-39, 64⟩ ⟨525, 512⟩ &&
  checkCase2Cert certS2p ⟨71, 64⟩ ⟨-21, 32⟩ ⟨263, 256⟩

-- ============================================================================
-- Section 5 (NEW): Adaptive Hybrid Bootstrap (C_3 = 24, C_4 = 864)
-- ============================================================================

/-- Pure-Q step functions certifying C_3 = 24 (3 all-class steps) and C_4 = 864 (6 hybrid steps)
    with `[propext]`-only axioms! -/
def qNorm (a : Q) : Q :=
  let g := Nat.gcd a.n.natAbs a.d
  if g == 0 then a else ⟨a.n / (g : Int), a.d / g⟩

def qStep2Call (c : Q) : Q :=
  -- c + 1 / (c + 1) = c + d / (n + d)
  qNorm (qAdd c ⟨(c.d : Int), (c.n + (c.d : Int)).toNat⟩)

def qStepAllClass (k : Int) (c : Q) : Q :=
  -- mult = min(2, (k + 1) - c); alpha = 1 / (c + mult); c' = c + mult * alpha = c + mult / (c + mult)
  let two : Q := ⟨2, 1⟩
  let kmc : Q := qNorm ⟨(k + 1) * (c.d : Int) - c.n, c.d⟩
  let mult : Q := if qLt kmc two then kmc else two
  let denom : Q := qNorm (qAdd c mult)
  -- mult / denom = (mult.n * denom.d) / (mult.d * denom.n)
  let jump : Q := qNorm ⟨mult.n * (denom.d : Int), mult.d * denom.n.toNat⟩
  qNorm (qAdd c jump)

def checkSharpAdaptiveConstants : Bool :=
  -- k = 3: 3 all-class steps -> c_3 = 101/32 > 3, C_3 = 24!
  let k3_1 := qStepAllClass 3 ⟨2, 1⟩       -- 5/2, C=6
  let k3_2 := qStepAllClass 3 k3_1         -- 23/8, C=12
  let k3_3 := qStepAllClass 3 k3_2         -- 101/32 > 3, C=24
  let ok3 := qEq k3_1 ⟨5, 2⟩ && qEq k3_2 ⟨23, 8⟩ && qEq k3_3 ⟨101, 32⟩ && qLt ⟨3, 1⟩ k3_3
  -- k = 4: 3 all-class steps (C: 2 -> 12 -> 36 -> 108) + 3 two-call steps (C: 108 -> 216 -> 432 -> 864)!
  let k4_1 := qStepAllClass 4 ⟨2, 1⟩       -- 5/2, C=12
  let k4_2 := qStepAllClass 4 k4_1         -- 53/18, C=36
  let k4_3 := qStepAllClass 4 k4_2         -- 5365/1602, C=108
  let k4_4 := qStep2Call k4_3              -- C=216
  let k4_5 := qStep2Call k4_4              -- C=432
  let k4_6 := qStep2Call k4_5              -- > 4, C=864!
  let ok4 := qEq k4_1 ⟨5, 2⟩ && qEq k4_2 ⟨53, 18⟩ && qEq k4_3 ⟨5365, 1602⟩ && qLt ⟨4, 1⟩ k4_6
  -- Crossover at s = 10^10 - 1: 4 + 863 * 86 = 74222 vs HO 5999999944 (> 80,000x tighter!)
  let ours864 := 4 + 863 * (5 * 17 + 1)
  let ho := 60 * (10 ^ 8) - 56
  ok3 && ok4 && (ours864 == 74222) && (ours864 * 80000 < ho)

-- ============================================================================
-- Section 6 (NEW): Exact Case-0 Strict Gap (mu(P) <= 11/108) &
--                  Sharp Quantitative L^1 Stability of Conjecture 8.6
-- ============================================================================

-- ============================================================================
-- Axiom Audit on All 14 Headline Theorems (0 sorry, 0 Classical.choice!)
-- ============================================================================

end KSumFreeDilatesSharp


