-- Prove2me | Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM
-- name    : MechanismStoppingDualityCore_86GAEM
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T02:00:05.178803+00:00
-- url     : https://prove2.me/theorems/1b4994ee-0454-5689-b359-0ccd3e3fd78e
-- title:
--   Core Lean 4 Definitions for Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitz
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 and Exact-Arithmetic Synthesis** (`ARR-2026-0PC61FD2NR86GAEM`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/MechanismStoppingDualityCore.lean` ([AIRR.SCIENCE record `ARR-2026-0PC61FD2NR86GAEM`](https://airr.science/papers/ARR-2026-0PC61FD2NR86GAEM/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Myerson MHR 1/e Revenue Floors, Bulow--Klemperer Competition Surpluses, Static (1 - 1/e) Prophet Inequalities, and Weitzman Amortized-Value Duality: A Lean 4 an", AIRR.SCIENCE record ARR-2026-0PC61FD2NR86GAEM, https://airr.science/papers/ARR-2026-0PC61FD2NR86GAEM/ (DOI: 10.5281/zenodo.24656967) — lean/MechanismStoppingDualityCore.lean (definitions)

/-
  MechanismStoppingDualityCore.lean
  Standalone, zero-import Lean 4.36.0 mechanization of:
    1. Discrete Myerson virtual-value revenue equivalence, IR upper bound,
       and threshold allocation optimality over finite-support distributions.
    2. Exact discrete MHR monopoly revenue floor and universal rational
       brackets for (1 - 1/n)^n.
    3. Pointwise Bulow-Klemperer surplus nonnegativity, exact Uniform[0,1]
       closed-form competition surplus, and Exponential harmonic/Mercator
       identity + strict gap positivity for all n >= 1.
    4. Exact Samuel-Cahn 1/2 prophet threshold decomposition, pathwise
       surplus identity, two-box sharpness witness, and static i.i.d.
       (1 - p) algebraic prophet core.
    5. Exact Weitzman / Kleinberg-Waggoner-Weyl Pandora's Box amortized-value
       duality, exact two-term suboptimality gap, Weitzman descending-sigma
       index policy optimality (with ties and nonpositive reservation values),
       two-sided utility sandwich, and non-anticipating fair-cap cost identity.

  Author: Lluis Eriksson
  Toolchain: leanprover/lean4:v4.36.0
  Zero external imports; zero sorry; zero custom axioms.
-/

namespace MechanismStoppingDualityCore

/-! ## Section 1: Exact Rational Arithmetic Kernel (`RatQ`) -/

/-- Unreduced exact rational `num / den` with strictly positive denominator `den`. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

/-- Rational equality by cross-multiplication. -/
def qEq (a b : RatQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Rational non-strict order by cross-multiplication. -/
def qLe (a b : RatQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Rational strict order by cross-multiplication. -/
def qLt (a b : RatQ) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

def qLeDec (a b : RatQ) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

def qLtDec (a b : RatQ) : Bool :=
  decide (a.num * (b.den : Int) < b.num * (a.den : Int))

def qZero : RatQ := ⟨0, 1, by omega⟩
def qOne  : RatQ := ⟨1, 1, by omega⟩

def ofInt (z : Int) : RatQ := ⟨z, 1, by omega⟩
def ofNat (n : Nat) : RatQ := ⟨(n : Int), 1, by omega⟩

def mkPos (p : Int) (q : Nat) (hq : 0 < q) : RatQ := ⟨p, q, hq⟩

def qAdd (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qNeg (a : RatQ) : RatQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def qSub (a b : RatQ) : RatQ :=
  qAdd a (qNeg b)

def qMul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qInvPos (a : RatQ) (ha : 0 < a.num) : RatQ :=
  ⟨(a.den : Int), a.num.toNat, by omega⟩

def qDivPos (a b : RatQ) (hb : 0 < b.num) : RatQ :=
  qMul a (qInvPos b hb)

def qDivNat (a : RatQ) (n : Nat) (hn : 0 < n) : RatQ :=
  ⟨a.num, a.den * n, Nat.mul_pos a.den_pos hn⟩

def qMax (a b : RatQ) : RatQ :=
  if qLeDec a b then b else a

def qMin (a b : RatQ) : RatQ :=
  if qLeDec a b then a else b

def qPosPart (a : RatQ) : RatQ :=
  qMax a qZero

def qPow (a : RatQ) : Nat → RatQ
  | 0     => qOne
  | k + 1 => qMul (qPow a k) a

/-! ### Private Algebraic & Order Lemmas for `RatQ` -/

/-- Exact sum of a list of rationals. -/
def qSum : List RatQ → RatQ
  | []      => qZero
  | x :: xs => qAdd x (qSum xs)

/-- Exact sum of `f 0 + f 1 + ... + f (n - 1)`. -/
def qSumFin (f : Nat → RatQ) : Nat → RatQ
  | 0     => qZero
  | n + 1 => qAdd (qSumFin f n) (f n)

/-! ## Section 2: Discrete Myerson Virtual-Value Equivalence & Optimality -/

/-- Type valuation at index `k` in a finite-support distribution `dist : List (RatQ × RatQ)`. -/
def distVal (dist : List (RatQ × RatQ)) (k : Nat) : RatQ :=
  match dist[k]? with
  | some (v, _) => v
  | none        => qZero

/-- Probability weight at index `k` in `dist : List (RatQ × RatQ)`. -/
def distProb (dist : List (RatQ × RatQ)) (k : Nat) : RatQ :=
  match dist[k]? with
  | some (_, p) => p
  | none        => qZero

/-- Total probability mass of `dist`. -/
def distMass (dist : List (RatQ × RatQ)) : RatQ :=
  qSumFin (fun k => distProb dist k) dist.length

/-- Strict upper tail mass `S_j = ∑_{k = j+1}^{m-1} p_k`. -/
def distTailMass (dist : List (RatQ × RatQ)) (j : Nat) : RatQ :=
  qSumFin (fun k => if j < k then distProb dist k else qZero) dist.length

/-- Discrete Myerson binding-IC envelope payment for type `k` with boundary utility `u0`. -/
def myersonEnvelopePay (dist : List (RatQ × RatQ)) (x : Nat → RatQ) (u0 : RatQ) (k : Nat) : RatQ :=
  qSub (qSub (qMul (distVal dist k) (x k))
             (qSumFin (fun j => qMul (qSub (distVal dist (j + 1)) (distVal dist j)) (x j)) k))
       u0

/-- Discrete virtual-value-weighted mass `p_k * ψ_k` for type `k`. -/
def myersonWeightedPsi (dist : List (RatQ × RatQ)) (k : Nat) : RatQ :=
  if k + 1 < dist.length then
    qSub (qMul (distProb dist k) (distVal dist k))
         (qMul (qSub (distVal dist (k + 1)) (distVal dist k)) (distTailMass dist k))
  else
    qMul (distProb dist k) (distVal dist k)

/-- Exact discrete Myerson virtual valuation `ψ_k = v_k - (v_{k+1} - v_k) * S_k / p_k`
    for `p_k > 0`. -/
def myersonVirtualVal (dist : List (RatQ × RatQ)) (k : Nat) (hp : 0 < (distProb dist k).num) : RatQ :=
  if k + 1 < dist.length then
    qSub (distVal dist k)
         (qDivPos (qMul (qSub (distVal dist (k + 1)) (distVal dist k)) (distTailMass dist k))
                  (distProb dist k) hp)
  else
    distVal dist k

/-- Optimal threshold allocation `x*_k = 1` iff `myersonWeightedPsi dist k ≥ 0`. -/
def myersonOptAlloc (dist : List (RatQ × RatQ)) (k : Nat) : RatQ :=
  if qLeDec qZero (myersonWeightedPsi dist k) then qOne else qZero

/-! ## Section 3: Exact Discrete MHR Revenue Floor and Universal `(1 - 1/n)^n` Brackets -/

/-- Exact rational `(1 - 1/n)^n` for `n ≥ 1`. -/
def oneSubInvPow (n : Nat) (hn : 0 < n) : RatQ :=
  qPow (mkPos ((n : Int) - 1) n hn) n

/-- Standalone binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0         => 1
  | 0, _ + 1     => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-! ## Section 4: Bulow–Klemperer Pointwise Surplus, Uniform & Exponential Closed Forms -/

/-- Pointwise Bulow–Klemperer surplus `Δ_BK(V_(1:n), V_(n+1))`. -/
def bkDelta (ψ : RatQ → RatQ) (rStar v1n vnp1 : RatQ) : RatQ :=
  if qLeDec rStar v1n then
    qSub (ψ (qMax v1n vnp1)) (ψ v1n)
  else
    qSub (ψ (qMax v1n vnp1)) (ψ vnp1)

/-- Exact `Unif[0, 1]` SPA revenue for `m` bidders: `(m - 1) / (m + 1)`. -/
def revSpaUnif (m : Nat) : RatQ :=
  mkPos ((m : Int) - 1) (m + 1) (by omega)

/-- Exact `Unif[0, 1]` Myerson optimal revenue for `n` bidders: `(n - 1)/(n + 1) + 1/((n + 1) 2^n)`. -/
def revMyeUnif (n : Nat) : RatQ :=
  qAdd (mkPos ((n : Int) - 1) (n + 1) (by omega))
       (mkPos 1 ((n + 1) * 2 ^ n) (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))))

/-- Harmonic number `H_m = ∑_{k=1}^m 1/k`. -/
def harmonic (m : Nat) : RatQ :=
  qSumFin (fun k => mkPos 1 (k + 1) (by omega)) m

/-- Exact `Exp(1)` SPA revenue for `n + 1` bidders: `H_{n+1} - 1`. -/
def revSpaExp (n : Nat) : RatQ :=
  qSub (harmonic (n + 1)) qOne

/-- Exact alternating binomial representation of `Exp(1)` Myerson revenue at `x = e^{-1}`:
    `∑_{k=1}^n (-1)^(k-1) C(n, k) x^k / k`. -/
def revMyeExpAlt (n : Nat) (x : RatQ) : RatQ :=
  qSumFin (fun j =>
    let k := j + 1
    let sign : Int := if j % 2 = 0 then 1 else -1
    qMul (mkPos (sign * (binom n k : Int)) k (by omega)) (qPow x k)) n

/-- Mercator partial sum `∑_{k=1}^n q^k / k`. -/
def mercatorPartial (n : Nat) (q : RatQ) : RatQ :=
  qSumFin (fun j => qDivNat (qPow q (j + 1)) (j + 1) (by omega)) n

/-! ## Section 5: Prophet Inequality Algebraic Core (Samuel-Cahn `1/2` & Static I.I.D.) -/

/-- Threshold stopping value on a realization list `xs`: first `x ≥ τ`, else `0`. -/
def prophetAlg (τ : RatQ) : List RatQ → RatQ
  | []      => qZero
  | x :: xs => if qLeDec τ x then x else prophetAlg τ xs

/-- Maximum of a nonnegative realization list `xs` (0 if empty). -/
def prophetMax : List RatQ → RatQ
  | []      => qZero
  | x :: xs => qMax x (prophetMax xs)

/-- Exact pathwise prefix-below surplus sum `∑_i 1_{max_{j<i} x_j < τ} (x_i - τ)_+`. -/
def prophetPrefixSurplus (τ : RatQ) : List RatQ → RatQ
  | []      => qZero
  | x :: xs =>
      if qLeDec τ x then qPosPart (qSub x τ)
      else prophetPrefixSurplus τ xs

/-- Expected payoff of threshold `τ` on the two-box sharpness witness
    `X_1 ≡ 1`, `X_2 = 1/ε` w.p. `ε` (`0` w.p. `1 - ε`) for `0 < ε < 1`. -/
def twoBoxAlg (ε τ : RatQ) (hε : 0 < ε.num) : RatQ :=
  if qLeDec τ qOne then qOne
  else if qLeDec τ (qInvPos ε hε) then qMul ε (qInvPos ε hε)
  else qZero

/-- Expected maximum `E[M]` on the two-box sharpness witness: `(1 - ε) * 1 + ε * (1/ε)`. -/
def twoBoxMax (ε : RatQ) (hε : 0 < ε.num) : RatQ :=
  qAdd (qMul (qSub qOne ε) qOne) (qMul ε (qInvPos ε hε))

/-! ## Section 6: Weitzman / KWW Pandora's Box Amortized-Value Duality & Index Optimality -/

/-- Capped (amortized) value `κ_i = min(V_i, σ_i)`. -/
def kappa (v σ : RatQ) : RatQ := qMin v σ

/-- Maximum capped value including the outside option `κ_0 = 0`. -/
def maxKappa : List (RatQ × RatQ) → RatQ
  | []             => qZero
  | (v, σ) :: rest => qMax (kappa v σ) (maxKappa rest)

/-- Amortized payoff of a single realization under policy masks `(I_i, A_i)`:
    `∑_i (A_i V_i - I_i (V_i - σ_i)_+)`. -/
def policyAmortizedPayoff : List (RatQ × RatQ) → List Bool → List Bool → RatQ
  | (v, σ) :: bs, i :: is, a :: as =>
      let termA := if a then v else qZero
      let termI := if i then qPosPart (qSub v σ) else qZero
      qAdd (qSub termA termI) (policyAmortizedPayoff bs is as)
  | _, _, _ => qZero

/-- Claimed capped value `∑_i A_i κ_i`. -/
def claimedKappa : List (RatQ × RatQ) → List Bool → RatQ
  | (v, σ) :: bs, a :: as =>
      qAdd (if a then kappa v σ else qZero) (claimedKappa bs as)
  | _, _ => qZero

/-- Unclaimed-opened surplus gap `∑_i (I_i - A_i) (V_i - σ_i)_+`. -/
def unopenedSurplusGap : List (RatQ × RatQ) → List Bool → List Bool → RatQ
  | (v, σ) :: bs, i :: is, a :: as =>
      let term := if i && !a then qPosPart (qSub v σ) else qZero
      qAdd term (unopenedSurplusGap bs is as)
  | _, _, _ => qZero

/-- Count of `true` entries in a Boolean mask. -/
def countTrue : List Bool → Nat
  | []      => 0
  | b :: bs => (if b then 1 else 0) + countTrue bs

/-- Validity predicate `A_i ≤ I_i` across aligned lists. -/
def claimLeOpen : List Bool → List Bool → Prop
  | [], []         => True
  | a :: as, i :: is => (a = true → i = true) ∧ claimLeOpen as is
  | _, _           => False

/-- Nonincreasing reservation-value predicate `σ_1 ≥ σ_2 ≥ ... ≥ σ_n`. -/
def sortedDescSigma : List (RatQ × RatQ) → Prop
  | []                   => True
  | [_]                  => True
  | (_, s1) :: (v2, s2) :: rest => qLe s2 s1 ∧ sortedDescSigma ((v2, s2) :: rest)

/-- Computable Weitzman descending-`σ` inspection mask starting from running best prize `best`. -/
def weitzmanOpenMask (best : RatQ) : List (RatQ × RatQ) → List Bool
  | []             => []
  | (v, σ) :: rest =>
      if qLtDec best σ then
        true :: weitzmanOpenMask (qMax best v) rest
      else
        false :: List.replicate rest.length false

/-- Final best prize observed by Weitzman's policy starting from running maximum `best`. -/
def weitzmanBestPrize (best : RatQ) : List (RatQ × RatQ) → RatQ
  | []             => best
  | (v, σ) :: rest =>
      if qLtDec best σ then
        weitzmanBestPrize (qMax best v) rest
      else
        best

/-- Claim mask selecting the LAST opened box achieving `target`. -/
def claimLastMatching (target : RatQ) : List (RatQ × RatQ) → List Bool → Bool × List Bool
  | [], [] => (false, [])
  | (v, _) :: bs, i :: is =>
      let (foundLater, restMask) := claimLastMatching target bs is
      if foundLater then
        (true, false :: restMask)
      else if i && qLeDec target v && qLeDec v target then
        (true, true :: restMask)
      else
        (false, false :: restMask)
  | _, _ => (false, [])

/-- Full Weitzman index policy masks `(I, A)` starting from outside option `best = 0`. -/
def runWeitzmanMasks (bs : List (RatQ × RatQ)) : List Bool × List Bool :=
  let is := weitzmanOpenMask qZero bs
  let best := weitzmanBestPrize qZero bs
  let as := if qLtDec qZero best then (claimLastMatching best bs is).2
            else List.replicate bs.length false
  (is, as)

/-- Upper ceiling `max(0, max_i σ_i)`. -/
def maxSigma : List (RatQ × RatQ) → RatQ
  | []             => qZero
  | (_, σ) :: rest => qMax σ (maxSigma rest)

/-- Upper ceiling `max(0, max_i V_i)`. -/
def maxValList : List (RatQ × RatQ) → RatQ
  | []             => qZero
  | (v, _) :: rest => qMax v (maxValList rest)

end MechanismStoppingDualityCore


