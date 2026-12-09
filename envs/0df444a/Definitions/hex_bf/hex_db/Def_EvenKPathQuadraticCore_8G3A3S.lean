-- Prove2me | Definitions.hex_bf.hex_db.Def_EvenKPathQuadraticCore_8G3A3S
-- name    : EvenKPathQuadraticCore_8G3A3S
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T15:23:28.172624+00:00
-- url     : https://prove2.me/theorems/bfdbb573-d860-53e9-aa79-a255a4a1a01c
-- title:
--   Core Lean 4 Definitions for Universal Even-k Secular Rank-2 Schur Reduction, Affine-Quadratic Determinant Law for All Even k-Paths D(P_n^k), Complet
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Even-k Secular Rank-2 Schur Reduction, Affine-Quadratic Determinant Law for All Even k-Paths D(P_n^k), Complete Factored Period-12 Classification of D(P_n^4), and Parity-Decoupling Congruence** (`ARR-2026-16T6MY70D68G3A3S`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/EvenKPathQuadraticCore.lean` ([AIRR.SCIENCE record `ARR-2026-16T6MY70D68G3A3S`](https://airr.science/papers/ARR-2026-16T6MY70D68G3A3S/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Even-k Secular Rank-2 Schur Reduction, Affine-Quadratic Determinant Law for All Even k-Paths D(P_n^k), Complete Factored Period-12 Classification of D", AIRR.SCIENCE record ARR-2026-16T6MY70D68G3A3S, https://airr.science/papers/ARR-2026-16T6MY70D68G3A3S/ â€” src/lean/EvenKPathQuadraticCore.lean (definitions)

/-!
# EvenKPathQuadraticCore.lean

Strictly constructive, Mathlib-free Lean 4.36.0 formalization of the core algebraic
and arithmetic identities underlying Frontier F78 (`ARR-2026-16T6MY70D68G3A3S`):
1. Universal Sherman-Morrison determinant cancellation `(1 + k)*(1 + k*(t - 1)) - k^2*(t - 1) = 1 + k*t`
   and exact cleared-denominator induction identities for the even-`k` corner scalar
   and total inverse row-sum `1^T (T_{t P_k}^(k))^{-1} 1 = ((k - 1)/2)*t + t/(2*(1 + k*t))`.
2. Universal parity-decoupling ceiling laws for all `r ≥ 1` and `d : Nat`:
   `(2*d + 2*r - 1) / (2*r) = (d + r - 1) / r`,
   `(2*d + 1 + 2*r - 1) / (2*r) = (d + r - 1) / r + if d % r = 0 then 1 else 0`, and
   `(2*d - 1 + 2*r - 1) / (2*r) = (d + r - 1) / r` (for `d ≥ 1`).
3. Universal algebraic factorization of all 12 base quadratic polynomials `c0 + c1*s + c2*s^2`
   for `D(P_n^4)` (proving Theorem 3's closed-form factored period-12 law for ALL `s : Int`).
4. Kernel-decided (`0` axioms) exact matrix-vector certificates of `T_{t P_k}^(k) * z = (1 + kt) w_left`
   for `(k, t) ∈ {(2,1), (2,2), (4,1), (4,2), (6,1)}` and `T_{P_k}^(k) * Y_1 = 2*1 + w_left + w_right`
   for `k ∈ {2, 4, 6}`.

Every theorem uses ZERO `Classical.choice`, ZERO `sorryAx`, and ZERO
`Lean.ofReduceBool` (verified via `#print axioms` under `-DwarningAsError=true`).
-/

namespace EvenKPathQuadratic

def eqInt (a b : Int) : Bool := decide (a = b)

/-! ## Section 1: Universal Even-`k` Sherman-Morrison Cancellation & Row-Sum Identities -/

/-! ## Section 2: Universal Parity-Decoupling Ceiling Identities (Theorem 4) -/

/-! ## Section 3: Universal `P_n^4` Factored Period-12 Quadratics (Theorem 3) -/

/-! ## Section 4: Kernel-Decided Exact Staircase & Sign-Flip Certificates (`0` Axioms) -/

def zEntry (k t j : Nat) : Int :=
  let h := k - 1
  let amp : Int := ((k * t - j / h : Nat) : Int)
  if j % 2 == 0 then amp else -amp

def checkStaircase (k t : Nat) : Bool :=
  let h := k - 1
  let m := t * k * h
  let D : Int := ((1 + k * t : Nat) : Int)
  (List.range m).all fun i =>
    let rowSum := (List.range m).foldl (fun acc j =>
      let dist := if i ≥ j then i - j else j - i
      let coeff : Int := if i == j then 2 else if dist < k then 1 else 0
      acc + coeff * zEntry k t j
    ) 0
    let exp : Int := if i < h && i % 2 == 0 then D else 0
    eqInt rowSum exp

def ySignFlipEntry (k j : Nat) : Int :=
  let h := k - 1
  let P := k * h
  let pos := if j < P / 2 then j else P - 1 - j
  let b := pos / h
  let r := pos % h
  if r < b then
    if (b - 1 - r) % 2 == 0 then 1 else -1
  else
    if (b + r) % 2 == 0 then 1 else -1

def checkSignFlip (k : Nat) : Bool :=
  let h := k - 1
  let P := k * h
  let sumAll := (List.range P).foldl (fun acc j => acc + ySignFlipEntry k j) 0
  let rowsOk := (List.range P).all fun i =>
    let rowSum := (List.range P).foldl (fun acc j =>
      let dist := if i ≥ j then i - j else j - i
      let coeff : Int := if i == j then 2 else if dist < k then 1 else 0
      acc + coeff * ySignFlipEntry k j
    ) 0
    let wL : Int := if i < h && i % 2 == 0 then 1 else 0
    let wR : Int := if i ≥ P - h && (P - 1 - i) % 2 == 0 then 1 else 0
    eqInt rowSum (2 + wL + wR)
  rowsOk && eqInt sumAll (k : Int)

/-! ## Exhaustive Constructive Axiom Audit -/

end EvenKPathQuadratic


