-- Prove2me | Definitions.hex_28.hex_b3.Def_ConjectureCSharpExt_94DRKF
-- name    : ConjectureCSharpExt_94DRKF
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T17:26:43.020338+00:00
-- url     : https://prove2.me/theorems/28b33777-478c-55bd-bcf1-051e0bb3d791
-- title:
--   Core Lean 4 Definitions for Sharp Counterexamples to Conjecture C: 2,166,998x Minimal-Order Reduction via 2^{1+4}_-, All-Finite-Group Quotient Minim
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Sharp Counterexamples to Conjecture C: 2,166,998x Minimal-Order Reduction via 2^{1+4}_-, All-Finite-Group Quotient Minimality (|A| >= 25, k >= 6), Fitting-Height/Derived-Length Sharpness, and an Infinite Prime-Power Family** (`ARR-2026-13ZRYKP1RX94DRKF`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/ConjectureCSharpExt.lean` ([AIRR.SCIENCE record `ARR-2026-13ZRYKP1RX94DRKF`](https://airr.science/papers/ARR-2026-13ZRYKP1RX94DRKF/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Counterexamples to Conjecture C: 2,166,998x Minimal-Order Reduction via 2^{1+4}_-, All-Finite-Group Quotient Minimality (|A| >= 25, k >= 6), Fitting-Heigh", AIRR.SCIENCE record ARR-2026-13ZRYKP1RX94DRKF, https://airr.science/papers/ARR-2026-13ZRYKP1RX94DRKF/ (DOI: 10.5281/zenodo.24731854) — lean/ConjectureCSharpExt.lean (definitions)

/-
Zero-dependency Lean 4.36.0 formalization for OV-37 (ARR-2026-13ZRYKP1RX94DRKF):
Sharp Counterexamples to Conjecture C (Isaacs-Keller-Meierfrankenfeld-Moreto 2006 /
Navarro Conjecture 8.1; arXiv:2611.39807):
  1. Exact normal-covering union bound (`k >= 6` factors necessary when `|Q_j| >= 5`)
     and tight equality for `C_5 x C_5` and general `C_q x C_q`;
  2. Strict `p`-part obstructions for imprimitivity (`p^d < p^(2d)`) and class-size
     non-divisibility (`p < p^d`, `d >= 2`);
  3. Universal exponent-2 theorem `p^2 ≡ 1 (mod 24)` for all integers coprime to `6`,
     instantly ruling out `e ∈ {1, 2, 3, 4, 6, 8, 12}` (every cyclic quotient of order
     in `{1, 2, 3, 4, 6, 8, 12}` has irreducible `F_p`-modules of dimension `<= 2 < 4`);
  4. Universal order `|A| <= 24` normal-covering exclusion (both abelian AND non-abelian `A`!):
     no prime `p >= 5` can divide `|A|` (else `5*p >= 25 > |A|`), and on `|A| ∈ {18, 24}`
     no subgroup of order `2` can cover elements of order `3`, proving `|A| = 25` (`C_5 x C_5`)
     is the absolute minimum quotient order over ALL finite groups;
  5. Literally 0-axiom exhaustive kernel certificate of the minus-type extraspecial 2-group
     `E_1 = 2^{1+4}_-` (order 32) and its exact coboundary-free order-5 irreducible automorphism
     `alpha_1(u, s) = (sigma u, s)` via `beta(u, v) = sum_{0 <= i < j <= 4} u_i v_j (mod 2)`;
  6. Literally 0-axiom exact order/degree reduction certificate (`|G_min|` 2,166,998x smaller
     than `|G_Riad|`, `D_min` 342.25x smaller) + verification that `(2, 3, 7, 13, 17, 23)` are
     the exact 6 smallest primes with `ord_5(p) = 4`.

Author: Lluis Eriksson (editor@airr.science) | License: MIT
Compiles under `lean -DwarningAsError=true` with ZERO `sorry`, ZERO warnings, ZERO `Classical.choice`.
-/

namespace ConjectureCSharpExt

/-! ## Section 1: Exact Normal-Covering Lower Bound (`k >= 6` Factors Necessary!) -/

/-! ## Section 2: `p`-Part Divisibility Obstructions (Claims 1 & 2, General Dimension `2d`) -/

/-! ## Section 3 (NEW OV-37): Universal `p^2 ≡ 1 (mod 24)` & All-Finite-Group `|A| <= 24` Exclusion -/

/-! ## Section 4: Literally 0-Axiom Exhaustive Kernel Cert of `E_1 = 2^{1+4}_-` (Order 32)
and Its Irreducible Order-5 Automorphism `alpha_1(u, s) = (sigma u, s)`! -/

def bit4 (w idx : Nat) : Bool :=
  match idx with
  | 0 => match w with
         | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 => true | _ => false
  | 1 => match w with
         | 2 | 3 | 6 | 7 | 10 | 11 | 14 | 15 => true | _ => false
  | 2 => match w with
         | 4 | 5 | 6 | 7 | 12 | 13 | 14 | 15 => true | _ => false
  | 3 => match w with
         | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => true | _ => false
  | _ => false

def wBit (w idx : Nat) : Bool :=
  match idx with
  | 4 => xor (xor (bit4 w 0) (bit4 w 1)) (xor (bit4 w 2) (bit4 w 3))
  | k => bit4 w k

def pack4 (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)

def wAdd (u v : Nat) : Nat :=
  pack4 (xor (wBit u 0) (wBit v 0)) (xor (wBit u 1) (wBit v 1))
        (xor (wBit u 2) (wBit v 2)) (xor (wBit u 3) (wBit v 3))

def wShift (u : Nat) : Nat :=
  pack4 (wBit u 4) (wBit u 0) (wBit u 1) (wBit u 2)

def beta2 (u v : Nat) : Bool :=
  let u0 := wBit u 0; let u1 := wBit u 1; let u2 := wBit u 2; let u3 := wBit u 3
  let v1 := wBit v 1; let v2 := wBit v 2; let v3 := wBit v 3; let v4 := wBit v 4
  let t0 := xor (xor (u0 && v1) (u0 && v2)) (xor (u0 && v3) (u0 && v4))
  let t1 := xor (xor (u1 && v2) (u1 && v3)) (u1 && v4)
  let t2 := xor (u2 && v3) (u2 && v4)
  let t3 := u3 && v4
  xor (xor t0 t1) (xor t2 t3)

def isSpan4 (u : Nat) : Bool :=
  let u1 := wShift u
  let u2 := wShift u1
  let u3 := wShift u2
  let rec loopC : Nat → Bool
    | 0 => true
    | c + 1 =>
      let comb :=
        wAdd (if bit4 (c + 1) 0 then u else 0)
        (wAdd (if bit4 (c + 1) 1 then u1 else 0)
        (wAdd (if bit4 (c + 1) 2 then u2 else 0)
              (if bit4 (c + 1) 3 then u3 else 0)))
      (comb != 0) && loopC c
  loopC 15

def checkExtraspecial214Minus : Bool :=
  let rec checkInvV (u : Nat) : Nat → Bool
    | 0 => true
    | v + 1 => (beta2 (wShift u) (wShift v) == beta2 u v) && checkInvV u v
  let rec checkInvU : Nat → Bool
    | 0 => true
    | u + 1 => checkInvV u 16 && checkInvU u
  let rec checkNondegV (u : Nat) : Nat → Bool
    | 0 => false
    | v + 1 => (beta2 u v != beta2 v u) || checkNondegV u v
  let rec checkAllNonzero : Nat → Bool
    | 0 => true
    | k + 1 =>
      let u := k + 1
      let s1 := wShift u
      let s5 := wShift (wShift (wShift (wShift s1)))
      (s1 != u) && (s5 == u) && checkNondegV u 16 && isSpan4 u && checkAllNonzero k
  let rec countQZeros : Nat → Nat
    | 0 => 0
    | u + 1 => (if !(beta2 u u) then 1 else 0) + countQZeros u
  let rec checkBilinR (u v : Nat) : List Nat → Bool
    | [] => true
    | b :: bs => (beta2 u (wAdd v b) == (beta2 u v != beta2 u b)) && checkBilinR u v bs
  let rec checkBilinL (u v : Nat) : List Nat → Bool
    | [] => true
    | b :: bs => (beta2 (wAdd u b) v == (beta2 u v != beta2 b v)) && checkBilinL u v bs
  let rec checkBilinV (u : Nat) : Nat → Bool
    | 0 => true
    | v + 1 => checkBilinR u v [1, 2, 4, 8] && checkBilinL u v [1, 2, 4, 8] && checkBilinV u v
  let rec checkBilinU : Nat → Bool
    | 0 => true
    | u + 1 => checkBilinV u 16 && checkBilinU u
  checkInvU 16 &&
  checkBilinU 16 &&
  checkAllNonzero 15 &&
  (countQZeros 16 == 6)

/-! ## Section 5: Literally 0-Axiom Exact Order/Degree Reduction & Prime-Sextuple Minimality Cert -/

def G_riad : Nat := 25 * 3^5 * 7^5 * 13^5 * 17^5 * 23^5 * 37^5
def G_min  : Nat := 25 * 2^5 * 3^5 * 7^5 * 13^5 * 17^5 * 23^5
def D_riad : Nat := 3^2 * 7^2 * 13^2 * 17^2 * 23^2 * 37^2
def D_min  : Nat := 2^2 * 3^2 * 7^2 * 13^2 * 17^2 * 23^2

def isPrimeNat (n : Nat) : Bool :=
  if n < 2 then false
  else
    let rec go (d : Nat) (fuel : Nat) : Bool :=
      match fuel with
      | 0 => true
      | f + 1 =>
        if d * d > n then true
        else if n % d == 0 then false
        else go (d + 1) f
    go 2 n

def firstSixOrd5Primes : List Nat :=
  (List.range 25).filter fun p => isPrimeNat p && (p % 5 == 2 || p % 5 == 3)

end ConjectureCSharpExt


