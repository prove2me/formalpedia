-- Prove2me | Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R
-- name    : RegularSemilatticeDesignsT2LPComplete_9TG82R
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T18:12:01.036379+00:00
-- url     : https://prove2.me/theorems/cb1c1b5c-82dd-5253-ac61-49d84099009e
-- title:
--   Core Lean 4 Definitions for Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Fam
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons** (`ARR-2026-7N07CM49FF9TG82R`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/RegularSemilatticeDesignsT2LPComplete.lean` ([AIRR.SCIENCE record `ARR-2026-7N07CM49FF9TG82R`](https://airr.science/papers/ARR-2026-7N07CM49FF9TG82R/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons", AIRR.SCIENCE record ARR-2026-7N07CM49FF9TG82R, https://airr.science/papers/ARR-2026-7N07CM49FF9TG82R/ — lean/RegularSemilatticeDesignsT2LPComplete.lean (definitions)

/-
  OV-64 / ARR-2026-7N07CM49FF9TG82R (v2) — Zero-Dependency, Zero-Classical.choice Lean 4.36.0
  Formalization for Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound
  in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons.

  20/20 Theorems, 0 Mathlib, 0 sorry, 0 warnings, 0 Classical.choice:
    1.  `q_adjacent_pair_poly_nonneg` — universal nonnegativity & exact iff roots of f_k^(q)(s)
    2.  `q_adjacent_pair_basis_expansion` — exact {1, [s]_q, [s]_q([s]_q-1)} expansion
    3.  `q_binomial_two_identity` — universal division-free identity q*(q+1)*qBin2(q,s) = [s]_q*([s]_q-1)
    4.  `combinatorial_lp_t2_dual_bound` — genuine t=2 combinatorial LP dual inequality c_B(k)*B >= c_0(k)
        for any nonnegative primal vector b satisfying the r=0,1,2 LP equations with b_m = 1
    5.  `v_ary_hamming_t2_beats_rao_all_v_j` — universal 2-parameter family H(v*j, v) (v,j >= 2)
        beating Rao by v - 1 with nonnegative 2-point primal & exact r=0,1,2 equations
    6.  `binary_hamming_odd_t2_equals_rao_all_j` — universal odd binary Hamming H(2j+1, 2) (j >= 2)
        with c_B > 0, nonnegative 1-point primal & exact r=0,1,2 equations
    7.  `johnson_half_even_t2_beats_fisher_all_p` — universal even balanced Johnson J(4p, 2p) (p >= 2)
        achieving B* = (p+1)(4p-1)/p > 4p with c_B > 0, nonnegative 2-point primal & r=0,1,2 equations
    8.  `johnson_half_odd_t2_beats_fisher_all_p` — universal odd balanced Johnson J(4p+2, 2p+1) (p >= 1,
        including J(6,3) at p=1) achieving B* = (p+1)(4p+1)/p > 4p+2 with c_B > 0, nonnegative 2-point primal & r=0,1,2
    9.  `corollary5_exact_threshold_equivalence` — genuine k = 0 primal-dual LP proof: B_0 = th0/th2,
        exact r=0,1,2 equations for (b_0, b_1, 1), and b_0 >= 0 <-> Corollary 5 threshold
   10.  `ternary_hamming_H53_H83_exact_lp_cert` — exact full LP derivation (c_B, c_0, B*, b_k, b_{k+1},
        all r=0..m equalities & higher-rank inequalities, and Rao beats) for H(5,3), H(6,3), H(8,3), and H(9,3)
   11.  `paper_examples_exact_audit` — complete primal LP (r=0..m), full Krawtchouk dual vector ahat
        (including ahat_5 = -4 for OA(N,5,2,2), ahat_7 = -20 for comb OA(N,7,2,4), ahat >= 0 for
        Delsarte OA(N,7,2,4)), and exact dual LP optimality certificates for all 3 starred Hamming rows
   12.  `higher_rank_weierstrass_threshold_lemmas` — universal Bernoulli and dominating exponential
        threshold inequalities (1 + j*(v-1) <= v^j; r*(r+1)+1 <= 2^r for r >= 5;
        9*r^2 + 3*r + 4 <= 4*2^r for r >= 7) supporting the analytic higher-rank feasibility proofs
   13.  `short_qjohnson_corollary5_universal` — universal strict Corollary 5 collapse for every
        short q-Johnson scheme J_q(v, m) (q >= 2, m >= 2, v >= 2*m)
   14.  `two_point_lp_global_optimality_iff` — universal 2-point LP weak & strong duality (iff) over exact
        RatQ with explicit c_B(k) > 0, free LP variable B, and monotone theta
   15.  `weierstrass_pos_prod_ge_one_sub_sum` — universal Weierstrass product lower bound over exact RatQ
        with explicit positivity 0 <= x_i < 1 (1 - x_i > 0)
   16.  `hamming_low_r_higher_rank_all_t` — exact universal algebraic higher-rank feasibility for binary
        Hamming H(2j,2) and H(2j+1,2) at r = 3, 4 for ALL t : Nat (exact degree r, zero interpolation)
   17.  `johnson_low_r_higher_rank_all_t` — exact universal algebraic higher-rank feasibility for balanced
        Johnson J(4p,2p) and J(4p+2,2p+1) at ALL FOUR low ranks r = 3, 4, 5, 6 for ALL t : Nat
        (exact degree 2r+1, zero interpolation)
   18.  `odd_johnson_high_rank_factor_bounds` — universal odd balanced Johnson (m = 2p+1) factor positivity
        (1 - x_i > 0, f_i > 1 - x_i > 0), 0 < f_i < 1 (2 <= i <= p), explicit p >= 6 product contraction
        (f_0*f_1 < 1 + 3/(4p), f_5 < 1 - 3/(4p), f_0*f_1*f_5 < 1), and coefficient bounds for r >= 7
   19.  `hamming_4s1_delsarte_dual_separation_all_s` — universal Delsarte LP dual bound B >= 4s+4 on
        H(4s+1, 2) for ALL s >= 1 (proving exact +2 separation over Comb LP = 4s+2 via 3-term Krawtchouk
        dual polynomial g(i) >= 0) AND universal divisibility-crossing dual bound B_{v-1}^* > (v-1)v^2
        on H(v^2 - 1, v) for ALL v >= 3
   20.  `delsarte_benchmark_dual_feasibility_cert` — exact kernel-certified Krawtchouk & Eberlein Delsarte
        dual-feasibility benchmarks across H(vj, v), H(5,3), H(8,3), H(4s+3,2), H(4s+1,2) punctured
        Hadamard Delsarte optimality (s=1,2,3), and balanced Johnson J(6,3), J(8,4), J(10,5), J(12,6).
-/

namespace Airr_9TG82R

namespace RegularSemilatticeDesignsT2LPComplete

/-- q-integer `[n]_q = 1 + q + ... + q^(n-1)` over `Int` (`[0]_q = 0`, `[n]_1 = n`). -/
def qNum (q : Int) : Nat → Int
  | 0 => 0
  | n + 1 => q * qNum q n + 1

/-- Division-free Gaussian binomial coefficient `[n choose 2]_q` over `Int`. -/
def qBin2 (q : Int) : Nat → Int
  | 0 => 0
  | n + 1 => q * q * qBin2 q n + qNum q n

/-- Finite integer sum `∑_{i=0}^{n-1} f i`. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

/-- Executable binomial coefficient over `Nat`. -/
def binomNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomNat n k + binomNat n (k + 1)

def powNat (b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => b * powNat b n

/-- Exact cleared verification of `t = 2` Hamming `H(m, v)` at adjacent pair `(k, k+1)`:
    computes `cB_num`, `c0_num`, verifies `B_num / B_den = c0 / cB > Rao`, computes exact
    cleared `b_k, b_{k+1} ≥ 0`, and checks ALL `r = 0..m` LP equalities (`r ≤ 2`) and
    higher-rank inequalities (`3 ≤ r ≤ m`)! -/
def checkHammingT2Full (m v k B_num B_den bk_num bk1_num : Nat) : Bool :=
  -- cB = (m*(m-1) - 2*k*v*m + v*v*k*(k+1)) / v^2; c0 = (m - k)*(m - k - 1)
  if B_den == 0 || m < k + 1 then false
  else
    let pos1 := m * (m - 1) + v * v * k * (k + 1)
    let neg1 := 2 * k * v * m
    if pos1 ≤ neg1 then false
    else
      let cB_num := pos1 - neg1
      let c0_num := v * v * (m - k) * (m - (k + 1))
      let optEq := c0_num * B_den == cB_num * B_num
      let beatsRao := (1 + (v - 1) * m) * B_den < B_num
      let r0Ok := bk_num + bk1_num + B_den == B_num
      let allRanksOk := (List.range (m + 1)).all (fun r =>
        let vr := powNat v r
        let lhs := vr * (binomNat k r * bk_num + binomNat (k + 1) r * bk1_num + binomNat m r * B_den)
        let rhs := binomNat m r * B_num
        if r ≤ 2 then lhs == rhs else rhs ≤ lhs)
      optEq && beatsRao && r0Ok && allRanksOk

def intLeBool (a b : Int) : Bool :=
  match b - a with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

def intEqBool (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => m == n
  | Int.negSucc m, Int.negSucc n => m == n
  | _, _ => false

def listGetD {α : Type} (xs : List α) (i : Nat) (d : α) : α :=
  match xs, i with
  | [], _ => d
  | x :: _, 0 => x
  | _ :: rest, k + 1 => listGetD rest k d

def krawtchoukBinary (m k i : Nat) : Int :=
  (List.range (k + 1)).foldl (fun acc j =>
    let term : Int := ((binomNat i j * binomNat (m - i) (k - j) : Nat) : Int)
    if j % 2 == 0 then acc + term else acc - term) 0

def checkHammingExampleFull
    (m t scale : Nat) (aScaled : List Nat) (wScaled : List Nat)
    (ahatScaled : List Int) (yNum : List Int) (yDen : Int) (isDelsarte : Bool) : Bool :=
  let dimsOk := (0 < scale) && intLeBool 1 yDen &&
    (aScaled.length == m + 1) && (wScaled.length == m + 1) &&
    (ahatScaled.length == m + 1) && (yNum.length == m + 1)
  let a0Ok := listGetD aScaled 0 0 == scale
  let tot := aScaled.foldl (· + ·) 0
  let wAndLpOk := (List.range (m + 1)).all (fun r =>
    let wr := (List.range (m + 1)).foldl (fun acc i => acc + binomNat (m - i) r * listGetD aScaled i 0) 0
    let wMatch := wr == listGetD wScaled r 0
    let lhs := powNat 2 r * wr
    let rhs := binomNat m r * tot
    let lpOk := if r ≤ t then lhs == rhs else rhs ≤ lhs
    wMatch && lpOk)
  let ahatOk := (List.range (m + 1)).all (fun k =>
    let ak := (List.range (m + 1)).foldl (fun acc i =>
      acc + krawtchoukBinary m k i * ((listGetD aScaled i 0 : Nat) : Int)) 0
    intEqBool ak (listGetD ahatScaled k 0))
  let dualOk :=
    if isDelsarte then
      let delPrimal := (List.range (m + 1)).all (fun k =>
        if k == 0 then true
        else if k ≤ t then intEqBool (listGetD ahatScaled k 0) 0
        else intLeBool 0 (listGetD ahatScaled k 0))
      let ySign := (List.range (m + 1)).all (fun k =>
        if t < k then intLeBool 0 (listGetD yNum k 0) else true)
      let yFeas := (List.range m).all (fun idx =>
        let i := idx + 1
        let lhs := (List.range m).foldl (fun acc kidx =>
          let k := kidx + 1
          acc + listGetD yNum k 0 * krawtchoukBinary m k i) 0
        intLeBool lhs yDen)
      let dualObjNum := yDen - (List.range m).foldl (fun acc kidx =>
        let k := kidx + 1
        acc + listGetD yNum k 0 * krawtchoukBinary m k 0) 0
      delPrimal && ySign && yFeas && intEqBool (dualObjNum * (scale : Int)) ((tot : Int) * yDen)
    else
      let ySign := (List.range (m + 1)).all (fun r =>
        if t < r then intLeBool 0 (listGetD yNum r 0) else true)
      let pow2m : Int := (powNat 2 m : Int)
      let yFeas := (List.range m).all (fun idx =>
        let i := idx + 1
        let lhs := (List.range m).foldl (fun acc ridx =>
          let r := ridx + 1
          let scaleR : Int := (powNat 2 (m - r) : Int)
          let coeff : Int := ((powNat 2 r * binomNat (m - i) r : Nat) : Int) - ((binomNat m r : Nat) : Int)
          acc + listGetD yNum r 0 * (scaleR * coeff)) 0
        intLeBool lhs (yDen * pow2m))
      let dualObjNum := yDen * pow2m - (List.range m).foldl (fun acc ridx =>
        let r := ridx + 1
        let scaleR : Int := (powNat 2 (m - r) : Int)
        let coeff : Int := ((powNat 2 r * binomNat m r : Nat) : Int) - ((binomNat m r : Nat) : Int)
        acc + listGetD yNum r 0 * (scaleR * coeff)) 0
      ySign && yFeas && intEqBool (dualObjNum * (scale : Int)) ((tot : Int) * (yDen * pow2m))
  dimsOk && a0Ok && wAndLpOk && ahatOk && dualOk

def powInt (q : Int) : Nat → Int
  | 0 => 1
  | n + 1 => q * powInt q n

/-- Exact rational numbers over `Int` with positive denominator. -/
structure RatQ where
  num : Int
  den : Int
  hden : 0 < den

namespace RatQ

def ofInt (n : Int) : RatQ := ⟨n, 1, by decide⟩
def mkPos (n d : Int) (hd : 0 < d) : RatQ := ⟨n, d, hd⟩

def eq (a b : RatQ) : Prop := a.num * b.den = b.num * a.den
def le (a b : RatQ) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : RatQ) : Prop := a.num * b.den < b.num * a.den

def add (a b : RatQ) : RatQ := ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.hden b.hden⟩
def neg (a : RatQ) : RatQ := ⟨-a.num, a.den, a.hden⟩
def sub (a b : RatQ) : RatQ := ⟨a.num * b.den - b.num * a.den, a.den * b.den, Int.mul_pos a.hden b.hden⟩
def mul (a b : RatQ) : RatQ := ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.hden b.hden⟩

theorem num_pos_of_pos {b : RatQ} (hb : lt (ofInt 0) b) : 0 < b.num := by
  unfold lt ofInt at hb; simp only [Int.zero_mul, Int.mul_one] at hb; exact hb

def divPos (a b : RatQ) (hb : lt (ofInt 0) b) : RatQ :=
  ⟨a.num * b.den, a.den * b.num, Int.mul_pos a.hden (num_pos_of_pos hb)⟩

def sum : Nat → (Nat → RatQ) → RatQ
  | 0, _ => ofInt 0
  | n + 1, f => add (sum n f) (f n)

def prod : Nat → (Nat → RatQ) → RatQ
  | 0, _ => ofInt 1
  | n + 1, f => mul (prod n f) (f n)

end RatQ

/-- Combinatorial `t = 2` LP feasibility over exact `RatQ` with free variable `B`. -/
def CombLPFeasible (m : Nat) (nu : Nat → Nat → RatQ) (th : Nat → RatQ) (B : RatQ) (b : Nat → RatQ) : Prop :=
  (∀ s, s < m → RatQ.le (RatQ.ofInt 0) (b s)) ∧
  RatQ.eq (b m) (RatQ.ofInt 1) ∧
  (∀ r, r ≤ 2 →
    RatQ.eq (RatQ.mul (th 0) (RatQ.sum (m + 1) (fun s => RatQ.mul (nu r s) (b s))))
      (RatQ.mul (RatQ.mul (nu r m) (th r)) B)) ∧
  (∀ r, 3 ≤ r → r ≤ m →
    RatQ.le (RatQ.mul (RatQ.mul (nu r m) (th r)) B)
      (RatQ.mul (th 0) (RatQ.sum (m + 1) (fun s => RatQ.mul (nu r s) (b s)))))

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

def fallFactInt (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => fallFactInt x k * (x - (k : Int))

/-- Univariate integer polynomial evaluation via Horner's rule. -/
def evalPoly : List Int → Int → Int
  | [], _ => 0
  | a :: p, x => a + x * evalPoly p x

def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: p => (c * a) :: polyScale c p

def polySub (p q : List Int) : List Int := polyAdd p (polyScale (-1) q)

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

def polyTrimRev : List Int → List Int
  | [] => []
  | 0 :: p => polyTrimRev p
  | a :: p => a :: p

def polyTrim (p : List Int) : List Int := (polyTrimRev p.reverse).reverse

def polyFallFact (c0 c1 : Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => polyMul (polyFallFact c0 c1 k) [c0 - (k : Int), c1]

def intPosBool (a : Int) : Bool :=
  match a with
  | Int.ofNat (_ + 1) => true
  | _ => false

def polyStrictPosBool : List Int → Bool
  | [] => false
  | [a] => intPosBool a
  | a :: p => intPosBool a && polyStrictPosBool p

/-- Exact symbolic difference polynomial for even binary Hamming `H(2j, 2)` at `j = r + t`. -/
def hammingEvenDiffPoly (r : Nat) : List Int :=
  let pr : Int := (r : Int)
  let c2r : Int := (powNat 2 r : Int)
  let t1 := polyMul (polyFallFact (pr - 1) 1 r) [pr, 1]
  let t2 := polyMul (polyFallFact pr 1 r) [pr + 1, 1]
  let t3 := polyFallFact (2 * pr) 2 r
  let lhs := polyScale c2r (polyAdd (polyAdd t1 t2) t3)
  let rhs := polyMul [2 * pr + 2, 2] t3
  polyTrim (polySub lhs rhs)

/-- Exact symbolic difference polynomial for odd binary Hamming `H(2j+1, 2)` at `j = r + t`. -/
def hammingOddDiffPoly (r : Nat) : List Int :=
  let pr : Int := (r : Int)
  let c2r : Int := (powNat 2 r : Int)
  let t1 := polyMul (polyFallFact pr 1 r) [2 * pr + 1, 2]
  let t2 := polyFallFact (2 * pr + 1) 2 r
  let lhs := polyScale c2r (polyAdd t1 t2)
  let rhs := polyMul [2 * pr + 2, 2] t2
  polyTrim (polySub lhs rhs)

/-- Exact symbolic difference polynomial for even balanced Johnson `J(4p, 2p)` at `p = r + t`. -/
def johnsonEvenDiffPoly (r : Nat) : List Int :=
  let pr : Int := (r : Int)
  let pPoly : List Int := [pr, 1]
  let pSq : List Int := polyMul pPoly pPoly
  let pp1 : List Int := [pr + 1, 1]
  let p3m1 : List Int := [3 * pr - 1, 3]
  let p4m1 : List Int := [4 * pr - 1, 4]
  let fPm1 := polyFallFact (pr - 1) 1 r
  let fP := polyFallFact pr 1 r
  let f2P := polyFallFact (2 * pr) 2 r
  let f4P := polyFallFact (4 * pr) 4 r
  let inner := polyAdd (polyAdd (polyMul fPm1 pSq) (polyMul fP (polyMul pp1 p3m1))) (polyMul f2P pPoly)
  let lhs := polyMul inner f4P
  let rhs := polyMul (polyMul f2P f2P) (polyMul pp1 p4m1)
  polyTrim (polySub lhs rhs)

/-- Exact symbolic difference polynomial for odd balanced Johnson `J(4p+2, 2p+1)` at `p = p0 + t`. -/
def johnsonOddDiffPoly (r p0 : Nat) : List Int :=
  let q0 : Int := (p0 : Int)
  let p2p1 : List Int := [2 * q0 + 1, 2]
  let p3p1 : List Int := [3 * q0 + 1, 3]
  let pp1 : List Int := [q0 + 1, 1]
  let p2p : List Int := [2 * q0, 2]
  let p4p1 : List Int := [4 * q0 + 1, 4]
  let fP := polyFallFact q0 1 r
  let fPp1 := polyFallFact (q0 + 1) 1 r
  let fM := polyFallFact (2 * q0 + 1) 2 r
  let f2M := polyFallFact (4 * q0 + 2) 4 r
  let inner := polyAdd (polyAdd (polyMul fP (polyMul p2p1 p3p1)) (polyMul fPp1 (polyMul pp1 p2p1)))
    (polyMul fM p2p)
  let lhs := polyMul inner f2M
  let rhs := polyScale 2 (polyMul (polyMul fM fM) (polyMul pp1 p4p1))
  polyTrim (polySub lhs rhs)

/-- Exact parity sign `(-1)^i` over `Int`. -/
def altSign (i : Nat) : Int := if i % 2 = 0 then 1 else -1

/-- Universal 3-term Krawtchouk dual polynomial on `H(4s+1, 2)`:
    `g(i) = (m - 1) + 2 K_1(i) + 2 K_2(i) - 2 K_m(i) = u^2 + 2u - 1 - 2*(-1)^i`,
    where `m = 4s + 1` and `u = m - 2i`. -/
def dualPoly4s1 (s i : Nat) : Int :=
  let u : Int := ((4 * s + 1 : Nat) : Int) - 2 * (i : Int)
  u * u + 2 * u - 1 - 2 * altSign i

/-- General `v`-ary Krawtchouk polynomial `K_k(i; m, v)` over `Int`. -/
def krawtchoukGen (m v k i : Nat) : Int :=
  (List.range (k + 1)).foldl (fun acc j =>
    let sign : Int := if j % 2 == 0 then 1 else -1
    let term : Int := sign * (powNat (v - 1) (k - j) : Int) *
      (binomNat i j : Int) * (binomNat (m - i) (k - j) : Int)
    acc + term) 0

/-- Exact Krawtchouk Delsarte dual-feasibility checker for scaled `v`-ary Hamming distribution `aScaled`:
    checks `ahat_1 = ahat_2 = 0` and `ahat_k >= 0` for all `3 <= k <= m`. -/
def checkHammingDelsarteFeas (m v : Nat) (aScaled : List Nat) : Bool :=
  (aScaled.length == m + 1) &&
  (List.range (m + 1)).all (fun k =>
    let ak := (List.range (m + 1)).foldl (fun acc i =>
      acc + krawtchoukGen m v k i * ((listGetD aScaled i 0 : Nat) : Int)) 0
    if k == 0 then intLeBool 1 ak
    else if k ≤ 2 then intEqBool ak 0
    else intLeBool 0 ak)

/-- Exact Krawtchouk Delsarte primal + dual optimality checker for `H(4s+1, 2)` punctured Hadamard
    distribution at `t = 2` (objective `B = 4s + 4`, dual `g(i) >= 0`). -/
def checkH4s1DelsarteOpt (s : Nat) : Bool :=
  let m := 4 * s + 1
  let a := (List.range (m + 1)).map (fun i =>
    if i == 0 then 1
    else if i == 2 * s then s + 1
    else if i == 2 * s + 1 then 2 * s + 2
    else if i == 2 * s + 2 then s
    else 0)
  let feas := checkHammingDelsarteFeas m 2 a
  let ahatLastZero :=
    intEqBool ((List.range (m + 1)).foldl (fun acc i =>
      acc + krawtchoukGen m 2 m i * ((listGetD a i 0 : Nat) : Int)) 0) 0
  let sumOk := (a.foldl (· + ·) 0) == 4 * s + 4
  let dualOk := (List.range (m + 1)).all (fun i =>
    intLeBool 0 (((m : Int) - 1) + 2 * krawtchoukGen m 2 1 i + 2 * krawtchoukGen m 2 2 i -
      2 * krawtchoukGen m 2 m i))
  feas && ahatLastZero && sumOk && dualOk

/-- Exact Eberlein polynomial `E_i(k)` on `J(v, m)` over `Int`. -/
def eberleinE (v m k i : Nat) : Int :=
  (List.range (i + 1)).foldl (fun acc j =>
    let sign : Int := if j % 2 == 0 then 1 else -1
    let term : Int := sign * (binomNat k j : Int) *
      (binomNat (m - k) (i - j) : Int) * (binomNat (v - m - k) (i - j) : Int)
    acc + term) 0

/-- Exact cleared Eberlein Delsarte dual-feasibility checker on `J(v, m)` for scaled distribution `aScaled`.
    Clears denominators via `L = prod_{i=0}^m v_i` where `v_i = C(m, i) * C(v - m, i) > 0`;
    since `mu_k = C(v,k) - C(v,k-1) > 0`, sign of `ahat_k` equals sign of `sum_i (L / v_i) * E_i(k) * a_i`. -/
def checkJohnsonDelsarteFeas (v m : Nat) (aScaled : List Nat) : Bool :=
  let vList : List Nat := (List.range (m + 1)).map (fun i => binomNat m i * binomNat (v - m) i)
  let L : Int := vList.foldl (fun (acc : Int) (vi : Nat) => acc * (vi : Int)) 1
  (aScaled.length == m + 1) &&
  (List.range (m + 1)).all (fun k =>
    let akCleared := (List.range (m + 1)).foldl (fun acc i =>
      let vi : Int := ((binomNat m i * binomNat (v - m) i : Nat) : Int)
      let weight : Int := L / vi
      acc + weight * eberleinE v m k i * ((listGetD aScaled i 0 : Nat) : Int)) 0
    if k == 0 then intLeBool 1 akCleared
    else if k ≤ 2 then intEqBool akCleared 0
    else intLeBool 0 akCleared)

end RegularSemilatticeDesignsT2LPComplete

-- Axiom audit across ALL 20 theorems (must show ZERO sorryAx and ZERO Classical.choice!)

end Airr_9TG82R


