-- Prove2me | Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E
-- name    : LogRankBarrierSharp_8E0S7E
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T19:49:11.051565+00:00
-- url     : https://prove2.me/theorems/b072da19-0698-5676-8740-5b3a4db706fa
-- title:
--   Core Lean 4 Definitions for Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generali
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-Ratio Ranks** (`ARR-2026-0SV99Q90YJ8E0S7E`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/LogRankBarrierSharp.lean` ([AIRR.SCIENCE record `ARR-2026-0SV99Q90YJ8E0S7E`](https://airr.science/papers/ARR-2026-0SV99Q90YJ8E0S7E/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-", AIRR.SCIENCE record ARR-2026-0SV99Q90YJ8E0S7E, https://airr.science/papers/ARR-2026-0SV99Q90YJ8E0S7E/ (DOI: 10.5281/zenodo.24731846) — lean/LogRankBarrierSharp.lean (definitions)

/-
  LogRankBarrierSharp.lean — Standalone zero-dependency Lean 4.36.0 kernel
  (0 imports, 0 sorry, 0 warnings under -DwarningAsError=true, 0 Classical.choice, 0 custom axioms)

  Paper: ARR-2026-0SV99Q90YJ8E0S7E (v2)
  Title: Rigorous Parameter-System Sharpness, Generalized (gamma, delta) Supply Law,
         Radical-Reduced Galois Rigidity, Complete r=2 Realization Spectrum, and
         Generalized c-Reciprocal Collapse for Conjugate-Ratio Ranks

  Formalizes 18 substantive theorems across 4 clusters:
  Cluster 1 (Discrete Bernoulli & Weighted AM-GM Engine over Nat):
    1.  nat_bernoulli_add
    2.  nat_bernoulli_sub_lb
    3.  nat_rev_bernoulli_ub
    4.  weighted_amgm_barrier
  Cluster 2 (Full 4-Variable Positive-Rational Parameter System P(gamma, delta; nu)):
    5.  param_system_necessity
    6.  generalized_sufficiency_power_ineq
    7.  chudnovsky_full_rational_sufficiency
  Cluster 3 (Crystallographic & Octahedral Obstructions, GL_2(Z)/GL_3(Z) Subgroups, r=2 Orbits):
    8.  totient_le_two_classification
    9.  gl2q_crystallographic_order_divisors
    10. gl3q_octahedral_order_divisors
    11. gl2z_d6_subgroup_order_12
    12. gl3z_octahedral_b3_order_48
    13. r2_spectrum_orbit_sizes_exact
  Cluster 4 (Exact Z[x] c-Reciprocity, F_p[x] Squarefreeness/Factor-Degree Engine, Benchmarks):
    14. c_reciprocal_minus_sign_obstruction
    15. fp_squarefree_and_factor_degrees_certs
    16. even_salem_quartic_no_split_mod4
    17. biquadratic_minpoly_and_antirecip
    18. benchmark_root_and_bound_zero_axiom_certs
-/

namespace LogRankBarrierSharp

/-! ### Cluster 1: Discrete Bernoulli, Reverse-Bernoulli, and Weighted AM-GM over `Nat` -/

/-! ### Cluster 2: Exact Positive Rationals (`PosRat`) & Full 4-Variable System `P(γ, δ; ν)` -/

structure PosRat where
  num : Nat
  den : Nat
  hnum : 0 < num
  hden : 0 < den

namespace PosRat

def one : PosRat := ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one⟩

def add (x y : PosRat) : PosRat :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den,
   Nat.add_pos_left (Nat.mul_pos x.hnum y.hden) _, Nat.mul_pos x.hden y.hden⟩

def mul (x y : PosRat) : PosRat :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.hnum y.hnum, Nat.mul_pos x.hden y.hden⟩

def inv (x : PosRat) : PosRat := ⟨x.den, x.num, x.hden, x.hnum⟩

def pow (x : PosRat) (k : Nat) : PosRat :=
  ⟨x.num ^ k, x.den ^ k, Nat.pow_pos x.hnum, Nat.pow_pos x.hden⟩

def lt (x y : PosRat) : Prop := x.num * y.den < y.num * x.den

def half (x : PosRat) : PosRat :=
  ⟨x.num, 2 * x.den, x.hnum, Nat.mul_pos (by omega) x.hden⟩

def mid (x y : PosRat) : PosRat := half (add x y)

end PosRat

/-- Exact 6-inequality generalized parameter system `P(γ, δ; ν)` over `PosRat`. -/
def SolvesParamSys (γ δ : Nat) (ν θ A B C : PosRat) : Prop :=
  PosRat.lt θ A ∧
  PosRat.lt A PosRat.one ∧
  PosRat.lt (PosRat.add PosRat.one (PosRat.mul ν θ)) (PosRat.add θ (PosRat.mul ν A)) ∧
  PosRat.lt (PosRat.mul A (PosRat.pow C δ)) B ∧
  PosRat.lt (PosRat.mul C B) PosRat.one ∧
  PosRat.lt B (PosRat.mul (PosRat.pow C γ) θ) ∧
  PosRat.lt (PosRat.mul C θ) PosRat.one

/-! ### Cluster 3: Crystallographic & Octahedral Obstructions, `GL_2(Z)`/`GL_3(Z)` Subgroups, and `r = 2` Orbits -/

/-! #### Explicit `GL_2(Z)` Dihedral Subgroup `D_6` (Order 12) and `GL_3(Z)` Hyperoctahedral Subgroup `B_3` (Order 48) -/

structure Mat2Int where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

def Mat2Int.mul (x y : Mat2Int) : Mat2Int :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

def Mat2Int.det (x : Mat2Int) : Int := x.a * x.d - x.b * x.c

def Mat2Int.id : Mat2Int := ⟨1, 0, 0, 1⟩

def Mat2Int.pow (x : Mat2Int) : Nat → Mat2Int
  | 0 => Mat2Int.id
  | k + 1 => Mat2Int.mul (Mat2Int.pow x k) x

def d6R : Mat2Int := ⟨0, -1, 1, 1⟩
def d6S : Mat2Int := ⟨0, 1, 1, 0⟩

def d6Group : List Mat2Int :=
  [Mat2Int.pow d6R 0, Mat2Int.pow d6R 1, Mat2Int.pow d6R 2,
   Mat2Int.pow d6R 3, Mat2Int.pow d6R 4, Mat2Int.pow d6R 5,
   Mat2Int.mul d6S (Mat2Int.pow d6R 0), Mat2Int.mul d6S (Mat2Int.pow d6R 1),
   Mat2Int.mul d6S (Mat2Int.pow d6R 2), Mat2Int.mul d6S (Mat2Int.pow d6R 3),
   Mat2Int.mul d6S (Mat2Int.pow d6R 4), Mat2Int.mul d6S (Mat2Int.pow d6R 5)]

def intEqBool (x y : Int) : Bool :=
  match x, y with
  | Int.ofNat m, Int.ofNat n => Nat.beq m n
  | Int.negSucc m, Int.negSucc n => Nat.beq m n
  | _, _ => false

def listContainsBy {α : Type} (eq : α → α → Bool) : List α → α → Bool
  | [], _ => false
  | x :: xs, y => eq x y || listContainsBy eq xs y

def allDistinctBy {α : Type} (eq : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => !(listContainsBy eq xs x) && allDistinctBy eq xs

def Mat2Int.eqBool (x y : Mat2Int) : Bool :=
  intEqBool x.a y.a && intEqBool x.b y.b && intEqBool x.c y.c && intEqBool x.d y.d

def allDistinct {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinct xs

structure Mat3Int where
  r00 : Int
  r01 : Int
  r02 : Int
  r10 : Int
  r11 : Int
  r12 : Int
  r20 : Int
  r21 : Int
  r22 : Int
deriving DecidableEq

def Mat3Int.mul (A B : Mat3Int) : Mat3Int :=
  ⟨A.r00*B.r00 + A.r01*B.r10 + A.r02*B.r20, A.r00*B.r01 + A.r01*B.r11 + A.r02*B.r21, A.r00*B.r02 + A.r01*B.r12 + A.r02*B.r22,
   A.r10*B.r00 + A.r11*B.r10 + A.r12*B.r20, A.r10*B.r01 + A.r11*B.r11 + A.r12*B.r21, A.r10*B.r02 + A.r11*B.r12 + A.r12*B.r22,
   A.r20*B.r00 + A.r21*B.r10 + A.r22*B.r20, A.r20*B.r01 + A.r21*B.r11 + A.r22*B.r21, A.r20*B.r02 + A.r21*B.r12 + A.r22*B.r22⟩

def Mat3Int.det (A : Mat3Int) : Int :=
  A.r00 * (A.r11 * A.r22 - A.r12 * A.r21) -
  A.r01 * (A.r10 * A.r22 - A.r12 * A.r20) +
  A.r02 * (A.r10 * A.r21 - A.r11 * A.r20)

def signedPermMat3 (p : Nat × Nat × Nat) (s0 s1 s2 : Int) : Mat3Int :=
  let row := fun (idx : Nat) (s : Int) =>
    match idx with
    | 0 => (s, (0 : Int), (0 : Int))
    | 1 => (0, s, 0)
    | _ => (0, 0, s)
  let (a0, a1, a2) := row p.1 s0
  let (b0, b1, b2) := row p.2.1 s1
  let (c0, c1, c2) := row p.2.2 s2
  ⟨a0, a1, a2, b0, b1, b2, c0, c1, c2⟩

def b3Perms : List (Nat × Nat × Nat) :=
  [(0,1,2), (0,2,1), (1,0,2), (1,2,0), (2,0,1), (2,1,0)]

def b3Signs : List (Int × Int × Int) :=
  [(1,1,1), (1,1,-1), (1,-1,1), (1,-1,-1), (-1,1,1), (-1,1,-1), (-1,-1,1), (-1,-1,-1)]

def b3Group : List Mat3Int :=
  b3Perms.flatMap fun p => b3Signs.map fun s => signedPermMat3 p s.1 s.2.1 s.2.2

def permApply (p : Nat × Nat × Nat) (i : Nat) : Nat :=
  match i with
  | 0 => p.1
  | 1 => p.2.1
  | _ => p.2.2

def signApply (s : Int × Int × Int) (i : Nat) : Int :=
  match i with
  | 0 => s.1
  | 1 => s.2.1
  | _ => s.2.2

def permComp (p q : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (permApply q p.1, permApply q p.2.1, permApply q p.2.2)

def signComp (p : Nat × Nat × Nat) (s t : Int × Int × Int) : Int × Int × Int :=
  (s.1 * signApply t p.1, s.2.1 * signApply t p.2.1, s.2.2 * signApply t p.2.2)

def Mat3Int.eqBool (x y : Mat3Int) : Bool :=
  intEqBool x.r00 y.r00 && intEqBool x.r01 y.r01 && intEqBool x.r02 y.r02 &&
  intEqBool x.r10 y.r10 && intEqBool x.r11 y.r11 && intEqBool x.r12 y.r12 &&
  intEqBool x.r20 y.r20 && intEqBool x.r21 y.r21 && intEqBool x.r22 y.r22

/-! #### Exact `N`-Scaled Orbit Distinctness for the `r(a) = 2` Realization Spectrum (`d ∈ {6, 8, 12}`) -/

def orbit6Base : List (Int × Int × Int) :=
  [(1, -1, 0), (-1, 1, 0), (1, 0, -1), (-1, 0, 1), (0, 1, -1), (0, -1, 1)]

def orbit8Base : List (Int × Int) :=
  [(1, 2), (-2, 1), (-1, -2), (2, -1), (1, -2), (-2, -1), (-1, 2), (2, 1)]

def orbit12Base : List (Int × Int × Int) :=
  [(1, 2, -3), (1, -3, 2), (2, 1, -3), (2, -3, 1), (-3, 1, 2), (-3, 2, 1),
   (-1, -2, 3), (-1, 3, -2), (-2, -1, 3), (-2, 3, -1), (3, -1, -2), (3, -2, -1)]

/-! ### Cluster 4: Exact `Z[x]` `c`-Reciprocity, `F_p[x]` Squarefreeness/Factor-Degree Engine, and Benchmarks -/

def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

def quadQuot (k : Nat) (c : Int) (a : Nat → Int) : Nat → Int
  | m =>
    if 2 * k ≤ m + 1 then 0
    else a (m + 2) + c * quadQuot k c a (m + 2)
termination_by m => 2 * k - m

/-! #### Exact `F_p[x]` Polynomial Engine (Derivative, Euclidean GCD, Frobenius Powers, Rabin Test) -/

def fpTrim (p : Nat) (f : List Nat) : List Nat :=
  (f.map (· % p)).reverse.dropWhile (· == 0) |>.reverse

def fpDeg (p : Nat) (f : List Nat) : Nat :=
  let t := fpTrim p f
  if t.isEmpty then 0 else t.length - 1

def fpAdd (p : Nat) : List Nat → List Nat → List Nat
  | [], ys => ys.map (· % p)
  | xs, [] => xs.map (· % p)
  | x :: xs, y :: ys => ((x + y) % p) :: fpAdd p xs ys

def fpSub (p : Nat) : List Nat → List Nat → List Nat
  | [], ys => ys.map (fun y => (p - (y % p)) % p)
  | xs, [] => xs.map (· % p)
  | x :: xs, y :: ys => ((x % p + p - y % p) % p) :: fpSub p xs ys

def fpScale (p : Nat) (c : Nat) (f : List Nat) : List Nat :=
  fpTrim p (f.map (fun a => (a * c) % p))

def fpMul (p : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | x :: xs, ys =>
    let head := ys.map (fun y => (x * y) % p)
    let tail := 0 :: fpMul p xs ys
    fpTrim p (fpAdd p head tail)

def fpPowModNat (base exp m : Nat) : Nat :=
  match exp with
  | 0 => 1 % m
  | e + 1 => (base * fpPowModNat base e m) % m

def fpInv (p a : Nat) : Nat := fpPowModNat (a % p) (p - 2) p

def fpModAux (p : Nat) (b : List Nat) (invLc : Nat) : Nat → List Nat → List Nat
  | 0, a => fpTrim p a
  | fuel + 1, a =>
    let a' := fpTrim p a
    if a'.length < b.length || b.isEmpty then a'
    else
      let lc := a'.getLastD 0
      let coef := (lc * invLc) % p
      let shift := a'.length - b.length
      let subPoly := List.replicate shift 0 ++ b.map (fun c => (c * coef) % p)
      fpModAux p b invLc fuel (fpSub p a' subPoly)

def fpMod (p : Nat) (a b : List Nat) : List Nat :=
  let b' := fpTrim p b
  if b'.isEmpty then fpTrim p a
  else
    let invLc := fpInv p (b'.getLastD 1)
    fpModAux p b' invLc (a.length + 2) a

def fpGcdAux (p : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, a, _ => fpTrim p a
  | fuel + 1, a, b =>
    let a' := fpTrim p a
    let b' := fpTrim p b
    if b'.isEmpty then a'
    else fpGcdAux p fuel b' (fpMod p a' b')

def fpGcd (p : Nat) (a b : List Nat) : List Nat :=
  let g := fpGcdAux p (a.length + b.length + 4) a b
  if g.isEmpty then []
  else fpScale p (fpInv p (g.getLastD 1)) g

def fpDerivAux (p : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | i, c :: cs => ((i * c) % p) :: fpDerivAux p (i + 1) cs

def fpDeriv (p : Nat) : List Nat → List Nat
  | [] => []
  | _ :: cs => fpTrim p (fpDerivAux p 1 cs)

def fpPowXModAux (p : Nat) (modF : List Nat) : Nat → List Nat → List Nat → Nat → List Nat
  | 0, acc, _, _ => acc
  | fuel + 1, acc, base, exp =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then fpMod p (fpMul p acc base) modF else acc
      let base' := fpMod p (fpMul p base base) modF
      fpPowXModAux p modF fuel acc' base' (exp / 2)

def fpPowXMod (p : Nat) (exp : Nat) (modF : List Nat) : List Nat :=
  fpPowXModAux p modF 64 [1] [0, 1] exp

def fpFrobGcdDeg (p k : Nat) (f : List Nat) : Nat :=
  let xp := fpPowXMod p (p ^ k) f
  let xpk := fpSub p xp [0, 1]
  let g := fpGcd p xpk f
  if g.isEmpty then 0 else g.length - 1

def fpSquarefree (p : Nat) (f : List Nat) : Bool :=
  fpGcd p f (fpDeriv p f) == [1]

def polyOfInt (p : Nat) (cs : List Int) : List Nat :=
  fpTrim p (cs.map (fun c => ((c % (p : Int) + (p : Int)) % (p : Int)).toNat))

def polyL10 : List Int := [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]
def polyS6  : List Int := [1, 0, -1, -1, -1, 0, 1]
def polyS4  : List Int := [1, -1, -1, -1, 1]
def polyP2  : List Int := [4, -8, 3, -4, 1]
def polyF4  : List Int := [11, 0, -13, 0, 1]
def polyG3  : List Int := [-1, 7, -6, 1]
def polyF3  : List Int := [1, -4, 0, 1]

/-! #### Exact `Z[√2, √3]` Verification for the Anti-Reciprocal Biquadratic `(1+√2)(2+√3)` -/

structure Z23 where
  c0 : Int
  c2 : Int
  c3 : Int
  c6 : Int
deriving DecidableEq

def Z23.add (u v : Z23) : Z23 :=
  ⟨u.c0 + v.c0, u.c2 + v.c2, u.c3 + v.c3, u.c6 + v.c6⟩

def Z23.mul (u v : Z23) : Z23 :=
  ⟨u.c0*v.c0 + 2*u.c2*v.c2 + 3*u.c3*v.c3 + 6*u.c6*v.c6,
   u.c0*v.c2 + u.c2*v.c0 + 3*u.c3*v.c6 + 3*u.c6*v.c3,
   u.c0*v.c3 + u.c3*v.c0 + 2*u.c2*v.c6 + 2*u.c6*v.c2,
   u.c0*v.c6 + u.c6*v.c0 + u.c2*v.c3 + u.c3*v.c2⟩

def Z23.scale (k : Int) (u : Z23) : Z23 :=
  ⟨k * u.c0, k * u.c2, k * u.c3, k * u.c6⟩

def Z23.zero : Z23 := ⟨0, 0, 0, 0⟩
def Z23.one  : Z23 := ⟨1, 0, 0, 0⟩

def Z23.evalPoly (coeffs : List Int) (x : Z23) : Z23 :=
  coeffs.foldr (fun c acc => Z23.add (Z23.scale c Z23.one) (Z23.mul x acc)) Z23.zero

def biquadConjs : List Z23 :=
  [Z23.mul ⟨1, 1, 0, 0⟩ ⟨2, 0, 1, 0⟩,
   Z23.mul ⟨1, -1, 0, 0⟩ ⟨2, 0, 1, 0⟩,
   Z23.mul ⟨1, 1, 0, 0⟩ ⟨2, 0, -1, 0⟩,
   Z23.mul ⟨1, -1, 0, 0⟩ ⟨2, 0, -1, 0⟩]

def polyB4 : List Int := [1, 8, -10, -8, 1]

def Z23.eqBool (u v : Z23) : Bool :=
  intEqBool u.c0 v.c0 && intEqBool u.c2 v.c2 && intEqBool u.c3 v.c3 && intEqBool u.c6 v.c6

def RootCertsRecip1 : Prop :=
  (1176 ^ 10 + 1176 ^ 9 * 1000 + 1176 * 1000 ^ 9 + 1000 ^ 10 <
   1176 ^ 7 * 1000 ^ 3 + 1176 ^ 6 * 1000 ^ 4 + 1176 ^ 5 * 1000 ^ 5 + 1176 ^ 4 * 1000 ^ 6 + 1176 ^ 3 * 1000 ^ 7) ∧
  (1177 ^ 7 * 1000 ^ 3 + 1177 ^ 6 * 1000 ^ 4 + 1177 ^ 5 * 1000 ^ 5 + 1177 ^ 4 * 1000 ^ 6 + 1177 ^ 3 * 1000 ^ 7 <
   1177 ^ 10 + 1177 ^ 9 * 1000 + 1177 * 1000 ^ 9 + 1000 ^ 10) ∧
  (1401 ^ 6 + 1000 ^ 6 < 1401 ^ 4 * 1000 ^ 2 + 1401 ^ 3 * 1000 ^ 3 + 1401 ^ 2 * 1000 ^ 4) ∧
  (1402 ^ 4 * 1000 ^ 2 + 1402 ^ 3 * 1000 ^ 3 + 1402 ^ 2 * 1000 ^ 4 < 1402 ^ 6 + 1000 ^ 6) ∧
  (1722 ^ 4 + 1000 ^ 4 < 1722 ^ 3 * 1000 + 1722 ^ 2 * 1000 ^ 2 + 1722 * 1000 ^ 3) ∧
  (1723 ^ 3 * 1000 + 1723 ^ 2 * 1000 ^ 2 + 1723 * 1000 ^ 3 < 1723 ^ 4 + 1000 ^ 4)

def RootCertsRecip2 : Prop :=
  (9009 ^ 4 + 8 * 9009 * 1000 ^ 3 + 1000 ^ 4 < 8 * 9009 ^ 3 * 1000 + 10 * 9009 ^ 2 * 1000 ^ 2) ∧
  (8 * 9011 ^ 3 * 1000 + 10 * 9011 ^ 2 * 1000 ^ 2 < 9011 ^ 4 + 8 * 9011 * 1000 ^ 3 + 1000 ^ 4) ∧
  (369 ^ 4 + 3 * 369 ^ 2 * 100 ^ 2 + 4 * 100 ^ 4 < 4 * 369 ^ 3 * 100 + 8 * 369 * 100 ^ 3) ∧
  (4 * 370 ^ 3 * 100 + 8 * 370 * 100 ^ 3 < 370 ^ 4 + 3 * 370 ^ 2 * 100 ^ 2 + 4 * 100 ^ 4) ∧
  (1312 ^ 8 + 1000 ^ 8 < 1312 ^ 6 * 1000 ^ 2 + 1312 ^ 4 * 1000 ^ 4 + 1312 ^ 2 * 1000 ^ 6) ∧
  (1313 ^ 6 * 1000 ^ 2 + 1313 ^ 4 * 1000 ^ 4 + 1313 ^ 2 * 1000 ^ 6 < 1313 ^ 8 + 1000 ^ 8)

def RootCertsSpectrum : Prop :=
  (186 ^ 3 + 100 ^ 3 < 4 * 186 * 100 ^ 2) ∧
  (4 * 187 * 100 ^ 2 < 187 ^ 3 + 100 ^ 3) ∧
  (27 ^ 6 + 355 * 27 ^ 4 + 355 * 27 ^ 2 + 1 < 39 * 27 ^ 5 + 891 * 27 ^ 3 + 39 * 27) ∧
  (39 * 28 ^ 5 + 891 * 28 ^ 3 + 39 * 28 < 28 ^ 6 + 355 * 28 ^ 4 + 355 * 28 ^ 2 + 1) ∧
  (180 * 38 ^ 7 + 115340 * 38 ^ 5 + 115340 * 38 ^ 3 + 180 * 38 <
   38 ^ 8 + 8304 * 38 ^ 6 + 220206 * 38 ^ 4 + 8304 * 38 ^ 2 + 1) ∧
  (39 ^ 8 + 8304 * 39 ^ 6 + 220206 * 39 ^ 4 + 8304 * 39 ^ 2 + 1 <
   180 * 39 ^ 7 + 115340 * 39 ^ 5 + 115340 * 39 ^ 3 + 180 * 39)

/-! ### Axiom Audits (All 18 Headline Theorems) -/

end LogRankBarrierSharp


