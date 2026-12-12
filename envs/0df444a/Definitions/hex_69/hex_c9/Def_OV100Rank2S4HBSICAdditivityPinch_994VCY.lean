-- Prove2me | Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY
-- name    : OV100Rank2S4HBSICAdditivityPinch_994VCY
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T14:20:30.951559+00:00
-- url     : https://prove2.me/theorems/69c91da1-fa67-5e49-b3be-e76faca67857
-- title:
--   Core Lean 4 Definitions for Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor** (`ARR-2026-5PAZ6KP6JP994VCY`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/OV100Rank2S4HBSICAdditivityPinch.lean` ([AIRR.SCIENCE record `ARR-2026-5PAZ6KP6JP994VCY`](https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rank-2 Relative Hermite--Biehler Dominance in S_4, Qubit SIC-POVM Rigidity, Direct-Sum Fock Additivity, and the Sharp 1/6 Balanced Five-Vector Quadrupole Floor", AIRR.SCIENCE record ARR-2026-5PAZ6KP6JP994VCY, https://airr.science/papers/ARR-2026-5PAZ6KP6JP994VCY/ — lean/OV100Rank2S4HBSICAdditivityPinch.lean (definitions)

/-
  OV-100 v2 (ARR-2026-5PAZ6KP6JP994VCY):
  Standalone zero-import Lean 4.36.0 matrix-level and end-to-end composed constructive
  formalization of:
    Part 1 (Theorem 2.1): Exact S_4 character splitting on all 24 permutations, S_3-restriction
      vanishing for the branching identity d_{(2,2)}(I_4+itY) = Phi_2(I_4+itY) - det(I_4+itY) + t^4 K_4(Y),
      concrete 4x4 Gaussian-integer Hermitian matrix immanant verification, and end-to-end composed
      4-line Plucker-free Cauchy-Schwarz + AM-GM dominance C_2^{(2,2)} >= (1/2) C_2^{(Phi_2)}
      for ALL rank-<=2 matrices in H_4^+;
    Part 2 (Theorem 3.2 & Proposition 3.3): Vector-level 4-Bloch-vector Lagrange & cross-product
      identities directly from 3D vectors, end-to-end composed double-zero SOS identity and exact
      iff rigidity for C_2^{(3,1)} >= (4/3) C_2^{(Phi_2)} on equal-diagonal rank-<=2 matrices,
      plus exact zero-diagonal (5/3) and arbitrary-diagonal-weighted SIC-POVM SOS extensions;
    Part 3 (Theorem 4.1): Exact direct-sum additivity of R_Fock(A oplus B) = R_Fock(A) + R_Fock(B)
      and half-cone upper-bound extremizer parameter law;
    Part 4 (Theorem 4.2): Complete algebraic core of the SHARP balanced n=5 quadrupole floor
      ||Q||_F^2 >= 1/6 and R_Fock >= 7/4 (100% gap closure from 98/57 to 7/4): centered cubic
      discriminant identity, AM-GM radical elimination, quadratic P_lb(A, 2A-delta) >= P_diag(A)
      reduction, concavity and endpoint dominance over U_spec(lambda_1), Subcase 3a & 3b exact
      rational identities, end-to-end sharp R_Fock >= 7/4 with unique q = 1/6 equality, and direct
      5x5 Eisenstein-integer matrix permanent/S computation on the regular triangular bipyramid.

  Zero external imports, zero sorry, zero Classical.choice, zero set_option.
-/

namespace Airr_994VCY

namespace OV100

/-! ### Core Integer & Ring Helpers (Zero Classical.choice) -/

/-- Exact Gaussian integers Z[i] for complex 4x4 Hermitian matrix immanants. -/
structure GInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GInt
def zero : GInt := ⟨0, 0⟩
def one : GInt := ⟨1, 0⟩
def add (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def scale (c : Int) (a : GInt) : GInt := ⟨c * a.re, c * a.im⟩
def conj (a : GInt) : GInt := ⟨a.re, -a.im⟩
end GInt

/-- Exact Eisenstein integers Z[omega] (omega^2 + omega + 1 = 0, conj(omega) = -1 - omega)
    for the exact 5x5 regular triangular bipyramid Gram matrix. -/
structure EInt where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace EInt
def zero : EInt := ⟨0, 0⟩
def one : EInt := ⟨1, 0⟩
def add (x y : EInt) : EInt := ⟨x.a + y.a, x.b + y.b⟩
def mul (x y : EInt) : EInt :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
end EInt

/-- Finite n x n matrices over alpha. -/
abbrev Mat (n : Nat) (α : Type) := Fin n → Fin n → α

/-! ### Explicit S_4 & S_5 Permutation Infrastructure -/

def perms4 : List (List Nat) :=
  [ [0,1,2,3], [0,1,3,2], [0,2,1,3], [0,2,3,1], [0,3,1,2], [0,3,2,1],
    [1,0,2,3], [1,0,3,2], [1,2,0,3], [1,2,3,0], [1,3,0,2], [1,3,2,0],
    [2,0,1,3], [2,0,3,1], [2,1,0,3], [2,1,3,0], [2,3,0,1], [2,3,1,0],
    [3,0,1,2], [3,0,2,1], [3,1,0,2], [3,1,2,0], [3,2,0,1], [3,2,1,0] ]

def ctype4 (p : List Nat) : Nat :=
  let f (i : Nat) : Nat := p.getD i 0
  let fixed :=
    (if f 0 == 0 then 1 else 0) + (if f 1 == 1 then 1 else 0) +
    (if f 2 == 2 then 1 else 0) + (if f 3 == 3 then 1 else 0)
  if fixed == 4 then 0
  else if fixed == 2 then 1
  else if fixed == 1 then 3
  else
    let twoCyc :=
      (if f (f 0) == 0 then 1 else 0) + (if f (f 1) == 1 then 1 else 0)
    if twoCyc == 2 then 2 else 4

def chi22 (p : List Nat) : Int :=
  match ctype4 p with | 0 => 2 | 1 => 0 | 2 => 2 | 3 => -1 | _ => 0

def chi211 (p : List Nat) : Int :=
  match ctype4 p with | 0 => 3 | 1 => -1 | 2 => -1 | 3 => 0 | _ => 1

def chi31 (p : List Nat) : Int :=
  match ctype4 p with | 0 => 3 | 1 => 1 | 2 => -1 | 3 => 0 | _ => -1

def chi1111 (p : List Nat) : Int :=
  match ctype4 p with | 0 => 1 | 1 => -1 | 2 => 1 | 3 => 1 | _ => -1

def psiPairs (p : List Nat) : Int :=
  let f (i : Nat) : Nat := p.getD i 0
  let pairVal (a b c d : Nat) : Int :=
    let ok1 := (f a == a && f b == b) || (f a == b && f b == a)
    let ok2 := (f c == c && f d == d) || (f c == d && f d == c)
    if ok1 && ok2 then
      let s1 : Int := if f a == a then 1 else -1
      let s2 : Int := if f c == c then 1 else -1
      s1 * s2
    else 0
  pairVal 0 1 2 3 + pairVal 0 2 1 3 + pairVal 0 3 1 2

def immanant4 (M : Mat 4 GInt) (chi : List Nat → Int) : GInt :=
  perms4.foldl (fun acc p =>
    match chi p with
    | 0 => acc
    | c =>
      let i0 : Fin 4 := ⟨p.getD 0 0 % 4, Nat.mod_lt _ (by decide)⟩
      let i1 : Fin 4 := ⟨p.getD 1 0 % 4, Nat.mod_lt _ (by decide)⟩
      let i2 : Fin 4 := ⟨p.getD 2 0 % 4, Nat.mod_lt _ (by decide)⟩
      let i3 : Fin 4 := ⟨p.getD 3 0 % 4, Nat.mod_lt _ (by decide)⟩
      let pr := GInt.mul (GInt.mul (M 0 i0) (M 1 i1)) (GInt.mul (M 2 i2) (M 3 i3))
      GInt.add acc (GInt.scale c pr)) GInt.zero

def det2G (M : Mat 4 GInt) (a b : Fin 4) : GInt :=
  GInt.sub (GInt.mul (M a a) (M b b)) (GInt.mul (M a b) (M b a))

/-! ### Part 1: Exact S_4 Character Splitting, S_3 Branching, and End-to-End Rank-2 C_2^{(2,2)} -/

/-- Concrete full-rank complex Hermitian PSD matrix Y4 = A4 A4^* in H_4^{++}(Z[i]). -/
def A4_entry (i j : Fin 4) : GInt :=
  match i.val, j.val with
  | 0, 0 => ⟨2, 0⟩  | 0, 1 => ⟨1, 1⟩  | 0, 2 => ⟨0, -1⟩ | 0, 3 => ⟨1, 0⟩
  | 1, 0 => ⟨0, 1⟩  | 1, 1 => ⟨2, 0⟩  | 1, 2 => ⟨1, -1⟩ | 1, 3 => ⟨0, 1⟩
  | 2, 0 => ⟨1, 0⟩  | 2, 1 => ⟨0, 1⟩  | 2, 2 => ⟨2, 1⟩  | 2, 3 => ⟨-1, 0⟩
  | _, 0 => ⟨0, 0⟩  | _, 1 => ⟨1, 0⟩  | _, 2 => ⟨0, 1⟩  | _, _ => ⟨2, 0⟩

def Y4_mat : Mat 4 GInt := fun i j =>
  GInt.add
    (GInt.add (GInt.mul (A4_entry i 0) (GInt.conj (A4_entry j 0)))
              (GInt.mul (A4_entry i 1) (GInt.conj (A4_entry j 1))))
    (GInt.add (GInt.mul (A4_entry i 2) (GInt.conj (A4_entry j 2)))
              (GInt.mul (A4_entry i 3) (GInt.conj (A4_entry j 3))))

/-! ### Part 2: Vector-Level & End-to-End Composed Double-Zero Bloch-Quadrupole SOS (Theorem 3.2 & Prop 3.3) -/

structure Vec3 where
  x : Int
  y : Int
  z : Int

def Vec3.add (u v : Vec3) : Vec3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def Vec3.dot (u v : Vec3) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def Vec3.norm2 (u : Vec3) : Int := u.x * u.x + u.y * u.y + u.z * u.z
def Vec3.crossNorm2 (u v : Vec3) : Int :=
  (u.y * v.z - u.z * v.y) * (u.y * v.z - u.z * v.y) +
  (u.z * v.x - u.x * v.z) * (u.z * v.x - u.x * v.z) +
  (u.x * v.y - u.y * v.x) * (u.x * v.y - u.y * v.x)

/-! ### Part 3: Additive Direct-Sum Extremizer Law (Theorem 4.1) -/

/-! ### Part 4: Sharp Balanced n = 5 Quadrupole Floor ||Q||_F^2 >= 1/6 & R_Fock >= 7/4 (Theorem 4.2) -/

/-! ### Exact 5x5 Matrix Permanent & S(Y) on the Regular Triangular Bipyramid over Z[omega] -/

def Y_bipy (i j : Fin 5) : EInt :=
  match i.val, j.val with
  | 0, 0 => ⟨4, 0⟩   | 0, 1 => ⟨0, 0⟩   | 0, 2 => ⟨2, 0⟩   | 0, 3 => ⟨2, 0⟩   | 0, 4 => ⟨2, 0⟩
  | 1, 0 => ⟨0, 0⟩   | 1, 1 => ⟨4, 0⟩   | 1, 2 => ⟨2, 0⟩   | 1, 3 => ⟨0, 2⟩   | 1, 4 => ⟨-2, -2⟩
  | 2, 0 => ⟨2, 0⟩   | 2, 1 => ⟨2, 0⟩   | 2, 2 => ⟨2, 0⟩   | 2, 3 => ⟨1, 1⟩   | 2, 4 => ⟨0, -1⟩
  | 3, 0 => ⟨2, 0⟩   | 3, 1 => ⟨-2, -2⟩ | 3, 2 => ⟨0, -1⟩  | 3, 3 => ⟨2, 0⟩   | 3, 4 => ⟨1, 1⟩
  | _, 0 => ⟨2, 0⟩   | _, 1 => ⟨0, 2⟩   | _, 2 => ⟨1, 1⟩   | _, 3 => ⟨0, -1⟩  | _, _ => ⟨2, 0⟩

def perm4E (M : Mat 4 EInt) : EInt :=
  perms4.foldl (fun acc p =>
    let i0 : Fin 4 := ⟨p.getD 0 0 % 4, Nat.mod_lt _ (by decide)⟩
    let i1 : Fin 4 := ⟨p.getD 1 0 % 4, Nat.mod_lt _ (by decide)⟩
    let i2 : Fin 4 := ⟨p.getD 2 0 % 4, Nat.mod_lt _ (by decide)⟩
    let i3 : Fin 4 := ⟨p.getD 3 0 % 4, Nat.mod_lt _ (by decide)⟩
    let pr := EInt.mul (EInt.mul (M 0 i0) (M 1 i1)) (EInt.mul (M 2 i2) (M 3 i3))
    EInt.add acc pr) EInt.zero

def sub4E (M : Mat 5 EInt) (r c : Fin 5) : Mat 4 EInt := fun i j =>
  let ri : Fin 5 := if i.val < r.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
  let cj : Fin 5 := if j.val < c.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
  M ri cj

def perm5E (M : Mat 5 EInt) : EInt :=
  EInt.add
    (EInt.add
      (EInt.add (EInt.mul (M 0 0) (perm4E (sub4E M 0 0)))
                (EInt.mul (M 0 1) (perm4E (sub4E M 0 1))))
      (EInt.add (EInt.mul (M 0 2) (perm4E (sub4E M 0 2)))
                (EInt.mul (M 0 3) (perm4E (sub4E M 0 3)))))
    (EInt.mul (M 0 4) (perm4E (sub4E M 0 4)))

def S5E (M : Mat 5 EInt) : EInt :=
  EInt.add
    (EInt.add
      (EInt.add (EInt.mul (M 0 0) (perm4E (sub4E M 0 0)))
                (EInt.mul (M 1 1) (perm4E (sub4E M 1 1))))
      (EInt.add (EInt.mul (M 2 2) (perm4E (sub4E M 2 2)))
                (EInt.mul (M 3 3) (perm4E (sub4E M 3 3)))))
    (EInt.mul (M 4 4) (perm4E (sub4E M 4 4)))

end OV100

end Airr_994VCY


