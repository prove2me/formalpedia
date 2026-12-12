-- Prove2me | Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V
-- name    : OV99MajoranaBlochSICMUBFock_98Y83V
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T17:51:34.495062+00:00
-- url     : https://prove2.me/theorems/30754b1d-7532-5b07-aaec-d558cb6129f0
-- title:
--   Core Lean 4 Definitions for Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balan
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity** (`ARR-2026-7RC2XVPZS898Y83V`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/OV99MajoranaBlochSICMUBFock.lean` ([AIRR.SCIENCE record `ARR-2026-7RC2XVPZS898Y83V`](https://airr.science/papers/ARR-2026-7RC2XVPZS898Y83V/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity", AIRR.SCIENCE record ARR-2026-7RC2XVPZS898Y83V, https://airr.science/papers/ARR-2026-7RC2XVPZS898Y83V/ — lean/OV99MajoranaBlochSICMUBFock.lean (definitions)

/-
  OV-99 v2 (ARR-2026-7RC2XVPZS898Y83V):
  Standalone zero-import Lean 4.36.0 constructive formalization directly from
  Gaussian integers Z[i], spinors Z[i]^2, Bloch vectors Z^3, Hermitian Gram
  matrices, exact matrix permanents, and combinatorial pairing invariants E_2, E_4, E_6:
    (1) Constructive multivariate polynomial ring reflection engine (0 axioms);
    (2) Exact Z[i] spinor-to-Bloch correspondence, exact Gram-matrix permanent
        and principal minor sum S(G), exact rank-1 formula, and Bloch moment
        identities (tr(M^2), s^T M s, ||s||^2 directly from 3D coordinates);
    (3) Universal tight-frame permanent-to-hook ceiling equivalences & strictness;
    (4) All-n universal E_4 trace/SOS identities AND direct vector-level derivations
        at n=4 and n=5 directly from symbolic Bloch vectors (no decoupled hypotheses,
        no integer-division hacks);
    (5) Exact n=3 Gram-matrix permanent from symbolic spinors & Trine rigidity;
        exact n=4 Qubit SIC-POVM quadrupole SOS, nonnegativity, and algebraic
        tetrahedron rigidity (tr(R^2) = 0 => 3 b_i . b_j = -L^2) directly from
        symbolic Bloch vectors;
    (6) Exact n=5 unconstrained strict 2-design relaxation SOS directly from
        symbolic Bloch vectors, rank-1 projection parity obstruction, AND the
        new Theorem 3.2 sharp balanced-n=5 quadrupole floor (||Q||_F^2 >= 1/6,
        R_Fock >= 7/4, per >= (16/9) bar_Phi_4) via exact rational SOS certificates
        for both critical subcases (2,1,2) and (3,1,1) plus spectral spread >= 1/2;
    (7) Exact n=6 three-orthonormal-bases E_2, E_4, E_6 matching enumeration
        directly from 3 symbolic Bloch axes, radical-free 2abc <= a^2+b^2 bound,
        and unique 3-MUB regular octahedron rigidity;
    (8) Direct kernel-checked matrix permanent computations for 2-MUB square,
        3-MUB octahedron in Z[i]^2, and Bloch-vector verification for Tetrahedron
        SIC-POVM, Triangular Bipyramid, and Bloch Cube, plus 9-design census.
  Zero external imports, zero sorry, zero Classical.choice, zero set_option.
-/

namespace OV99

/-! ### Part 1: Constructive Multivariate Polynomial Reflection Engine -/

inductive RExpr where
  | const (c : Int)
  | var (k : Nat)
  | add (a b : RExpr)
  | sub (a b : RExpr)
  | neg (a : RExpr)
  | mul (a b : RExpr)

def RExpr.eval (env : Nat → Int) : RExpr → Int
  | .const c => c
  | .var k => env k
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .neg a => -(a.eval env)
  | .mul a b => a.eval env * b.eval env

abbrev Mono := List Nat
abbrev Poly := List (Int × Mono)

def evalMono (env : Nat → Int) : Mono → Int
  | [] => 1
  | k :: ks => env k * evalMono env ks

def evalPoly (env : Nat → Int) : Poly → Int
  | [] => 0
  | (c, m) :: rest => c * evalMono env m + evalPoly env rest

def insertVar (k : Nat) : Mono → Mono
  | [] => [k]
  | h :: t => if Nat.ble k h then k :: h :: t else h :: insertVar k t

def mulMono : Mono → Mono → Mono
  | [], m2 => m2
  | k :: ks, m2 => insertVar k (mulMono ks m2)

def cmpMono : Mono → Mono → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if Nat.blt a b then .lt
    else if Nat.beq a b then cmpMono as bs
    else .gt

def addTerm (c : Int) (m : Mono) (p : Poly) : Poly :=
  if c = 0 then p
  else match p with
  | [] => [(c, m)]
  | (c', m') :: rest =>
    match cmpMono m m' with
    | .lt => (c, m) :: (c', m') :: rest
    | .eq =>
      let s := c + c'
      if s = 0 then rest else (s, m') :: rest
    | .gt => (c', m') :: addTerm c m rest

def addPoly (p q : Poly) : Poly :=
  match p with
  | [] => q
  | (c, m) :: rest => addTerm c m (addPoly rest q)

def scalePoly (c : Int) (m : Mono) (p : Poly) : Poly :=
  match p with
  | [] => []
  | (c', m') :: rest => addTerm (c * c') (mulMono m m') (scalePoly c m rest)

def mulPoly (p q : Poly) : Poly :=
  match p with
  | [] => []
  | (c, m) :: rest => addPoly (scalePoly c m q) (mulPoly rest q)

def negPoly (p : Poly) : Poly :=
  match p with
  | [] => []
  | (c, m) :: rest => (-c, m) :: negPoly rest

def RExpr.norm : RExpr → Poly
  | .const c => addTerm c [] []
  | .var k => [(1, [k])]
  | .add a b => addPoly a.norm b.norm
  | .sub a b => addPoly a.norm (negPoly b.norm)
  | .neg a => negPoly a.norm
  | .mul a b => mulPoly a.norm b.norm

/-! ### Part 2: Gaussian Integers Z[i], Spinors Z[i]^2, Bloch Vectors Z^3, Matrices & Exact Permanents -/

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq

def GaussInt.zero : GaussInt := ⟨0, 0⟩
def GaussInt.one : GaussInt := ⟨1, 0⟩
def GaussInt.add (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def GaussInt.sub (a b : GaussInt) : GaussInt := ⟨a.re - b.re, a.im - b.im⟩
def GaussInt.mul (a b : GaussInt) : GaussInt :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def GaussInt.conj (a : GaussInt) : GaussInt := ⟨a.re, -a.im⟩
def GaussInt.normSq (a : GaussInt) : Int := a.re * a.re + a.im * a.im

structure Spinor where
  z0 : GaussInt
  z1 : GaussInt
  deriving DecidableEq

structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def Vec3.zero : Vec3 := ⟨0, 0, 0⟩
def Vec3.add (a b : Vec3) : Vec3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
def Vec3.neg (a : Vec3) : Vec3 := ⟨-a.x, -a.y, -a.z⟩
def dot3 (a b : Vec3) : Int := a.x * b.x + a.y * b.y + a.z * b.z
def cross3 (a b : Vec3) : Vec3 :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

def innerS (u v : Spinor) : GaussInt :=
  GaussInt.add (GaussInt.mul u.z0.conj v.z0) (GaussInt.mul u.z1.conj v.z1)

def normSqS (v : Spinor) : Int :=
  v.z0.normSq + v.z1.normSq

/-- Exact unnormalized Bloch vector B(v) = (2 Re(z0* z1), 2 Im(z0* z1), |z0|^2 - |z1|^2)
    in Z^3, satisfying ||B(v)||^2 = (||v||^2)^2 for every spinor v in Z[i]^2. -/
def blochVec (v : Spinor) : Vec3 :=
  let c := GaussInt.mul v.z0.conj v.z1
  ⟨2 * c.re, 2 * c.im, v.z0.normSq - v.z1.normSq⟩

/-- Gram matrix of a list of spinors over Z[i]. -/
def gramList (vs : List Spinor) : List (List GaussInt) :=
  vs.map fun u => vs.map fun v => innerS u v

/-- Remove element at index k from a list. -/
def removeAt {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: removeAt k xs

/-- Helper fold along a row for Laplace permanent expansion (pure structural recursion). -/
def permRowFold (f : List (List GaussInt) → GaussInt) (rest : List (List GaussInt))
    (j : Nat) : List GaussInt → GaussInt
  | [] => GaussInt.zero
  | a :: as =>
    GaussInt.add (GaussInt.mul a (f (rest.map (removeAt j)))) (permRowFold f rest (j + 1) as)

/-- Exact matrix permanent over Z[i] via Laplace expansion along the first row
    (sum over all n! permutations). -/
def permMatAux : Nat → List (List GaussInt) → GaussInt
  | 0, _ => GaussInt.one
  | _ + 1, [] => GaussInt.one
  | k + 1, row :: rest => permRowFold (permMatAux k) rest 0 row

def permMat (M : List (List GaussInt)) : GaussInt :=
  permMatAux M.length M

/-- Principal submatrix deleting row i and column i. -/
def principalSub (M : List (List GaussInt)) (i : Nat) : List (List GaussInt) :=
  (removeAt i M).map (removeAt i)

/-- Helper loop for principal-minor sum S(G) (pure structural recursion). -/
def sumPrincipalPermsAux (G : List (List GaussInt)) (i : Nat) : List (List GaussInt) → GaussInt
  | [] => GaussInt.zero
  | r :: rs =>
    GaussInt.add (GaussInt.mul (r.getD i GaussInt.zero) (permMat (principalSub G i)))
                 (sumPrincipalPermsAux G (i + 1) rs)

/-- Exact principal-minor sum S(G) = sum_i G_{ii} * per(G[{i}^c]) directly from permMat. -/
def sumPrincipalPerms (G : List (List GaussInt)) : GaussInt :=
  sumPrincipalPermsAux G 0 G

/-- Exact matrix permanent over Z[i] via Ryser's inclusion-exclusion formula
    (2^n - 1 subset sums; matches permMat identically and executes in O(n * 2^n) in the kernel). -/
def subsetRowSum (mask : Nat) (j : Nat) : List GaussInt → GaussInt
  | [] => GaussInt.zero
  | a :: as =>
    let rest := subsetRowSum mask (j + 1) as
    if (mask / (2 ^ j)) % 2 == 1 then GaussInt.add a rest else rest

def subsetRowProd (mask : Nat) : List (List GaussInt) → GaussInt
  | [] => GaussInt.one
  | row :: rest => GaussInt.mul (subsetRowSum mask 0 row) (subsetRowProd mask rest)

def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m => (m % 2) + popcountAux fuel (m / 2)

def permRyserRange (n : Nat) (M : List (List GaussInt)) : Nat → Nat → GaussInt
  | 0, mask =>
    if mask == 0 then GaussInt.zero
    else
      let term := subsetRowProd mask M
      let pc := popcountAux n mask
      if (n - pc) % 2 == 0 then term else GaussInt.sub GaussInt.zero term
  | k + 1, base =>
    GaussInt.add (permRyserRange n M k base) (permRyserRange n M k (base + 2 ^ k))

def permRyser (M : List (List GaussInt)) : GaussInt :=
  permRyserRange M.length M M.length 0

/-- Helper loop for principal-minor sum S(G) using Ryser permanent (pure structural recursion). -/
def sumPrincipalRyserAux (G : List (List GaussInt)) (i : Nat) : List (List GaussInt) → GaussInt
  | [] => GaussInt.zero
  | r :: rs =>
    GaussInt.add (GaussInt.mul (r.getD i GaussInt.zero) (permRyser (principalSub G i)))
                 (sumPrincipalRyserAux G (i + 1) rs)

def sumPrincipalRyser (G : List (List GaussInt)) : GaussInt :=
  sumPrincipalRyserAux G 0 G

/-- Exact 2x2 permanent over Z[i]. -/
def perm2 (a00 a01 a10 a11 : GaussInt) : GaussInt :=
  GaussInt.add (GaussInt.mul a00 a11) (GaussInt.mul a01 a10)

/-- Exact n=3 principal-minor sum S(G) directly from 2x2 permanents. -/
def sumS3 (v0 v1 v2 : Spinor) : GaussInt :=
  let g00 := innerS v0 v0; let g01 := innerS v0 v1; let g02 := innerS v0 v2
  let g10 := innerS v1 v0; let g11 := innerS v1 v1; let g12 := innerS v1 v2
  let g20 := innerS v2 v0; let g21 := innerS v2 v1; let g22 := innerS v2 v2
  GaussInt.add
    (GaussInt.add (GaussInt.mul g00 (perm2 g11 g12 g21 g22))
                  (GaussInt.mul g11 (perm2 g00 g02 g20 g22)))
    (GaussInt.mul g22 (perm2 g00 g01 g10 g11))

/-- Exact factorial on Nat. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- All-ones n x n matrix (rank-1 Gram matrix of n identical unit vectors). -/
def allOnesMat (n : Nat) : List (List GaussInt) :=
  List.replicate n (List.replicate n GaussInt.one)

/-! ### Part 2B: Exact 3D Moment Tensors Directly from Bloch Vector Lists -/

def dipole (bs : List Vec3) : Vec3 :=
  bs.foldl Vec3.add Vec3.zero

def coord (v : Vec3) : Fin 3 → Int
  | ⟨0, _⟩ => v.x
  | ⟨1, _⟩ => v.y
  | ⟨2, _⟩ => v.z

/-- Actual (r,c) entry of the 3x3 frame operator M = sum_i b_i b_i^T. -/
def frameMatEntry (bs : List Vec3) (r c : Fin 3) : Int :=
  bs.foldl (fun acc b => acc + coord b r * coord b c) 0

/-- Actual Frobenius norm squared tr(M^2) = sum_{r,c} M_{rc}^2 of the 3x3 matrix M. -/
def trM2Mat (bs : List Vec3) : Int :=
  let m (r c : Fin 3) := frameMatEntry bs r c
  let r0 := m ⟨0, by decide⟩ ⟨0, by decide⟩ * m ⟨0, by decide⟩ ⟨0, by decide⟩ +
            m ⟨0, by decide⟩ ⟨1, by decide⟩ * m ⟨0, by decide⟩ ⟨1, by decide⟩ +
            m ⟨0, by decide⟩ ⟨2, by decide⟩ * m ⟨0, by decide⟩ ⟨2, by decide⟩
  let r1 := m ⟨1, by decide⟩ ⟨0, by decide⟩ * m ⟨1, by decide⟩ ⟨0, by decide⟩ +
            m ⟨1, by decide⟩ ⟨1, by decide⟩ * m ⟨1, by decide⟩ ⟨1, by decide⟩ +
            m ⟨1, by decide⟩ ⟨2, by decide⟩ * m ⟨1, by decide⟩ ⟨2, by decide⟩
  let r2 := m ⟨2, by decide⟩ ⟨0, by decide⟩ * m ⟨2, by decide⟩ ⟨0, by decide⟩ +
            m ⟨2, by decide⟩ ⟨1, by decide⟩ * m ⟨2, by decide⟩ ⟨1, by decide⟩ +
            m ⟨2, by decide⟩ ⟨2, by decide⟩ * m ⟨2, by decide⟩ ⟨2, by decide⟩
  r0 + r1 + r2

/-- Actual quadratic form s^T M s directly from s = dipole(bs) and M_{rc}. -/
def sMsMat (bs : List Vec3) : Int :=
  let s := dipole bs
  let m (r c : Fin 3) := frameMatEntry bs r c
  let rowSum (r : Fin 3) :=
    coord s r * (m r ⟨0, by decide⟩ * s.x + m r ⟨1, by decide⟩ * s.y + m r ⟨2, by decide⟩ * s.z)
  rowSum ⟨0, by decide⟩ + rowSum ⟨1, by decide⟩ + rowSum ⟨2, by decide⟩

/-- Sum of (b_i . b_j)^2 over all pairs (i, j). -/
def sumDotSq (bs : List Vec3) : Int :=
  bs.foldl (fun acc bi => acc + bs.foldl (fun acc2 bj => acc2 + dot3 bi bj * dot3 bi bj) 0) 0

/-- Sum of (b_i . b_j)(b_i . b_k) over all triples (i, j, k). -/
def sumTripleDot (bs : List Vec3) : Int :=
  bs.foldl (fun acc bi =>
    let si := bs.foldl (fun a bj => a + dot3 bi bj) 0
    acc + si * si) 0

/-- Sum of (b_i . b_j) over all pairs (i, j). -/
def sumAllDots (bs : List Vec3) : Int :=
  bs.foldl (fun acc bi => acc + bs.foldl (fun acc2 bj => acc2 + dot3 bi bj) 0) 0

/-! ### Part 3: Universal Tight-Frame Ceiling & All-n E_4 Quadrupole SOS (Theorem 2.1) -/

/-! ### Part 3B: Direct Combinatorial E_2, E_4, E_6 Pairing Invariants on Bloch Vectors -/

/-- Exact pairwise pairing invariant E_2(b_1,...,b_n) = sum_{i<j} b_i . b_j. -/
def E2_list : List Vec3 → Int
  | [] => 0
  | b :: bs => bs.foldl (fun acc x => acc + dot3 b x) 0 + E2_list bs

/-- Exact 4-matching sum on a 4-tuple of Bloch vectors. -/
def match4 (a b c d : Vec3) : Int :=
  dot3 a b * dot3 c d + dot3 a c * dot3 b d + dot3 a d * dot3 b c

/-- Exact E_4(b_0, b_1, b_2, b_3). -/
def E4_4 (b0 b1 b2 b3 : Vec3) : Int := match4 b0 b1 b2 b3

/-- Exact E_4(b_0, b_1, b_2, b_3, b_4) = sum over all 5 subsets of size 4. -/
def E4_5 (b0 b1 b2 b3 b4 : Vec3) : Int :=
  match4 b0 b1 b2 b3 + match4 b0 b1 b2 b4 + match4 b0 b1 b3 b4 +
  match4 b0 b2 b3 b4 + match4 b1 b2 b3 b4

/-- Scaled trace-free quadrupole 3*Q = 3*M - n*L2*I_3 entry (exact integer). -/
def quad3Entry (bs : List Vec3) (L2 : Int) (r c : Fin 3) : Int :=
  3 * frameMatEntry bs r c - if r = c then Int.ofNat bs.length * L2 else 0

/-- Scaled dipole quadrupole 3*T = 3*(s s^T) - D12*I_3 entry (exact integer). -/
def dipT3Entry (bs : List Vec3) (r c : Fin 3) : Int :=
  let s := dipole bs
  3 * (coord s r * coord s c) - if r = c then dot3 s s else 0

/-- Frobenius norm squared of a 3x3 integer matrix given by entry function. -/
def frobSq3 (A : Fin 3 → Fin 3 → Int) : Int :=
  let sq (r c : Fin 3) := A r c * A r c
  sq ⟨0, by decide⟩ ⟨0, by decide⟩ + sq ⟨0, by decide⟩ ⟨1, by decide⟩ + sq ⟨0, by decide⟩ ⟨2, by decide⟩ +
  sq ⟨1, by decide⟩ ⟨0, by decide⟩ + sq ⟨1, by decide⟩ ⟨1, by decide⟩ + sq ⟨1, by decide⟩ ⟨2, by decide⟩ +
  sq ⟨2, by decide⟩ ⟨0, by decide⟩ + sq ⟨2, by decide⟩ ⟨1, by decide⟩ + sq ⟨2, by decide⟩ ⟨2, by decide⟩

/-- Exact scaled ||Q - T||_F^2 = (1/9) * frobSq3(3Q - 3T) (integer quantity 9 * ||Q - T||_F^2). -/
def QT9 (bs : List Vec3) (L2 : Int) : Int :=
  frobSq3 (fun r c => quad3Entry bs L2 r c - dipT3Entry bs r c)

/-- Exact scaled ||Q - (3/4)T||_F^2 (integer quantity 144 * ||Q - (3/4)T||_F^2). -/
def Q34_144 (bs : List Vec3) (L2 : Int) : Int :=
  frobSq3 (fun r c => 4 * quad3Entry bs L2 r c - 3 * dipT3Entry bs r c)

/-- Exact sum_i ||b_i x s||^2 directly from 3D cross products. -/
def Ccross_list (bs : List Vec3) : Int :=
  let s := dipole bs
  bs.foldl (fun acc b => acc + dot3 (cross3 b s) (cross3 b s)) 0

/-- Frobenius inner product of two 3x3 integer matrices. -/
def innerFrob3 (A B : Fin 3 → Fin 3 → Int) : Int :=
  let pr (r c : Fin 3) := A r c * B r c
  pr ⟨0, by decide⟩ ⟨0, by decide⟩ + pr ⟨0, by decide⟩ ⟨1, by decide⟩ + pr ⟨0, by decide⟩ ⟨2, by decide⟩ +
  pr ⟨1, by decide⟩ ⟨0, by decide⟩ + pr ⟨1, by decide⟩ ⟨1, by decide⟩ + pr ⟨1, by decide⟩ ⟨2, by decide⟩ +
  pr ⟨2, by decide⟩ ⟨0, by decide⟩ + pr ⟨2, by decide⟩ ⟨1, by decide⟩ + pr ⟨2, by decide⟩ ⟨2, by decide⟩

/-! ### Part 4: n=3 Exact Spinor Permanent & Trine Rigidity, n=4 Qubit SIC-POVM Rigidity Directly from Vectors -/

/-! ### Part 5: n=5 Unconstrained Strict Bound, Parity Obstruction & Sharp Balanced Bipyramid Theorem -/

/-! ### Part 5B: Exact Rational SOS Certificates for Theorem 3.2 (Balanced n=5 ||Q||_F^2 >= 1/6) -/

/-! ### Part 6: Exact n=6 Three-Orthonormal-Bases / 3-MUB Rigidity Directly from Bloch Vectors (Theorem 4.1) -/

/-- Exact E_4 on a 6-tuple of Bloch vectors (sum over all 15 4-subsets = 45 matchings). -/
def E4_6 (b0 b1 b2 b3 b4 b5 : Vec3) : Int :=
  match4 b0 b1 b2 b3 + match4 b0 b1 b2 b4 + match4 b0 b1 b2 b5 +
  match4 b0 b1 b3 b4 + match4 b0 b1 b3 b5 + match4 b0 b1 b4 b5 +
  match4 b0 b2 b3 b4 + match4 b0 b2 b3 b5 + match4 b0 b2 b4 b5 +
  match4 b0 b3 b4 b5 + match4 b1 b2 b3 b4 + match4 b1 b2 b3 b5 +
  match4 b1 b2 b4 b5 + match4 b1 b3 b4 b5 + match4 b2 b3 b4 b5

/-- Exact E_6 on a 6-tuple of Bloch vectors (all 15 perfect matchings of {0,1,2,3,4,5}!). -/
def E6_6 (b0 b1 b2 b3 b4 b5 : Vec3) : Int :=
  dot3 b0 b1 * match4 b2 b3 b4 b5 +
  dot3 b0 b2 * match4 b1 b3 b4 b5 +
  dot3 b0 b3 * match4 b1 b2 b4 b5 +
  dot3 b0 b4 * match4 b1 b2 b3 b5 +
  dot3 b0 b5 * match4 b1 b2 b3 b4

/-! ### Part 7: Direct Kernel-Checked Matrix Permanents & Quantum-Design Census -/

def mub2Spinors : List Spinor :=
  [ ⟨⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨1, 0⟩⟩,
    ⟨⟨1, 0⟩, ⟨1, 0⟩⟩, ⟨⟨1, 0⟩, ⟨-1, 0⟩⟩ ]

def mub3Spinors : List Spinor :=
  [ ⟨⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨1, 0⟩⟩,
    ⟨⟨1, 0⟩, ⟨1, 0⟩⟩, ⟨⟨1, 0⟩, ⟨-1, 0⟩⟩,
    ⟨⟨1, 0⟩, ⟨0, 1⟩⟩, ⟨⟨1, 0⟩, ⟨0, -1⟩⟩ ]

def tetraBloch : List Vec3 :=
  [ ⟨1, 1, 1⟩, ⟨1, -1, -1⟩, ⟨-1, 1, -1⟩, ⟨-1, -1, 1⟩ ]

def cubeBloch : List Vec3 :=
  [ ⟨1, 1, 1⟩, ⟨1, 1, -1⟩, ⟨1, -1, 1⟩, ⟨1, -1, -1⟩,
    ⟨-1, 1, 1⟩, ⟨-1, 1, -1⟩, ⟨-1, -1, 1⟩, ⟨-1, -1, -1⟩ ]

end OV99


