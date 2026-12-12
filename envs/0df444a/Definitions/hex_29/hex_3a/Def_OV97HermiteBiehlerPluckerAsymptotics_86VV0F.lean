-- Prove2me | Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F
-- name    : OV97HermiteBiehlerPluckerAsymptotics_86VV0F
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T16:33:39.368356+00:00
-- url     : https://prove2.me/theorems/293a931e-cb80-5b49-a2a2-778a708eadcf
-- title:
--   Core Lean 4 Definitions for Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrelated Hook-to-Permanent Bounds** (`ARR-2026-04C7MDBTPZ86VV0F`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/OV97HermiteBiehlerPluckerAsymptotics.lean` ([AIRR.SCIENCE record `ARR-2026-04C7MDBTPZ86VV0F`](https://airr.science/papers/ARR-2026-04C7MDBTPZ86VV0F/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrela", AIRR.SCIENCE record ARR-2026-04C7MDBTPZ86VV0F, https://airr.science/papers/ARR-2026-04C7MDBTPZ86VV0F/ — lean/OV97HermiteBiehlerPluckerAsymptotics.lean (definitions)

/-
  OV-97 v2 (ARR-2026-04C7MDBTPZ86VV0F):
  Substantive standalone zero-import Lean 4.36.0 formalization of:
    (1) Gaussian integers GInt, exact finite S_3 and S_4 permutation groups,
        full S_4 character orthogonality (15/15 pairs over all 24 permutations),
        symbolic 3x3 Hermitian trace identities for C_1^(lambda) (Theorem 2.1(a)),
        symbolic 4x4 Schur-branching diagonal linearity (Theorem 2.1(b)), and
        symbolic 4x4 Hermitian immanant-to-K_4 identity (Theorem 3.2(b));
    (2) Complex 2D Lagrange identity over GInt, degree-8 homogeneous SOS proof of
        pairwise Lagrange-AM-GM dominance (Lemma 3.1), unified repeated-eigenvalue (and arbitrary
        rank-<=2) d_(2,2) dominance with explicit excess (Theorem 3.2(c)), Grassmannian
        Plucker-triangle projection dominance, and lambda_1 >= 4m even-index
        obstruction strict negativity (Theorem 3.2(a));
    (3) Unconditional ALL-n >= 3 inductive rational two-sided sandwich for the
        equicorrelated hook-to-permanent ratio:
            2n(n-1)/(4n-3) <= per(Y_n)/bar_Phi_2(Y_n) <= n/2 - 1/8
        with strict upper inequality for all n != 4 and exact equality iff n = 4
        (Theorem 4.2(a,b)).

  Zero external imports, zero sorry, zero Classical.choice, zero set_option.
  Compiled cleanly under `lean -DwarningAsError=true`.
-/

namespace Airr_86VV0F

namespace OV97

/-! ### Part 1: Gaussian Integers GInt and Exact Ring / Norm Identities -/

structure GInt where
  re : Int
  im : Int
  deriving DecidableEq

namespace GInt

def zero : GInt := ⟨0, 0⟩
def one : GInt := ⟨1, 0⟩
def ofInt (a : Int) : GInt := ⟨a, 0⟩
def neg (z : GInt) : GInt := ⟨-z.re, -z.im⟩
def add (z w : GInt) : GInt := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : GInt) : GInt := ⟨z.re - w.re, z.im - w.im⟩
def mul (z w : GInt) : GInt := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def smul (c : Int) (z : GInt) : GInt := ⟨c * z.re, c * z.im⟩
def conj (z : GInt) : GInt := ⟨z.re, -z.im⟩
def normSq (z : GInt) : Int := z.re * z.re + z.im * z.im

instance : Zero GInt := ⟨zero⟩
instance : One GInt := ⟨one⟩
instance : Neg GInt := ⟨neg⟩
instance : Add GInt := ⟨add⟩
instance : Sub GInt := ⟨sub⟩
instance : Mul GInt := ⟨mul⟩

end GInt

/-! ### Part 2: Finite S_3 and S_4 Groups, Exact Character Orthogonality & Symbolic Matrix Identities -/

inductive S3Class where
  | id | transp | cyc3
  deriving DecidableEq

inductive S4Class where
  | id | transp | dtransp | cyc3 | cyc4
  deriving DecidableEq

def allS3 : List (S3Class × (Fin 3 → Fin 3)) :=
  [ (.id,     fun | 0 => 0 | 1 => 1 | 2 => 2),
    (.transp, fun | 0 => 1 | 1 => 0 | 2 => 2),
    (.transp, fun | 0 => 2 | 1 => 1 | 2 => 0),
    (.transp, fun | 0 => 0 | 1 => 2 | 2 => 1),
    (.cyc3,   fun | 0 => 1 | 1 => 2 | 2 => 0),
    (.cyc3,   fun | 0 => 2 | 1 => 0 | 2 => 1) ]

def allS4 : List (S4Class × (Fin 4 → Fin 4)) :=
  [ (.id,      fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3),
    (.transp,  fun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3),
    (.transp,  fun | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3),
    (.transp,  fun | 0 => 3 | 1 => 1 | 2 => 2 | 3 => 0),
    (.transp,  fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3),
    (.transp,  fun | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1),
    (.transp,  fun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2),
    (.dtransp, fun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2),
    (.dtransp, fun | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1),
    (.dtransp, fun | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0),
    (.cyc3,    fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3),
    (.cyc3,    fun | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3),
    (.cyc3,    fun | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 0),
    (.cyc3,    fun | 0 => 3 | 1 => 0 | 2 => 2 | 3 => 1),
    (.cyc3,    fun | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 0),
    (.cyc3,    fun | 0 => 3 | 1 => 1 | 2 => 0 | 3 => 2),
    (.cyc3,    fun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1),
    (.cyc3,    fun | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2),
    (.cyc4,    fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0),
    (.cyc4,    fun | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2),
    (.cyc4,    fun | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1),
    (.cyc4,    fun | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 0),
    (.cyc4,    fun | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2),
    (.cyc4,    fun | 0 => 3 | 1 => 2 | 2 => 0 | 3 => 1) ]

def permToTuple4 (p : Fin 4 → Fin 4) : Nat × Nat × Nat × Nat :=
  ((p 0).val, (p 1).val, (p 2).val, (p 3).val)

def classifyS4 (p : Fin 4 → Fin 4) : S4Class :=
  let fix := (if (p 0).val == 0 then 1 else 0) + (if (p 1).val == 1 then 1 else 0) +
             (if (p 2).val == 2 then 1 else 0) + (if (p 3).val == 3 then 1 else 0)
  let isInv := ((p (p 0)).val == 0) && ((p (p 1)).val == 1) && ((p (p 2)).val == 2) && ((p (p 3)).val == 3)
  if fix == 4 then .id
  else if fix == 2 then .transp
  else if fix == 1 then .cyc3
  else if isInv then .dtransp
  else .cyc4

def isBijection4 (p : Fin 4 → Fin 4) : Bool :=
  let v := [(p 0).val, (p 1).val, (p 2).val, (p 3).val]
  v.contains 0 && v.contains 1 && v.contains 2 && v.contains 3

def eqS4Class : S4Class → S4Class → Bool
  | .id, .id => true | .transp, .transp => true | .dtransp, .dtransp => true
  | .cyc3, .cyc3 => true | .cyc4, .cyc4 => true | _, _ => false

def eqTuple4 (a b : Nat × Nat × Nat × Nat) : Bool :=
  a.1 == b.1 && a.2.1 == b.2.1 && a.2.2.1 == b.2.2.1 && a.2.2.2 == b.2.2.2

def allDistinctT4 : List (Nat × Nat × Nat × Nat) → Bool
  | [] => true
  | x :: xs => !(xs.any (eqTuple4 x)) && allDistinctT4 xs

def chi4 : S4Class → Int | _ => 1
def chi31 : S4Class → Int | .id => 3 | .transp => 1 | .dtransp => -1 | .cyc3 => 0 | .cyc4 => -1
def chi22 : S4Class → Int | .id => 2 | .transp => 0 | .dtransp => 2 | .cyc3 => -1 | .cyc4 => 0
def chi211 : S4Class → Int | .id => 3 | .transp => -1 | .dtransp => -1 | .cyc3 => 0 | .cyc4 => 1
def chi1111 : S4Class → Int | .id => 1 | .transp => -1 | .dtransp => 1 | .cyc3 => 1 | .cyc4 => -1

def s4Inner24 (f g : S4Class → Int) : Int :=
  allS4.foldl (fun acc e => acc + f e.1 * g e.1) 0

def psiS4 (c : S4Class) : Int := chi22 c - chi211 c + chi1111 c

def immanant3 (chi : S3Class → Int) (M : Fin 3 → Fin 3 → GInt) : GInt :=
  allS3.foldl (fun acc e =>
    acc + GInt.smul (chi e.1) (M 0 (e.2 0) * M 1 (e.2 1) * M 2 (e.2 2))) 0

def immanant4 (chi : S4Class → Int) (M : Fin 4 → Fin 4 → GInt) : GInt :=
  allS4.foldl (fun acc e =>
    acc + GInt.smul (chi e.1) (M 0 (e.2 0) * M 1 (e.2 1) * M 2 (e.2 2) * M 3 (e.2 3))) 0

def restrictS4toS3 (chi : S4Class → Int) : S3Class → Int
  | .id => chi .id
  | .transp => chi .transp
  | .cyc3 => chi .cyc3

def herm4 (d0 d1 d2 d3 : Int) (z01 z02 z03 z12 z13 z23 : GInt) : Fin 4 → Fin 4 → GInt
  | 0, 0 => GInt.ofInt d0 | 0, 1 => z01           | 0, 2 => z02           | 0, 3 => z03
  | 1, 0 => GInt.conj z01 | 1, 1 => GInt.ofInt d1 | 1, 2 => z12           | 1, 3 => z13
  | 2, 0 => GInt.conj z02 | 2, 1 => GInt.conj z12 | 2, 2 => GInt.ofInt d2 | 2, 3 => z23
  | 3, 0 => GInt.conj z03 | 3, 1 => GInt.conj z13 | 3, 2 => GInt.conj z23 | 3, 3 => GInt.ofInt d3

def herm3 (d0 d1 d2 : Int) (z01 z02 z12 : GInt) : Fin 3 → Fin 3 → GInt
  | 0, 0 => GInt.ofInt d0 | 0, 1 => z01           | 0, 2 => z02
  | 1, 0 => GInt.conj z01 | 1, 1 => GInt.ofInt d1 | 1, 2 => z12
  | 2, 0 => GInt.conj z02 | 2, 1 => GInt.conj z12 | 2, 2 => GInt.ofInt d2

def K4_mat (Y : Fin 4 → Fin 4 → GInt) : Int :=
  let m12_34 := Y 0 2 * Y 1 3 - Y 0 3 * Y 1 2
  let m13_24 := Y 0 1 * Y 2 3 - Y 0 3 * Y 2 1
  let m14_23 := Y 0 1 * Y 3 2 - Y 0 2 * Y 3 1
  2 * (GInt.normSq m12_34 + GInt.normSq m13_24 + GInt.normSq m14_23)

def shift00 (M : Fin 4 → Fin 4 → GInt) (s : GInt) : Fin 4 → Fin 4 → GInt
  | 0, 0 => M 0 0 - s
  | i, j => M i j

def chi3_triv : S3Class → Int | _ => 1
def chi3_std  : S3Class → Int | .id => 2 | .transp => 0 | .cyc3 => -1
def chi3_sgn  : S3Class → Int | .id => 1 | .transp => -1 | .cyc3 => 1

/-! ### Part 3: Pairwise Lagrange-AM-GM SOS, Repeated-Eigenvalue d_(2,2) Dominance & Obstructions -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-! ### Part 4: Unconditional ALL-n >= 3 Inductive Rational Permanent Sandwich (Theorem 4.2) -/

def scaledI (n : Int) : Nat → Int
  | 0 => 1
  | m + 1 => n ^ (m + 1) - ((m + 1 : Nat) : Int) * scaledI n m

def numL (n m : Int) : Int := n * (n + m - 2)
def denL (n m : Int) : Int := (n + m) * (n + m - 2) + m

def numU (n m : Int) : Int := n * (3 * n + 3 * m - 2)
def denU (n m : Int) : Int := (n + m) * (3 * n + 3 * m - 2) + 3 * m

end OV97

end Airr_86VV0F


