-- Prove2me | Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G
-- name    : CliffordOddLocaliser_9SJV2G
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T09:33:39.631988+00:00
-- url     : https://prove2.me/theorems/08394c10-fb15-5225-a37f-cfcd5b44096d
-- title:
--   Core Lean 4 Definitions for Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers** (`ARR-2026-0T8VR98ND49SJV2G`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/CliffordOddLocaliser.lean` ([AIRR.SCIENCE record `ARR-2026-0T8VR98ND49SJV2G`](https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers", AIRR.SCIENCE record ARR-2026-0T8VR98ND49SJV2G, https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/ — src/lean/CliffordOddLocaliser.lean (definitions)

/-!
# Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws
# for Clifford and Odd Spectral Localisers

Standalone zero-Mathlib Lean 4.36.0 formalization accompanying:
  Lluis Eriksson, "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap
  Uncertainty Laws for Clifford and Odd Spectral Localisers" (December 2026).

Contains 24 exported theorems (all 24 axiom-audited in `AuditAxioms.lean`), compiling cleanly
with `lean -DwarningAsError=true`, zero `sorry`, core axioms only.
-/

namespace Airr_9SJV2G

namespace CliffordOddLocaliser

/-! ## Exact Gaussian Integers `Z[i]` -/

structure GInt where
  re : Int
  im : Int
deriving DecidableEq

namespace GInt
def zero : GInt := ⟨0, 0⟩
def one  : GInt := ⟨1, 0⟩
def neg1 : GInt := ⟨-1, 0⟩
def I    : GInt := ⟨0, 1⟩
def negI : GInt := ⟨0, -1⟩
def add (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GInt) : GInt := ⟨-a.re, -a.im⟩
def conj (a : GInt) : GInt := ⟨a.re, -a.im⟩
def mul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def scale (k : Int) (a : GInt) : GInt := ⟨k * a.re, k * a.im⟩
end GInt

/-! ## Section 1: 3-Matrix & General Clifford Topological Capacity Bounds (Theorems 2.1 & 5.1) -/

/-- Exact 4x4 Pauli Clifford localiser `L_0(sx, sy, sz) = sx(x)sx + sy(x)sy + sz(x)sz` over `Z[i]`. -/
def pauliL0 (r c : Fin 4) : GInt :=
  match r.val, c.val with
  | 0, 0 => ⟨1, 0⟩
  | 1, 1 => ⟨-1, 0⟩ | 1, 2 => ⟨2, 0⟩
  | 2, 1 => ⟨2, 0⟩  | 2, 2 => ⟨-1, 0⟩
  | 3, 3 => ⟨1, 0⟩
  | _, _ => GInt.zero

def mat4Mul (A B : Fin 4 → Fin 4 → GInt) (r c : Fin 4) : GInt :=
  (List.finRange 4).foldl (fun acc k => GInt.add acc (GInt.mul (A r k) (B k c))) GInt.zero

def mat4Shift (A : Fin 4 → Fin 4 → GInt) (s : Int) (r c : Fin 4) : GInt :=
  if r = c then GInt.add (A r c) ⟨s, 0⟩ else A r c

def mat4Tr (A : Fin 4 → Fin 4 → GInt) : GInt :=
  (List.finRange 4).foldl (fun acc i => GInt.add acc (A i i)) GInt.zero

/-! ## Section 2: Odd Spectral Localiser Unitarity Deficit & Staircase Inequalities (Theorem 3.1) -/

/-! ## Section 3: Hadamard-Cauchy Uncertainty Laws & Exact Pythagorean Saturation (Theorem 4.1) -/

/-- Exact 6x6 integer-scaled extremal odd localiser `M := 2 * L_1(diag(3/2, -3/2, 0), S_3)`
    with `S_3 = [[0,1,0],[0,0,1],[1,0,0]]` at the Pythagorean boundary `mu_0 = 1/2` (`beta = 3/2`),
    having exact integer spectrum `{+5, +1, +1, +1, -4, -4}` (4 positive, 2 negative, `sig = +2`, `gap = 1`). -/
def pyth6M (r c : Fin 6) : Int :=
  match r.val, c.val with
  | 0, 0 => 3  | 0, 4 => 2
  | 1, 1 => -3 | 1, 5 => 2
  | 2, 2 => 0  | 2, 3 => 2
  | 3, 2 => 2  | 3, 3 => -3
  | 4, 0 => 2  | 4, 4 => 3
  | 5, 1 => 2  | 5, 5 => 0
  | _, _ => 0

def mat6MulI (A B : Fin 6 → Fin 6 → Int) (r c : Fin 6) : Int :=
  (List.finRange 6).foldl (fun acc k => acc + A r k * B k c) 0

def mat6ShiftI (A : Fin 6 → Fin 6 → Int) (s : Int) (r c : Fin 6) : Int :=
  if r = c then A r c + s else A r c

def mat6TrI (A : Fin 6 → Fin 6 → Int) : Int :=
  (List.finRange 6).foldl (fun acc i => acc + A i i) 0

/-! ## Section 4: Exterior Casimir, Inductive Binomial/Pascal Laws & 16x16 `d=5` Certificates (Theorem 6.1) -/

/-- Exact binomial coefficients `binom n k` defined recursively via Pascal's rule. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Partial binomial sum `sum_{i=0}^{b} binom m i`. -/
def sumBinom (m : Nat) : Nat → Nat
  | 0 => binom m 0
  | b + 1 => sumBinom m b + binom m (b + 1)

/-! ## Exact 16x16 `d = 5` Diagonal Clifford Localiser `L_0^{Cl} = sum_{j=1}^5 Gamma_j (x) Gamma_j` -/

def sx2 (r c : Fin 2) : GInt :=
  match r.val, c.val with | 0, 1 | 1, 0 => GInt.one | _, _ => GInt.zero

def sy2 (r c : Fin 2) : GInt :=
  match r.val, c.val with | 0, 1 => GInt.negI | 1, 0 => GInt.I | _, _ => GInt.zero

def sz2 (r c : Fin 2) : GInt :=
  match r.val, c.val with | 0, 0 => GInt.one | 1, 1 => GInt.neg1 | _, _ => GInt.zero

def id2 (r c : Fin 2) : GInt :=
  if r = c then GInt.one else GInt.zero

def kron2 (A B : Fin 2 → Fin 2 → GInt) (r c : Fin 4) : GInt :=
  GInt.mul (A ⟨r.val / 2, by omega⟩ ⟨c.val / 2, by omega⟩)
           (B ⟨r.val % 2, by omega⟩ ⟨c.val % 2, by omega⟩)

def gamma5 (j : Fin 5) : Fin 4 → Fin 4 → GInt :=
  match j.val with
  | 0 => kron2 sx2 id2
  | 1 => kron2 sy2 id2
  | 2 => kron2 sz2 sx2
  | 3 => kron2 sz2 sy2
  | _ => kron2 sz2 sz2

def cliffordD5L0 (r c : Fin 16) : GInt :=
  let r1 : Fin 4 := ⟨r.val / 4, by omega⟩
  let r2 : Fin 4 := ⟨r.val % 4, by omega⟩
  let c1 : Fin 4 := ⟨c.val / 4, by omega⟩
  let c2 : Fin 4 := ⟨c.val % 4, by omega⟩
  (List.finRange 5).foldl (fun acc j =>
    GInt.add acc (GInt.mul (gamma5 j r1 c1) (gamma5 j r2 c2))) GInt.zero

def cliffordD5Gd (r c : Fin 16) : GInt :=
  if r.val / 4 = c.val / 4 then
    gamma5 ⟨4, by decide⟩ ⟨r.val % 4, by omega⟩ ⟨c.val % 4, by omega⟩
  else GInt.zero

/-- Direct integer table of `L_0^{Cl} = sum_{j=1}^5 Gamma_j (x) Gamma_j` in `d = 5`
    (verified entrywise equal to `cliffordD5L0` in `clifford_d5_diagonal_hermitian`). -/
def d5L0Int (r c : Fin 16) : Int :=
  match r.val, c.val with
  | 0, 0 => 1
  | 1, 1 => -1 | 1, 4 => 2
  | 2, 2 => -1 | 2, 8 => 2
  | 3, 3 => 1  | 3, 6 => -2 | 3, 9 => 2
  | 4, 1 => 2  | 4, 4 => -1
  | 5, 5 => 1
  | 6, 3 => -2 | 6, 6 => 1  | 6, 12 => 2
  | 7, 7 => -1 | 7, 13 => 2
  | 8, 2 => 2  | 8, 8 => -1
  | 9, 3 => 2  | 9, 9 => 1  | 9, 12 => -2
  | 10, 10 => 1
  | 11, 11 => -1 | 11, 14 => 2
  | 12, 6 => 2 | 12, 9 => -2 | 12, 12 => 1
  | 13, 7 => 2 | 13, 13 => -1
  | 14, 11 => 2 | 14, 14 => -1
  | 15, 15 => 1
  | _, _ => 0

def d5GdInt (r c : Fin 16) : Int :=
  if r = c then
    match r.val % 4 with
    | 0 | 3 => 1
    | _ => -1
  else 0

def d5Sphere1Int (r c : Fin 16) : Int := d5L0Int r c - d5GdInt r c

def mat16MulI (A B : Fin 16 → Fin 16 → Int) (r c : Fin 16) : Int :=
  (List.finRange 16).foldl (fun acc k => acc + A r k * B k c) 0

def mat16ShiftI (A : Fin 16 → Fin 16 → Int) (s : Int) (r c : Fin 16) : Int :=
  if r = c then A r c + s else A r c

def mat16TrI (A : Fin 16 → Fin 16 → Int) : Int :=
  (List.finRange 16).foldl (fun acc i => acc + A i i) 0

/-- Exact 3-dimensional orthogonal kernel on the unit sphere `||lambda|| = 1` in `d = 5`:
    `kv0 = e_0`, `kv1 = e_3 + e_12`, `kv2 = e_15` are mutually orthogonal nonzero vectors
    annihilated by `L_0^{Cl} - I_4 (x) Gamma_5` (proving `dim ker >= 3 = binom(3, 1)`). -/
def kv0 (i : Fin 16) : Int := if i.val = 0 then 1 else 0
def kv1 (i : Fin 16) : Int := if i.val = 3 ∨ i.val = 12 then 1 else 0
def kv2 (i : Fin 16) : Int := if i.val = 15 then 1 else 0

def mv16I (A : Fin 16 → Fin 16 → Int) (v : Fin 16 → Int) (r : Fin 16) : Int :=
  (List.finRange 16).foldl (fun acc c => acc + A r c * v c) 0

def ip16I (u v : Fin 16 → Int) : Int :=
  (List.finRange 16).foldl (fun acc i => acc + u i * v i) 0

end CliffordOddLocaliser

end Airr_9SJV2G


