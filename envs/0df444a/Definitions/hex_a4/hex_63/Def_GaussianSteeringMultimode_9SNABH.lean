-- Prove2me | Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH
-- name    : GaussianSteeringMultimode_9SNABH
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T18:12:58.225142+00:00
-- url     : https://prove2.me/theorems/a4638fcc-be67-5049-b1b5-2f8160655f25
-- title:
--   Core Lean 4 Definitions for Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certi
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates** (`ARR-2026-4A8FSJ64DF9SNABH`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/GaussianSteeringMultimode.lean` ([AIRR.SCIENCE record `ARR-2026-4A8FSJ64DF9SNABH`](https://airr.science/papers/ARR-2026-4A8FSJ64DF9SNABH/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates", AIRR.SCIENCE record ARR-2026-4A8FSJ64DF9SNABH, https://airr.science/papers/ARR-2026-4A8FSJ64DF9SNABH/ (DOI: 10.5281/zenodo.24652439) — lean/GaussianSteeringMultimode.lean (definitions)

/-
  GaussianSteeringMultimode.lean
  ARR-2026-4A8FSJ64DF9SNABH (v2):
  Non-Isotropic Multimode Symplectic Reduction, Thermal Monogamy Collapse,
  and Closed-Form Sparse Rational Projectors for Gaussian Steering and
  Remote Wigner Negativity.

  Standalone zero-import Lean 4.36.0 mechanization (Init only, no Mathlib).
  Zero sorry, zero warnings (-DwarningAsError=true), zero custom axioms.

  Real arbitrary-dimension finite matrices (Fin m -> Fin n -> Q) over our exact
  ordered rational field Q (numerator/denominator with positive denominator):
    1. Matrix transpose, multiplication, trace, and exact projector/share-budget laws
       for arbitrary M, k : Nat and arbitrary passive optical isometries W (W^T W = I_k):
         P = W W^T satisfies P^T = P, P^2 = P, P_{jj} >= 0, and Tr(P) = sum_j P_{jj} = k.
    2. Exact non-isotropic multimode squeezing-cancellation identity (Theorem 2.1):
         sum_r w_r^2 (a_r^2 - 1)/(a_r - 1) - ((1 - eta) v + sum_r w_r^2 a_r) = eta (1 + v) - v
       for arbitrary mode count k, arbitrary unequal squeezings a_r > 1, arbitrary weights w_r,
       and arbitrary thermal ancilla variance v >= 1, plus isotropic Schur-complement factorization.
    3. Exact thermal monogamy collapse ceiling M_max(k, v) and critical thermal photon number
       n_th*(k, M) = (2k - M)/(2(M - k)) (Theorem 2.2), plus general n-setting ceiling M <= n*k - 1.
    4. Modular algebraic engine for the sparse projector family P_k(alpha) = I_{2k-1} - B_k G^{-1} B_k^T
       (Theorem 3.1): machine-checked matrix Sherman-Morrison inverse (2 I_m + a2 J_m) * G^{-1} = I_m,
       general complement-projector laws (P^T = P, P^2 = P, Tr(P) = M - m) for arbitrary (B, Ginv)
       satisfying (B^T B) Ginv = I_m, and exact diagonal bounds, universal rational alpha = 1/k
       saturation, equal-share balance at alpha^2 = 2/k, and exact-Q balance family k = 2 l^2.
    5. Exact joint thermal-heralding remote Wigner-negativity formula and threshold equivalence
       with non-isotropic Gaussian steering at eps = 0 (Theorem 4.1).
-/

namespace Airr_9SNABH

namespace GaussianSteeringMultimode

/-! ### Part 0: Exact Rational Arithmetic over `RatQ` (no Mathlib, zero Float) -/

structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace RatQ

def equiv (x y : RatQ) : Prop :=
  x.num * (y.den : Int) = y.num * (x.den : Int)

infix:50 " ≈ " => equiv

def ofInt (n : Int) : RatQ := ⟨n, 1, Nat.zero_lt_one⟩
def zero : RatQ := ofInt 0
def one : RatQ := ofInt 1

def add (x y : RatQ) : RatQ :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def neg (x : RatQ) : RatQ := ⟨-x.num, x.den, x.den_pos⟩

def sub (x y : RatQ) : RatQ := add x (neg y)

def mul (x y : RatQ) : RatQ :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def le (x y : RatQ) : Prop := x.num * (y.den : Int) ≤ y.num * (x.den : Int)
def lt (x y : RatQ) : Prop := x.num * (y.den : Int) < y.num * (x.den : Int)

instance : Add RatQ := ⟨add⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨sub⟩
instance : Mul RatQ := ⟨mul⟩
instance : Zero RatQ := ⟨zero⟩
instance : One RatQ := ⟨one⟩
instance : LE RatQ := ⟨le⟩
instance : LT RatQ := ⟨lt⟩

end RatQ

/-! ### Part 1: Finite Sums over `Fin n` and Arbitrary-Dimension Rational Matrices -/

def finSum : (n : Nat) → (Fin n → RatQ) → RatQ
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-! #### Arbitrary-Dimension Matrices over `RatQ` -/

abbrev MatQ (m n : Nat) := Fin m → Fin n → RatQ

def matEquiv {m n : Nat} (A B : MatQ m n) : Prop := ∀ i j, A i j ≈ B i j
infix:50 " ≈ₘ " => matEquiv

def matTrans {m n : Nat} (A : MatQ m n) : MatQ n m := fun i j => A j i

def matMul {m k n : Nat} (A : MatQ m k) (B : MatQ k n) : MatQ m n :=
  fun i j => finSum k (fun r => A i r * B r j)

def matId (n : Nat) : MatQ n n := fun i j => if i = j then 1 else 0

def matSub {m n : Nat} (A B : MatQ m n) : MatQ m n := fun i j => A i j - B i j

def matTrace {n : Nat} (A : MatQ n n) : RatQ := finSum n (fun i => A i i)

/-! ### Part 2: Theorem 2.1 — Matrix Share-Budget Law & Non-Isotropic Squeezing Cancellation -/

/-! ### Part 3: Theorem 2.2 — Exact Thermal Monogamy Collapse Ceiling & n-Setting Bound -/

/-! ### Part 4: Theorem 3.1 — Closed-Form All-k Sparse Real & Exact-Q Projectors P_k(alpha) -/

/-- Exact closed-form Gram matrix G = 2 I_{k-1} + alpha^2 J_{k-1} and its exact inverse
    G^{-1} = (1/2) (I_{k-1} - (alpha^2 / (2 + (k-1)*alpha^2)) J_{k-1}) over RatQ
    for arbitrary k >= 2 and arbitrary rational alpha > 0 (represented by a = alpha^2 > 0). -/
def gramMat (m : Nat) (a2 : RatQ) : MatQ m m :=
  fun i j => (if i = j then RatQ.ofInt 2 else 0) + a2

def gramInvMat (m : Nat) (a2 : RatQ) (hDen : 0 < (2 * a2.den + m * a2.num.toNat)) : MatQ m m :=
  -- exact scalar c = a2 / (2 * (2 + m * a2)), diag = 1/2 - c, off-diag = -c
  let half : RatQ := ⟨1, 2, by omega⟩
  let denom : Nat := 2 * (2 * a2.den + m * a2.num.toNat)
  let c : RatQ := ⟨a2.num, denom, Nat.mul_pos (by omega) hDen⟩
  fun i j => (if i = j then half else 0) - c

/-! ### Part 5: Theorem 4.1 — Joint Thermal-Heralding Remote Wigner-Negativity Boundary -/

end GaussianSteeringMultimode

end Airr_9SNABH


