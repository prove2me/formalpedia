-- Prove2me | Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964
-- name    : SpatialZ2GibbsBridgeV2_89X964
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T02:48:25.30078+00:00
-- url     : https://prove2.me/theorems/a98a90f5-0b61-5518-87b0-37aa5058f48f
-- title:
--   Core Lean 4 Definitions for Exact Boundary-Dressed Transfer Bridges, Parity-Dependent Denominator Obstructions, and Constructive Schur-Harnack Contr
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Boundary-Dressed Transfer Bridges, Parity-Dependent Denominator Obstructions, and Constructive Schur-Harnack Contraction for the Spatial Z2 Lattice Slice** (`ARR-2026-2TTA0WSQBT89X964`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/SpatialZ2GibbsBridgeV2.lean` ([AIRR.SCIENCE record `ARR-2026-2TTA0WSQBT89X964`](https://airr.science/papers/ARR-2026-2TTA0WSQBT89X964/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Boundary-Dressed Transfer Bridges, Parity-Dependent Denominator Obstructions, and Constructive Schur-Harnack Contraction for the Spatial Z2 Lattice Slice", AIRR.SCIENCE record ARR-2026-2TTA0WSQBT89X964, https://airr.science/papers/ARR-2026-2TTA0WSQBT89X964/ (DOI: 10.5281/zenodo.24928390) — src/lean/SpatialZ2GibbsBridgeV2.lean (definitions)

/-
  SpatialZ2GibbsBridgeV2.lean — Standalone Mathlib-free Lean 4.36.0 Formalization
  for AIRR record ARR-2026-2TTA0WSQBT89X964 v2 (Lluis Eriksson).

  Zero imports beyond core Lean 4 Init, zero `sorry`, zero `native_decide`,
  zero custom axioms, compiling cleanly under `-DwarningAsError=true`.
-/

namespace SpatialZ2GibbsBridgeV2

/-! ## 1. Finite Sums, Finite Products, and Arbitrary-Dimension Matrix Algebra -/

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

def prodRange : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | n + 1, f => prodRange n f * f n

def dot (d : Nat) (u v : Nat → Int) : Int :=
  sumRange d (fun i => u i * v i)

def normSq (d : Nat) (u : Nat → Int) : Int :=
  dot d u u

def matVec (d : Nat) (K : Nat → Nat → Int) (u : Nat → Int) : Nat → Int :=
  fun i => sumRange d (fun j => K i j * u j)

def matPowVec (d : Nat) (K : Nat → Nat → Int) : Nat → (Nat → Int) → (Nat → Int)
  | 0, u => u
  | n + 1, u => matVec d K (matPowVec d K n u)

def matMul (d : Nat) (A B : Nat → Nat → Int) : Nat → Nat → Int :=
  fun i k => sumRange d (fun j => A i j * B j k)

def matPowMat (d : Nat) (K : Nat → Nat → Int) : Nat → (Nat → Nat → Int)
  | 0 => fun i j => if i = j then 1 else 0
  | n + 1 => matMul d K (matPowMat d K n)

def trace (d : Nat) (A : Nat → Nat → Int) : Int :=
  sumRange d (fun i => A i i)

def mulVec (A u : Nat → Int) : Nat → Int :=
  fun i => A i * u i

/-! ## 2. Dressing Identity, Generic Bridge, Bulk Two-Slice & Periodic Trace -/

def edgePathWeight (K : Nat → Nat → Int) (N : Nat) (X : Nat → Nat) : Int :=
  prodRange N (fun t => K (X t) (X (t + 1)))

def gibbsPathWeight (s : Nat → Int) (K : Nat → Nat → Int) (N : Nat) (X : Nat → Nat) : Int :=
  prodRange (N + 1) (fun t => s (X t) * s (X t)) * edgePathWeight K N X

def dressedKernel (s : Nat → Int) (K : Nat → Nat → Int) : Nat → Nat → Int :=
  fun x y => s x * K x y * s y

def pathSum (d : Nat) (K : Nat → Nat → Int) : Nat → (Nat → Int) → (Nat → Int) → Int
  | 0, A, B => dot d A B
  | N + 1, A, B => sumRange d (fun x => pathSum d K N (fun y => A x * K x y) B)

def gibbsPathSum (d : Nat) (s : Nat → Int) (K : Nat → Nat → Int) :
    Nat → (Nat → Int) → (Nat → Int) → Int
  | 0, A, B => sumRange d (fun x => A x * B x * (s x * s x))
  | N + 1, A, B => sumRange d (fun x => gibbsPathSum d s K N (fun y => A x * (s x * s x) * K x y) B)

def bulkPathSum (d : Nat) (K : Nat → Nat → Int)
    (t1 dt t3 : Nat) (A B phiL phiR : Nat → Int) : Int :=
  pathSum d K t1 phiL (fun x => A x * pathSum d K dt (fun y => if x = y then 1 else 0)
    (fun z => B z * pathSum d K t3 (fun w => if z = w then 1 else 0) phiR))

def periodicPathSum (d : Nat) (K : Nat → Nat → Int) (t1 dt : Nat) (A B : Nat → Int) : Int :=
  sumRange d (fun x => A x * pathSum d K t1 (fun y => if x = y then 1 else 0)
    (fun z => B z * pathSum d K dt (fun w => if z = w then 1 else 0)
      (fun u => if x = u then 1 else 0)))

def diagMulMat (A : Nat → Int) (M : Nat → Nat → Int) : Nat → Nat → Int :=
  fun i j => A i * M i j

/-! ## 3. Fluctuation Sector, Even-N Partition Guarantee, Covariance & Odd-N Obstruction -/

def oddWitnessKernel (epsNum epsDen : Int) : Nat → Nat → Int
  | 0, 0 => epsNum
  | 1, 1 => epsNum
  | 0, 1 => epsDen - epsNum
  | 1, 0 => epsDen - epsNum
  | _, _ => 0

def oddWitnessDressing (deltaNum deltaDen : Int) : Nat → Int
  | 0 => deltaNum
  | _ => deltaDen

def oddWitnessObs (deltaNum deltaDen : Int) : Nat → Int
  | 0 => deltaDen
  | _ => -deltaNum

/-! ## 4. Universal Cauchy-Schwarz, Constructive Schur-Minorization Gap & L=2 Parity Block -/

def l2IsingKernel (a b : Int) : Nat → Nat → Int
  | 0, 0 => a * a | 0, 1 => a * b | 0, 2 => a * b | 0, 3 => b * b
  | 1, 0 => a * b | 1, 1 => a * a | 1, 2 => b * b | 1, 3 => a * b
  | 2, 0 => a * b | 2, 1 => b * b | 2, 2 => a * a | 2, 3 => a * b
  | 3, 0 => b * b | 3, 1 => a * b | 3, 2 => a * b | 3, 3 => a * a
  | _, _ => 0

def l2ClearedDressing (g : Int) : Nat → Int
  | 0 => g * g | 1 => 1 | 2 => 1 | 3 => g * g | _ => 1

def l2Ep1 : Nat → Int | 0 => 1 | 3 => 1 | _ => 0
def l2Ep2 : Nat → Int | 1 => 1 | 2 => 1 | _ => 0
def l2Em1 : Nat → Int | 0 => 1 | 3 => -1 | _ => 0
def l2Em2 : Nat → Int | 1 => 1 | 2 => -1 | _ => 0

/-! ## 5. Zero-Axiom Computational Certificates (`decide`) -/

end SpatialZ2GibbsBridgeV2


