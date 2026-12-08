-- Prove2me | Definitions.hex_1b.hex_11.Def_VpVnpSeparationCore_91RAWQ
-- name    : VpVnpSeparationCore_91RAWQ
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T07:34:01.334223+00:00
-- url     : https://prove2.me/theorems/1b11dca5-2d87-5867-997b-5e88e6e34b44
-- title:
--   Core Lean 4 Definitions for Constructive Lean 4 Kernel and Exact Zero-Float Certificates for OpenAI's VP != VNP Separation Preprint
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Constructive Lean 4 Kernel and Exact Zero-Float Certificates for OpenAI's VP != VNP Separation Preprint** (`ARR-2026-1E5QXZDKD291RAWQ`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/VpVnpSeparationCore.lean` ([AIRR.SCIENCE record `ARR-2026-1E5QXZDKD291RAWQ`](https://airr.science/papers/ARR-2026-1E5QXZDKD291RAWQ/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Kernel and Exact Zero-Float Certificates for OpenAI's VP != VNP Separation Preprint", AIRR.SCIENCE record ARR-2026-1E5QXZDKD291RAWQ, https://airr.science/papers/ARR-2026-1E5QXZDKD291RAWQ/ (DOI: 10.5281/zenodo.24648125) â€” lean/VpVnpSeparationCore.lean (definitions)

/-
  ARR-2026-1E5QXZDKD291RAWQ v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal 2x2 Matrix Clifford Algebra Relations, 2x2 & 3x3 Permanent-vs-Determinant
  Characteristic-2 Collapse and Characteristic-0 Separation, and Arbitrary-Dimension
  Boolean XOR Involution & Unit-Hamming Single-Bit Steps.
-/

namespace VpVnpSeparationCore

/-! ## Section 1: Exact 2x2 Matrix Algebra and Clifford Generators X, Z -/

/-- Exact integer 2x2 matrix [[a, b], [c, d]]. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int

def mat2Mul (A B : Mat2) : Mat2 :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d,
   A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩

def mat2Add (A B : Mat2) : Mat2 :=
  ⟨A.a + B.a, A.b + B.b, A.c + B.c, A.d + B.d⟩

def mat2Neg (A : Mat2) : Mat2 :=
  ⟨-A.a, -A.b, -A.c, -A.d⟩

def mat2Scale (s : Int) (A : Mat2) : Mat2 :=
  ⟨s * A.a, s * A.b, s * A.c, s * A.d⟩

def I2 : Mat2 := ⟨1, 0, 0, 1⟩
def pauliX : Mat2 := ⟨0, 1, 1, 0⟩
def pauliZ : Mat2 := ⟨1, 0, 0, -1⟩

/-! ## Section 2: 2x2 and 3x3 Permanent vs Determinant Separation & Char-2 Collapse -/

def perm2 (M : Mat2) : Int := M.a * M.d + M.b * M.c
def det2 (M : Mat2) : Int := M.a * M.d - M.b * M.c

/-- Exact integer 3x3 matrix. -/
structure Mat3 where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a31 : Int
  a32 : Int
  a33 : Int

def perm3 (M : Mat3) : Int :=
  M.a11 * (M.a22 * M.a33 + M.a23 * M.a32) +
  M.a12 * (M.a21 * M.a33 + M.a23 * M.a31) +
  M.a13 * (M.a21 * M.a32 + M.a22 * M.a31)

def det3 (M : Mat3) : Int :=
  M.a11 * (M.a22 * M.a33 - M.a23 * M.a32) -
  M.a12 * (M.a21 * M.a33 - M.a23 * M.a31) +
  M.a13 * (M.a21 * M.a32 - M.a22 * M.a31)

/-! ## Section 3: Arbitrary-Dimension Boolean XOR Involution & Unit-Hamming Single-Bit Steps -/

def hamming : {d : Nat} → (Fin d → Bool) → (Fin d → Bool) → Nat
  | 0, _, _ => 0
  | _ + 1, x, y =>
      hamming (fun i => x i.castSucc) (fun i => y i.castSucc) +
      (if x (Fin.last _) = y (Fin.last _) then 0 else 1)

def flipBit {d : Nat} (v : Fin d → Bool) (k : Fin d) : Fin d → Bool :=
  fun i => if i = k then !(v i) else v i

def vecXor {d : Nat} (x y : Fin d → Bool) : Fin d → Bool :=
  fun i => xor (x i) (y i)

end VpVnpSeparationCore


