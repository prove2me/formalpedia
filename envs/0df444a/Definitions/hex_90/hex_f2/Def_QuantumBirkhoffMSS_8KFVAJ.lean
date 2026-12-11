-- Prove2me | Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ
-- name    : QuantumBirkhoffMSS_8KFVAJ
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T15:33:42.827378+00:00
-- url     : https://prove2.me/theorems/90f26e43-5a07-5b36-955c-0f6c83babe40
-- title:
--   Core Lean 4 Definitions for Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Inva
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Phase Transitions of the Marcus-Spielman-Srivastava Mixed Characteristic Polynomial** (`ARR-2026-4D93M3C01B8KFVAJ`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/QuantumBirkhoffMSS.lean` ([AIRR.SCIENCE record `ARR-2026-4D93M3C01B8KFVAJ`](https://airr.science/papers/ARR-2026-4D93M3C01B8KFVAJ/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Pha", AIRR.SCIENCE record ARR-2026-4D93M3C01B8KFVAJ, https://airr.science/papers/ARR-2026-4D93M3C01B8KFVAJ/ — lean/QuantumBirkhoffMSS.lean (definitions)

/-
  QuantumBirkhoffMSS.lean
  Constructive, Init-only (0 Mathlib, 0 sorry, 0 Classical.choice, 0 native_decide)
  Lean 4.36.0 formalization of all core algebraic, spectral, non-commutative,
  and phase-transition theorems for:
    "Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem,
     Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Phase Transitions
     of the Marcus-Spielman-Srivastava Mixed Characteristic Polynomial."
-/

namespace QuantumBirkhoffMSS

/-! ## Section 0: Pure Constructive Integer & Matrix Primitives (0 Classical.choice) -/

/-- Exact 4x4 integer matrices (for scaled rational non-commuting certificates). -/
abbrev Mat4 := Fin 4 → Fin 4 → Int

def mat4Add (A B : Mat4) : Mat4 := fun i j => A i j + B i j
def mat4Sub (A B : Mat4) : Mat4 := fun i j => A i j - B i j
def mat4Scale (c : Int) (A : Mat4) : Mat4 := fun i j => c * A i j
def mat4Mul (A B : Mat4) : Mat4 := fun i j =>
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j
def mat4Tr (A : Mat4) : Int := A 0 0 + A 1 1 + A 2 2 + A 3 3
def mat4Id (c : Int) : Mat4 := fun i j => if i = j then c else 0
def mat4Comm (A B : Mat4) : Mat4 := mat4Sub (mat4Mul A B) (mat4Mul B A)
def mat4FrobSq (A : Mat4) : Int :=
  let r (i : Fin 4) : Int :=
    A i 0 * A i 0 + A i 1 * A i 1 + A i 2 * A i 2 + A i 3 * A i 3
  r 0 + r 1 + r 2 + r 3

/-- Exact 4x4 mixed discriminant D_4(A,B,C,D) via trace polarization over Z. -/
def mat4D4 (A B C D : Mat4) : Int :=
  let tA := mat4Tr A; let tB := mat4Tr B; let tC := mat4Tr C; let tD := mat4Tr D
  let AB := mat4Mul A B; let AC := mat4Mul A C; let AD := mat4Mul A D
  let BC := mat4Mul B C; let BD := mat4Mul B D; let CD := mat4Mul C D
  let CB := mat4Mul C B; let DB := mat4Mul D B; let DC := mat4Mul D C
  let tAB := mat4Tr AB; let tAC := mat4Tr AC; let tAD := mat4Tr AD
  let tBC := mat4Tr BC; let tBD := mat4Tr BD; let tCD := mat4Tr CD
  let term1 := tA * tB * tC * tD
  let term2 := -(tA*tB*tCD + tA*tC*tBD + tA*tD*tBC + tB*tC*tAD + tB*tD*tAC + tC*tD*tAB)
  let term3 := tAB*tCD + tAC*tBD + tAD*tBC
  let term4 :=
    tA * (mat4Tr (mat4Mul BC D) + mat4Tr (mat4Mul BD C)) +
    tB * (mat4Tr (mat4Mul AC D) + mat4Tr (mat4Mul AD C)) +
    tC * (mat4Tr (mat4Mul AB D) + mat4Tr (mat4Mul AD B)) +
    tD * (mat4Tr (mat4Mul AB C) + mat4Tr (mat4Mul AC B))
  let term5 := -(
    mat4Tr (mat4Mul AB CD) + mat4Tr (mat4Mul AB DC) +
    mat4Tr (mat4Mul AC BD) + mat4Tr (mat4Mul AC DB) +
    mat4Tr (mat4Mul AD BC) + mat4Tr (mat4Mul AD CB))
  term1 + term2 + term3 + term4 + term5

/-- Exact 3x3 integer matrices for Theorem 2(a) non-commuting trace verification. -/
abbrev Mat3 := Fin 3 → Fin 3 → Int

def mat3Sub (A B : Mat3) : Mat3 := fun i j => A i j - B i j
def mat3Mul (A B : Mat3) : Mat3 := fun i j =>
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j
def mat3Tr (A : Mat3) : Int := A 0 0 + A 1 1 + A 2 2
def mat3Comm (A B : Mat3) : Mat3 := mat3Sub (mat3Mul A B) (mat3Mul B A)
def mat3FrobSq (A : Mat3) : Int :=
  let r (i : Fin 3) : Int := A i 0 * A i 0 + A i 1 * A i 1 + A i 2 * A i 2
  r 0 + r 1 + r 2
def mat3D3 (A B C : Mat3) : Int :=
  let tA := mat3Tr A; let tB := mat3Tr B; let tC := mat3Tr C
  let AB := mat3Mul A B; let AC := mat3Mul A C; let BC := mat3Mul B C
  tA * tB * tC - (tA * mat3Tr BC + tB * mat3Tr AC + tC * mat3Tr AB)
    + mat3Tr (mat3Mul AB C) + mat3Tr (mat3Mul AC B)

/-! ## Section 1: Universal n = 3 Quantum van der Waerden Stability & Schur Identity -/

/-- Theorem 1.4: Raw 3x3 non-commuting trace-polarization identity check (scaled by 75). -/
def q3H1 : Mat3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 2 | 1, 1 => -1 | _, _ => 0
def q3H2 : Mat3 := fun i j =>
  match i.val, j.val with
  | 0, 2 => 2 | 2, 0 => 2 | 1, 1 => 2 | 1, 2 => 1 | 2, 1 => 1 | 2, 2 => -2 | _, _ => 0
def q3H3 : Mat3 := fun i j => -(q3H1 i j + q3H2 i j)
def q3A (H : Mat3) : Mat3 := fun i j => (if i = j then 25 else 0) + 3 * H i j
def q3Hs (H : Mat3) : Mat3 := fun i j => 3 * H i j

/-! ## Section 2: Universal All-(d, m) Cubic e_3 Stability & d = 3 Strict Convexity -/

/-! ## Section 3: Universal n = 4 Non-Commutative Algebra & Halmos Two-Projections Bound -/

/-- Theorem 3.3: Raw 4x4 NON-COMMUTING U(2)-rotated C_2^(4) matrix certificate (scaled by 50). -/
def rotB0 : Mat4 := fun i j => if i = j ∧ (i.val = 2 ∨ i.val = 3) then 25 else 0
def rotB1 : Mat4 := fun i j => if i = j ∧ (i.val = 1 ∨ i.val = 2) then 25 else 0
def rotB2 : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 25 | 1, 1 => 9 | 1, 3 => 12 | 3, 1 => 12 | 3, 3 => 16 | _, _ => 0
def rotB3 : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 25 | 1, 1 => 16 | 1, 3 => -12 | 3, 1 => -12 | 3, 3 => 9 | _, _ => 0

def rotH (B : Mat4) : Mat4 := mat4Sub (mat4Scale 2 B) (mat4Id 25)

/-- Theorem 3.4: Raw 4x4 Real Clifford Anticommuting vs Commuting Hadamard PSD Separation (a=1/3). -/
def clifG1 : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 2 => 1 | 1, 3 => 1 | 2, 0 => 1 | 3, 1 => 1 | _, _ => 0
def clifG2 : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => -1 | 3, 3 => -1 | _, _ => 0
def clifG3 : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 3 => 1 | 1, 2 => -1 | 2, 1 => -1 | 3, 0 => 1 | _, _ => 0

def commG1 : Mat4 := clifG2
def commG2 : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 1, 1 => -1 | 2, 2 => 1 | 3, 3 => -1 | _, _ => 0
def commG3 : Mat4 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 1, 1 => -1 | 2, 2 => -1 | 3, 3 => 1 | _, _ => 0

def mkHad (G1 G2 G3 : Mat4) (s1 s2 s3 : Int) : Mat4 :=
  fun i j => (if i = j then 3 else 0) + s1 * G1 i j + s2 * G2 i j + s3 * G3 i j

/-! ## Section 4: Exact All-n S_n-Irrep Hessian Spectrum & Convexity Phase Transitions -/

/-- Exact Z[sqrt(d)] arithmetic helpers for algebraic root certificates. -/
def zSqrtMul (d : Int) (p q : Int × Int) : Int × Int :=
  (p.1 * q.1 + d * p.2 * q.2, p.1 * q.2 + p.2 * q.1)

def isPosZSqrt (d : Int) (p : Int × Int) : Bool :=
  (p.1 >= 0 && p.2 >= 0 && (p.1 > 0 || p.2 > 0)) ||
  (p.1 > 0 && p.2 < 0 && p.1 * p.1 > d * p.2 * p.2) ||
  (p.1 < 0 && p.2 > 0 && d * p.2 * p.2 > p.1 * p.1)

def evalPolyZSqrt (d : Int) (coeffs : List Int) (u : Int × Int) : Int × Int :=
  coeffs.foldl (fun acc c =>
    let m := zSqrtMul d acc u
    (m.1 + c, m.2)) (0, 0)

def evalPolyInt (coeffs : List Int) (u : Int) : Int :=
  coeffs.foldl (fun acc c => acc * u + c) 0

/-! ## Section 5: Axiom Audits (ALL 29 must be [] or [propext, Quot.sound]) -/

end QuantumBirkhoffMSS


