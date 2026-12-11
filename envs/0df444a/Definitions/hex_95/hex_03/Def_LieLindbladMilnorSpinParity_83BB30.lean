-- Prove2me | Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30
-- name    : LieLindbladMilnorSpinParity_83BB30
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T08:06:11.41828+00:00
-- url     : https://prove2.me/theorems/95039a60-7d24-5c43-a88a-15339add6e53
-- title:
--   Core Lean 4 Definitions for Exact Complete Bakry-Emery Curvature of Compact Lie-Algebra Lindbladians: The Quantum Milnor Law, Spin-Parity Boson-Ferm
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Complete Bakry-Emery Curvature of Compact Lie-Algebra Lindbladians: The Quantum Milnor Law, Spin-Parity Boson-Fermion Dichotomy on Berger Spheres, Qubit Symmetric-Cubic Law, All-N su(N) Cartan-Free Survival, and the j >= 3/2 Entanglement-Gap Threshold** (`ARR-2026-7E41QKWH3P83BB30`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/LieLindbladMilnorSpinParity.lean` ([AIRR.SCIENCE record `ARR-2026-7E41QKWH3P83BB30`](https://airr.science/papers/ARR-2026-7E41QKWH3P83BB30/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Complete Bakry-Emery Curvature of Compact Lie-Algebra Lindbladians: The Quantum Milnor Law, Spin-Parity Boson-Fermion Dichotomy on Berger Spheres, Qubit S", AIRR.SCIENCE record ARR-2026-7E41QKWH3P83BB30, https://airr.science/papers/ARR-2026-7E41QKWH3P83BB30/ — lean/LieLindbladMilnorSpinParity.lean (definitions)

/-
  LieLindbladMilnorSpinParity.lean
  Standalone zero-Mathlib (Init-only) Lean 4.36.0 formalization for Cycle 14
  (ARR-2026-7E41QKWH3P83BB30 v1):
  "Exact Complete Bakry-Emery Curvature of Compact Lie-Algebra Lindbladians:
   The Quantum Milnor Law, Spin-Parity Boson-Fermion Dichotomy on Berger Spheres,
   Qubit Symmetric-Cubic Law, All-N su(N) Cartan-Free Survival, and the j >= 3/2
   Entanglement-Gap Threshold"

  Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
  Compiled with: lean -DwarningAsError=true lean/LieLindbladMilnorSpinParity.lean
  16 substantive all-parameter algebraic/polynomial/SOS core theorems.
  Zero external dependencies, zero sorry, zero native_decide, zero custom axioms.
-/

namespace LieLindbladMilnorSpinParity

/-! ## Section 1: Quantum Milnor Law & Boson-Fermion Spin-Parity Dichotomy on Berger Spheres -/

/-- Homogeneous cleared-denominator universal Casimir-Milnor quadratic `Q_CM(d, lam, p, q)`
    evaluated at rational curvature `kappa = p / q` (scaled by `q^2`, positive leading `p^2` coeff):
    `(2*lam*p - q)*((2*lam*p - (2*lam - 1)*q)*(2*lam^2 + 1) - 2*(d^2 - 2)*lam^3*q)
      - 2*lam^2*q*(2*lam*p - (2*lam - 1)*q)`. -/
def casimirMilnorHom (d lam p q : Int) : Int :=
  (2 * lam * p - q) * ((2 * lam * p - (2 * lam - 1) * q) * (2 * lam * lam + 1) - 2 * (d * d - 2) * lam * lam * lam * q)
    - 2 * lam * lam * q * (2 * lam * p - (2 * lam - 1) * q)

/-- Integer-`k` specialization `q = 1`: `casimirMilnorPoly d lam k = -casimirMilnorHom d lam k 1`. -/
def casimirMilnorPoly (d lam k : Int) : Int :=
  -casimirMilnorHom d lam k 1

/-! ## Section 2: Exact Symmetric-Cubic Curvature Law for the Anisotropic Qubit `j = 1/2` -/

/-- The pure symmetric cubic `P(w1, w2, w3, k)` in elementary symmetric polynomials `(e1, e2, e3)`. -/
def qubitCubic (w1 w2 w3 k : Int) : Int :=
  let e1 := w1 + w2 + w3
  let e2 := w1 * w2 + w2 * w3 + w3 * w1
  let e3 := w1 * w2 * w3
  2 * e3 * k * k * k - (e2 * e2 + 2 * e1 * e3) * k * k + (e1 * e2 * e2 + 3 * e2 * e3) * k - e2 * e2 * e2

/-- Homogeneous form `q^3 * P(w1, w2, w3, p/q)` for rational roots `k = p / q`. -/
def qubitCubicHom (w1 w2 w3 p q : Int) : Int :=
  let e1 := w1 + w2 + w3
  let e2 := w1 * w2 + w2 * w3 + w3 * w1
  let e3 := w1 * w2 * w3
  2 * e3 * p * p * p - (e2 * e2 + 2 * e1 * e3) * p * p * q
    + (e1 * e2 * e2 + 3 * e2 * e3) * p * q * q - e2 * e2 * e2 * q * q * q

/-! ## Section 3: All-`N` Fundamental `su(N)` Isotropic & Cartan-Free Sub-Riemannian Survival -/

/-! ## Section 4: Sharp `j >= 3/2` Entanglement-Gap Threshold for Isotropic `su(2)` Casimir -/

/-- Exact 5-level rational ladder vector `(c0, c1, c2, c3, c4)` in the basis `{f_0, f_1, f_2, f_3, f_4}`
    (`f_k = J_-^k |j>`, `n = 2*j >= 3`). -/
structure Vec5 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int

def vZero : Vec5 := ⟨0, 0, 0, 0, 0⟩
def vAdd (u w : Vec5) : Vec5 := ⟨u.c0 + w.c0, u.c1 + w.c1, u.c2 + w.c2, u.c3 + w.c3, u.c4 + w.c4⟩
def vSub (u w : Vec5) : Vec5 := ⟨u.c0 - w.c0, u.c1 - w.c1, u.c2 - w.c2, u.c3 - w.c3, u.c4 - w.c4⟩

def ladderJp (n : Int) (v : Vec5) : Vec5 :=
  ⟨1 * n * v.c1, 2 * (n - 1) * v.c2, 3 * (n - 2) * v.c3, 4 * (n - 3) * v.c4, 0⟩

def ladderJm (v : Vec5) : Vec5 :=
  ⟨0, v.c0, v.c1, v.c2, v.c3⟩

def ladderTwoJ3 (n : Int) (v : Vec5) : Vec5 :=
  ⟨n * v.c0, (n - 2) * v.c1, (n - 4) * v.c2, (n - 6) * v.c3, (n - 8) * v.c4⟩

def applyX0 (v : Vec5) : Vec5 := ⟨-v.c3, 0, 0, 0, 0⟩
def applyX1 (v : Vec5) : Vec5 := ⟨5 * v.c1, 8 * v.c2, 0, 0, 0⟩
def v0 : Vec5 := ⟨1, 0, 0, 0, 0⟩
def v1 : Vec5 := ⟨0, 0, 1, 0, 0⟩

def comm1 (O : Vec5 → Vec5) (X : Vec5 → Vec5) (v : Vec5) : Vec5 :=
  vSub (O (X v)) (X (O v))

def comm2 (Oa Ob : Vec5 → Vec5) (X : Vec5 → Vec5) (v : Vec5) : Vec5 :=
  vSub (Oa (comm1 Ob X v)) (comm1 Ob X (Oa v))

-- Scaled operators: `O_1 = 2*J_1 = J_+ + J_-`, `O_2 = 2*i*J_2 = J_+ - J_-`, `O_3 = 2*J_3`.
def O1 (n : Int) (v : Vec5) : Vec5 := vAdd (ladderJp n v) (ladderJm v)
def O2 (n : Int) (v : Vec5) : Vec5 := vSub (ladderJp n v) (ladderJm v)
def O3 (n : Int) (v : Vec5) : Vec5 := ladderTwoJ3 n v

def firstDerivO1 (O : Vec5 → Vec5) : Vec5 :=
  vAdd (comm1 O applyX0 v1) (comm1 O applyX1 v0)

def symHessO1 (Oa Ob : Vec5 → Vec5) : Vec5 :=
  vAdd
    (vAdd (comm2 Oa Ob applyX0 v1) (comm2 Ob Oa applyX0 v1))
    (vAdd (comm2 Oa Ob applyX1 v0) (comm2 Ob Oa applyX1 v0))

end LieLindbladMilnorSpinParity


