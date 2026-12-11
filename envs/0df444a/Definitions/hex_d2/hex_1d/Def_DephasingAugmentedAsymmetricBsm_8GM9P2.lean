-- Prove2me | Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2
-- name    : DephasingAugmentedAsymmetricBsm_8GM9P2
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T19:59:55.819005+00:00
-- url     : https://prove2.me/theorems/d21ddda6-1d09-51b7-b70f-ac15cb70b931
-- title:
--   Core Lean 4 Definitions for The Dephasing-Augmented Asymmetric Quantum Bochner-Sherman-Morrison Master Equation: Exact Curvature of Generalized Depo
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **The Dephasing-Augmented Asymmetric Quantum Bochner-Sherman-Morrison Master Equation: Exact Curvature of Generalized Depolarizing Semigroups, the Thermal Qubit Anti-Zeno Dip, Quantum-to-Classical Zeno Interpolation, and W(B_3)-Selective Healing on the W(F_4) RG Bridge** (`ARR-2026-6S8P655C6N8GM9P2`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/DephasingAugmentedAsymmetricBsm.lean` ([AIRR.SCIENCE record `ARR-2026-6S8P655C6N8GM9P2`](https://airr.science/papers/ARR-2026-6S8P655C6N8GM9P2/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Dephasing-Augmented Asymmetric Quantum Bochner-Sherman-Morrison Master Equation: Exact Curvature of Generalized Depolarizing Semigroups, the Thermal Qubit A", AIRR.SCIENCE record ARR-2026-6S8P655C6N8GM9P2, https://airr.science/papers/ARR-2026-6S8P655C6N8GM9P2/ — lean/DephasingAugmentedAsymmetricBsm.lean (definitions)

/-!
# Cycle 25 (`ARR-2026-6S8P655C6N8GM9P2`): The Dephasing-Augmented Asymmetric Quantum BSM Master Equation

Standalone zero-Mathlib (`Init`-only) Lean 4.36.0 formalization of 26 core algebraic,
spectral, matrix-level (`Mat2`), and sign-dichotomy theorems for:
  1. Universal Dephasing-Augmented Asymmetric Quantum BSM (gamma-ABSM) Master Equation &
     Quantum-to-Classical Zeno Interpolation Law (`thm01`--`thm04`),
  2. Exact Universal Complete Curvature `k_BE^cb(L_sigma) = 1/2 + 1/Tr(sigma^{-1})`,
     Entangled Witness Saturation, Tracial Optimality, and Strict Three-Level
     Ancilla-Drop Hierarchy `k_cb < k_{d=1} < k_cl` (`thm05`--`thm09`),
  3. The Thermal Qubit Anti-Zeno Dephasing-Dip Paradox on `L_{K_2(pi; gamma)}`
     (exact recrossing `gamma_0(p) = 2p - 1`, unconditional positivity `k_cb > 0`,
     AM-GM `sqrt(2/3 * (1-p))` low-temperature collapse) & Universal Hierarchical
     Healing of `L_{K_N(pi; gamma)}` (`thm10`--`thm15`),
  4. Uniform `O(1)` Minimal Dephasing Healing of Secularized Thermal Hypercubes
     `L_{Q_n}(a, b; gamma)` across all Hamming weights `0 <= k <= n` & Chiral
     Cycle Flatness Rigidity for `n >= 5` (`thm16`--`thm20`),
  5. `W(B_3)`-Symmetry-Protected Selective Dephasing Healing on the Self-Dual
     `W(F_4)` RG Bridge `G_RG(F_4; al, be; gamma)`: Classical Positivity Equivalence
     `k_cl > 0 <-> P_vec(al, be) > 0`, Exact `Q_triv(be, al; th)` Determinant, and
     Tricritical Healing Threshold Certification (`thm21`--`thm26`).

Zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`, `-DwarningAsError=true`.
-/

namespace DephasingAugmentedBsm

/-- Minimal exact 2x2 symmetric integer matrix storing `a11`, `a22`, and exact squared
    off-diagonal `a12sq = a12^2`. -/
structure Mat2 where
  a11 : Int
  a12sq : Int
  a22 : Int

def Mat2.tr (M : Mat2) : Int := M.a11 + M.a22
def Mat2.det (M : Mat2) : Int := M.a11 * M.a22 - M.a12sq

/-! ## Section 1: Universal gamma-ABSM Master Equation & Zeno Classical Limit -/

/-! ## Section 2: Exact Complete Curvature & Strict Ancilla-Drop Hierarchy of L_sigma -/

/-! ## Section 3: Thermal Qubit Anti-Zeno Dephasing-Dip Paradox & K_N Hierarchical Healing -/

/-- Exact cleared secular polynomial `det_q(p, g, kap) = 16 * det(A^(0) - kap*G^(0)) / (p - 1)`
    for the thermal qubit `L_{K_2(pi; g)}` with `pi = (p, 1-p)`, `D_{01} = g/2`. -/
def qubitSecular (p g kap : Int) : Int :=
  2 * g ^ 2 * kap - 2 * g ^ 2 * p - g ^ 2
  - 4 * g * kap ^ 2 + 6 * g * kap + 4 * g * p ^ 2 - 2 * g * p - 2 * g
  - 4 * kap * p ^ 2 + 4 * kap * p + 2 * p ^ 2 - 2 * p

/-- Homogenized secular polynomial `qubitSecularHom(P, G, K, D) = D^3 * qubitSecular(P/D, G/D, K/D)`. -/
def qubitSecularHom (P G K D : Int) : Int :=
  2 * G ^ 2 * K - 2 * G ^ 2 * P - G ^ 2 * D
  - 4 * G * K ^ 2 + 6 * G * K * D + 4 * G * P ^ 2 - 2 * G * P * D - 2 * G * D ^ 2
  - 4 * K * P ^ 2 + 4 * K * P * D + 2 * P ^ 2 * D - 2 * P * D ^ 2

/-! ## Section 4: Secularized Thermal Hypercubes L_{Q_n}(a, b; g) & Chiral Cycle Rigidity -/

/-- Exact cleared ground-state Cartan healing quadratic for `L_{Q_n}(a, b; g)` (`N2 = 2^n >= 8`):
    `qnCartanQuad N2 n a b g = (N2 + 2)*(a + 3b)*g^2 + 2*N2*n*a*(a + 3b)*g - n*a*b*((N2 - 4)*b - N2*a)`. -/
def qnCartanQuad (N2 n a b g : Int) : Int :=
  (N2 + 2) * (a + 3 * b) * g ^ 2
  + 2 * N2 * n * a * (a + 3 * b) * g
  - n * a * b * ((N2 - 4) * b - N2 * a)

/-! ## Section 5: W(B_3)-Symmetry-Protected Selective Dephasing Healing on W(F_4) RG Bridge -/

/-- Exact cleared numerator of `det(Q_triv^cl(be, al))` on the short shell `w_S` of `G_RG(F_4; al, be)`
    in the classical Zeno limit `g -> infinity` (`theta = 0`):
    `det(Q_triv^cl(be, al)) = wf4TrivClDetNum(al, be) / (4*(al*be + 1))`. -/
def wf4TrivClDetNum (al be : Int) : Int :=
  -12 * al ^ 3 * be ^ 2 + 36 * al ^ 2 * be ^ 3 + 84 * al ^ 2 * be ^ 2
  + 49 * al ^ 2 * be + 36 * al * be ^ 3 + 93 * al * be ^ 2
  + 108 * al * be + 63 * al + 36 * be ^ 2 + 21 * be

/-- Homogenized `wf4TrivClDetNum(alN/D, beN/D) * D^5`. -/
def wf4TrivClDetHom (alN beN D : Int) : Int :=
  -12 * alN ^ 3 * beN ^ 2 + 36 * alN ^ 2 * beN ^ 3 + 84 * alN ^ 2 * beN ^ 2 * D
  + 49 * alN ^ 2 * beN * D ^ 2 + 36 * alN * beN ^ 3 * D + 93 * alN * beN ^ 2 * D ^ 2
  + 108 * alN * beN * D ^ 3 + 63 * alN * D ^ 4 + 36 * beN ^ 2 * D ^ 3 + 21 * beN * D ^ 4

/-- Homogenized trace numerator `4*(al*be+1)*Tr(Q_triv^cl(be, al)) * D^4` for rational `(alN/D, beN/D)`. -/
def wf4TrivClTrHom (alN beN D : Int) : Int :=
  12 * alN ^ 2 * beN ^ 2 + 28 * alN ^ 2 * beN * D + 24 * alN * beN ^ 2 * D
  + 31 * alN * beN * D ^ 2 + 36 * alN * D ^ 3 + 24 * beN * D ^ 3 + 7 * D ^ 4

/-- Exact quantum penalty coefficient `wf4TrivThCoeff(al, be)` multiplying `-th` in
    `4*(al*be+1)*det(Q_triv(be, al; th)) = wf4TrivClDetNum(al, be) - th * wf4TrivThCoeff(al, be)`. -/
def wf4TrivThCoeff (al be : Int) : Int :=
  144 * al ^ 4 * be ^ 3 + 144 * al ^ 3 * be ^ 3 + 564 * al ^ 3 * be ^ 2
  + 144 * al ^ 2 * be ^ 2 + 428 * al ^ 2 * be + 24 * al * be ^ 2 + 72 * al + 24 * be

end DephasingAugmentedBsm


