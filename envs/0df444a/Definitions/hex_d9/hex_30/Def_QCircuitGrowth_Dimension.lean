-- Prove2me | Definitions.hex_d9.hex_30.Def_QCircuitGrowth_Dimension
-- name    : QCircuitGrowth_Dimension
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:12.113556+00:00
-- url     : https://prove2.me/theorems/d9307685-6e0e-5979-b9ec-4590f202b0d3
-- title:
--   Zariski closure in $SU(2^n)$ and the dimensions $d^B(k)$, $d(s)$, $\dim SU(2^n)$
-- statement:
--   Regard $SU(2^n)$ as a real affine variety in $\mathbb R^{2^{2n+1}}$ through the real and imaginary parts of the $4^n$ matrix entries. For a set $A$ of $n$-qubit matrices let $I(A)$ be the ideal of real polynomials in these $2^{2n+1}$ coordinates that vanish on $A$.
--
--   1. The **Zariski closure** $\overline{A}$ of $A$ in $SU(2^n)$ is the set of $g\in SU(2^n)$ at which every polynomial of $I(A)$ vanishes.
--   2. The **dimension** of $A$ is the Krull dimension of the ring of polynomial functions on $A$,
--   $$\dim A=\dim_{\mathrm{Krull}}\ \mathbb R[X]/I(A),$$
--   which for a semialgebraic set is its (semialgebraic) dimension and equals the dimension of its Zariski closure; $\dim\emptyset=-\infty$.
--   3. $d^B(k)=\dim U^B(k)$, $d(s)=\dim U(s)$, and $\dim SU(2^n)$ is the same notion applied to $SU(2^n)$.
--
--   The module also defines the $32m$ real coordinates of a point of $SU(4)^m$ (real and imaginary parts of the entries of the $m$ matrices), the coordinates in which "a polynomial on $SU(4)^m$" is written.
--
--   **Formalization Note** Dimensions take values in `WithBot ℕ∞` (Mathlib's `ringKrullDim`). Because $I(A)=I(\overline A)$, the definition gives the dimension of the Zariski closure directly, matching the paper's remark citing Bochnak–Coste–Roy [5].
-- source:
--   Zhi Li, Short Proofs of Linear Growth of Quantum Circuit Complexity, arXiv:2205.05668v1, Section II p. 1 (dimension d^B(k), Zariski closure, K), Section III p. 2 (d(s)), Eq. (8) p. 2 (dim SU(2^n))

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates

/-!
# Zariski closure and dimension on `SU(2^n)`; real coordinates on `SU(4)^m`

Zhi Li, *Short Proofs of Linear Growth of Quantum Circuit Complexity*, arXiv:2205.05668v1,
Section II (p. 1) and Section III (pp. 1–2).

`SU(2^n)` is regarded as a real affine variety in `ℝ^{2^{2n+1}}`: a matrix is identified with the
real and imaginary parts of its `4^n` entries (`realCoord`). For a set `A` of `n`-qubit matrices:

* `zariskiClosure A` is the set of points of `SU(2^n)` at which every real polynomial vanishing on
  `A` vanishes (the closure of `A` in the Zariski topology of `SU(2^n)`);
* `dimSet A` is the Krull dimension of the ring `ℝ[X] / I(A)` of polynomial functions on `A`, where
  `I(A)` is the ideal of real polynomials vanishing on `A`. For a semialgebraic set this is its
  dimension (Bochnak–Coste–Roy, *Real Algebraic Geometry*, Def. 2.8.1), and it equals the dimension
  of the Zariski closure of `A` (`I(A) = I(closure A)`); it is `⊥` for `A = ∅`.

`d^B(k) = dimSet (U^B(k))`, `d(s) = dimSet (U(s))`, and `dim SU(2^n) = dimSet (SU(2^n))`.

For Section II, `configCoord` gives the `32 m` real coordinates of a point of `SU(4)^m`.
-/

namespace QCircuitGrowth

/-- Real coordinates of an `n`-qubit matrix: `(a, b, false) ↦ Re M_{ab}`, `(a, b, true) ↦ Im M_{ab}`
(a point of `ℝ^{2·4^n} = ℝ^{2^{2n+1}}`). -/
noncomputable def realCoord {n : ℕ} (M : MatN n) : Qubits n × Qubits n × Bool → ℝ :=
  fun c => if c.2.2 then (M c.1 c.2.1).im else (M c.1 c.2.1).re

/-- The ideal `I(A)` of real polynomials in the real coordinates that vanish on `A`. -/
noncomputable def vanishing {n : ℕ} (A : Set (MatN n)) :
    Ideal (MvPolynomial (Qubits n × Qubits n × Bool) ℝ) :=
  MvPolynomial.vanishingIdeal ℝ (realCoord '' A)

/-- The Zariski closure of `A` in `SU(2^n)` (regarded as an affine variety in `ℝ^{2^{2n+1}}`): the
points of `SU(2^n)` at which every real polynomial vanishing on `A` vanishes. -/
def zariskiClosure {n : ℕ} (A : Set (MatN n)) : Set (MatN n) :=
  {g | g ∈ SUset n ∧ ∀ p ∈ vanishing A, MvPolynomial.eval (realCoord g) p = 0}

/-- The (semialgebraic = algebraic) dimension of a set `A` of `n`-qubit matrices: the Krull
dimension of the ring `ℝ[X]/I(A)` of real polynomial functions on `A` (`⊥` iff `A = ∅`). -/
noncomputable def dimSet {n : ℕ} (A : Set (MatN n)) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial (Qubits n × Qubits n × Bool) ℝ ⧸ vanishing A)

/-- `d^B(k)`: the dimension of `U^B(k)`. -/
noncomputable def dimB {n : ℕ} (B : Architecture n) (k : ℕ) : WithBot ℕ∞ := dimSet (UB B k)

/-- `d(s)`: the dimension of `U(s)`. -/
noncomputable def dimU (n s : ℕ) : WithBot ℕ∞ := dimSet (U n s)

/-- Real coordinates of a point `x ∈ SU(4)^m`: `(t, a, b, false) ↦ Re (x_t)_{ab}`,
`(t, a, b, true) ↦ Im (x_t)_{ab}` (a point of `ℝ^{32 m}`). -/
noncomputable def configCoord {m : ℕ} (x : Config m) : Fin m × Fin 4 × Fin 4 × Bool → ℝ :=
  fun c => if c.2.2.2 then ((x c.1 : Matrix (Fin 4) (Fin 4) ℂ) c.2.1 c.2.2.1).im
    else ((x c.1 : Matrix (Fin 4) (Fin 4) ℂ) c.2.1 c.2.2.1).re

end QCircuitGrowth


