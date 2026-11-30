-- Prove2me | Definitions.hex_7e.hex_08.Def_QMatVecLB_CO2_Core
-- name    : QMatVecLB_CO2_Core
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T19:39:28.010243+00:00
-- url     : https://prove2.me/theorems/7e08c902-9599-51d9-aba1-29718149b047
-- title:
--   Witness, hard instances and amplification vocabulary for the n/log n lower bound
-- statement:
--   Shared vocabulary for a self-contained proof of the $\Omega(n/\log n)$ quantum query lower bound for convex optimization (Corollary 6.9 of Childs, *Quantum lower bounds for convex optimization and real matrix-vector query problems*).
--
--   1. **Gaussian matrix measure.** $\gamma_n$ (`gaussMat n`) is the law of an $n\times n$ real matrix $A$ with independent $N(0,1)$ entries.
--
--   2. **Laguerre functional and witness.** For a real polynomial $p(X)=\sum_m p_mX^m$ put $L(p)=\sum_m m!\,p_m=\int_0^\infty p(t)e^{-t}\,dt$ (`lagL`). The dual witness is
--   $$q(A)=(-1)^n L\big(\chi_{A^{\mathsf T}A}\big)=\int_0^\infty \det(A^{\mathsf T}A-tI)\,e^{-t}\,dt,$$
--   where $\chi_M$ is the characteristic polynomial (`witness`). It equals $\det(A)^2$ plus terms of lower degree and agrees with $e^{\|A\|^2/2}\det(\partial_A)^2 e^{-\|A\|^2/2}$ (equation (56) of the source).
--
--   3. **Hard instances.** $f_A(x)=\frac{\alpha}{2}\|A^{\mathsf T}x\|^2+\beta x_0$ (`hardF`), with $\alpha=1/(4n^2)$ (`hardAlpha`) and $\beta=1/(8n^{14})$ (`hardBeta`). Its minimizer satisfies $x^\star=-(\beta/\alpha)(AA^{\mathsf T})^{-1}e_0$.
--
--   4. **Decoded statistic.** $V(A)=((AA^{\mathsf T})^{-1})_{00}$ (`invCorner`). The bounded decision function is $\Psi(V)=e^{-1/(2V)}$ for $V>0$ and $\Psi(V)=0$ otherwise (`decPsi`).
--
--   5. **Amplification.** `medianVal` is a median of finitely many reals: the least entry $x$ with more than half of the entries $\le x$. For an outcome law $p$ and decoded values $v$, `ampStat r p v` is the expectation of $\Psi(\mathrm{median}(v(z_1),\dots,v(z_r)))$ over $r$ independent draws $z_l\sim p$.
--
--   6. **Good matrices.** `goodSet n` is the set of matrices with $\|A\|_F^2\le 2n^2$ and $\|y\|^2\le n^{12}\|A^{\mathsf T}y\|^2$ for all $y$.
--
--   7. **Outcome law.** `outProb alg A z` is the Born probability $\|U_tO_{f_A}\cdots U_1O_{f_A}U_0\psi_0\|_z^2$ of basis outcome $z$ when the algorithm runs with the function oracle of $f_A$ restricted to the unit ball.
--
--   **Formalization Note** Indices are 0-based (`x 0`, `(A Aᵀ)⁻¹ 0 0`), and `[NeZero n]` is assumed where index $0$ is used.
-- source:
--   Childs, Quantum lower bounds for convex optimization and real matrix-vector query problems (STOC 2027 submission 252), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/252.pdf, Section 5 eq. (56) (witness q), Section 6 Corollary 6.9 (hard family f = (1/10n)(x^T M x/2 + n^{-14} x_1)), Theorem 6.6 (boosting)

import Mathlib
import Definitions.hex_4b.hex_4d.Def_QMatVecLB_ConvexOpt_Optimization

noncomputable section

namespace QMatVecLB.CO2
open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt
open scoped BigOperators Matrix

/-- The standard Gaussian measure on real n×n matrices: iid N(0,1) entries (row by row). -/
def gaussMat (n : ℕ) : Measure (RMat n) :=
  Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => gaussianReal 0 1))

instance gaussMat_isProb (n : ℕ) : IsProbabilityMeasure (gaussMat n) := by
  have h1 : IsProbabilityMeasure (Measure.pi fun _ : Fin n => gaussianReal 0 1) := inferInstance
  have h2 : IsProbabilityMeasure
      (Measure.pi fun _ : Fin n => (Measure.pi fun _ : Fin n => gaussianReal 0 1)) := inferInstance
  exact h2

/-- The Laguerre functional L(p) = Σ_m m! · p_m (that is, ∫_0^∞ p(t) e^{-t} dt). -/
def lagL (p : Polynomial ℝ) : ℝ := p.sum (fun m a => (m.factorial : ℝ) * a)

/-- The dual witness q(A) = (-1)^n L(charpoly(AᵀA)) = ∫_0^∞ det(AᵀA - t) e^{-t} dt. -/
def witness {n : ℕ} (A : RMat n) : ℝ := (-1 : ℝ) ^ n * lagL (Aᵀ * A).charpoly

/-- Hard quadratic f_A(x) = α/2 |Aᵀx|² + β x₀. -/
def hardF {n : ℕ} [NeZero n] (α β : ℝ) (A : RMat n) (x : RVec n) : ℝ :=
  α / 2 * ∑ j, (∑ i, A i j * x i) ^ 2 + β * x 0

def hardAlpha (n : ℕ) : ℝ := 1 / (4 * (n : ℝ) ^ 2)
def hardBeta (n : ℕ) : ℝ := 1 / (8 * (n : ℝ) ^ 14)

/-- V(A) = ((A Aᵀ)⁻¹)₀₀ = |A⁻¹ e₀|². -/
def invCorner {n : ℕ} [NeZero n] (A : RMat n) : ℝ := (A * Aᵀ)⁻¹ 0 0

/-- Smooth bounded decision function Ψ(V) = exp(-1/(2V)) for V > 0, and 0 otherwise. -/
def decPsi (V : ℝ) : ℝ := if 0 < V then Real.exp (-(1 / (2 * V))) else 0

/-- A median: the least entry exceeded-or-equalled by more than half of the entries. -/
def medianVal {r : ℕ} (v : Fin r → ℝ) : ℝ :=
  sInf {x | ∃ k, v k = x ∧ r < 2 * (Finset.univ.filter (fun l => v l ≤ x)).card}

/-- Expected decision of r independent runs with outcome law p, decoded values val. -/
def ampStat {Z : Type*} [Fintype Z] (r : ℕ) (p val : Z → ℝ) : ℝ :=
  ∑ z : Fin r → Z, (∏ l, p (z l)) * decPsi (medianVal (fun l => val (z l)))

/-- Good matrices: bounded Frobenius norm and σ_min(Aᵀ) ≥ n^{-6}. -/
def goodSet (n : ℕ) : Set (RMat n) :=
  {A | ∑ i, ∑ j, A i j ^ 2 ≤ 2 * (n : ℝ) ^ 2 ∧
       ∀ y : Fin n → ℝ, ∑ i, y i ^ 2 ≤ (n : ℝ) ^ 12 * ∑ j, (∑ i, A i j * y i) ^ 2}

/-- Born probability of basis outcome z when the algorithm queries the hard instance f_A. -/
def outProb {n k : ℕ} [NeZero n] {W : Type} [Fintype W] {t : ℕ} {Y : Type}
    (alg : QueryAlg (FunQuery n k) W Y t) (A : RMat n) (z : FunQuery n k × W) : ℝ :=
  ‖alg.circuit.evolve (funPhase (unitBall n) (hardF (hardAlpha n) (hardBeta n) A))
      alg.initial z‖ ^ 2

end QMatVecLB.CO2
end


