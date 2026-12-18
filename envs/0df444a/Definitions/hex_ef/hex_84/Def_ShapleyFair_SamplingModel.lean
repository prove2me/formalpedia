-- Prove2me | Definitions.hex_ef.hex_84.Def_ShapleyFair_SamplingModel
-- name    : ShapleyFair_SamplingModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:23.280484+00:00
-- url     : https://prove2.me/theorems/ef842b78-b108-5a90-84d0-08cf4c849ee5
-- title:
--   Appendix A sampling estimator and convex program
-- statement:
--   The sample count is the ceiling of $9n^2(\ln(2n)-\ln\delta)/(2\epsilon^2)$. A sample is a tuple of independent uniform permutations, and $\widetilde\phi_i$ is the average marginal contribution on the shared tuple. Finite uniform probability is cardinality divided by sample-space cardinality. The convex program requires exact feasibility and $v_i(x_i)\ge\lambda\widetilde\phi_i$, and optimality maximizes $\lambda$. Running times are counted in the unit-cost oracle model of Appendix A: one step per welfare query $f(S)$, per solution of program (6), per permutation entry and per real arithmetic operation; `estimatorCost` and `samplingAlgorithmCost` count the steps of the estimator and of the Theorem 3.8 algorithm.
-- source:
--   arXiv:2606.16743v1, program (6) and Appendix A, pp. 14, 23-24

import Definitions.hex_06.hex_4c.Def_ShapleyFair_ConcaveModel

noncomputable section

open scoped BigOperators

namespace ShapleyFair

/-- The ceiling of Appendix A's printed real sample count. -/
def sampleCount (n : ℕ) (ε δ : ℝ) : ℕ :=
  Nat.ceil (9 * (n : ℝ) ^ 2 * (Real.log (2 * n) - Real.log δ) / (2 * ε ^ 2))

abbrev SampleSpace (n T : ℕ) := Fin T → Equiv.Perm (Fin n)

def sampleEstimate {n m T : ℕ} (I : Instance n m) (ω : SampleSpace n T)
    (i : Fin n) : ℝ :=
  (∑ t, marginalContribution I (ω t) i) / (T : ℝ)

/-- Probability under the finite uniform law. Function-space uniformity is the product of the
independent uniform laws of the `T` coordinates. -/
def uniformProbability {Ω : Type*} [Fintype Ω] (E : Set Ω) : ℝ := by
  classical
  exact ((Finset.univ.filter fun ω => ω ∈ E).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Feasibility for program (6). `Feasible` contains nonnegativity and exact market clearing. -/
def IsCPFeasible {n m : ℕ} (I : Instance n m) (φtilde : Fin n → ℝ)
    (x : Allocation n m) (ell : ℝ) : Prop :=
  Feasible x ∧ ∀ i, I.value i (x i) ≥ ell * φtilde i

def IsCPOptimal {n m : ℕ} (I : Instance n m) (φtilde : Fin n → ℝ)
    (x : Allocation n m) (ell : ℝ) : Prop :=
  IsCPFeasible I φtilde x ell ∧
    ∀ y r, IsCPFeasible I φtilde y r → r ≤ ell

/-! ### Running time in the unit-cost oracle model of Appendix A

Appendix A (p. 23) assumes that for every coalition the welfare-maximizing allocation, hence
`f(S)`, is computable in polynomial time "e.g., by solving a convex program"; Section 3.4 (p. 14)
says program (6) is solved "efficiently using standard convex optimization techniques". The
source gives no machine model, so running times are counted in the unit-cost model these
sentences describe: one welfare-oracle query `f(S)`, one solution of program (6), one uniform
random permutation entry and one real arithmetic operation or comparison each cost one step. -/

/-- Steps of the Appendix A estimator with `T` samples: for each sample, `n` steps to draw the
permutation; for each agent, `n` comparisons to form its predecessor set, two oracle queries
`f(S ∪ {i})`, `f(S)`, one subtraction and one addition; finally one division per agent. -/
def estimatorCost (n T : ℕ) : ℕ :=
  T * (n + n * (n + 4)) + n

/-- Steps of the Theorem 3.8 algorithm: the Appendix A estimator followed by one solution of
program (6). -/
def samplingAlgorithmCost (n T : ℕ) : ℕ :=
  estimatorCost n T + 1

end ShapleyFair


