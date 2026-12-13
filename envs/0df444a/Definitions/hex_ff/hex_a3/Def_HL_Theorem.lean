-- Prove2me | Definitions.hex_ff.hex_a3.Def_HL_Theorem
-- name    : HL_Theorem
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:26:57.529687+00:00
-- url     : https://prove2.me/theorems/ffa3d81a-f746-59f6-ba25-fffbf246626f
-- title:
--   Subgraph counts and their average class probabilities
-- statement:
--   For a probability space $(\Omega, \mu)$ and a classification $\mathrm{cls}(\omega, K)$ of the $k$-subsets $K$ of a finite node set $V$ defines the count $H_u(\omega)$ of $k$-subsets in class $u$ (`H`), the probabilities $P_K(u)$ and $P_{K,L}(u, v)$ (`P`, `P2`), the average $\bar p(u) = \binom gk^{-1}\sum_K P_K(u)$ (`pbar`), and the average $\bar p_j(u, v)$ of $P_{K,L}(u,v)$ over the $\binom gk\binom{g-k}{k-j}\binom kj$ pairs with $j$ common nodes (`pbarj`, Wasserman–Faust (14.16)).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/HollandLeinhardt/HollandLeinhardt/Theorem.lean

import Mathlib
import Definitions.hex_65.hex_b9.Def_HL_Counting

open Finset MeasureTheory ProbabilityTheory

namespace HollandLeinhardt

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

open Classical in
/-- `H_u`: the number of `k`-subgraphs whose isomorphism class is `u`. -/
noncomputable def H (u : ι) (ω : Ω) : ℝ := #{K ∈ subsets V k | cls ω K = u}

/-- `P_K(u)`: the probability that the subgraph on `K` is in class `u`. -/
noncomputable def P (K : Finset V) (u : ι) : ℝ := μ.real {ω | cls ω K = u}

/-- `P_{K,L}(u,v)`: the probability that `K` is in class `u` and `L` in class `v`. -/
noncomputable def P2 (K L : Finset V) (u v : ι) : ℝ := μ.real {ω | cls ω K = u ∧ cls ω L = v}

/-- `p̄(u)`: the average over all `k`-subgraphs of the probability of class `u`. -/
noncomputable def pbar (u : ι) : ℝ :=
  (∑ K ∈ subsets V k, P μ cls K u) / (Fintype.card V).choose k

/-- `p̄_j(u,v)` (14.16): the average over all pairs of `k`-subgraphs with `j` common nodes of the
probability that the first is in class `u` and the second in class `v`. -/
noncomputable def pbarj (j : ℕ) (u v : ι) : ℝ :=
  (∑ p ∈ pairsWith V k j, P2 μ cls p.1 p.2 u v) /
    ((Fintype.card V).choose k * (Fintype.card V - k).choose (k - j) * k.choose j)

section Indicators

variable {μ k cls}
variable (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u})
include hcls

end Indicators

end HollandLeinhardt


