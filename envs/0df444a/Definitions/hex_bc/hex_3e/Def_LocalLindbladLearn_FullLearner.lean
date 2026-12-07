-- Prove2me | Definitions.hex_bc.hex_3e.Def_LocalLindbladLearn_FullLearner
-- name    : LocalLindbladLearn_FullLearner
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:49.766025+00:00
-- url     : https://prove2.me/theorems/bc3e2764-7fb5-58d3-8ac0-e6f0769a4105
-- title:
--   The learner of Theorem 3.11
-- statement:
--   The learner in the proof of Theorem 3.11 (p. 34): given $n,k,\Lambda,\varepsilon,\delta$, a degree input $D$ (the dissipative site degree or an upper bound on it) and the constant $C$ of Algorithm 1, run Algorithm 1 with PTM accuracy $\eta=\varepsilon/K_{\mathrm{rec}}$ (so $q=\lceil\log_2(2k\Lambda/\eta)\rceil$ and $N$ is computed with $\eta$), then Algorithm 2 if $K_{\mathrm{den}}\le K_{\mathrm{deg}}$ and Algorithm 3 otherwise. The module defines its estimates $\hat h_a=\frac i2(\hat\chi_{a0}-\hat\chi_{0a})$ and $\hat\gamma_{bc}=\hat\chi_{bc}$ as functions of the data set of the Algorithm 1 run, and its classical operation count (Algorithm 1 plus the selected recovery algorithm).
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, proof of Theorem 3.11, p. 34 (PDF 36)

import Mathlib
import Definitions.hex_2a.hex_29.Def_LocalLindbladLearn_Algorithm1
import Definitions.hex_b0.hex_4e.Def_LocalLindbladLearn_Recovery

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix

/-!
# The learner of Theorem 3.11

Arad, Chen, Guo, Rebentrost, Yu, *Near-Optimal Learning of Local Lindbladians*,
arXiv:2606.20535v3, proof of Theorem 3.11 (p. 34, PDF 36): "Run Algorithm 1 with PTM accuracy
parameter `η = ε/K_rec`, and then run Algorithm 2 when `K_den ≤ K_deg`, and Algorithm 3
otherwise."

The learner is given `n, k`, the strength bound `Λ`, the accuracy `ε`, the failure probability
`δ`, the dissipative site degree (or an upper bound on it) `D`, and the constant `C` of
Algorithm 1, line 3.
-/

noncomputable section

namespace LocalLindbladLearn

open LindbladTolerant.Testing ArbLindbladLearn

/-- The PTM accuracy `η = ε / K_rec` given to Algorithm 1. -/
def learnerEta (n k D : ℕ) (ε : ℝ) : ℝ := ε / Krec n k D

/-- The number of nonzero nodes of the learner's Algorithm 1 run:
`q = ⌈log₂(2kΛ/η)⌉`, `η = ε/K_rec`. -/
def learnerQ (n k D : ℕ) (Λ ε : ℝ) : ℕ := alg1q k Λ (learnerEta n k D ε)

/-- The number of records per node of the learner's Algorithm 1 run (accuracy `η`). -/
def learnerN (C : ℝ) (n k D : ℕ) (Λ ε δ : ℝ) : ℕ :=
  alg1N C n k Λ (learnerEta n k D ε) δ (learnerQ n k D Λ ε)

/-- The `χ`-matrix estimates of the learner on the data set `Dset` of its Algorithm 1 run. -/
def learnerChi (C : ℝ) (n k D : ℕ) (Λ ε δ : ℝ)
    (Dset : Alg1Data n (learnerQ n k D Λ ε) (learnerN C n k D Λ ε δ)) (b c : Pauli n) : ℂ :=
  recChi k D (learnerEta n k D ε) (alg1Estimate (alg1T k Λ) Dset) b c

/-- The learner's Hamiltonian estimate `ĥ_a = (i/2)(χ̂_{a0} − χ̂_{0a})`. -/
def learnerH (C : ℝ) (n k D : ℕ) (Λ ε δ : ℝ)
    (Dset : Alg1Data n (learnerQ n k D Λ ε) (learnerN C n k D Λ ε δ)) (a : Pauli n) : ℂ :=
  hHat (learnerChi C n k D Λ ε δ Dset) a

/-- The learner's dissipative estimate `γ̂_bc = χ̂_bc`. -/
def learnerGamma (C : ℝ) (n k D : ℕ) (Λ ε δ : ℝ)
    (Dset : Alg1Data n (learnerQ n k D Λ ε) (learnerN C n k D Λ ε δ)) (b c : Pauli n) : ℂ :=
  learnerChi C n k D Λ ε δ Dset b c

/-- The classical operation count of the learner: Algorithm 1 followed by the selected recovery
algorithm. -/
def learnerCost (C : ℝ) (n k D : ℕ) (Λ ε δ : ℝ)
    (Dset : Alg1Data n (learnerQ n k D Λ ε) (learnerN C n k D Λ ε δ)) : ℕ :=
  alg1Cost n k (learnerQ n k D Λ ε) (learnerN C n k D Λ ε δ) +
    (if (Kden n k : ℝ) ≤ Kdeg D k then alg2Cost n k
     else alg3Cost k D (learnerEta n k D ε) (alg1Estimate (alg1T k Λ) Dset))

end LocalLindbladLearn


