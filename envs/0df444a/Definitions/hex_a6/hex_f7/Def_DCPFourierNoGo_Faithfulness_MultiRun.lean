-- Prove2me | Definitions.hex_a6.hex_f7.Def_DCPFourierNoGo_Faithfulness_MultiRun
-- name    : DCPFourierNoGo_Faithfulness_MultiRun
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-14T22:17:05.348545+00:00
-- url     : https://prove2.me/theorems/a6f76368-1c29-56e6-beac-b0de8ecc2bc8
-- title:
--   Multi-run (retry / amplify) algorithm built on independent single runs: eventual output law, expected number of runs, eventual advantage (Remark 2.4)
-- statement:
--   A **multi-run algorithm** repeats single runs of an algorithm on fresh, independent copies of the same state $\rho$ (in Remark 2.4: fresh Fourier samples of the same secret $d$, i.e. a fresh copy of Simon's Step-3 state $\rho^{(3)}_d$). It is given by
--
--   * a finite set $U$ of possible outputs of one run (for Simon's algorithm $U=\{\mathrm{restart},0,1\}$);
--   * for every finite transcript $h=(u_1,\dots,u_t)$ of earlier run outputs, a measurement (POVM) $P_h=\{E^h_u\}_{u\in U}$ applied to the next run's fresh state;
--   * a halting rule $\mathrm{stop}(h)\in\{\text{continue}\}\cup\{0,1\}$: after the runs $h$, either do another run or halt and output a bit.
--
--   Only the classical outputs of earlier runs are kept between runs; the choice of the next measurement, the decision to halt and the output bit may depend on all of them. This covers retrying after a `restart` and amplifying by repeated runs.
--
--   On state $\rho$ the transcript $h$ has probability $\Pr_\rho[h]=\prod_{t<|h|}\operatorname{Re}\operatorname{tr}\big(E^{h_{<t}}_{h_t}\rho\big)$. With $\tau$ the number of runs (the first $t$ with $\mathrm{stop}(h_{\le t})\ne\text{continue}$, $\tau=\infty$ if there is none):
--
--   * the **eventual output law** is $\Pr_\rho[\mathrm{out}=b]=\sum_{h:\ \tau=|h|,\ \mathrm{stop}(h)=b}\Pr_\rho[h]$, a sub-probability on $\{0,1\}$ (the missing mass is $\Pr_\rho[\tau=\infty]$);
--   * the **expected number of runs** is $\mathbb E_\rho[\tau]=\sum_{t\ge0}\Pr_\rho[\tau>t]=\sum_{h:\ \tau>|h|}\Pr_\rho[h]\in[0,\infty]$, which is $\infty$ when the algorithm fails to halt with positive probability;
--   * the **eventual distinguishing advantage** between $\rho$ and $\sigma$ is $\max_{S\subseteq\{0,1\}}\big|\Pr_\rho[\mathrm{out}\in S]-\Pr_\sigma[\mathrm{out}\in S]\big|$, the statistical distance of the two eventual output laws (Definition 3.1 applied to the final bit).
--
--   **Formalization Note** One run's measurement is the published `ShadowTomography.QuantumLB.POVM` and its outcome probabilities are the published `POVM.prob`, exactly the per-run law that Corollary 2.2 bounds. Probabilities, the expected number of runs and the advantage take values in $[0,\infty]$ (`ℝ≥0∞`): a single-run probability $\operatorname{Re}\operatorname{tr}(E_u\rho)$ is entered as `ENNReal.ofReal`, which is the identity on a density matrix ($\operatorname{Re}\operatorname{tr}(E_u\rho)\ge0$), and $|a-b|$ is written $(a-b)\sqcup(b-a)$ with truncated subtraction. Randomness in the halting rule or between runs can be folded into the runs' outcomes, so deterministic rules on the transcript lose no generality.
-- source:
--   Gupte, Ragavan, Zhandry, A Fourier-Label Information-Loss Barrier for Dihedral Coset Algorithms, arXiv:2609.40062v1, Remark 2.4, pp. 5-6

import Mathlib
import Definitions.hex_90.hex_77.Def_ShadowTomography_QuantumLB_POVM

/-!
Gupte, Ragavan, Zhandry, *A Fourier-Label Information-Loss Barrier for Dihedral Coset
Algorithms*, arXiv:2609.40062v1, Remark 2.4 (Post-selection technicalities), pp. 5-6.

A **multi-run algorithm** built on single runs: run `t + 1` receives a fresh, independent copy of
the same state `ρ` (fresh samples of the same secret), measures it with a finite-outcome POVM
chosen from the classical transcript `h = [u₁, …, u_t]` of the earlier run outputs, and after
each run a decision rule on the transcript either asks for another run (`none`, e.g. after a
`restart`) or halts with a bit (`some b`). Between runs only the classical outputs are kept.
This covers retries ("the run would output restart") and amplification ("the algorithm
terminates when sufficiently-many runs output a bit").
-/

namespace DCPFourierNoGo.Faithfulness

open ShadowTomography.QuantumLB
open scoped ENNReal

/-- **Multi-run algorithm** (Remark 2.4, p. 5). `U` is the finite set of outputs of one run
(e.g. `Option Bool`, with `none = restart`). For every transcript `h : List U` of earlier run
outputs, `cont h` is the measurement (POVM) applied to the fresh state of the next run, and
`stop h` decides after the runs `h`: `none` = do another run, `some b` = halt and output `b`. -/
structure MultiRunAlgorithm (U ι : Type) [Fintype U] [Fintype ι] [DecidableEq ι] where
  /-- The continuation (one run's measurement) used after the transcript `h`. -/
  cont : List U → POVM U ι
  /-- The halting rule: `none` = run again, `some b` = halt with output `b`. -/
  stop : List U → Option Bool

namespace MultiRunAlgorithm

variable {U ι : Type} [Fintype U] [Fintype ι] [DecidableEq ι]

/-- Probability that the next run, after the transcript `h`, outputs `u`, when the run's
fresh state is `ρ`: `(cont h).prob ρ {u} = Re tr(E_u ρ)` (published `POVM.prob`). -/
noncomputable def runProb (A : MultiRunAlgorithm U ι) (ρ : Matrix ι ι ℂ) (h : List U) (u : U) :
    ℝ≥0∞ :=
  ENNReal.ofReal ((A.cont h).prob ρ (fun v => v = u))

/-- Probability that the first `|h|` runs output the transcript `h` (each run on a fresh copy
of `ρ`): `Pr_ρ[h] = ∏_{t < |h|} (cont (h.take t)).prob ρ {h_t}`. -/
noncomputable def transcriptProb (A : MultiRunAlgorithm U ι) (ρ : Matrix ι ι ℂ) (h : List U) :
    ℝ≥0∞ :=
  ∏ i : Fin h.length, A.runProb ρ (h.take i) (h.get i)

/-- The algorithm is still running after the transcript `h`: it did not halt after any prefix
of `h`, including `h` itself (so with `τ` the number of runs, `τ > |h|`). -/
def Running (A : MultiRunAlgorithm U ι) (h : List U) : Prop :=
  ∀ j ≤ h.length, A.stop (h.take j) = none

/-- The algorithm halts exactly after the transcript `h`, with output `b`: it did not halt after
any proper prefix and `stop h = some b` (so `τ = |h|`). -/
def HaltsWith (A : MultiRunAlgorithm U ι) (h : List U) (b : Bool) : Prop :=
  A.stop h = some b ∧ ∀ j < h.length, A.stop (h.take j) = none

/-- **Eventual output law** on state `ρ`: `Pr_ρ[out = b]`, the total probability of the
transcripts after which the algorithm halts with output `b`. It is a sub-probability on `Bool`;
the missing mass is the probability that the algorithm never halts. -/
noncomputable def outputProb (A : MultiRunAlgorithm U ι) (ρ : Matrix ι ι ℂ) (b : Bool) :
    ℝ≥0∞ := by
  classical
  exact ∑' h : List U, if A.HaltsWith h b then A.transcriptProb ρ h else 0

/-- **Expected number of runs** `E_ρ[τ] = Σ_{t ≥ 0} Pr_ρ[τ > t]`, in `[0, ∞]`: the sum over all
transcripts `h` after which the algorithm is still running of their probability. It is `∞`
whenever the algorithm fails to halt with positive probability. -/
noncomputable def expectedRuns (A : MultiRunAlgorithm U ι) (ρ : Matrix ι ι ℂ) : ℝ≥0∞ := by
  classical
  exact ∑' h : List U, if A.Running h then A.transcriptProb ρ h else 0

/-- **Eventual distinguishing advantage** between the states `ρ` and `σ` (Definition 3.1 applied
to the final bit): `max_{S ⊆ {0,1}} |Pr_ρ[out ∈ S] − Pr_σ[out ∈ S]|`, the statistical distance
of the two eventual output laws (`|a − b|` written as `(a − b) ⊔ (b − a)` in `[0, ∞]`). -/
noncomputable def eventualAdvantage (A : MultiRunAlgorithm U ι) (ρ σ : Matrix ι ι ℂ) : ℝ≥0∞ :=
  ⨆ S : Finset Bool,
    (((∑ b ∈ S, A.outputProb ρ b) - ∑ b ∈ S, A.outputProb σ b) ⊔
      ((∑ b ∈ S, A.outputProb σ b) - ∑ b ∈ S, A.outputProb ρ b))

end MultiRunAlgorithm

end DCPFourierNoGo.Faithfulness


