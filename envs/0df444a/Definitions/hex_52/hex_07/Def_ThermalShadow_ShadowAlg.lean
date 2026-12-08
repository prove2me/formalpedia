-- Prove2me | Definitions.hex_52.hex_07.Def_ThermalShadow_ShadowAlg
-- name    : ThermalShadow_ShadowAlg
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:28.518829+00:00
-- url     : https://prove2.me/theorems/52071b92-552d-586d-8ad9-f311c0085d7a
-- title:
--   Online, nonadaptive, single-copy estimation algorithms for $M$ observables (Theorem 1's algorithm model)
-- statement:
--   An algorithm for $M$ observables, each given by an $a$-qubit block-encoding $U_m$, consists of:
--   * a number $S$ of copies of the Gibbs state;
--   * for every copy $s$ and index $m$, a black-box oracle circuit $C_{s,m}$ that may use only the block-encoding $U_m$ and controlled $e^{iHt}$;
--   * estimates $\hat a_m$, functions of the outcome record.
--
--   On every copy the instruments $C_{s,1},\dots,C_{s,M}$ are applied in this order, each with a fresh workspace measured at its end. The outcome record $(o_{s,m})$ has the law given by the product over the independent copies of the sequential Born-rule laws. The algorithm is *online* if moreover $\hat a_m$ depends only on the outcomes of the columns $\le m$.
--
--   The model builds in the structural clauses of Theorem 1:
--   * single-copy: every instrument acts on one copy;
--   * nonadaptive: the circuits are fixed and do not depend on outcomes;
--   * online: column $m$ uses only $U_m$ and precedes column $m+1$.
--
--   The costs are $S$ samples, $\sum_{s,m}$ block-encoding uses and $\sum_{s,m}$ Hamiltonian-simulation time. The success probability is the probability that $|\hat a_m-\operatorname{Tr}[\rho A_m]|\le\varepsilon$ for all $m$ simultaneously.
-- source:
--   Chen, Gilyén, Efficiently estimating quantum thermal properties from exponentially fewer samples, arXiv:2603.16845v2, Theorem 1, p. 4; Figure 2, p. 8

import Mathlib
import Definitions.hex_d7.hex_ea.Def_ThermalShadow_MeasChannel
import Definitions.hex_c8.hex_51.Def_ThermalShadow_OracleCircuit

/-!
# Online, nonadaptive, single-copy estimation algorithms for many observables

Chen, Gilyén, arXiv:2603.16845v2, Theorem 1 (p. 4), the access model (p. 4) and the scheme of
Figure 2 (p. 8).

A `ShadowAlg ι a M` estimates `M` observables, each given by an `a`-qubit block-encoding. It
consists of:
* `S`, the number of copies of the Gibbs state it consumes;
* a workspace size `q`;
* for every copy `s` and observable index `m`, a black-box oracle circuit `circ s m` that may use
  only the block-encoding `U_m` of `A_m` and controlled `e^{iHt}`;
* estimates `est m`, functions of the classical outcome record.

**Execution.** On each copy `s`, the instruments `circ s 0, circ s 1, …, circ s (M−1)` are applied
in this order to that copy alone. Each instrument uses a fresh workspace in `|0^q⟩`, which is
measured and discarded. The `M` columns are processed in the order `m = 0, …, M−1`; on a column,
the order of the copies is immaterial because the copies are independent. The outcome record is
`o : Fin S → Fin M → Qb q`. Its law (`outcomeProb`) is the product over the independent copies of
the sequential Born-rule laws (`seqProb`, Definition file `MeasChannel`).

The structural clauses of Theorem 1 are built in:
* **Single-copy.** Every operation acts on one copy.
* **Nonadaptive.** The circuits are fixed in advance and do not depend on any outcome.
* **Online.** `circ s m` touches only `U_m`, and the operations for `A_m` precede those for
  `A_{m+1}` on every copy.

`IsOnline` adds the requirement that the estimate for `A_m` is a function of the outcomes of the
columns `≤ m` only, i.e. it can be output before `A_{m+1}` arrives.

Costs:
* `alg.S` Gibbs samples;
* `totalBEUses = ∑_{s,m} beUses (circ s m)` block-encoding uses;
* `totalHamTime = ∑_{s,m} hamTime (circ s m)` Hamiltonian-simulation time.

`successProb` is the probability that `|est m − Tr[ρ_β A_m]| ≤ ε` for every `m` simultaneously.
-/

namespace ThermalShadow

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An estimation algorithm for `M` observables given by `a`-qubit block-encodings (Theorem 1). -/
structure ShadowAlg (ι : Type) [Fintype ι] [DecidableEq ι] (a M : ℕ) where
  /-- The number of copies of the Gibbs state used. -/
  S : ℕ
  /-- The workspace size (qubits) of each instrument. -/
  q : ℕ
  /-- The black-box circuit applied to copy `s` for observable `m`; it uses only `U_m`. -/
  circ : Fin S → Fin M → OracleCircuit ι a q
  /-- The estimate of `Tr[ρ A_m]` as a function of the outcome record. -/
  est : Fin M → (Fin S → Fin M → Qb q) → ℝ

namespace ShadowAlg

variable {a M : ℕ}

/-- Online output: the estimate for `A_m` depends only on the outcomes of the columns `m' ≤ m`. -/
def IsOnline (alg : ShadowAlg ι a M) : Prop :=
  ∀ (m : Fin M) (o o' : Fin alg.S → Fin M → Qb alg.q), (∀ s m', m' ≤ m → o s m' = o' s m') →
    alg.est m o = alg.est m o'

/-- The total number of block-encoding uses. -/
def totalBEUses (alg : ShadowAlg ι a M) : ℕ := ∑ s, ∑ m, beUses (alg.circ s m)

/-- The total Hamiltonian-simulation time. -/
def totalHamTime (alg : ShadowAlg ι a M) : ℝ := ∑ s, ∑ m, hamTime (alg.circ s m)

/-- The probability of the outcome record `o` when every copy is in state `ρ`, the Hamiltonian
oracle is `H` and the block-encoding oracles are `U`: the product over copies of the sequential
Born-rule probabilities of the instruments `circ s 0, …, circ s (M−1)`. -/
noncomputable def outcomeProb (alg : ShadowAlg ι a M) (ρ H : Matrix ι ι ℂ)
    (U : Fin M → Matrix (Qb a × ι) (Qb a × ι) ℂ) (o : Fin alg.S → Fin M → Qb alg.q) : ℝ :=
  ∏ s, seqProb ρ (fun m => circKraus (alg.circ s m) H (U m)) (o s)

open Classical in
/-- The probability that all `M` estimates are within `ε` of `⟨A_m⟩_ρ` simultaneously. -/
noncomputable def successProb (alg : ShadowAlg ι a M) (ρ H : Matrix ι ι ℂ)
    (U : Fin M → Matrix (Qb a × ι) (Qb a × ι) ℂ) (A : Fin M → Matrix ι ι ℂ) (ε : ℝ) : ℝ :=
  ∑ o, if (∀ m, |alg.est m o - expect ρ (A m)| ≤ ε) then alg.outcomeProb ρ H U o else 0

end ShadowAlg

end ThermalShadow


