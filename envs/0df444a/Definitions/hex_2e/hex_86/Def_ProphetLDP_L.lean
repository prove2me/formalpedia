-- Prove2me | Definitions.hex_2e.hex_86.Def_ProphetLDP_L
-- name    : ProphetLDP_L
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:19:20.704676+00:00
-- url     : https://prove2.me/theorems/2e862765-a3aa-5c0f-922c-712035062e0f
-- title:
--   The private prophet: L(Q_1..Q_n) (eq. (19)), L_ε(X) (eq. (20)), binary B_ε(X) and discrete-output values
-- statement:
--   For mechanisms $Q_{1:n}$, $L(Q_1,\dots,Q_n)=\mathbb E[\max_{i\in[n]}\mathbb E[X_i\mid Z_i]]$ (eq. (19)): the prophet sees all reports and picks the index with the largest posterior mean. The optimal private prophet is $\mathcal L_\varepsilon(X)=\sup_{Q\in\mathcal Q_\varepsilon^n}L(Q)$ (eq. (20)). `Bε` restricts to binary mechanisms (Remark 1) and `Ldisc` to discrete mechanisms $\mathcal Q^{disc}_\varepsilon$ with outputs in $\mathbb N$ (§6.1).
--
--   **Formalization Note.** On the run law, user $i$'s posterior mean is `posteriorMean (F i) (Q i)` at $(X_i,Z_i)$, a function of $Z_i$; the pairs are independent, so it is a version of $\mathbb E[X_i\mid Z_i]$. Values in $[0,\infty]$; suprema over one output space in `Type` (as for $\mathcal W_\varepsilon$), `Bool` and `ℕ` respectively.
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, §6.1, eqs. (19)–(20), p. 15; Remark 1, p. 18

import Mathlib
import Definitions.hex_8a.hex_43.Def_ProphetLDP_IsLDP
import Definitions.hex_e1.hex_ef.Def_ProphetLDP_Wvec
import Definitions.hex_d2.hex_91.Def_ProphetLDP_J

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-!
# The private prophet: `L(Q_1, …, Q_n)`, `L_ε(X)`, its binary and discrete-output versions

Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local Differential Privacy*,
arXiv:2606.21524v1, §6.1, eqs. (19)–(20), p. 15 (PDF 16); `Q_ε^disc`, p. 15 (PDF 16); Remark 1,
p. 18 (PDF 19).

"The decision-making of the prophet consists of choosing `Q_{1:n} ∈ Q_ε^n` that produce the signals `Z_{1:n}`
from `X_{1:n}` and then choosing an index `s ∈ [n]` based on `Z_{1:n}`. … the optimal index selection is
`s ∈ argmax_i E[X_i | Z_i]`. Hence, the goal of the prophet is to find the best private channels that maximize
`L(Q_1, …, Q_n) := E[max_{i∈[n]} E[X_i | Z_i]]` (19). We define the optimal value of the private prophet as
`L_ε(X) := max_{(Q_1,…,Q_n)∈Q_ε^n} L(Q_1, …, Q_n)` (20)." "`Q_ε^disc := {Q ∈ Q_ε : Range(Q) ⊂ N}`." Remark 1:
"let `B_ε(X)` denote the performance of an optimal binary private prophet".

**Formalization Note.**
* `L F Q = E[max_i E[X_i | Z_i]]` on the run law `runLaw F Q` (independent pairs). The posterior
  mean of user `i` is `posteriorMean (F i) (Q i)` evaluated at the pair `(X_i, Z_i)`; it is a
  function of `Z_i` alone and, the pairs being independent, a version of `E[X_i | Z_i]` (and of
  `E[X_i | Z_{1:n}]`). Values in `[0, ∞]`; `ofReal` clips only the null set where a version of the
  posterior mean is negative.
* `Lε ε F` is the supremum of `L` over `ε`-LDP mechanisms with one output space `Ω : Type` (as for
  `W`); the paper's `max` is a supremum here, attainment is not assumed.
* `Bε ε F` restricts to binary mechanisms (`Ω = Bool`, `Q_{ε,B}`), and `Ldisc ε F` to discrete
  mechanisms (`Ω = ℕ`, `Q_ε^disc`).
-/

/-- The private prophet's objective `L(Q_1, …, Q_n) = E[max_i E[X_i | Z_i]]` (eq. (19)). -/
noncomputable def L {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (F : Fin n → Measure ℝ≥0)
    (Q : Fin n → Kernel ℝ≥0 Ω) : ℝ≥0∞ :=
  ∫⁻ ω, ⨆ i : Fin n, ENNReal.ofReal (posteriorMean (F i) (Q i) (ω i)) ∂(runLaw F Q)

/-- The optimal private prophet value `L_ε(X) = sup_{Q ∈ Q_ε^n} L(Q)` (eq. (20)). -/
noncomputable def Lε {n : ℕ} (ε : ℝ) (F : Fin n → Measure ℝ≥0) : ℝ≥0∞ :=
  ⨆ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Fin n → Kernel ℝ≥0 Ω) (_ : ∀ i, IsLDP ε (Q i)), L F Q

/-- The optimal binary private prophet `B_ε(X)` (Remark 1): mechanisms in `Q_{ε,B}`. -/
noncomputable def Bε {n : ℕ} (ε : ℝ) (F : Fin n → Measure ℝ≥0) : ℝ≥0∞ :=
  ⨆ (Q : Fin n → Kernel ℝ≥0 Bool) (_ : ∀ i, IsLDP ε (Q i)), L F Q

/-- The optimal private prophet over discrete-output mechanisms `Q_ε^disc` (`Range(Q) ⊂ ℕ`, §6.1). -/
noncomputable def Ldisc {n : ℕ} (ε : ℝ) (F : Fin n → Measure ℝ≥0) : ℝ≥0∞ :=
  ⨆ (Q : Fin n → Kernel ℝ≥0 ℕ) (_ : ∀ i, IsLDP ε (Q i)), L F Q

end ProphetLDP


