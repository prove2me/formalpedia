-- Prove2me | Definitions.hex_0e.hex_40.Def_ProphetLDP_thresholdMech
-- name    : ProphetLDP_thresholdMech
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:21:03.593484+00:00
-- url     : https://prove2.me/theorems/0e40f001-0f6f-526b-8812-a743d2c2831d
-- title:
--   The single-threshold rule τ(T) and the time-varying randomized response of Proposition 5.7
-- statement:
--   $\tau(T)=\min\{i\in[n]:X_i\ge T\}$ (`thresholdRule T`), $\infty$ if no value reaches $T$. The mechanisms of Proposition 5.7 are $Q_n=1$ (constant report $1$) and, for $i\le n-1$,
--   $$Q_i(\cdot\mid x)=\mathrm{Ber}\Big(\frac{e^\varepsilon}{n-i+e^\varepsilon}\mathbf 1[x\ge T]+\frac{1}{n-i+e^\varepsilon}\mathbf 1[x<T]\Big).$$
--
--   **Formalization Note.** 0-based: `thresholdMech ε n T i` is the paper's $Q_{i+1}$, so its denominators are $n-(i+1)+e^\varepsilon$; the last position $i=n-1$ is the constant report `dirac true`.
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, §5.3, Proposition 5.7, p. 14

import Mathlib
import Definitions.hex_8a.hex_43.Def_ProphetLDP_IsLDP
import Definitions.hex_78.hex_e5.Def_ProphetLDP_Wseq

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-!
# The single-threshold rule `τ(T)` and the time-varying randomized response of Proposition 5.7

Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local Differential Privacy*,
arXiv:2606.21524v1, §5.3, Proposition 5.7, p. 14 (PDF 15).

"single-threshold policies which for some threshold `T ≥ 0` correspond to the stopping rule
`τ(T) := min{i ∈ [n] : X_i ≥ T}`." "consider the sequence of mechanisms `Q_i` defined as, `Q_n = 1`, and for
`i ≤ n − 1` and `x ≥ 0`, `Q_i(· | x) = Ber(e^ε/(n−i+e^ε) 1[x ≥ T] + 1/(n−i+e^ε) 1[x < T])`. Let
`τ_ε = min{i ∈ [n] : Z_i = 1}`."

**Formalization Note.**
* `thresholdRule T` is `τ(T)` on the values `ω : Fin n → ℝ≥0` (`⊤` if no value reaches `T`).
* `thresholdMech ε n T i` is `Q_{i+1}` (0-based `i`): the constant report `1` (`dirac true`) at the
  last position `i = n − 1`; otherwise randomized response on `x ≥ T` with denominator
  `n − (i+1) + e^ε`, the paper's `n − i + e^ε` for its 1-based `i`.
* `τ_ε` is `firstTrue` on the reports (`Def_ProphetLDP_Wseq`).
-/

/-- The single-threshold rule `τ(T) = min{i : X_i ≥ T}`. -/
noncomputable def thresholdRule {n : ℕ} (T : ℝ≥0) : (Fin n → ℝ≥0) → WithTop (Fin n) :=
  firstTrue (fun i ω => decide (T ≤ ω i))

/-- The mechanisms of Proposition 5.7: `Q_n = 1` and, for the paper's `i ≤ n − 1`,
`Q_i(· | x) = Ber(e^ε/(n−i+e^ε) 1[x ≥ T] + 1/(n−i+e^ε) 1[x < T])`. -/
noncomputable def thresholdMech (ε : ℝ) (n : ℕ) (T : ℝ≥0) (i : Fin n) : Kernel ℝ≥0 Bool :=
  haveI : DecidablePred (· ∈ {x : ℝ≥0 | T ≤ x}) := Classical.decPred _
  if i.val + 1 = n then Kernel.const ℝ≥0 (Measure.dirac true)
  else Kernel.piecewise (s := {x : ℝ≥0 | T ≤ x}) (measurableSet_le measurable_const measurable_id)
    (Kernel.const ℝ≥0
      (bern (ENNReal.ofReal (Real.exp ε / ((n : ℝ) - ((i : ℕ) + 1 : ℝ) + Real.exp ε)))))
    (Kernel.const ℝ≥0
      (bern (ENNReal.ofReal (1 / ((n : ℝ) - ((i : ℕ) + 1 : ℝ) + Real.exp ε)))))

end ProphetLDP


