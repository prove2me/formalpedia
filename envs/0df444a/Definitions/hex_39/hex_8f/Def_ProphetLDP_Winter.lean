-- Prove2me | Definitions.hex_39.hex_8f.Def_ProphetLDP_Winter
-- name    : ProphetLDP_Winter
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:17:56.292486+00:00
-- url     : https://prove2.me/theorems/398f5c7d-633d-51a2-905d-e1c93a3d35a7
-- title:
--   Interactive ε-LDP mechanisms and the interactive optimal stopping value W^{(n),I}_ε(X)
-- statement:
--   An **interactive** mechanism lets user $i$'s kernel depend on the earlier reports: $Z_i\sim Q_i(\cdot\mid Z_1,\dots,Z_{i-1},X_i)$. It is $\varepsilon$-LDP if, **for every history** $h$, $Q_i(S\mid h,x)\le e^\varepsilon Q_i(S\mid h,x')$ for all values $x,x'$ and measurable $S$. The run is built forward (`interLaw`): $X_k\sim F_k$ independently of the past, then $Z_k\sim Q_k(\cdot\mid Z_{<k},X_k)$. $\mathcal W^{(n),I}_\varepsilon(X)$ (`Winter`) is the supremum of $\mathbb E[X_\tau]$ over interactive $\varepsilon$-LDP mechanisms and stopping rules adapted to $\sigma(Z_{1:i})$.
--
--   **Formalization Note.** No kernel sees an earlier value. One output space $\Omega$ in `Type` for all users, as for $\mathcal W_\varepsilon$.
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, §4.4, pp. 11–12; Proposition 4.5, p. 12

import Mathlib
import Definitions.hex_a7.hex_02.Def_ProphetLDP_IsStoppingRule

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-!
# Interactive LDP mechanisms and the interactive optimal stopping value `W^{(n),I}_ε(X)`

Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local Differential Privacy*,
arXiv:2606.21524v1, §4.4, pp. 11–12 (PDF 12–13), Proposition 4.5.

"A closely related notion in differential privacy … is to consider interactive local differential
privacy [Joseph et al., 2019]. This allows the decision maker to choose a mechanism for time `i` by
leveraging the messages observed at times `j < i`. Concretely, the kernel `Q_i` can generate a message
`Z_i` conditionally on `(Z_1, …, Z_{i−1}, X_i)`." Proposition 4.5: "allow for each mechanism `Q_i` to depend
on the history `H_i = (Z_1, …, Z_{i−1})`, and denote by `W^{(n),I}_ε(X)` the (weakly larger) optimal stopping
value for this enlarged space of mechanisms."

**Formalization Note.**
* An interactive mechanism is a family of kernels `Q i : Kernel ((Fin i → Ω) × ℝ≥0) Ω`: user `i`
  (0-based) reports from the earlier reports `z_{<i}` and its own value; no kernel sees an earlier
  value. `IsInteractiveLDP ε Q`: every `Q i` is Markov and `ε`-LDP in the value **for every history**:
  `Q_i(S | h, x) ≤ e^ε Q_i(S | h, x')`.
* The run is built forward: `interLaw F Q k` is the law of the first `k` pairs `(X_j, Z_j)`; at step
  `k`, `X_k ∼ F k` independently of the past, then `Z_k ∼ Q_k(· | Z_{<k}, X_k)`.
* `Winter ε F` is the supremum of `E[X_τ]` over interactive `ε`-LDP mechanisms (one output space
  `Ω : Type`, as for `W`) and stopping rules adapted to `σ(Z_{1:i})`, with `X_∞ = 0`.
-/

/-- `Q` is an interactive `ε`-LDP mechanism: each `Q i` is a Markov kernel, `ε`-LDP in the value for
every history of earlier reports. -/
def IsInteractiveLDP {n : ℕ} (ε : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Q : (i : Fin n) → Kernel ((Fin i → Ω) × ℝ≥0) Ω) : Prop :=
  ∀ i : Fin n, IsMarkovKernel (Q i) ∧
    ∀ (h : Fin i → Ω) (x x' : ℝ≥0) (S : Set Ω), MeasurableSet S →
      Q i (h, x) S ≤ ENNReal.ofReal (Real.exp ε) * Q i (h, x') S

/-- One step of an interactive run: from the record of the first `i` pairs, draw `X_i ∼ F i`, then
`Z_i ∼ Q_i(· | earlier reports, X_i)`. -/
noncomputable def interStep {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (F : Fin n → Measure ℝ≥0)
    (Q : (i : Fin n) → Kernel ((Fin i → Ω) × ℝ≥0) Ω) (i : Fin n) :
    Kernel (Fin i → ℝ≥0 × Ω) (ℝ≥0 × Ω) :=
  Kernel.const _ (F i) ⊗ₖ
    (Q i).comap (fun p : (Fin i → ℝ≥0 × Ω) × ℝ≥0 => (fun j => (p.1 j).2, p.2))
      ((measurable_pi_lambda _ fun j => (measurable_pi_apply j).snd.comp measurable_fst).prodMk
        measurable_snd)

/-- The law of the first `k` pairs `(X_j, Z_j)` of an interactive run. -/
noncomputable def interLaw {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (F : Fin n → Measure ℝ≥0)
    (Q : (i : Fin n) → Kernel ((Fin i → Ω) × ℝ≥0) Ω) :
    (k : ℕ) → k ≤ n → Measure (Fin k → ℝ≥0 × Ω)
  | 0, _ => Measure.dirac default
  | k + 1, hk =>
    (interLaw F Q k (Nat.le_of_succ_le hk) ⊗ₘ interStep F Q ⟨k, hk⟩).map
      (fun p => Fin.snoc (α := fun _ => ℝ≥0 × Ω) p.1 p.2)

/-- `W^{(n),I}_ε(X)`: the optimal stopping value over interactive `ε`-LDP mechanisms and stopping
rules adapted to `σ(Z_{1:i})`. -/
noncomputable def Winter {n : ℕ} (ε : ℝ) (F : Fin n → Measure ℝ≥0) : ℝ≥0∞ :=
  ⨆ (Ω : Type) (_ : MeasurableSpace Ω) (Q : (i : Fin n) → Kernel ((Fin i → Ω) × ℝ≥0) Ω)
    (_ : IsInteractiveLDP ε Q) (τ : (Fin n → ℝ≥0 × Ω) → WithTop (Fin n))
    (_ : IsStoppingRule (fun i (ω : Fin n → ℝ≥0 × Ω) => (ω i).2) τ),
    ∫⁻ ω, stopped (fun i ω => (ω i).1) τ ω ∂(interLaw F Q n le_rfl)

end ProphetLDP


