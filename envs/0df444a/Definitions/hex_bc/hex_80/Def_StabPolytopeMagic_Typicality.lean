-- Prove2me | Definitions.hex_bc.hex_80.Def_StabPolytopeMagic_Typicality
-- name    : StabPolytopeMagic_Typicality
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:34:25.56848+00:00
-- url     : https://prove2.me/theorems/bc805779-4b94-598d-988b-04560da5c71c
-- title:
--   Magic typicality threshold (Eq. (9)) and sound single-copy linear detection protocols
-- statement:
--   Let $d=2^n$ and $\rho\sim\pi_{d,k}$.
--
--   - **Magic typicality threshold** (Eq. (9)). A function $k_\star$ of $n$ is a magic typicality threshold if, for every fixed $\varepsilon>0$ and every sequence of environment dimensions $k=k(n)\ge1$, as $n\to\infty$:
--     - if $k(n)\le(1-\varepsilon)k_\star(n)$ for all large $n$, then $\Pr_{\rho\sim\pi_{d,k}}[\rho\notin\mathrm{STAB}_n]\to1$;
--     - if $k(n)\ge(1+\varepsilon)k_\star(n)$ for all large $n$, then $\Pr_{\rho\sim\pi_{d,k}}[\rho\notin\mathrm{STAB}_n]\to0$.
--   - **Single-copy linear detection protocol** (Sec. V). There are $M$ observables $O_1,\dots,O_M$, fixed independently of the state, and a decision rule on their exact expectation values $(\mathrm{Tr}(O_i\rho))_i$, with arbitrary post-processing. The protocol is **sound** when it certifies magic only if no mixture of stabilizer states is compatible with all $M$ values: the rule never accepts the values $(\mathrm{Tr}(O_i\sigma))_i$ of any $\sigma\in\mathrm{STAB}_n$.
--
--   **Formalization Note** "As $d\to\infty$" is $n\to\infty$, and the window condition of (9) is required to hold eventually. The decision rule is an arbitrary predicate on $\mathbb R^M$. Expectation values are real parts of traces, which are real for Hermitian $O_i$ and $\rho$.
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Sec. IV, Eq. (9), p. 3; Sec. V, p. 4

import Definitions.hex_b0.hex_49.Def_StabPolytopeMagic_StabilizerPolytope
import Definitions.hex_f6.hex_1e.Def_StabPolytopeMagic_InducedMeasure

/-!
Magic typicality thresholds and single-copy linear detection protocols (Z. Liu and Z.-W. Liu,
arXiv:2609.03944v3, Sec. IV, Eq. (9), p. 3; Sec. V, p. 4).

`n` qubits, `d = 2^n`; `π_{d,k}` is `inducedMeasure (Qubits n) k`. "As `d → ∞`" is `n → ∞`, and an
environment dimension `k = k(n) ≥ 1` is an arbitrary sequence; the window conditions of (9) are
required to hold for all sufficiently large `n`.
-/

namespace StabPolytopeMagic

open MeasureTheory Filter Topology Matrix

/-- Eq. (9), p. 3: `k⋆` (a function of `n`, `d = 2^n`) is a magic typicality threshold if for every
fixed `ε > 0` and every environment-dimension sequence `k(n) ≥ 1`:
if eventually `k ≤ (1 − ε) k⋆` then `Pr_{ρ∼π_{d,k}}[ρ ∉ STAB_n] → 1`, and
if eventually `k ≥ (1 + ε) k⋆` then `Pr_{ρ∼π_{d,k}}[ρ ∉ STAB_n] → 0`, as `n → ∞`. -/
def IsMagicTypicalityThreshold (kstar : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ k : ℕ → ℕ, (∀ n, 1 ≤ k n) →
    ((∀ᶠ n in atTop, (k n : ℝ) ≤ (1 - ε) * kstar n) →
      Tendsto (fun n => (inducedMeasure (QAlgorithms.Qubits n) (k n) {ρ | ρ ∉ STAB n}).toReal)
        atTop (𝓝 1)) ∧
    ((∀ᶠ n in atTop, (1 + ε) * kstar n ≤ (k n : ℝ)) →
      Tendsto (fun n => (inducedMeasure (QAlgorithms.Qubits n) (k n) {ρ | ρ ∉ STAB n}).toReal)
        atTop (𝓝 0))

/-- The exact expectation values `(Tr(O_i ρ))_{i < M}` of `M` fixed observables (real parts; they
are real for Hermitian `O_i` and `ρ`). -/
noncomputable def expectations {n M : ℕ} (O : Fin M → Mat n) (ρ : Mat n) : Fin M → ℝ :=
  fun i => (trace (O i * ρ)).re

/-- A single-copy linear detection protocol (p. 4) is a family of `M` observables `O`, chosen
independently of the state, and a decision rule `cert` on their exact expectation values (arbitrary
post-processing). It is sound when it certifies magic only if no mixture of stabilizer states is
compatible with all `M` values: `cert` never accepts the values of any `σ ∈ STAB_n`. -/
def IsSoundProtocol {n M : ℕ} (O : Fin M → Mat n) (cert : (Fin M → ℝ) → Prop) : Prop :=
  ∀ σ ∈ STAB n, ¬ cert (expectations O σ)

end StabPolytopeMagic


