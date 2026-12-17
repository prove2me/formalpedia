-- Prove2me | Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes
-- name    : MmsApsXos_Processes
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:13:17.450487+00:00
-- url     : https://prove2.me/theorems/e783cf7b-012d-5a42-a794-67ba2b9bef7a
-- title:
--   The processes γ of Definitions A.1, C.2, C.3, D.1, E.1, F.1 and Lemma A.10
-- statement:
--   For $n$ agents, $\beta$ and $\varepsilon$, indexed from $k=1$:
--
--   * $\gamma^k_n(\beta,\varepsilon)$ of Definitions C.2/E.1: $\gamma^1=\beta$, $\gamma^{k+1}=\bigl(1-\frac{1-\alpha}{2(\gamma^k-\varepsilon-\alpha)n}\bigr)\gamma^k$.
--   * $\gamma^k_n(\beta,\varepsilon)$ of Definitions C.3/F.1: $\gamma^1=\beta$; the factor is $1-\frac{2(1-3\alpha)}{(\gamma^k-\varepsilon-12\alpha+3)n}$ if $\gamma^k-\varepsilon\ge3\alpha$ and $1-\frac{4\alpha}{3(\gamma^k-\varepsilon-\alpha)n}$ otherwise.
--   * Definition A.1 is the first with $\beta=1,\varepsilon=0$; Lemma A.10's process is the second with $\beta=1,\varepsilon=0$.
--   * Definition D.1: $\hat\gamma^k_{n_0}$ is the second process with $n=n_0$, $\varepsilon=\tau$ and start $1-\frac{16(\rho+\alpha)\varepsilon_4}{3(1-\varepsilon_4)(\rho-\alpha)}$.
--
--   **Formalization Note** The paper defines these processes while the denominators are positive; outside that domain Lean's $x/0=0$ yields some value, and every theorem is stated on the paper's domain. The value at the unused index $0$ is $\beta$.
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Definitions A.1, C.2, C.3, D.1, E.1, F.1, Lemma A.10, pp. 29, 32, 46, 50, 62, 64, 68

import Mathlib

namespace MmsApsXos

/-!
# The deterministic processes `γ`

Feige and Grinberg, *On MMS, APS and XOS*, arXiv:2605.08859v1: Definition A.1 (p. 29),
Lemma A.10 (p. 32), Definitions C.2 (p. 46), C.3 (p. 50), E.1 (p. 64), F.1 (p. 68) and D.1
(p. 62).

**Formalization Note.**
* The processes are indexed as in the paper, from `k = 1`: `gammaE α n β ε 1 = β` and
  `gammaE α n β ε (k+1) = (1 − (1−α)/(2(γ^k − ε − α)n))·γ^k` for `k ≥ 1` (Definitions C.2 and
  E.1, which have the same formula; C.2 adds `1/4 ≤ α`, `β ≤ 1`). The value at the unused index
  `0` is set to `β`.
* `gammaF α n β ε` is Definitions C.3 / F.1: the step factor is
  `1 − 2(1−3α)/((γ^k − ε − 12α + 3)n)` when `γ^k − ε ≥ 3α` and `1 − 4α/(3(γ^k − ε − α)n)`
  otherwise.
* Definition A.1 is `gammaE` with `β = 1, ε = 0` (`gammaA1`), Lemma A.10's process is `gammaF`
  with `β = 1, ε = 0` (`gammaA10`), and Definition D.1's `γ̂` is `gammaF` with `n = n0`,
  `ε = τ` and start `1 − 16(ρ+α)ε₄/(3(1−ε₄)(ρ−α))` (`gammaHat`); the formulas coincide term by
  term.
* The paper defines the processes only while the denominators are positive (`β > α + ε`); Lean's
  `x / 0 = 0` gives a value outside that domain, and every theorem about a process is stated on
  the paper's domain.
-/

/-- The process `γ^k_n(β, ε)` of Definitions C.2 / E.1 (pp. 46, 64), indexed from `k = 1`. -/
noncomputable def gammaE (α : ℝ) (n : ℕ) (β ε : ℝ) : ℕ → ℝ
  | 0 => β
  | 1 => β
  | k + 2 => (1 - (1 - α) / (2 * (gammaE α n β ε (k + 1) - ε - α) * n)) * gammaE α n β ε (k + 1)

/-- The process `γ^k_n(β, ε)` of Definitions C.3 / F.1 (pp. 50, 68), indexed from `k = 1`. -/
noncomputable def gammaF (α : ℝ) (n : ℕ) (β ε : ℝ) : ℕ → ℝ
  | 0 => β
  | 1 => β
  | k + 2 =>
    if 3 * α ≤ gammaF α n β ε (k + 1) - ε then
      (1 - 2 * (1 - 3 * α) / ((gammaF α n β ε (k + 1) - ε - 12 * α + 3) * n)) *
        gammaF α n β ε (k + 1)
    else
      (1 - 4 * α / (3 * (gammaF α n β ε (k + 1) - ε - α) * n)) * gammaF α n β ε (k + 1)

/-- The process `γ^i_n` of Definition A.1 (p. 29): `γ^1_n = 1`,
`γ^{i+1}_n = (1 − (1−α)/(2(γ^i_n − α)n))·γ^i_n`. -/
noncomputable def gammaA1 (α : ℝ) (n : ℕ) (i : ℕ) : ℝ :=
  gammaE α n 1 0 i

/-- The process `γ^i_n` of Lemma A.10 (p. 32): `γ^1_n = 1`; the step factor is
`1 − 2(1−3α)/((γ^i_n − 12α + 3)n)` if `γ^i_n ≥ 3α` and `1 − 4α/(3(γ^i_n − α)n)` otherwise. -/
noncomputable def gammaA10 (α : ℝ) (n : ℕ) (i : ℕ) : ℝ :=
  gammaF α n 1 0 i

/-- The process `γ̂^k_{n0}` of Definition D.1 (p. 62): start
`1 − 16(ρ+α)ε₄/(3(1−ε₄)(ρ−α))`, then the steps of `gammaF` with `τ` in place of `ε` and `n0` in
place of `n`. -/
noncomputable def gammaHat (α ρ ε₄ τ : ℝ) (n0 : ℕ) (k : ℕ) : ℝ :=
  gammaF α n0 (1 - 16 * (ρ + α) * ε₄ / (3 * (1 - ε₄) * (ρ - α))) τ k

end MmsApsXos


