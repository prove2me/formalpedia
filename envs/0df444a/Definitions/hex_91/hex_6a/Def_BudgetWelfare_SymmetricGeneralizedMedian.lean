-- Prove2me | Definitions.hex_91.hex_6a.Def_BudgetWelfare_SymmetricGeneralizedMedian
-- name    : BudgetWelfare_SymmetricGeneralizedMedian
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:21:03.076196+00:00
-- url     : https://prove2.me/theorems/916aff20-5842-584a-bb03-efe90d2eef88
-- title:
--   Symmetric generalized median mechanisms and $\trianglerighteq_2$
-- statement:
--   For $m = 2$, a **symmetric generalized median mechanism** is given, for each $n$, by constant phantoms $f_0 \ge \dots \ge f_n$ in $[0,1]$ with $f_k = 1 - f_{n-k}$; on $P \in \mathcal P_{n,2}$ it returns $a_1 = \mathrm{med}(f_0,\dots,f_n,p_{1,1},\dots,p_{n,1})$, $a_2 = 1 - a_1$. $A \trianglerighteq_2 B$ if for every $P \in \mathcal P_{n,2}$ the outcome of $A$ has at least the welfare of the outcome of $B$.
--
--   **Formalization Note** Mechanisms are identified with their families of phantom vectors (`SGM`, `f n : Fin (n+1) → ℝ`); the $n = 0$ component, outside the paper, is forced to $1/2$ by symmetry.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Appendix B.7, p. 47 (PDF p. 48)

import Mathlib
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare
import Definitions.hex_2c.hex_95.Def_BudgetWelfare_MovingPhantom

namespace BudgetWelfare

/-- A **family of symmetric constant phantom vectors** (Appendix B.7, p. 47, PDF p. 48): for every
`n`, constant phantoms `f_0 ≥ f_1 ≥ ⋯ ≥ f_n` in `[0,1]` with `f_k = 1 − f_{n−k}`.

**Formalization Note** `f n k` is the phantom `f_k` for `n` voters, `k : Fin (n+1)`, and
`Fin.rev k = n − k`. The symmetry is imposed for every `k` (equivalent to the paper's
`k ∈ {0, …, ⌊n/2⌋}`). For `n = 0` (not a case of the paper) symmetry forces `f_0 = 1/2`, so this
component carries no information. -/
def IsSGMFamily (f : (n : ℕ) → Fin (n + 1) → ℝ) : Prop :=
  ∀ n, (∀ k, 0 ≤ f n k ∧ f n k ≤ 1) ∧ (∀ k k' : Fin (n + 1), k ≤ k' → f n k' ≤ f n k) ∧
    (∀ k : Fin (n + 1), f n k = 1 - f n (Fin.rev k))

/-- **Symmetric generalized median mechanisms** for two alternatives (Appendix B.7, p. 47,
PDF p. 48), identified with their families of symmetric constant phantom vectors. -/
def SGM := {f : (n : ℕ) → Fin (n + 1) → ℝ // IsSGMFamily f}

/-- The outcome of the symmetric generalized median mechanism `f` on `P ∈ 𝒫_{n,2}`:
`a_1 = med(f_0, …, f_n, p_{1,1}, …, p_{n,1})` and `a_2 = 1 − a_1` (Appendix B.7, p. 47,
PDF p. 48; alternatives `1, 2` are `0, 1 : Fin 2`). -/
noncomputable def sgmOutcome {n : ℕ} (f : SGM) (P : Profile n 2) : Fin 2 → ℝ :=
  let a₁ := med (List.ofFn (f.1 n) ++ List.ofFn (fun i => vote P i 0))
  ![a₁, 1 - a₁]

/-- `A ⊵₂ B` (Appendix B.7, p. 47, PDF p. 48): for every `n ≥ 1` and profile `P ∈ 𝒫_{n,2}`, the
outcome of `A` yields at least as much social welfare as that of `B`. -/
def SGMDominates2 (A B : SGM) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ P : Profile n 2, welfare P (sgmOutcome B P) ≤ welfare P (sgmOutcome A P)

end BudgetWelfare


