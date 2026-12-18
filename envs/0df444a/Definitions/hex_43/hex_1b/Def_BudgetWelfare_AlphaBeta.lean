-- Prove2me | Definitions.hex_43.hex_1b.Def_BudgetWelfare_AlphaBeta
-- name    : BudgetWelfare_AlphaBeta
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:09.49392+00:00
-- url     : https://prove2.me/theorems/431b40c9-77d6-561b-91c0-790a62c6c76d
-- title:
--   The constants $\alpha^\star(n)$, $\beta^\star(m)$ and the Ladder bound $\max_\ell n\ell/(n+(\ell-1)^2)$
-- statement:
--   $\alpha^\star(n) = \max_{\ell \in [n]} \frac{n\ell}{n + \ell(\ell-1)}$ and $\beta^\star(m) = \frac{\sqrt m + 1}{2}$ (§3.3). The bound of Propositions 15–16 is $\max_{\ell \in [n]} \frac{n\ell}{n + (\ell-1)^2}$.
--
--   **Formalization Note** The maxima are `Finset.sup'` over $[n] = \{1,\dots,n\}$, with a junk value $0$ at $n = 0$ (never used).
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, §3.3, p. 11 (PDF p. 12); Appendix B.6, pp. 45–46 (PDF pp. 46–47)

import Mathlib

namespace BudgetWelfare

/-- `α⋆(n) = max_{ℓ ∈ [n]} nℓ / (n + ℓ(ℓ − 1))` (§3.3, p. 11, PDF p. 12).

**Formalization Note** A maximum over the finite nonempty set `[n] = {1, …, n}` (`Finset.sup'`);
the value at `n = 0` (empty `[n]`) is a junk `0` and is never used. -/
noncomputable def alphaStar (n : ℕ) : ℝ :=
  if h : (Finset.Icc 1 n).Nonempty then
    (Finset.Icc 1 n).sup' h (fun ℓ : ℕ => (n : ℝ) * ℓ / ((n : ℝ) + (ℓ : ℝ) * ((ℓ : ℝ) - 1)))
  else 0

/-- `β⋆(m) = (√m + 1)/2` (§3.3, p. 11, PDF p. 12). -/
noncomputable def betaStar (m : ℕ) : ℝ := (Real.sqrt m + 1) / 2

/-- The constant of Propositions 15–16 (Appendix B.6, pp. 45–46, PDF pp. 46–47):
`max_{ℓ ∈ [n]} nℓ / (n + (ℓ − 1)²)`.

**Formalization Note** As for `alphaStar`, a maximum over `[n] = {1, …, n}`, with a junk `0` at
`n = 0` (never used). -/
noncomputable def ladderBound (n : ℕ) : ℝ :=
  if h : (Finset.Icc 1 n).Nonempty then
    (Finset.Icc 1 n).sup' h (fun ℓ : ℕ => (n : ℝ) * ℓ / ((n : ℝ) + ((ℓ : ℝ) - 1) ^ 2))
  else 0

end BudgetWelfare


