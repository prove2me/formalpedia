-- Prove2me | Definitions.hex_78.hex_b3.Def_WinningLimitAverage_ImpartialCulture
-- name    : WinningLimitAverage_ImpartialCulture
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:49.646993+00:00
-- url     : https://prove2.me/theorems/78b3f782-4f61-57c1-9c4d-d9ce10f5da6c
-- title:
--   Impartial culture $\mathrm{IC}(n,m)$ and the probability functions $f_{\alpha,k}$, $g_{\alpha,k}$ (Definitions 2.3–2.4)
-- statement:
--   Under the **impartial culture** $\mathrm{IC}(n,m)$ each voter's ranking is drawn independently and uniformly from the $m!$ linear orders of $[m]$.
--
--   **Definition 2.3.** $f_{\alpha,k}(n,m)=\Pr_{\mathcal P\sim\mathrm{IC}(n,m)}[\exists S\subseteq[m],\ |S|=k,\ S\text{ is }\alpha\text{-winning in }\mathcal P]$.
--
--   **Definition 2.4.** $g_{\alpha,k}(n,m)=\Pr_{\mathcal P\sim\mathrm{IC}(n,m)}[\exists S\subseteq[m],\ |S|=k,\ S\text{ is }\alpha\text{-dominating in }\mathcal P]$.
--
--   **Formalization Note** The i.i.d. uniform law on rankings is the uniform law on the $(m!)^n$ profiles, so a probability is a count of profiles divided by $(m!)^n$. Committees have exactly $k$ members.
-- source:
--   Lin, Qin, Wang, and Xia, Winning in the Limit: Average-Case Committee Selection with Many Candidates, arXiv:2602.04815v1, §2, printed p. 7, PDF 8

import Mathlib
import Definitions.hex_7f.hex_cf.Def_WinningLimitAverage_Profile

namespace WinningLimitAverage

open Classical in
/-- The **impartial culture** `IC(n, m)` (printed p. 7, PDF 8): every voter's ranking is drawn
independently and uniformly from the `m!` linear orders of `[m]`, i.e. the profile is uniform over
the `(m!)^n` profiles. `icProb n m E = Pr_{𝒫 ∼ IC(n,m)}[E(𝒫)]`.

**Formalization Note** The product of `n` independent uniform distributions on `Perm(m)` is the
uniform distribution on `Profile n m = Fin n → Perm (Fin m)`, so the probability of an event is the
number of profiles in it divided by `(m!)^n`. -/
noncomputable def icProb (n m : ℕ) (E : Profile n m → Prop) : ℝ :=
  ((Finset.univ.filter E).card : ℝ) / (Fintype.card (Profile n m) : ℝ)

/-- **Definition 2.3** (`α`-winning probability function, printed p. 7, PDF 8):
`f_{α,k}(n, m) := Pr_{𝒫 ∼ IC(n,m)}[∃ S ⊆ [m], |S| = k and S is α-winning in 𝒫]`. -/
noncomputable def winningProb (α : ℝ) (k n m : ℕ) : ℝ :=
  icProb n m fun P => ∃ S : Finset (Fin m), S.card = k ∧ IsAlphaWinning P α S

/-- **Definition 2.4** (`α`-dominating probability function, printed p. 7, PDF 8):
`g_{α,k}(n, m) := Pr_{𝒫 ∼ IC(n,m)}[∃ S ⊆ [m], |S| = k and S is α-dominating in 𝒫]`. -/
noncomputable def dominatingProb (α : ℝ) (k n m : ℕ) : ℝ :=
  icProb n m fun P => ∃ S : Finset (Fin m), S.card = k ∧ IsAlphaDominating P α S

end WinningLimitAverage


