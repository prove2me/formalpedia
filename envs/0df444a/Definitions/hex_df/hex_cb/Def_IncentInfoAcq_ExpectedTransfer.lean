-- Prove2me | Definitions.hex_df.hex_cb.Def_IncentInfoAcq_ExpectedTransfer
-- name    : IncentInfoAcq_ExpectedTransfer
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:18.006074+00:00
-- url     : https://prove2.me/theorems/dfcb4bc3-8a45-5a42-980a-b434d02e179e
-- title:
--   Admissible transfers, cutoff transfers, expected transfer $E(\lambda;t)$, truthful reporting and $\hat E(\lambda;t)$
-- statement:
--   An **admissible transfer** $t$ is a measurable function of the prediction error $\theta - a$ with values in $[0,1]$ that vanishes at $\pm\infty$; transfers are paid in utils. The **cutoff transfer** with cutoff $d$ pays $1$ when $|\theta - a| \le d$ and $0$ otherwise.
--
--   After a signal at precision $\lambda > 0$ the agent reports $a$; writing $x = \theta - s$ and $b = a - s$, his expected transfer is $\int t(x - b)\,\phi(x;0,\lambda)\,dx$, and
--   $$E(\lambda; t) = \max_a \int t(\theta' - a)\,\phi(\theta'; s, \lambda)\,d\theta' = \sup_b \int t(x-b)\,\phi(x;0,\lambda)\,dx, \qquad E(0;t) = 0 .$$
--   The transfer **induces truthful reporting** at $\lambda$ if $b = 0$ attains this maximum. $\hat E(\lambda;t) = \int t(x)\phi(x;0,\lambda)\,dx$ is the expected transfer when the agent must report truthfully ($\hat E(0;t) = 0$).
--
--   **Formalization Note** The maximum is written as a supremum of a set contained in $[0,1]$; it is attained (Lemma 5).
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, §2, pp. 9–10; §4, p. 13; Appendix C, p. 43

import Mathlib
import Definitions.hex_2b.hex_8f.Def_IncentInfoAcq_SignalDensity

namespace IncentInfoAcq

/-- An **admissible transfer rule** (arXiv:2410.13978v5, §2, p. 9): `t` is a function of the
prediction error `θ − a`, takes values in `[0, 1]` (limited liability and a budget normalized to
`1`) and vanishes at infinity, `lim_{x → ±∞} t(x) = 0`. Transfers are paid in utils (p. 10).

**Formalization Note** Measurability of `t` is required so that expected transfers are integrals
of measurable functions. -/
def IsAdmissible (t : ℝ → ℝ) : Prop :=
  Measurable t ∧ (∀ x, 0 ≤ t x ∧ t x ≤ 1) ∧ Filter.Tendsto t (Filter.cocompact ℝ) (nhds 0)

/-- The **cutoff transfer** with cutoff `d` (arXiv:2410.13978v5, §4, p. 13, Figure 1): it pays `1`
when `|θ − a| ≤ d` and `0` otherwise. -/
noncomputable def cutoff (d : ℝ) : ℝ → ℝ :=
  fun x => if |x| ≤ d then 1 else 0

/-- The agent's expected transfer at precision `λ` when he displaces his report by `b = a − s`
from his signal (arXiv:2410.13978v5, §2, p. 10 and footnote 14):
`∫ t(x − b) φ(x; 0, λ) dx`, where `x = θ − s` (so `θ − a = x − b`). -/
noncomputable def reportPayoff (ϕ : ℝ → ℝ) (lam : ℝ) (t : ℝ → ℝ) (b : ℝ) : ℝ :=
  ∫ x, t (x - b) * sigDens ϕ x 0 lam

/-- The agent's **expected transfer** (arXiv:2410.13978v5, §2, p. 10):
`E(λ; t) = max_a ∫ t(θ′ − a) φ(θ′; s, λ) dθ′`, which does not depend on `s`; `E(0; t) = 0`
(footnote 12).

**Formalization Note** The maximum over the report is written over the report displacement
`b = a − s` and as the supremum of the set of payoffs, which lies in `[0, 1]` for an admissible `t`
(so the real `sSup` is the true supremum); that it is attained is Lemma 5. -/
noncomputable def E (ϕ : ℝ → ℝ) (lam : ℝ) (t : ℝ → ℝ) : ℝ :=
  if 0 < lam then sSup (Set.range fun b => reportPayoff ϕ lam t b) else 0

/-- The transfer `t` **induces truthful reporting** at precision `λ` (arXiv:2410.13978v5, §3,
p. 12): reporting the signal, `b = 0`, is an optimal report. -/
def IsTruthful (ϕ : ℝ → ℝ) (lam : ℝ) (t : ℝ → ℝ) : Prop :=
  ∀ b, reportPayoff ϕ lam t b ≤ reportPayoff ϕ lam t 0

/-- The expected transfer when the agent must report truthfully,
`Ê(λ; t) = ∫ t(θ′) φ(θ′; 0, λ) dθ′` (arXiv:2410.13978v5, Appendix C, p. 43, and Appendix B,
p. 38), with `Ê(0; t) = 0` as for `E`. -/
noncomputable def Ehat (ϕ : ℝ → ℝ) (lam : ℝ) (t : ℝ → ℝ) : ℝ :=
  if 0 < lam then reportPayoff ϕ lam t 0 else 0

end IncentInfoAcq


