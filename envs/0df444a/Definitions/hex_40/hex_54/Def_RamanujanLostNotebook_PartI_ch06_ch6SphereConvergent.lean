-- Prove2me | Definitions.hex_40.hex_54.Def_RamanujanLostNotebook_PartI_ch06_ch6SphereConvergent
-- name    : RamanujanLostNotebook_PartI_ch06_ch6SphereConvergent
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T04:44:23.527492+00:00
-- url     : https://prove2.me/theorems/4054a17a-7f63-5d15-aa67-004be0f5bf57
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 6: ch6SphereConvergent
-- statement:
--   For a continued fraction $d_0+\cfrac{u_1}{d_1+\cfrac{u_2}{d_2+\cdots}}$ with complex partial numerators $u_n$ and denominators $d_n$, let $A_n,B_n$ be its continuants (`ch6Continuants`): $A_{-1}=1$, $A_0=d_0$, $B_{-1}=0$, $B_0=1$ and $X_n=d_nX_{n-1}+u_nX_{n-2}$ for $X\in\{A,B\}$, $n\ge1$. The $n$-th approximant of the reciprocal fraction $1/(d_0+\cdots)$ is $B_n/A_n$.
--
--   This definition returns that approximant as a point of the Riemann sphere $\widehat{\mathbb C}=\mathbb C\cup\{\infty\}$:
--
--   $$
--   \operatorname{ch6SphereConvergent}(u,d)(n)=\begin{cases}\infty, & A_n=0,\\ B_n/A_n\in\mathbb C, & A_n\ne0.\end{cases}
--   $$
--
--   Convergence of this sequence in $\widehat{\mathbb C}$ is convergence of the reciprocal continued fraction in the extended complex plane, where the value $\infty$ is allowed. This is the notion of convergence of Van Vleck's theorem, which Andrews and Berndt use in the proof of Entry 6.5.1; with it Entry 6.5.1 holds on its whole domain, while the finite-limit notion `ch6HasCF` fails at the zeros of the denominator.
--
--   **Formalization Note** The Riemann sphere is Mathlib's one-point compactification `OnePoint ℂ`; $A_n$ and $B_n$ are the second components of the two pairs returned by `ch6Continuants u d n`.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.5.1, p. 162 (convergence of continued fractions in the extended complex plane, as in Van Vleck's theorem cited in the proof).

import Mathlib
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- The n-th reciprocal convergent Bₙ/Aₙ of d₀+u₁/d₁+⋯ as a point of the Riemann sphere `OnePoint ℂ`, with the continuants Aₙ, Bₙ of `ch6Continuants`. A vanishing denominator Aₙ = 0 gives the point ∞. Convergence of these points in `OnePoint ℂ` is convergence of the continued fraction in the extended complex plane, where the value ∞ is allowed. -/
def ch6SphereConvergent (u d : ℕ → ℂ) (n : ℕ) : OnePoint ℂ :=
  if (ch6Continuants u d n).1.2 = 0 then OnePoint.infty
  else (((ch6Continuants u d n).2.2 / (ch6Continuants u d n).1.2 : ℂ) : OnePoint ℂ)

end RamanujanLostNotebook.PartI

end


