-- Prove2me | Definitions.hex_2a.hex_8d.Def_FourierLLogL
-- name    : FourierLLogL
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T22:40:30.462768+00:00
-- url     : https://prove2.me/theorems/2a8d021f-c416-50ba-a4d3-177c8bb039da
-- title:
--   The circle R/2πZ with positive period (OpenAI's L log L Fourier-convergence challenge)
-- statement:
--   The single definition of OpenAI's comparator challenge `lean/ComparatorChallenges/FourierLLogL.lean` (openai/math, result family 075), copied unchanged except that `import Mathlib` is narrowed to one Mathlib module (the declaration elaborates to the same term). The paper sets up the circle on p. 2: “Let $\mathbb{T} = \mathbb{R}/(2\pi\mathbb{Z})$, with normalized Lebesgue measure $d\mu(x) = dx/(2\pi)$.”
--
--   **The period.** `OAI.FourierLLogL.circlePeriod_pos` is an instance recording the fact $0 < 2\pi$. Mathlib's Fourier analysis on the additive circle $\mathbb{R}/T\mathbb{Z}$ requires the positivity of the period $T$ in this form, so the instance makes the Mathlib objects for $T = 2\pi$ available: the normalized Haar measure `AddCircle.haarAddCircle` (total mass $1$), the characters `fourier k`, $x \mapsto e^{ikx}$, and the coefficients `fourierCoeff f k`, the integral of $e^{-ikx} f(x)$ against that measure. The bundle declares nothing else.
--
--   **Written out in the theorem statement.** The paper's three further definitions are not declarations of the bundle; the statement of Theorem 1.1 spells them out with Mathlib's objects. Coefficients and partial sums (p. 2): “For an integrable complex-valued function $f$, write $$\widehat{f}(k) = \int_{\mathbb{T}} f(x) e^{-ikx}\, d\mu(x), \qquad S_N f(x) = \sum_{k=-N}^{N} \widehat{f}(k) e^{ikx}.$$” The class (p. 2): “The endpoint question concerns the Orlicz class $$L \log L(\mathbb{T}) = \left\{ f : \int_{\mathbb{T}} |f(x)| \log(2 + |f(x)|)\, d\mu(x) < \infty \right\}.$$”
-- source:
--   OpenAI, Almost-everywhere Fourier convergence in L log L, OpenAI Math Release preprint, September 23, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Almost-everywhere-Fourier-convergence-in-L-log-L-September-23-2026/paper.pdf, p. 2, §1 (the circle with period 2π); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FourierLLogL.lean (result family 075), Apache License 2.0

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace OAI.FourierLLogL

instance circlePeriod_pos : Fact (0 < 2 * Real.pi) :=
  ⟨mul_pos (by norm_num) Real.pi_pos⟩

end OAI.FourierLLogL


