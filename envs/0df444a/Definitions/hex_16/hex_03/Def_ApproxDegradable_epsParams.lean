-- Prove2me | Definitions.hex_16.hex_03.Def_ApproxDegradable_epsParams
-- name    : ApproxDegradable_epsParams
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:50.023391+00:00
-- url     : https://prove2.me/theorems/1603b54d-8391-599e-af74-a302c2d622e7
-- title:
--   Degradability parameter $\varepsilon_\Phi$ (20) and close-anti-degradability parameter $\tilde\varepsilon_\Phi$
-- statement:
--   - $\varepsilon_\Phi=\inf\{\|\Phi^c-\Xi\circ\Phi\|_\diamond:\Xi:S(B)\to S(E)\text{ cptp}\}$ (Eq. (20), p. 10), the smallest $\varepsilon$ such that $\Phi$ is $\varepsilon$-degradable.
--   - $\tilde\varepsilon_\Phi=\inf\{\|\Phi-\Xi\|_\diamond:\Xi:S(A)\to S(B)\text{ anti-degradable}\}$ (p. 19), the smallest $\varepsilon$ such that $\Phi$ is $\varepsilon$-close-anti-degradable.
--
--   **Formalization Note** Both are real infima (`⨅`). For a nonzero input space the families are nonempty (replacement channels $\sigma\mapsto\operatorname{tr}(\sigma)\tau$ are channels into any nonzero space and are anti-degradable) and bounded below by $0$, so these are the true infima; the theorems that use them assume a nonempty input type. On an empty input the value would be the junk $0$.
-- source:
--   D. Sutter, V. B. Scholz, A. Winter, R. Renner, Approximate Degradable Quantum Channels, arXiv:1412.0980v3, p. 10, Eq. (20); p. 19

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_93.hex_a5.Def_WildeQIT_diamondNorm
import Definitions.hex_fd.hex_e2.Def_ApproxDegradable_Channels
import Definitions.hex_f5.hex_5b.Def_ApproxDegradable_Degradable

/-!
Sutter, Scholz, Winter, Renner, *Approximate Degradable Quantum Channels*, arXiv:1412.0980v3,
p. 10, Eq. (20): "The smallest possible parameter ε such that Φ is ε-degradable is given by
ε_Φ := inf_Ξ ‖Φc − Ξ ∘ Φ‖⋄ s.t. Ξ : S(B) → S(E) is cptp"; p. 19: "the smallest parameter ε such
that Φ is ε-close-anti-degradable is given by ε̃_Φ := inf_Ξ ‖Φ − Ξ‖⋄ s.t. Ξ = Θ ∘ Ξc,
Ξ : S(A) → S(B) is cptp, Θ : S(E) → S(B) is cptp."
-/

open Matrix

namespace ApproxDegradable

open Classical in
/-- The degradability parameter `ε_Φ` of Eq. (20): the infimum of `‖Φc − Ξ ∘ Φ‖⋄` over all
channels `Ξ : S(B) → S(E)`. Real infimum: for a nonzero input space the family is nonempty
(replacement channels) and bounded below by `0`, so this is the true infimum. -/
noncomputable def epsDeg {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : WildeQIT.QChannel a b) : ℝ :=
  ⨅ Ξ : WildeQIT.QChannel b N.ι, WildeQIT.diamondNorm (complChannel N) (compChannel Ξ N)

/-- The close-anti-degradability parameter `ε̃_Φ` (p. 19): the infimum of `‖Φ − Ξ‖⋄` over all
anti-degradable channels `Ξ : S(A) → S(B)`. Real infimum: for a nonzero input space the family
is nonempty (replacement channels are anti-degradable) and bounded below by `0`. -/
noncomputable def epsTilde {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : WildeQIT.QChannel a b) : ℝ :=
  ⨅ Ξ : {Ξ : WildeQIT.QChannel a b // IsAntiDegradable Ξ}, WildeQIT.diamondNorm N Ξ.1

end ApproxDegradable


