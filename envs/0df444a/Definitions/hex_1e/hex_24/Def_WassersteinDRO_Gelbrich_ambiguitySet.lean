-- Prove2me | Definitions.hex_1e.hex_24.Def_WassersteinDRO_Gelbrich_ambiguitySet
-- name    : WassersteinDRO_Gelbrich_ambiguitySet
-- status  : Definition
-- author  : @mikedeng1
-- created : 2026-09-21T02:23:53.077443+00:00
-- url     : https://prove2.me/theorems/1e2413da-ed6c-4d9f-8980-b1c40c90f0f5
-- title:
--   Wasserstein ambiguity set
-- statement:
--   The Wasserstein ambiguity set $B_{\varepsilon,p}(\hat{P}_N)$ of radius $\varepsilon$ around a
--   nominal distribution $\hat P_N$, supported on $\Xi$, is the set of probability measures $Q$
--   on $\Xi$ with $W_p(Q,\hat P_N) \le \varepsilon$.
-- source:
--   Kuhn, Mohajerin Esfahani, Nguyen & Shafieezadeh-Abadeh, Wasserstein Distributionally Robust Optimization, INFORMS TutORials 2019, displayed equation, p. 6, just before eq. (6)

import Mathlib
import Definitions.hex_bb.hex_a1.Def_WassersteinDRO_Gelbrich_wassersteinDistance

open MeasureTheory

namespace WassersteinDRO.Gelbrich

/-- The Wasserstein ambiguity set, Kuhn et al. 2019, p. 6, displayed equation just before
eq. (6). Redefined locally in this chapter's own namespace; see
`Def_WassersteinDRO_Gelbrich_wassersteinDistance` for why. -/
def ambiguitySet {m : ℕ} (ε p : ℝ) (Ξ : Set (EuclideanSpace ℝ (Fin m)))
    (PN : Measure (EuclideanSpace ℝ (Fin m))) : Set (Measure (EuclideanSpace ℝ (Fin m))) :=
  {Q | Q Set.univ = 1 ∧ Q Ξᶜ = 0 ∧ wassersteinDistance p Q PN ≤ ENNReal.ofReal ε}

end WassersteinDRO.Gelbrich


