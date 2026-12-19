-- Prove2me | Definitions.hex_b7.hex_f3.Def_DeliberationMatching_QuantileView
-- name    : DeliberationMatching_QuantileView
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:29:26.753577+00:00
-- url     : https://prove2.me/theorems/b7f3d204-8eb5-5455-b95a-65759e17dfec
-- title:
--   The quantile view on $[0,1]$: step functions, matchings of masses and favourable mass
-- statement:
--   In the view of Remark 5.6 the voters are $[0,1]$ with Lebesgue measure, $X$ is nonincreasing and $Y$ nondecreasing, both **step functions** (finitely many values on $[0,1]$). $|AC|=\mathrm{Leb}\{s\in[0,1]:X(s)\ge0\}$ and $|BC|=\mathrm{Leb}\{s\in[0,1]:Y(s)<0\}$. A **matching of masses** between blocks $I$ and $J$ is a measure $\pi$ on $\mathbb R^2$ whose marginals are at most Lebesgue measure on $I$ and on $J$, with total mass $m$ ($m=\min(|I|,|J|)$ for a maximum matching). Its favourable mass for the signed variable $S$ is $\pi\{(s,t):S(s)+S(t)\ge0\}$.
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Remark 5.6 and Table 1, pp. 16–18 (PDF 18–20)

import Mathlib

set_option autoImplicit false

namespace DeliberationMatching

open MeasureTheory

/-- `X` is a **step function on `[0, 1]`**: it takes finitely many values there.

arXiv:2511.00986v2, Remark 5.6, p. 16 (PDF 18): "As we assumed that the metric space is finite,
X and Y will be piecewise constant step functions." -/
def IsStepOn01 (X : ℝ → ℝ) : Prop :=
  (X '' Set.Icc (0 : ℝ) 1).Finite

/-- A **matching of masses in the quantile view** between the voter blocks `I` and `J` of `[0, 1]`
(Lebesgue mass): a measure `π` on `ℝ × ℝ` whose first marginal is at most Lebesgue measure on `I`,
whose second marginal is at most Lebesgue measure on `J`, and whose total mass is `m`
(`m = min(|I|, |J|)` for a maximum matching).

arXiv:2511.00986v2, Remark 5.6, p. 16 (PDF 18) ("Recall V is normalized into unit mass so it
naturally maps to [0, 1]") and Section 5.4, pp. 16–18 (PDF 18–20). -/
def IsQuantileMatching (I J : Set ℝ) (m : ℝ) (π : Measure (ℝ × ℝ)) : Prop :=
  π.map Prod.fst ≤ volume.restrict I ∧ π.map Prod.snd ≤ volume.restrict J ∧
    π Set.univ = ENNReal.ofReal m

/-- The matched mass whose deliberation favours the first candidate, for the signed variable
`S` (`S = X`: `A ≻ C` pairs, `X(u) + X(v) ⩾ 0`; `S = Y`: `C ≻ B` pairs, `Y(u) + Y(v) ⩾ 0`). -/
noncomputable def quantileWins (S : ℝ → ℝ) (π : Measure (ℝ × ℝ)) : ℝ :=
  (π {p | 0 ≤ S p.1 + S p.2}).toReal

/-- `|AC| = Leb{s ∈ [0,1] : X(s) ⩾ 0}` (Definition 5.1's convention). For nonincreasing `X`
this set is the initial block `[0, |AC|]` (up to an endpoint). -/
noncomputable def massNonneg (X : ℝ → ℝ) : ℝ :=
  (volume (Set.Icc (0 : ℝ) 1 ∩ {s | 0 ≤ X s})).toReal

/-- `|BC| = Leb{s ∈ [0,1] : Y(s) < 0}`. For nondecreasing `Y` this is the initial block
`[0, |BC|]`. -/
noncomputable def massNeg (Y : ℝ → ℝ) : ℝ :=
  (volume (Set.Icc (0 : ℝ) 1 ∩ {s | Y s < 0})).toReal

end DeliberationMatching


