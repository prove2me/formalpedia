-- Prove2me | Definitions.hex_68.hex_87.Def_ScreeningFrontiers_Applications
-- name    : ScreeningFrontiers_Applications
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:07.769906+00:00
-- url     : https://prove2.me/theorems/6887144a-af63-5324-a622-5df54b8e9299
-- title:
--   Main-model regularity on an allocation set; augmenting with the outside option
-- statement:
--   `IsRegularValueOn S tl th w`: $\underline t<\overline t$, $w$ continuous on $S\times[\underline t,\overline t]$, differentiable in $t$ with a derivative continuous on $S\times[\underline t,\overline t]$ (the main model's regularity, p. 10). `withOutside w` extends $w$ to $E\oplus\{\emptyset\}$ by $v(\emptyset,t)=0$; `outsideOpt` is $\emptyset$.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Section 2, p. 10

import Mathlib

open Set

namespace ScreeningFrontiers

variable {E : Type*}

/-- The main model's regularity of a value function on a set of allocations `S`
(arXiv:2602.20087v2, Section 2, p. 10): `t̲ < t̄`, `w` is continuous on `S × [t̲, t̄]`, and `w` is
differentiable in `t` with a derivative `w_t` that is continuous on `S × [t̲, t̄]` (one-sided at the
endpoints). Strict monotonicity in `t` is stated separately in each application. -/
def IsRegularValueOn [TopologicalSpace E] (S : Set E) (tl th : ℝ) (w : E → ℝ → ℝ) : Prop :=
  tl < th ∧ ContinuousOn (fun z : E × ℝ => w z.1 z.2) (S ×ˢ Icc tl th) ∧
    ∃ wt : E → ℝ → ℝ, ContinuousOn (fun z : E × ℝ => wt z.1 z.2) (S ×ˢ Icc tl th) ∧
      ∀ e ∈ S, ∀ t ∈ Icc tl th, HasDerivWithinAt (w e) (wt e t) (Icc tl th) t

/-- An allocation space `E` augmented with the outside option `∅` (arXiv:2602.20087v2, p. 10):
`Sum.inl e` is the allocation `e` and `Sum.inr ()` is `∅`. -/
def outsideOpt : E ⊕ Unit := Sum.inr ()

/-- The value on the augmented space: `w` on `E` and `0` at the outside option. -/
def withOutside (w : E → ℝ → ℝ) : E ⊕ Unit → ℝ → ℝ
  | Sum.inl e, t => w e t
  | Sum.inr _, _ => 0

end ScreeningFrontiers


