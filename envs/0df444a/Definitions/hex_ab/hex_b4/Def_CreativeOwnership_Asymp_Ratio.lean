-- Prove2me | Definitions.hex_ab.hex_b4.Def_CreativeOwnership_Asymp_Ratio
-- name    : CreativeOwnership_Asymp_Ratio
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:40.953481+00:00
-- url     : https://prove2.me/theorems/abb4e710-7f2e-55a3-b9d7-0a29b957b915
-- title:
--   Permissible ratio $r_g(C)$, the random corpus $C_n$ and uniform lower semicontinuity (§4, Definition 7)
-- statement:
--   $r_g(C)=\mathrm{Vol}(p_g(C))/\mathrm{Vol}(g(C))$ in $[0,\infty]$ with Lebesgue (outer) measure (p. 20); $C_n=\{X_1,\dots,X_n\}$ (p. 21; indices from $0$ in Lean); $g$ is **ULS** if $\forall\varepsilon>0\,\exists\delta>0\,\forall C\ni0$, $(1-\varepsilon)g(C)\subseteq g((1-\delta)C)$ (Definition 7, p. 22).
-- source:
--   Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1, pp. 20–22, §4 and Definition 7

import Mathlib
import Definitions.hex_76.hex_62.Def_CreativeOwnership_Core_Permissible

open MeasureTheory
open scoped Pointwise ENNReal

namespace CreativeOwnership

variable {E : Type*}

/-- §4 (p. 20): the permissible ratio `r_g(C) := Vol(p_g(C)) / Vol(g(C))`, with `Vol` the
Lebesgue (outer) measure `volume`, in `ℝ≥0∞`. -/
noncomputable def permissibleRatio [MeasureSpace E] (g : Generator E) (C : Set E) : ℝ≥0∞ :=
  volume (permissibleSet g C) / volume (g C)

/-- §4 (p. 21): the random corpus of the first `n` creations. The paper's `X_1, X_2, …` are
`X 0, X 1, …` here, so `corpus X n ω = {X_1(ω), …, X_n(ω)} = C_n(ω)`. -/
def corpus {Ω : Type*} (X : ℕ → Ω → E) (n : ℕ) (ω : Ω) : Set E :=
  (fun i => X i ω) '' Set.Iio n

/-- Definition 7 (p. 22): `g` is uniformly lower semicontinuous (ULS) if for every `ε > 0` there is
`δ > 0` such that for every corpus `C` with `0 ∈ C`, `(1 - ε) • g(C) ⊆ g((1 - δ) • C)` (pointwise
scalar dilation about the origin). -/
def IsULS [AddCommGroup E] [Module ℝ E] (g : Generator E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ C : Set E, (0 : E) ∈ C → (1 - ε) • g C ⊆ g ((1 - δ) • C)

end CreativeOwnership


