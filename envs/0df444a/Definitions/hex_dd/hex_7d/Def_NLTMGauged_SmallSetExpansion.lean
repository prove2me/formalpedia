-- Prove2me | Definitions.hex_dd.hex_7d.Def_NLTMGauged_SmallSetExpansion
-- name    : NLTMGauged_SmallSetExpansion
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:30.811084+00:00
-- url     : https://prove2.me/theorems/dd7d9bd5-1f1e-5631-ba78-03c9d4fb6b6f
-- title:
--   (α, β)-small-set expansion of ternary check matrices (Definition 16)
-- statement:
--   For $0<\alpha\le1$ and $\beta>0$, $H_X,H_Z$ have $(\alpha,\beta)$-small-set expansion if every $y\in\mathbb F_3^n$ with $|y|\le\alpha n$ satisfies $|H_Zy|/m_Z\ge\beta\,\mathrm{dist}(y,S_X)/n$ (145a) and $|H_Xy|/m_X\ge\beta\,\mathrm{dist}(y,S_Z)/n$ (145b).
--
--   **Formalization Note** The ranges $0<\alpha\le1$, $\beta>0$ are part of the predicate.
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Definition 16, p. 28

import Mathlib
import Definitions.hex_ea.hex_69.Def_NLTMGauged_TernaryCSS

/-!
# Small-set expansion (Definition 16)

arXiv:2609.40220v1, Definition 16, p. 28 (PDF 30).

For `0 < α ≤ 1` and `β > 0`, `H_X, H_Z` have `(α, β)`-small-set expansion if every `y ∈ F₃^n`
with `|y| ≤ αn` satisfies `|H_Z y|/m_Z ≥ β dist(y, S_X)/n` (145a) and
`|H_X y|/m_X ≥ β dist(y, S_Z)/n` (145b). The range conditions on `α, β` are part of the predicate.
-/

open Matrix

namespace NLTMGauged

/-- `(α, β)`-small-set expansion of `(H_X, H_Z)` (Eqs. (145a)-(145b)). -/
noncomputable def SmallSetExpansion {n mX mZ : ℕ} (HX : Matrix (Fin mX) (Fin n) (ZMod 3))
    (HZ : Matrix (Fin mZ) (Fin n) (ZMod 3)) (α β : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 0 < β ∧
    ∀ y : Fin n → ZMod 3, (hwt y : ℝ) ≤ α * n →
      β * (hdist y (rowSpace HX) : ℝ) / n ≤ (hwt (HZ *ᵥ y) : ℝ) / mZ ∧
      β * (hdist y (rowSpace HZ) : ℝ) / n ≤ (hwt (HX *ᵥ y) : ℝ) / mX

end NLTMGauged


