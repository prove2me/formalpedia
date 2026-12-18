-- Prove2me | Definitions.hex_a6.hex_34.Def_ScreeningTollsDamages_PiecewiseCkOn
-- name    : ScreeningTollsDamages_PiecewiseCkOn
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:12.781906+00:00
-- url     : https://prove2.me/theorems/a634920a-0981-5139-8a10-d950bdbc18c6
-- title:
--   Piecewise $C^k$ functions and Assumption 2 (piecewise $C^1$ quality rules)
-- statement:
--   A function $f$ is piecewise $C^k$ on $[lo, hi]$ if there are break points $lo = t_0 < \dots < t_n = hi$ such that on each open piece $(t_i, t_{i+1})$ it agrees with a function that is $C^k$ on the closed piece $[t_i, t_{i+1}]$ (finitely many jumps and kinks are allowed). **Assumption 2**: the quality rule $x : [0,L]^2 \to [0,1]$ is piecewise continuously differentiable in each dimension of the type ($L = 1$ in the baseline, $L = 1/\underline r$ in Corollary 2).
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Assumption 2, p. 14

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism

namespace ScreeningTollsDamages

/-- `f` is **piecewise `Cᵏ` on `[lo, hi]`**: there are finitely many break points
`lo = t₀ < t₁ < ⋯ < tₙ = hi` such that on every piece `f` agrees, on the open piece
`(tᵢ, tᵢ₊₁)`, with a function that is `Cᵏ` on the closed piece `[tᵢ, tᵢ₊₁]` (one-sided
derivatives at its end points). Finitely many discontinuities and kinks are allowed
(arXiv:2508.04456v6, Assumption 2, p. 14). -/
def PiecewiseCkOn (k : ℕ) (f : ℝ → ℝ) (lo hi : ℝ) : Prop :=
  ∃ (n : ℕ) (t : Fin (n + 1) → ℝ), StrictMono t ∧ t 0 = lo ∧ t (Fin.last n) = hi ∧
    ∀ i : Fin n, ∃ g : ℝ → ℝ, ContDiffOn ℝ k g (Set.Icc (t i.castSucc) (t i.succ)) ∧
      Set.EqOn f g (Set.Ioo (t i.castSucc) (t i.succ))

/-- **Assumption 2** (p. 14) on the type square `[0, L]²`: the quality rule
`x : [0, L]² → [0, 1]` is piecewise continuously differentiable in each dimension of the type,
i.e. `a ↦ x(a, b)` is piecewise `C¹` on `[0, L]` for every `b`, and `b ↦ x(a, b)` is piecewise
`C¹` on `[0, L]` for every `a`. (Corollary 2 uses `L = 1 / r̲`.) -/
def Assumption2 (L : ℝ) (M : Mechanism) : Prop :=
  (∀ b ∈ Set.Icc 0 L, PiecewiseCkOn 1 (fun a => M.qual (a, b)) 0 L) ∧
    ∀ a ∈ Set.Icc 0 L, PiecewiseCkOn 1 (fun b => M.qual (a, b)) 0 L

end ScreeningTollsDamages


