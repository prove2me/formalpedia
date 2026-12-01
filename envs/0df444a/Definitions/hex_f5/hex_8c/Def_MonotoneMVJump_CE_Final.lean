-- Prove2me | Definitions.hex_f5.hex_8c.Def_MonotoneMVJump_CE_Final
-- name    : MonotoneMVJump_CE_Final
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T05:00:48.164062+00:00
-- url     : https://prove2.me/theorems/f58c13ec-546d-5d8f-a37b-9e82a992003e
-- title:
--   Theorem 9 is false as formalized
-- statement:
--   **Theorem.** It is not true that for every market satisfying the standing assumptions, the conditions of Proposition 1, a Hopf–Cole solution $G$, a factor process $Z$, $\theta>0$ and $x$, one has
--   $$\sup_{\pi\in\mathcal B}U_\theta(X^\pi_T)=\sup_{\pi\in\mathcal A}V^{\mathcal Q^t}_\theta(X^\pi_T)\iff\text{Assumption 1}$$
--   (together with the analogous statement for $\mathcal Q_0$).
--
--   In the counterexample market (jump sizes with $\int p^2d\nu<\infty$ but $\int|p|^3d\nu=\infty$), Assumption 1 holds, the MV value is strictly larger than $x$, and the MMV value over Doléans-Dade measures is at most $x$. The paper's proof implicitly uses boundedness of $\zeta\gamma$, which fails here.
--
--   **Formalization Note** This file is one module of a machine-checked counterexample to Theorem 9 of the source paper; the modules are chained by imports and the final module `Def_MonotoneMVJump_CE_Final` proves `MonotoneMVJump.Compare.CE.theorem_9_false`.
-- source:
--   Counterexample to Theorem 9 (p. 28) of Li, Liang, Pang, *Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model*, https://arxiv.org/abs/2211.14473v2 (Definition 2 p. 7, Definition 3 p. 19, Assumption 1 p. 27, Theorem 9 p. 28)

import Mathlib
import Definitions.hex_69.hex_93.Def_MonotoneMVJump_CE_MMV
import Theorems.hex_04.hex_6c.Thm_ProbabilityTheory_exists_isPoissonPointFamily

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.CE

/-- Theorem 9 is false: in a market whose jump sizes have finite variance but infinite third
moment, the MV value strictly exceeds the MMV value over Doléans-Dade measures while
Assumption 1 holds. -/
theorem theorem_9_false : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] (M : Market Ω) (_ : M.Standing)
    (_ : PropOneConditions M) (G : ℝ → ℝ → ℝ) (_ : IsGSolution M G)
    (t : ℝ≥0) (_ : t < M.T) (z : ℝ) (Z : ℝ≥0 → Ω → ℝ) (_ : M.IsFactor t z Z)
    (θ : ℝ) (_ : 0 < θ) (x : ℝ),
    (M.mvValue t θ x Z = M.mmvValueQt t θ x Z ↔ Assumption1 M G t Z) ∧
      (M.mvValue t θ x Z = M.mmvValueQ0 t θ x Z ↔ Assumption1 M G t Z)) := by
  intro h
  obtain ⟨Ωp, mΩp, μp, K, X, hμ, hd⟩ := ProbabilityTheory.exists_isPoissonPointFamily mI
  haveI := hμ
  have hK := hd.measurable_count
  have hX := hd.measurable_point
  have h1 := (h (M0 μp K X) (standing_M0 K X hK hX hd) (propOne _ _ _) Gce (isGSolution _ _ _)
    0 (by show (0 : ℝ≥0) < 1; norm_num) 0 Zf (isFactor_Zf K X hK hX hd) 1 one_pos 0).1
  have heq := h1.2 (assumption1 (P0 μp) W0 (N00 K X) 0 Zf)
  have hlt := lt_mvValue K X hK hX hd 1 one_pos 0
  have hle := mmvValueQt_le K X hK hX hd 1 0
  rw [heq] at hlt
  exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)

end MonotoneMVJump.Compare.CE


