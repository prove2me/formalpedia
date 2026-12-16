-- Prove2me | Definitions.hex_21.hex_55.Def_Chemotaxis_Paper1_WholeLineChiPosEquilibriumRoot
-- name    : Chemotaxis_Paper1_WholeLineChiPosEquilibriumRoot
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:21:07.939033+00:00
-- url     : https://prove2.me/theorems/2155c491-d645-59a6-b329-6e828adf8c4e
-- title:
--   Existence and selection of an exact scalar equilibrium ceiling
-- statement:
--   The scalar equilibrium function $F(M)=M^\alpha-\chi M^{m+\gamma-1}-1$ is continuous on $[1,\infty)$. If $\chi\ge0$ and $m+\gamma-1<\alpha$, then, with $M_{\mathrm{par}}$ denoting the explicit parameter ceiling,
--   $$
--   \exists M\in\mathbb R\quad 1\le M\le M_{\mathrm{par}}\quad\text{and}\quad F(M)=0.
--   $$
--   The selected ceiling $M_*$ is one such root under these hypotheses and is defined to be $1$ otherwise.
--
--   The continuity and existence statements are auxiliary facts. The selection defines an exact scalar equilibrium ceiling in the stated regime and assigns a default value outside it without asserting that the default is a root.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosEquilibriumRoot.lean, lines 20-66, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ef.hex_57.Def_Chemotaxis_Paper1_WholeLineChiPosEquilibriumCeiling
import Definitions.hex_a9.hex_b3.Def_Chemotaxis_Paper1_WholeLineChiPosSupercriticalCeiling
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The positive-branch scalar equilibrium equation is continuous on the
half-line starting at `1`. -/
theorem continuousOn_chiPosEquilibriumEq_Ici (p : CMParams) :
    ContinuousOn (chiPosEquilibriumEq p) (Set.Ici 1) := by
  have hα : Continuous (fun M : ℝ => M ^ p.α) :=
    Real.continuous_rpow_const (zero_le_one.trans p.hα)
  have hq : (0 : ℝ) ≤ p.m + p.γ - 1 := by
    linarith [p.hm, p.hγ]
  have hpow : Continuous (fun M : ℝ => M ^ (p.m + p.γ - 1)) :=
    Real.continuous_rpow_const hq
  exact (hα.sub (continuous_const.mul hpow)).sub continuous_const |>.continuousOn
/-- In the supercritical nonnegative-sensitivity regime, an exact equilibrium
lies between `1` and the explicit parameter ceiling. -/
theorem exists_chiPosEquilibriumRoot
    (p : CMParams) (hχ : 0 ≤ p.χ)
    (hsuper : p.m + p.γ - 1 < p.α) :
    ∃ M, 1 ≤ M ∧ M ≤ wholeLineCauchyParameterCeiling p ∧
      chiPosEquilibriumEq p M = 0 := by
  let C : ℝ := wholeLineCauchyParameterCeiling p
  have h1C : (1 : ℝ) ≤ C :=
    one_le_wholeLineCauchyParameterCeiling_of_supercritical p hsuper
  have hlarge : 1 + p.χ ≤ C ^ (p.α - (p.m + p.γ - 1)) :=
    wholeLineCauchyParameterCeiling_pow_gap_of_supercritical
      p hχ hsuper (le_refl C)
  have hCnonneg : 0 ≤ chiPosEquilibriumEq p C :=
    chiPosEquilibriumEq_pos_of_large p hχ hsuper h1C hlarge
  have h1nonpos : chiPosEquilibriumEq p 1 ≤ 0 := by
    rw [chiPosEquilibriumEq_one]
    linarith
  have hcont : ContinuousOn (chiPosEquilibriumEq p) (Set.Icc 1 C) :=
    (continuousOn_chiPosEquilibriumEq_Ici p).mono Set.Icc_subset_Ici_self
  have hzero : (0 : ℝ) ∈
      Set.Icc (chiPosEquilibriumEq p 1) (chiPosEquilibriumEq p C) :=
    ⟨h1nonpos, hCnonneg⟩
  rcases intermediate_value_Icc h1C hcont hzero with ⟨M, hM, heq⟩
  exact ⟨M, hM.1, hM.2, heq⟩
/-- The selected exact positive-sensitivity equilibrium ceiling.  Outside the
supercritical nonnegative-sensitivity regime, where the required root need not
exist in the prescribed interval, the definition uses the harmless default
value `1`. -/
def chiPosEquilibriumCeiling (p : CMParams) : ℝ :=
  if h : 0 ≤ p.χ ∧ p.m + p.γ - 1 < p.α then
    Classical.choose (exists_chiPosEquilibriumRoot p h.1 h.2)
  else
    1
end Chemotaxis.Paper1
end
end


