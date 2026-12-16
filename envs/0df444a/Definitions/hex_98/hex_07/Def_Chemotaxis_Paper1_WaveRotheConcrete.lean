-- Prove2me | Definitions.hex_98.hex_07.Def_Chemotaxis_Paper1_WaveRotheConcrete
-- name    : Chemotaxis_Paper1_WaveRotheConcrete
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:56:31.204678+00:00
-- url     : https://prove2.me/theorems/98072f5f-a6b2-5ead-8964-0f751479f7dd
-- title:
--   Admissibility conditions for concrete Rothe iterates
-- statement:
--   For a frozen profile $u$, the collection defines conditions on an old profile $Z$ and its implicit successor $W$, all on $\mathbb R$. The successor satisfies the implicit step equation with step size $1/\lambda$, is continuous, differentiable, and of class $C^2$, is nonincreasing, and satisfies the frozen wave supersolution inequality. Writing $\mathcal I_h^u$ for the implicit operator at step size $h$ and $\mathcal W^u$ for the frozen wave operator, the pointwise conditions are
--   $$
--   \begin{aligned}
--   \mathcal I_{1/\lambda}^u[W](x)&=Z(x),& |W'(x)|&\le\Lambda,\\
--   0&\le W(x),& W(x)&\le U_{\kappa,M}(x),\\
--   W(x)&\le Z(x),& \mathcal W^u[W](x)&\le0
--   \end{aligned}
--   \qquad (x\in\mathbb R).
--   $$
--   The entry conditions for an iterate require continuity, monotonic nonincrease, nonnegativity, the upper barrier bound, and the same supersolution inequality. They also require that the profile equal the upper barrier or be differentiable, and that it equal the upper barrier or be of class $C^2$. There must exist $L\ge0$ bounding the absolute value of its derivative wherever the profile is differentiable, with the pointwise derivative bound stated on all of $\mathbb R$ using the totalized derivative. The auxiliary barrier estimate bounds this derivative by $\kappa M$ when $\kappa,M\ge0$. Under those sign conditions, the upper barrier meets the entry conditions if it satisfies the supersolution inequality. A successor satisfying the step conditions also meets the entry conditions.
--
--   The entry conditions allow the iteration to start at a supersolution upper barrier without requiring it to be smooth and to continue with each successor satisfying the stated step conditions.
-- source:
--   Chemotaxis/Paper1/WaveRotheConcrete.lean, lines 143-226, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_02.hex_8b.Def_Chemotaxis_Paper1_WaveRotheMaxPrinciple
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Set
noncomputable section
namespace Chemotaxis.Paper1
variable {p : CMParams} {c lam M κ Λ : ℝ} {u : ℝ → ℝ}
/-- Per-step facts for the paper implicit orbit. -/
structure PaperRotheStepFacts
    (p : CMParams) (c lam M κ Λ : ℝ) (u Z W : ℝ → ℝ) : Prop where
  step_op : ∀ x, paperImplicitStepOp p c (1 / lam) u W x = Z x
  cont : Continuous W
  diff : Differentiable ℝ W
  contDiff2 : ContDiff ℝ 2 W
  deriv_le : ∀ x, |deriv W x| ≤ Λ
  nonneg : ∀ x, 0 ≤ W x
  le_barrier : ∀ x, W x ≤ upperBarrier κ M x
  le_old : ∀ x, W x ≤ Z x
  anti : Antitone W
  paperSuper : ∀ x, paperWaveOperator p c u W x ≤ 0
/-- The base shape needed to keep producing paper iterates. -/
structure PaperIterateBase (p : CMParams) (c κ M : ℝ)
    (u Z : ℝ → ℝ) : Prop where
  cont : Continuous Z
  anti : Antitone Z
  nonneg : ∀ x, 0 ≤ Z x
  le_barrier : ∀ x, Z x ≤ upperBarrier κ M x
  diff : Z = upperBarrier κ M ∨ Differentiable ℝ Z
  contDiff2 : Z = upperBarrier κ M ∨ ContDiff ℝ 2 Z
  deriv_le : ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |deriv Z x| ≤ L
  paperSuper : ∀ x, paperWaveOperator p c u Z x ≤ 0
theorem upperBarrier_deriv_abs_le_mul {κ M : ℝ}
    (hκ : 0 ≤ κ) (hM : 0 ≤ M) :
    ∀ x, |deriv (upperBarrier κ M) x| ≤ κ * M := by
  intro x
  by_cases hconst : M < Real.exp (-κ * x)
  · rw [upperBarrier_deriv_eq_zero_of_const_lt hconst]
    simpa using mul_nonneg hκ hM
  · by_cases hexp : Real.exp (-κ * x) < M
    · rw [upperBarrier_deriv_eq_exp_of_lt hexp]
      have hE0 : 0 ≤ expDecay κ x := by
        unfold expDecay
        exact (Real.exp_pos _).le
      have hE_le : expDecay κ x ≤ M := by
        unfold expDecay
        simpa [neg_mul] using hexp.le
      rw [abs_mul, abs_neg, abs_of_nonneg hκ, abs_of_nonneg hE0]
      exact mul_le_mul_of_nonneg_left hE_le hκ
    · have heq : Real.exp (-κ * x) = M :=
        le_antisymm (not_lt.mp hconst) (not_lt.mp hexp)
      rcases eq_or_lt_of_le hκ with hκeq | hκpos
      · subst κ
        have hderiv0 : deriv (upperBarrier 0 M) x = 0 := by
          rw [show upperBarrier 0 M = fun _ : ℝ => min M 1 by
            funext y
            simp [upperBarrier]]
          exact deriv_const x (min M 1)
        rw [hderiv0]
        simp
      · rcases eq_or_lt_of_le hM with hMeq | hMpos
        · subst M
          have hpos : 0 < Real.exp (-κ * x) := Real.exp_pos _
          linarith
        · have hnot :
              ¬ DifferentiableAt ℝ (upperBarrier κ M) x :=
            not_differentiableAt_upperBarrier_of_interface
              (κ := κ) (M := M) (x := x) hκpos hMpos heq
          rw [deriv_zero_of_not_differentiableAt hnot]
          simpa using mul_nonneg hκ hM
theorem upperBarrier_paperIterateBase {κ M : ℝ}
    {p : CMParams} {c : ℝ} {u : ℝ → ℝ}
    (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    (hUbarSuper : ∀ x, paperWaveOperator p c u (upperBarrier κ M) x ≤ 0) :
    PaperIterateBase p c κ M u (upperBarrier κ M) :=
  ⟨upperBarrier_continuous κ M, upperBarrier_antitone hκ,
   fun x => upperBarrier_nonneg hM x, fun _ => le_rfl,
   Or.inl rfl, Or.inl rfl, ⟨κ * M, mul_nonneg hκ hM,
    upperBarrier_deriv_abs_le_mul hκ hM⟩,
   hUbarSuper⟩
theorem PaperRotheStepFacts.toBase
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (h : PaperRotheStepFacts p c lam M κ Λ u Z W) :
    PaperIterateBase p c κ M u W :=
  ⟨h.cont, h.anti, h.nonneg, h.le_barrier, Or.inr h.diff,
    Or.inr h.contDiff2,
    ⟨Λ, le_trans (abs_nonneg (deriv W 0)) (h.deriv_le 0), h.deriv_le⟩,
    h.paperSuper⟩
end Chemotaxis.Paper1
end
end


