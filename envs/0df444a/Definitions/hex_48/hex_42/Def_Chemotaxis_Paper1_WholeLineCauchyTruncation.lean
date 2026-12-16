-- Prove2me | Definitions.hex_48.hex_42.Def_Chemotaxis_Paper1_WholeLineCauchyTruncation
-- name    : Chemotaxis_Paper1_WholeLineCauchyTruncation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:55:59.022849+00:00
-- url     : https://prove2.me/theorems/48427fec-b5b2-5e99-b3d3-fb119cb0160d
-- title:
--   Strip truncation of whole-line chemotaxis nonlinearities
-- statement:
--   For $M\ge0$, define the projected profile $P_Mu$ and the truncated flux and shifted reaction by
--
--   $$
--   P_Mu(x)=\min\{M,\max\{0,u(x)\}\},\qquad J_M[u]=J[P_Mu],\qquad R_M[u]=R_*[P_Mu].
--   $$
--
--   Here $J$ is the physical chemotaxis flux and $R_*$ is the reaction source paired with the shifted generator $\partial_{xx}-1$. The projection takes values in $[0,M]$, preserves bounded uniform continuity, and preserves any pointwise difference bound $|u(x)-w(x)|\le D$ valid for every $x\in\mathbb R$. For bounded uniformly continuous profiles the truncated flux is bounded in absolute value by $M^mM^\gamma$ and its difference by $L_JD$, where $L_J$ is the flux Lipschitz constant on the strip. For arbitrary profiles the truncated shifted reaction is bounded in absolute value by $M+M(1+M^\alpha)$ and its difference by $(1+L_R)D$, where $L_R$ is the unshifted reaction Lipschitz constant on the strip. If $u(x)\in[0,M]$ for all $x$, the projection fixes $u$ and both truncated nonlinearities agree with their untruncated counterparts.
--
--   These definitions extend the strip nonlinearities to profiles not constrained to the strip, with uniform size and difference bounds and exact agreement on the strip.
-- source:
--   Chemotaxis/Paper1/WholeLineCauchyTruncation.lean, lines 21-120, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_a4.hex_56.Def_Chemotaxis_Paper1_WaveRotheTrunc
import Definitions.hex_35.hex_f0.Def_Chemotaxis_Paper1_WholeLineCauchyDuhamel
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Pointwise projection of a profile onto the nonnegative strip `[0,M]`. -/
def wholeLineCauchyClampProfile (M : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  clampIcc M (u x)
theorem wholeLineCauchyClampProfile_mem_Icc
    {M : ℝ} (hM : 0 ≤ M) (u : ℝ → ℝ) (x : ℝ) :
    wholeLineCauchyClampProfile M u x ∈ Set.Icc (0 : ℝ) M :=
  clampIcc_mem_Icc hM (u x)
theorem wholeLineCauchyClampProfile_isCUnifBdd
    {M : ℝ} (hM : 0 ≤ M) {u : ℝ → ℝ} (hu : IsCUnifBdd u) :
    IsCUnifBdd (wholeLineCauchyClampProfile M u) := by
  refine ⟨(clampIcc_lipschitz M).continuous.comp hu.1, ⟨M, ?_⟩⟩
  intro x
  have hx := wholeLineCauchyClampProfile_mem_Icc hM u x
  simpa [abs_of_nonneg hx.1] using hx.2
theorem wholeLineCauchyClampProfile_diff_abs_le
    (M : ℝ) {u w : ℝ → ℝ} {D : ℝ}
    (hD : ∀ x, |u x - w x| ≤ D) (x : ℝ) :
    |wholeLineCauchyClampProfile M u x -
        wholeLineCauchyClampProfile M w x| ≤ D := by
  have hlip := (clampIcc_lipschitz M).dist_le_mul (u x) (w x)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hlip
  exact hlip.trans (hD x)
theorem wholeLineCauchyClampProfile_eq_of_mem_Icc
    {M : ℝ} (hM : 0 ≤ M) {u : ℝ → ℝ}
    (huM : ∀ x, u x ∈ Set.Icc (0 : ℝ) M) :
    wholeLineCauchyClampProfile M u = u := by
  funext x
  exact clampIcc_eqOn_Icc hM (huM x)
/-- Globally truncated chemotaxis flux. -/
def wholeLineCauchyTruncatedFlux
    (p : CMParams) (M : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  wholeLineChemotaxisFlux p (wholeLineCauchyClampProfile M u) x
theorem wholeLineCauchyTruncatedFlux_abs_le
    (p : CMParams) {M : ℝ} (hM : 0 ≤ M)
    {u : ℝ → ℝ} (hu : IsCUnifBdd u) (x : ℝ) :
    |wholeLineCauchyTruncatedFlux p M u x| ≤
      M ^ p.m * M ^ p.γ := by
  exact wholeLineChemotaxisFlux_abs_le p hM
    (wholeLineCauchyClampProfile_isCUnifBdd hM hu)
    (wholeLineCauchyClampProfile_mem_Icc hM u) x
theorem wholeLineCauchyTruncatedFlux_diff_abs_le
    (p : CMParams) {M D : ℝ} (hM : 0 ≤ M)
    {u w : ℝ → ℝ} (hu : IsCUnifBdd u) (hw : IsCUnifBdd w)
    (hD : ∀ x, |u x - w x| ≤ D) (x : ℝ) :
    |wholeLineCauchyTruncatedFlux p M u x -
        wholeLineCauchyTruncatedFlux p M w x| ≤
      wholeLineCauchyFluxLip p M * D := by
  simpa [wholeLineCauchyTruncatedFlux, wholeLineCauchyFluxLip] using
    wholeLineChemotaxisFlux_diff_abs_le p hM
      (wholeLineCauchyClampProfile_isCUnifBdd hM hu)
      (wholeLineCauchyClampProfile_isCUnifBdd hM hw)
      (wholeLineCauchyClampProfile_mem_Icc hM u)
      (wholeLineCauchyClampProfile_mem_Icc hM w)
      (wholeLineCauchyClampProfile_diff_abs_le M hD) x
theorem wholeLineCauchyTruncatedFlux_eq_of_mem_Icc
    (p : CMParams) {M : ℝ} (hM : 0 ≤ M) {u : ℝ → ℝ}
    (huM : ∀ x, u x ∈ Set.Icc (0 : ℝ) M) :
    wholeLineCauchyTruncatedFlux p M u = wholeLineChemotaxisFlux p u := by
  unfold wholeLineCauchyTruncatedFlux
  rw [wholeLineCauchyClampProfile_eq_of_mem_Icc hM huM]
/-- Globally truncated source paired with the shifted generator `Delta-I`. -/
def wholeLineCauchyTruncatedReaction
    (p : CMParams) (M : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  wholeLineCauchyShiftedReaction p (wholeLineCauchyClampProfile M u) x
theorem wholeLineCauchyTruncatedReaction_abs_le
    (p : CMParams) {M : ℝ} (hM : 0 ≤ M)
    (u : ℝ → ℝ) (x : ℝ) :
    |wholeLineCauchyTruncatedReaction p M u x| ≤
      M + M * (1 + M ^ p.α) := by
  exact wholeLineCauchyShiftedReaction_abs_le p hM
    (wholeLineCauchyClampProfile_mem_Icc hM u) x
theorem wholeLineCauchyTruncatedReaction_diff_abs_le
    (p : CMParams) {M D : ℝ} (hM : 0 ≤ M)
    {u w : ℝ → ℝ} (hD : ∀ x, |u x - w x| ≤ D) (x : ℝ) :
    |wholeLineCauchyTruncatedReaction p M u x -
        wholeLineCauchyTruncatedReaction p M w x| ≤
      (1 + reactionLip p.α M) * D := by
  exact wholeLineCauchyShiftedReaction_diff_abs_le p hM
    (wholeLineCauchyClampProfile_mem_Icc hM u)
    (wholeLineCauchyClampProfile_mem_Icc hM w)
    (wholeLineCauchyClampProfile_diff_abs_le M hD) x
theorem wholeLineCauchyTruncatedReaction_eq_of_mem_Icc
    (p : CMParams) {M : ℝ} (hM : 0 ≤ M) {u : ℝ → ℝ}
    (huM : ∀ x, u x ∈ Set.Icc (0 : ℝ) M) :
    wholeLineCauchyTruncatedReaction p M u =
      wholeLineCauchyShiftedReaction p u := by
  unfold wholeLineCauchyTruncatedReaction
  rw [wholeLineCauchyClampProfile_eq_of_mem_Icc hM huM]
end Chemotaxis.Paper1
end
end


