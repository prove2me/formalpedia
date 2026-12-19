-- Prove2me | Definitions.hex_f4.hex_30.Def_AIWorkflow_StrategyCurve
-- name    : AIWorkflow_StrategyCurve
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:28:58.871475+00:00
-- url     : https://prove2.me/theorems/f4300bfb-d909-5a7c-9998-1b31db3ad224
-- title:
--   Fixed-strategy cost curves, regimes, and one-sided thresholds
-- statement:
--   A fixed strategy has the cost curve $C_T(\alpha)=K_T+\sum_c t^A_{r_c}\alpha^{-D_c}$ from (B.1), with $D_c\ge1$, and marginal gain $g_T=-C_T'$. A regime is an interval in $(0,1)$ on which one strategy minimizes a finite family. A reorganization threshold records strategies optimal immediately below and above the crossing. A threshold is transversal when their one-sided marginal gains differ.
-- source:
--   Demirer et al., Chaining Tasks, Redefining Work, arXiv:2606.15960v2, Equation (B.1) and threshold definitions, OA-15-OA-17 (PDF 60-62)

import Mathlib

namespace AIWorkflow

/-- The fixed-strategy cost data in (B.1): a manual constant and finitely many AI-chain
terms `tᴀ_r α⁻ᴰ`. -/
structure StrategyCurve where
  chainCount : ℕ
  manualTerm : ℝ
  verifyTime : Fin chainCount → ℝ
  difficulty : Fin chainCount → ℝ
  manualTerm_nonneg : 0 ≤ manualTerm
  verifyTime_pos : ∀ c, 0 < verifyTime c
  difficulty_ge_one : ∀ c, 1 ≤ difficulty c

/-- `C_T(α)` from (B.1). -/
noncomputable def strategyCost (T : StrategyCurve) (α : ℝ) : ℝ :=
  T.manualTerm + ∑ c, T.verifyTime c * Real.rpow α (-T.difficulty c)

/-- `g_T(α) = -C'_T(α)`, written explicitly on `α > 0`. -/
noncomputable def strategyGain (T : StrategyCurve) (α : ℝ) : ℝ :=
  ∑ c, T.verifyTime c * T.difficulty c *
    Real.rpow α (-T.difficulty c - 1)

/-- A member of a finite strategy family minimizes cost at `α`. -/
def IsOptimalAt {n : ℕ} (curves : Fin n → StrategyCurve) (α : ℝ) (T : Fin n) : Prop :=
  ∀ U, strategyCost (curves T) α ≤ strategyCost (curves U) α

def IsUniqueOptimalAt {n : ℕ} (curves : Fin n → StrategyCurve) (α : ℝ) (T : Fin n) : Prop :=
  ∀ U, U ≠ T → strategyCost (curves T) α < strategyCost (curves U) α

/-- A regime is an interval in `(0,1)` on which one fixed strategy is optimal. -/
def IsRegime {n : ℕ} (curves : Fin n → StrategyCurve) (T : Fin n) (I : Set ℝ) : Prop :=
  I.Nonempty ∧ Set.OrdConnected I ∧ ∀ α ∈ I, α ∈ Set.Ioo (0 : ℝ) 1 ∧ IsOptimalAt curves α T

/-- Adjacent one-sided optimizers at a reorganization threshold.  This exposes the two
one-sided marginal gains rather than assigning a classical derivative to the lower envelope's kink. -/
def IsReorganizationThreshold {n : ℕ} (curves : Fin n → StrategyCurve)
    (α₀ : ℝ) (below above : Fin n) : Prop :=
  below ≠ above ∧ α₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
  strategyCost (curves below) α₀ = strategyCost (curves above) α₀ ∧
  ∃ δ > 0, 0 < α₀ - δ ∧ α₀ + δ < 1 ∧
    (∀ α ∈ Set.Ioo (α₀ - δ) α₀, IsOptimalAt curves α below) ∧
    (∀ α ∈ Set.Ioo α₀ (α₀ + δ), IsOptimalAt curves α above)

/-- Non-tangential crossing: the two one-sided slopes, equivalently marginal gains, differ. -/
def IsTransversalThreshold {n : ℕ} (curves : Fin n → StrategyCurve)
    (α₀ : ℝ) (below above : Fin n) : Prop :=
  IsReorganizationThreshold curves α₀ below above ∧
    strategyGain (curves below) α₀ ≠ strategyGain (curves above) α₀

end AIWorkflow


