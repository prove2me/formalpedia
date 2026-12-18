-- Prove2me | Definitions.hex_80.hex_6b.Def_DynThreshRD_DiscountConstants
-- name    : DynThreshRD_DiscountConstants
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:39.105026+00:00
-- url     : https://prove2.me/theorems/806b078b-598a-537a-ae67-4b8eda4b85e3
-- title:
--   The discount constants C_1(γ, T), C_2(γ, T) and J(λ)
-- statement:
--   C_1(γ, T) = ∑_{t=0}^T γ^t and C_2(γ, T) = ∑_{t=0}^T γ^{2t} C_1(γ, T - t)^2 / C_1(γ, T)^2 for T ∈ ℕ ∪ {∞}, and J(λ) = ∫_0^1 e^{-2λu}(1 - e^{-λ(1-u)})^2/(1 - e^{-λ})^2 du for λ > 0.
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Remark 1, p. 10; Lemma D.2, p. 62; Lemma D.3, p. 65

import Mathlib

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology

noncomputable section

namespace DynThreshRD

/-! # The discount constants of Remark 1 and Lemmas D.2-D.3 (arXiv:2512.15244v2, pp. 10, 62, 65)
-/

/-- `C_1(γ, T) = ∑_{t=0}^T γ^t` for `T ∈ ℕ ∪ {∞}` (the series for `T = ∞`). -/
def C1 (γ : ℝ) (T : ℕ∞) : ℝ := ∑' t : ℕ, if (t : ℕ∞) ≤ T then γ ^ t else 0

/-- `C_2(γ, T) = ∑_{t=0}^T γ^{2t} C_1(γ, T - t)^2 / C_1(γ, T)^2`. -/
def C2 (γ : ℝ) (T : ℕ∞) : ℝ :=
  ∑' t : ℕ, if (t : ℕ∞) ≤ T then γ ^ (2 * t) * C1 γ (T - t) ^ 2 / C1 γ T ^ 2 else 0

/-- `J(λ) = ∫_0^1 e^{-2λu} (1 - e^{-λ(1-u)})^2 / (1 - e^{-λ})^2 du` (used for `λ = l > 0`). -/
def Jfun (l : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1,
    Real.exp (-2 * l * u) * (1 - Real.exp (-l * (1 - u))) ^ 2 / (1 - Real.exp (-l)) ^ 2

end DynThreshRD

end


