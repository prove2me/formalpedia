-- Prove2me | Definitions.hex_11.hex_ac.Def_DynThreshRD_Conditions
-- name    : DynThreshRD_Conditions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:47.398548+00:00
-- url     : https://prove2.me/theorems/11ac51ec-6ed3-5d1e-abcd-867e97355e77
-- title:
--   The hypotheses of Theorems 4 and 5
-- statement:
--   The conditions of Theorem 4 (discount convention, Assumptions 3-5, observed horizon, positive bandwidths with h_n → 0 and n h_n → ∞, and γ^{T_n} ≤ h_n^{1+ε} eventually if T = ∞); the population part of the conditions of Theorem 5 (used by Lemma C.5); and the conditions of Theorem 5 (Assumptions 3-6, observed horizon, positive bandwidths with h_n = O(n^{-1/5}); with the repair of this formalization, n h_n → ∞ and, if T = ∞, (T_n+1)γ^{T_n+1} = o(h_n^3); and, if T = ∞, T_n ≥ (3/5+ε) log n / log γ^{-1} eventually).
-- source:
--   Ghosh and Wager, Non-parametric Causal Inference in Dynamic Thresholding Designs, arXiv:2512.15244v2, Theorems 4 and 5, p. 9

import Definitions.hex_3a.hex_1f.Def_DynThreshRD_Regularity
import Definitions.hex_1a.hex_20.Def_DynThreshRD_Estimator

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal Topology

noncomputable section

namespace DynThreshRD

/-! # The hypotheses of Theorems 4 and 5 (arXiv:2512.15244v2, p. 9), shared by the appendix
lemmas that assume "the conditions of Theorem 4 / Theorem 5" -/

/-- The conditions of Theorem 4: the discount and horizon conventions, Assumptions 3-5 at the
cutoff `c` (Assumptions 1-2 are built into `law M c` and `sampleLaw M c`), the observed horizon
`T_n`, a positive bandwidth with `h_n → 0` and `n h_n → ∞`, and, if `T = ∞`,
`γ^{T_n} ≤ h_n^{1+ε}` for all large `n`, for some `ε > 0`. -/
def Thm4Conditions (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ)
    (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ) : Prop :=
  DiscountOK T γ ∧ Assumption3 M T γ c f ∧ Assumption4 M T γ c f ∧ Assumption5 M T γ c f K ∧
  ObservedHorizon T Tn ∧ (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧
  Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop ∧
  (T = ⊤ → ∃ ε > 0, ∀ᶠ n in atTop, γ ^ Tn n ≤ h n ^ (1 + ε))

/-- The population part of the conditions of Theorem 5 (used by the deterministic bias expansion
of Lemma C.5): Assumptions 3-6, the observed horizon, a positive bandwidth with
`h_n = O(n^{-1/5})`; if `T = ∞`, `T_n ≥ (3/5 + ε) log n / log γ^{-1}` for all large `n`, for
some `ε > 0`, and (added) `(T_n + 1) γ^{T_n + 1} = o(h_n^3)`, the inequality the proofs of
Lemmas C.5-C.7 derive from these conditions and use (pp. 49, 59), which follows from them only
when `h_n` is not much smaller than `n^{-1/5}`. -/
def Thm5PopConditions (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ)
    (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ) : Prop :=
  DiscountOK T γ ∧ Assumption3 M T γ c f ∧ Assumption4 M T γ c f ∧
  Assumptions56 M T γ c f K ∧ ObservedHorizon T Tn ∧ (∀ n, 0 < h n) ∧
  h =O[atTop] (fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ) / 5)) ∧
  (T = ⊤ → (∃ ε > 0, ∀ᶠ n : ℕ in atTop,
      (3 / 5 + ε) * Real.log (n : ℝ) / Real.log γ⁻¹ ≤ (Tn n : ℝ)) ∧
    (fun n : ℕ => ((Tn n : ℝ) + 1) * γ ^ (Tn n + 1)) =o[atTop] (fun n => h n ^ 3))

/-- The conditions of Theorem 5, with the bandwidth repair of this formalization: the
population conditions above (including, if `T = ∞`, the added `(T_n + 1) γ^{T_n + 1} = o(h_n^3)`)
and the added
`n h_n → ∞`. -/
def Thm5Conditions (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ)
    (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ) : Prop :=
  Thm5PopConditions M T γ c f K h Tn ∧ Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop

end DynThreshRD

end


