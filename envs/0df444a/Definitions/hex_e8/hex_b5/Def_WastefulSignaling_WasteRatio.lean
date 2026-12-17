-- Prove2me | Definitions.hex_e8.hex_b5.Def_WastefulSignaling_WasteRatio
-- name    : WastefulSignaling_WasteRatio
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:33.167816+00:00
-- url     : https://prove2.me/theorems/e8b59048-da0f-500f-9099-8560007c74f7
-- title:
--   The waste ratio and the benefit elasticity
-- statement:
--   For a separating strategy $A$ and $\theta>0$, the **waste ratio** is $W(\theta)=C(A(\theta),\theta)/V(\theta)$. The **benefit elasticity** is $\tilde\beta(\theta)=\theta V'(\theta)/V(\theta)$ (equal to $\theta B'(\theta)/B(\theta)$ when $V=sB$).
--
--   **Formalization Note** Used only at $\theta\in(0,\bar\theta\rangle$ (resp. the interior), where $C$ is finite and $V>0$.
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Definition 1, p. 5 (PDF p. 6); benefit elasticity, p. 6 (PDF p. 7)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1

open scoped ENNReal

namespace WastefulSignaling

/-!
# The waste ratio and the benefit elasticity

Frankel and Kartik, *How Wasteful is Signaling?*, arXiv:2601.14454v3, Definition 1, p. 5
(PDF p. 6), and the benefit elasticity, p. 6 (PDF p. 7).

**Formalization Note.**
* `waste V C A θ = C(A(θ), θ)/V(θ)` for a separating strategy `A`. It is only used at types
  `θ ∈ (0, θ̄⟩`, where `C` is finite (Assumption 1) and `V(θ) > 0` (`V` is strictly increasing
  with `V(0) = 0`), so neither `toReal` nor the division hides a junk value there.
* `benefitElasticity V θ = θ V'(θ)/V(θ)` (`= d ln V/d ln θ`), only used at interior types where
  `V(θ) > 0`. It is unchanged by a positive rescaling of `V`, so for `V = sB` it is the paper's
  `β̃(θ) = θ B'(θ)/B(θ)`.
-/

/-- Definition 1 (p. 5): the waste ratio `W(θ) = C(A(θ), θ)/V(θ)` of type `θ > 0` under the
separating strategy `A`. -/
noncomputable def waste (V : ℝ → ℝ) (C : ℝ → ℝ → ℝ≥0∞) (A : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (C (A θ) θ).toReal / V θ

/-- The benefit elasticity `β̃(θ) = d ln V(θ)/d ln θ = θ V'(θ)/V(θ)` (p. 6). -/
noncomputable def benefitElasticity (V : ℝ → ℝ) (θ : ℝ) : ℝ :=
  θ * deriv V θ / V θ

end WastefulSignaling


