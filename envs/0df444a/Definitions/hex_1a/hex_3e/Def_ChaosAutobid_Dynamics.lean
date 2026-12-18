-- Prove2me | Definitions.hex_1a.hex_3e.Def_ChaosAutobid_Dynamics
-- name    : ChaosAutobid_Dynamics
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T20:49:54.078709+00:00
-- url     : https://prove2.me/theorems/1a3ed03b-bbde-5a7f-883f-623e4cd56705
-- title:
--   Autobidding dynamics: solutions of the continuous-time system (3), entropic update (7), projected gradient update (8)
-- statement:
--   A **forward solution** of $dx/dt = G(x)$ is a function $x$ on $[0,\infty)$ that is differentiable at every $t \ge 0$ (from the right at $t = 0$) with $x'(t) = G(x(t))$. A **solution of the autobidding dynamics (3)** of a system is a forward solution of $dm_i/dt = u_i(m)$ for all autobidders $i$ (p. 8). With learning rate $\eta$, one step of the **entropic mirror-descent dynamics (7)** is $m^{(t+1)} = m^{(t)} \circ \exp(\eta u(m^{(t)}))$ (componentwise product), and one step of the **Euclidean mirror-descent (gradient) dynamics (8)** is $m_i^{(t+1)} = \max\{0, m_i^{(t)} + \eta u_i(m^{(t)})\}$ (p. 15).
--
--   **Formalization Note** The derivative in (3) is taken within $[0,\infty)$; nothing is assumed about the right-hand side, which is discontinuous at ties.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Chaos in Autobidding Auctions, arXiv:2602.09118v1, eq. (3) p. 8 (PDF 10); eqs. (7)–(8) p. 15 (PDF 17)

import Mathlib
import Definitions.hex_0f.hex_52.Def_ChaosAutobid_Model

namespace ChaosAutobid

/-- A forward solution of the autonomous differential equation `dx/dt = G(x)` on `t ∈ [0, ∞)`:
`x` is differentiable at every `t ≥ 0` (one-sided from the right at `t = 0`) with derivative
`G(x(t))`.

**Formalization Note** The derivative is taken within `[0, ∞)`, which is the two-sided derivative
at every `t > 0` and the right derivative at `t = 0`. Nothing is assumed about `G` (it may be
discontinuous, as the autobidding utilities are at ties). -/
def IsForwardSolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : E → E)
    (x : ℝ → E) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (G (x t)) (Set.Ici 0) t

namespace System

variable {n : ℕ} (S : System n)

/-- A solution of the continuous-time autobidding dynamics (3) (p. 8, PDF 10):
`dm_i/dt = u_i(m)` for every autobidder `i` and every `t ≥ 0`. -/
def IsSolution (m : ℝ → Fin n → ℝ) : Prop :=
  IsForwardSolution S.utility m

/-- One step of the entropic mirror-descent dynamics (7) (p. 15, PDF 17) with learning rate `η`:
`m^{(t+1)} = m^{(t)} ∘ exp(η u(m^{(t)}))`, the component-wise product. -/
noncomputable def entropicStep (η : ℝ) (m : Fin n → ℝ) : Fin n → ℝ :=
  fun i => m i * Real.exp (η * S.utility m i)

/-- One step of the Euclidean mirror-descent (projected gradient) dynamics (8) (p. 15, PDF 17) with
learning rate `η`: `m_i^{(t+1)} = max{0, m_i^{(t)} + η u_i(m^{(t)})}`. -/
noncomputable def gradientStep (η : ℝ) (m : Fin n → ℝ) : Fin n → ℝ :=
  fun i => max 0 (m i + η * S.utility m i)

end System

end ChaosAutobid


