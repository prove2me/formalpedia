-- Prove2me | Definitions.hex_55.hex_13.Def_SelDisclosure_IsICMechanism
-- name    : SelDisclosure_IsICMechanism
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:00.56448+00:00
-- url     : https://prove2.me/theorems/55132a4a-eda5-5072-9fa5-12c4f62f9b69
-- title:
--   Direct pure-strategy mechanisms: incentive compatibility and receiver value
-- statement:
--   A direct pure-strategy mechanism responds to the reported type $t$ with an action $a(t)$. It is implementable (IC) if $t\subseteq t'\Rightarrow a(t')\ge a(t)$: a type holding a superset of another type's dataset gets at least that type's action. Its value to the receiver is $\mathbb E_q[u_r(a(t),\theta(t))]$.
--
--   **Formalization Note** IC is required for types with mass in $[0,1]$; it makes $a(\cdot,j)$ monotone on $[0,1]$, hence measurable and bounded there, so the value is a genuine expectation.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Appendix C, p. 41 (PDF 42)

import Mathlib
import Definitions.hex_9a.hex_d6.Def_SelDisclosure_typeLaw
import Definitions.hex_41.hex_0d.Def_SelDisclosure_CanSend

open MeasureTheory

namespace SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D]

/-- Incentive compatibility (IC) of a direct pure-strategy mechanism `a : 𝒯 → ℝ`
(Gao, arXiv:2204.07191v3, Appendix C, p. 41 (PDF 42)): the receiver commits to the action
`a(t)` after the report `t`, and a type that holds a superset of another type's dataset gets at
least that type's action, `t ⊆ t' ⇒ a(t') ≥ a(t)` (for types `t, t'` with mass in `[0,1]`). -/
def IsICMechanism (G : Game J D) (a : ℝ × Fin J → ℝ) : Prop :=
  ∀ t t' : ℝ × Fin J, t.1 ∈ Set.Icc (0 : ℝ) 1 → t'.1 ∈ Set.Icc (0 : ℝ) 1 →
    CanSend (dataset G t') (dataset G t) → a t ≤ a t'

/-- The receiver's ex-ante expected utility `E_q[u_r(a(t), θ(t))]` of a direct mechanism `a`
(Appendix C, p. 41 (PDF 42)). -/
noncomputable def mechValue (G : Game J D) (ur : ℝ → ℝ → ℝ) (a : ℝ × Fin J → ℝ) : ℝ :=
  ∫ t, ur (a t) (G.θ t.2) ∂(typeLaw G)

end SelDisclosure


