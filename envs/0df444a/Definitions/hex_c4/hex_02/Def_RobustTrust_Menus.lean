-- Prove2me | Definitions.hex_c4.hex_02.Def_RobustTrust_Menus
-- name    : RobustTrust_Menus
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:09.790487+00:00
-- url     : https://prove2.me/theorems/c40277a9-8c6f-59b7-ac89-fb56d7bac8ef
-- title:
--   Measurable payoff maps g : ∆(Ω) → W, V(β, g), V(g), support functions h_C, ℓ_C, menus K_c(W), G(C) and K_g (Appendix A.1)
-- statement:
--   A payoff map is a measurable $g:\Delta(\Omega)\to W$. $V(\beta,g)=\alpha\int s\cdot g(s)\tau(ds)+(1-\alpha)\int\int s\cdot g(m)\beta(dm\mid s)\tau(ds)$ and $V(g)=\inf_\beta V(\beta,g)$. For $C\subseteq\mathbb R^\Omega$: $h_C(m)=\max_{w\in C}m\cdot w$, $\ell_C(m)=\min_{w\in C}m\cdot w$ (real sup/inf, used for nonempty compact $C$). A menu is a nonempty compact convex $C\subseteq W$ (an element of $K_c(W)$); $G(C)=\int[\alpha h_C(s)+(1-\alpha)\ell_C(s)]\tau(ds)$; $K_g$ is the closed convex hull of the image of $g$.
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Appendix A.1, pp. 43–45 (PDF 44–46)

import Mathlib
import Definitions.hex_fd.hex_1c.Def_RobustTrust_Model

open MeasureTheory ProbabilityTheory

namespace RobustTrust

variable {Ω : Type} [Fintype Ω]

/-- A measurable payoff mapping `g : ∆(Ω) → W` (arXiv:2602.09490v3, Lemma 2, p. 43 (PDF 44)). -/
def IsProfileMap (D : DecisionProblem Ω) (g : Belief Ω → Ω → ℝ) : Prop :=
  Measurable g ∧ ∀ m, g m ∈ feasibleProfiles D

/-- `V(β, g) = α ∫_M s · g(s) τ(ds) + (1 − α) ∫_M ∫_{∆(Ω)} s · g(m) β(dm | s) τ(ds)`
(arXiv:2602.09490v3, Appendix A.1, p. 44 (PDF 45)); it agrees with `V(β, σ)` when `g = g_σ`. -/
noncomputable def payoffVg (τ : Measure (Belief Ω)) (α : ℝ) (β : ReportStrat Ω)
    (g : Belief Ω → Ω → ℝ) : ℝ :=
  α * ∫ s, dot s.1 (g s) ∂τ + (1 - α) * ∫ s, ∫ m, dot s.1 (g m) ∂(β.1 s) ∂τ

/-- `V(g) = inf_{β ∈ B} V(β, g)` (arXiv:2602.09490v3, Appendix A.1, p. 45 (PDF 46)). -/
noncomputable def worstCaseG (τ : Measure (Belief Ω)) (α : ℝ) (g : Belief Ω → Ω → ℝ) : ℝ :=
  ⨅ β : ReportStrat Ω, payoffVg τ α β g

/-- The support function `h_C(m) = max_{w ∈ C} m · w` (arXiv:2602.09490v3, Appendix A.1, p. 44
(PDF 45)); a real supremum, used only for nonempty compact `C`. -/
noncomputable def upperSupp (C : Set (Ω → ℝ)) (m : Belief Ω) : ℝ :=
  sSup ((fun w => dot m.1 w) '' C)

/-- `ℓ_C(m) = min_{w ∈ C} m · w` (arXiv:2602.09490v3, Appendix A.1, p. 44 (PDF 45)); a real
infimum, used only for nonempty compact `C`. -/
noncomputable def lowerSupp (C : Set (Ω → ℝ)) (m : Belief Ω) : ℝ :=
  sInf ((fun w => dot m.1 w) '' C)

/-- A menu: an element of `K_c(W)`, the nonempty compact convex subsets of `W`
(arXiv:2602.09490v3, Appendix A.1, p. 44 (PDF 45)). -/
def IsMenu (D : DecisionProblem Ω) (C : Set (Ω → ℝ)) : Prop :=
  C ⊆ feasibleProfiles D ∧ C.Nonempty ∧ IsCompact C ∧ Convex ℝ C

/-- `G(C) = ∫_M [α h_C(s) + (1 − α) ℓ_C(s)] τ(ds)` (arXiv:2602.09490v3, Appendix A.1, p. 44
(PDF 45)). -/
noncomputable def menuValue (τ : Measure (Belief Ω)) (α : ℝ) (C : Set (Ω → ℝ)) : ℝ :=
  ∫ s, (α * upperSupp C s + (1 - α) * lowerSupp C s) ∂τ

/-- `K_g = co{g(m) : m ∈ ∆(Ω)}`, the closed convex hull of the image of `g` (arXiv:2602.09490v3,
Appendix A.1, p. 45 (PDF 46)). -/
def profileHull (g : Belief Ω → Ω → ℝ) : Set (Ω → ℝ) :=
  closure (convexHull ℝ (Set.range g))

end RobustTrust


