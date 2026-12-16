-- Prove2me | Definitions.hex_ed.hex_93.Def_Chemotaxis_Paper3_EventualGlobalStability
-- name    : Chemotaxis_Paper3_EventualGlobalStability
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:29:03.808824+00:00
-- url     : https://prove2.me/theorems/ed937952-eb86-5017-b9af-7f0cce6795ad
-- title:
--   Eventual global exponential attraction and the equilibrium mass constraint
-- statement:
--   The nonminimal stability condition combines global sup-norm attraction with an orbitwise eventual exponential $C^1$ estimate for positive, globally bounded classical solutions. In the neutral constant-mode case, the qualitative condition requires $\|u(t,\cdot)-u_*\|_\infty\to0$ as $t\to\infty$ for every such solution satisfying
--   $$
--   \forall t>0\quad \int_\Omega u(t,x)\,dx=|\Omega|u_*.
--   $$
--   The corresponding exponential condition adds orbitwise eventual exponential convergence for the same mass-compatible solutions. One formulation assumes $\chi_0\le0$ and $m\ge1$ and includes the positive logistic equilibrium branch for every $a>0$ and $b>0$. A separate nonminimal formulation assumes $a>0$, $b>0$, $\beta\ge0$, $\alpha>0$, and $\gamma>0$ and invokes four parameter thresholds whose formulas are not displayed. The minimal formulation assumes $a=b=0$, $m=1$, and $\beta\ge1$, then considers every $u_*>0$ and imposes a threshold condition involving the specified population and signal bounds at that value of $u_*$. The full threshold inequalities and exponential quantifiers are not displayed.
--
--   These definitions separate unrestricted attraction from attraction on a prescribed mass class. The mass restriction is imposed at positive times on the orbit itself rather than on its assigned value at time zero.
-- source:
--   Chemotaxis/Paper3/EventualGlobalStability.lean, lines 26-109, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8f.hex_23.Def_Chemotaxis_Paper3_EventualExponentialStability
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
/-- Global sup convergence together with orbitwise eventual exponential
convergence in the selected physical `C¹` gauge. -/
def EventuallyGloballyExponentiallyStableNonminimal
    (D : BoundedDomainData) (p : CM2Params) (N : StabilityNorms D)
    (uStar vStar : ℝ) : Prop :=
  GloballyAsymptoticallyStableNonminimal D p uStar vStar ∧
    ∀ u v : ℝ → D.Point → ℝ,
      PositiveGlobalBoundedSolution D p u v →
        ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
          EventualExponentialC1ConvergenceWith
            D N u v uStar vStar C rate t₀
/-- Physical mass compatibility for an already existing global orbit.

`HasInitialMass` reads the stored slice `u 0`.  The legacy classical-solution
API permits that slice to be re-anchored without changing any positive-time
PDE or initial-trace fact, so it is not by itself a faithful mass constraint
on an orbit supplied without its datum and trace. -/
def HasEquilibriumMassOnPositiveTimes
    (D : BoundedDomainData) (u : ℝ → D.Point → ℝ) (uStar : ℝ) : Prop :=
  ∀ t, 0 < t → D.integral (u t) = D.volume * uStar
/-- Faithful qualitative global attraction in the neutral-mode branch. -/
def GloballyAsymptoticallyStableMinimalOnPhysicalMass
    (D : BoundedDomainData) (p : CM2Params) (uStar _vStar : ℝ) : Prop :=
  ∀ u v : ℝ → D.Point → ℝ,
    PositiveGlobalBoundedSolution D p u v →
    HasEquilibriumMassOnPositiveTimes D u uStar →
      UniformConvergesInSup D u uStar
/-- Mass-constrained global sup convergence together with orbitwise eventual
exponential convergence.  This is the correct global target when the
constant mode is neutral. -/
def EventuallyGloballyExponentiallyStableMinimal
    (D : BoundedDomainData) (p : CM2Params) (N : StabilityNorms D)
    (uStar vStar : ℝ) : Prop :=
  GloballyAsymptoticallyStableMinimalOnPhysicalMass D p uStar vStar ∧
    ∀ u v : ℝ → D.Point → ℝ,
      PositiveGlobalBoundedSolution D p u v →
      HasEquilibriumMassOnPositiveTimes D u uStar →
        ∃ C > 0, ∃ rate > 0, ∃ t₀ > 0,
          EventualExponentialC1ConvergenceWith
            D N u v uStar vStar C rate t₀
/-- Additive, faithful eventual version of Paper 3 Theorem 2.3.  The original
all-time statement remains untouched. -/
def Theorem_2_3_EventualGlobalStability
    (D : BoundedDomainData) (p : CM2Params) (N : StabilityNorms D) : Prop :=
  p.χ₀ ≤ 0 → 1 ≤ p.m →
    (∀ (ha : 0 < p.a) (hb : 0 < p.b),
      let eq := positiveEquilibrium p ⟨ha, hb⟩
      EventuallyGloballyExponentiallyStableNonminimal
        D p N eq.1 eq.2) ∧
    (p.a = 0 → p.b = 0 →
      ∀ uStar > 0,
        let eq := minimalEquilibrium p uStar
        EventuallyGloballyExponentiallyStableMinimal
          D p N eq.1 eq.2)
/-- Formula-level, package-free eventual version of Paper 3 Theorem 2.4.
The four paper thresholds are exposed directly through
`NonminimalGlobalStabilityFormulaCondition`; no `Paper3Constants` field can
serve as a proof. -/
def Theorem_2_4_EventualGlobalStabilityFormula
    (D : BoundedDomainData) (p : CM2Params) (N : StabilityNorms D)
    (M0 : ℝ) : Prop :=
  0 < p.a → 0 < p.b → 0 ≤ p.β → 0 < p.α → 0 < p.γ →
    ∀ (ha : 0 < p.a) (hb : 0 < p.b),
      let eq := positiveEquilibrium p ⟨ha, hb⟩
      NonminimalGlobalStabilityFormulaCondition p eq.1 eq.2 M0 →
        EventuallyGloballyExponentiallyStableNonminimal
          D p N eq.1 eq.2
/-- Formula-level, package-free eventual version of Paper 3 Theorem 2.5. -/
def Theorem_2_5_EventualGlobalStabilityFormula
    (D : BoundedDomainData) (p : CM2Params) (N : StabilityNorms D)
    (uBar vLower : ℝ → ℝ) : Prop :=
  p.a = 0 → p.b = 0 → p.m = 1 → 1 ≤ p.β →
    ∀ uStar > 0,
      let eq := minimalEquilibrium p uStar
      MinimalGlobalStabilityFormulaCondition p uStar
          (uBar uStar) (vLower uStar) →
        EventuallyGloballyExponentiallyStableMinimal
          D p N eq.1 eq.2
end
end Chemotaxis.Paper3
end


