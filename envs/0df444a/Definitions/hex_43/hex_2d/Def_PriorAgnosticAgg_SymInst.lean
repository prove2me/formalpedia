-- Prove2me | Definitions.hex_43.hex_2d.Def_PriorAgnosticAgg_SymInst
-- name    : PriorAgnosticAgg_SymInst
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T15:00:18.159489+00:00
-- url     : https://prove2.me/theorems/432da354-4daf-50bc-8c7b-9ec24a6b3eb1
-- title:
--   Expert-exchanged and state-mirrored instances; symmetrized aggregator
-- statement:
--   Relabelled instances used to state the symmetries of the forecast-aggregation problem (arXiv:2604.24517v2, Section 2).
--
--   1. **Exchanging the experts.** For an instance $(\Theta,\pi)$ with signals $(s_1,s_2)\in S_1\times S_2$, the instance $\pi^{\rightleftarrows}$ has the same states, signal spaces $S_2,S_1$, and law $\pi^{\rightleftarrows}=\pi\circ\sigma^{-1}$, where $\sigma(\theta,s_1,s_2)=(\theta,s_2,s_1)$.
--   2. **Mirroring the states.** The instance $\pi^{*}$ has the state space $\{1-\theta_2\le 1-\theta_1\}$ and the same signals, and the state $\theta$ is replaced by $1-\theta$ (the high and low states are exchanged).
--   3. **Symmetrization of an aggregator.** For an aggregation function $f$,
--   $$f^{\mathrm{sym}}(x_1,x_2)=\frac{f(x_1,x_2)+f(x_2,x_1)+\big(1-f(1-x_1,1-x_2)\big)+\big(1-f(1-x_2,1-x_1)\big)}{4}.$$
--
--   Under the first two relabellings, reports transform as $x_i\mapsto x_{3-i}$ and $x_i\mapsto 1-x_i$ respectively, which is why the natural aggregators (such as the log-odds rule $f_\alpha$) are symmetric and self-dual.
--
--   **Formalization Note** The relabellings are push-forwards of the law along the measurable equivalences `swapEquiv` and `flipEquiv` on `Bool × S₁ × S₂`; `notEquiv` negates the state index.
-- source:
--   arXiv:2604.24517v2, Section 2 (pp. 6-7), model of instances (Theta, pi) and aggregation functions; symmetry of f_alpha (Definition 3.1, p. 8)

import Mathlib
import Definitions.hex_cd.hex_d0.Def_PriorAgnosticAgg_Instance

universe u
namespace PriorAgnosticAgg
open MeasureTheory Set

/-- The measurable equivalence `(b, s₁, s₂) ↦ (b, s₂, s₁)` exchanging the experts' signals. -/
def swapEquiv (S₁ S₂ : Type u) [MeasurableSpace S₁] [MeasurableSpace S₂] :
    (Bool × S₁ × S₂) ≃ᵐ (Bool × S₂ × S₁) :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl Bool) MeasurableEquiv.prodComm

@[simp] lemma swapEquiv_apply (S₁ S₂ : Type u) [MeasurableSpace S₁] [MeasurableSpace S₂] (c : Bool) (s₁ : S₁)
    (s₂ : S₂) : swapEquiv S₁ S₂ (c, s₁, s₂) = (c, s₂, s₁) := rfl

/-- The instance with the two experts exchanged: same states, `π' = π ∘ swap⁻¹`. -/
noncomputable def swapInst (I : Instance.{u}) : Instance.{u} where
  θ₁ := I.θ₁
  θ₂ := I.θ₂
  hθ := I.hθ
  S₁ := I.S₂
  S₂ := I.S₁
  law := I.law.map (swapEquiv I.S₁ I.S₂)
  isProb := Measure.isProbabilityMeasure_map (swapEquiv I.S₁ I.S₂).measurable.aemeasurable

/-- negation of the state index, as a measurable equivalence of `Bool` -/
def notEquiv : Bool ≃ᵐ Bool where
  toEquiv := ⟨not, not, Bool.not_not, Bool.not_not⟩
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

/-- The measurable equivalence `(b, s₁, s₂) ↦ (¬b, s₁, s₂)` exchanging the two states. -/
def flipEquiv (S₁ S₂ : Type u) [MeasurableSpace S₁] [MeasurableSpace S₂] :
    (Bool × S₁ × S₂) ≃ᵐ (Bool × S₁ × S₂) :=
  MeasurableEquiv.prodCongr notEquiv (MeasurableEquiv.refl _)

@[simp] lemma flipEquiv_apply (S₁ S₂ : Type u) [MeasurableSpace S₁] [MeasurableSpace S₂] (c : Bool) (s₁ : S₁)
    (s₂ : S₂) : flipEquiv S₁ S₂ (c, s₁, s₂) = (!c, s₁, s₂) := rfl

/-- The instance with the states mirrored, `θ ↦ 1 − θ`: state space `{1 − θ₂, 1 − θ₁}` and
`π' = π ∘ flip⁻¹`, with the same signals. -/
noncomputable def flipInst (I : Instance.{u}) : Instance.{u} where
  θ₁ := 1 - I.θ₂
  θ₂ := 1 - I.θ₁
  hθ := by obtain ⟨h0, h12, h1⟩ := I.hθ; exact ⟨by linarith, by linarith, by linarith⟩
  S₁ := I.S₁
  S₂ := I.S₂
  law := I.law.map (flipEquiv I.S₁ I.S₂)
  isProb := Measure.isProbabilityMeasure_map (flipEquiv I.S₁ I.S₂).measurable.aemeasurable

/-- The symmetrization `f^sym = (f + f^⇄ + f^* + (f^⇄)^*) / 4` of an aggregation function. -/
noncomputable def symFn (f : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  (f x₁ x₂ + f x₂ x₁ + (1 - f (1 - x₁) (1 - x₂)) + (1 - f (1 - x₂) (1 - x₁))) / 4

end PriorAgnosticAgg


