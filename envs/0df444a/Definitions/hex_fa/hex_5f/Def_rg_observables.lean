-- Prove2me | Definitions.hex_fa.hex_5f.Def_rg_observables
-- name    : rg_observables
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T14:45:48.543046+00:00
-- url     : https://prove2.me/theorems/fa5f6124-1210-5563-b92c-1c6d1e46fb06
-- title:
--   Eigen-observables and the relevant/irrelevant/marginal classification
-- statement:
--   **Eigen-observables and the relevant / irrelevant / marginal classification.** The article's § Relevant and irrelevant operators gives the classification table: for an observable $A$ of a system undergoing an RG transformation, judging "the magnitude of the observable as the scale of the system goes from small to large":
--
--   | If its magnitude ... | then the observable is ... |
--   |---|---|
--   | always increases | relevant |
--   | always decreases | irrelevant |
--   | other | marginal |
--
--   with the commentary "a relevant observable is needed to describe the macroscopic behavior of the system; irrelevant observables are not needed" and "marginal observables may or may not need to be taken into account".
--
--   The general definition quantifies over the whole running; the tractable class — and the one actually used, by linearizing the flow around a fixed point in Wilson's approach — is that of **eigen-observables**: observables reproducing under the RG step up to a scalar, $A(\beta J) = \lambda \cdot A(J)$ for all couplings $J$. For an eigen-observable the running value is $A(\beta^{[m]} J) = \lambda^m A(J)$, so the table becomes exact arithmetic on $\lambda$: the magnitude $|\lambda|^m |A J|$ always increases iff $|\lambda| > 1$ (**relevant**), always decreases iff $|\lambda| < 1$ (**irrelevant**), and is constant iff $\lambda = 1$ (**marginal**).
--
--   Defined: `IsEigenObservable beta A lam` as the reproduction law; `IsRelevant beta A := ∃ lam, 1 < lam ∧ IsEigenObservable beta A lam`; `IsIrrelevant beta A := ∃ lam, |lam| < 1 ∧ IsEigenObservable beta A lam`; `IsMarginal beta A := IsEigenObservable beta A 1`. The theorem items of this mission prove the three corresponding behaviors (m4, m5, m6), so the classification is *sound*: the linearized definitions deliver exactly the article's tabulated dynamics.
-- source:
--   Wikipedia, 'Renormalization group', https://en.wikipedia.org/wiki/Renormalization_group, §Relevant and irrelevant operators (if its magnitude always increases the observable is relevant; always decreases, irrelevant; other, marginal; a relevant observable is needed to describe the macroscopic behavior; marginal observables may or may not need to be taken into account)

import Mathlib
import Definitions.hex_21.hex_69.Def_rg_flow

/-!
# Eigen-observables and the relevant / irrelevant / marginal classification

The linearized form of the article's classification of observables under an
RG transformation: an eigen-observable reproduces under the RG step up to a
scalar $\lambda$ (the linearization of the flow around a fixed point), and
the magnitude of its running version behaves as $|\lambda|^m |A J|$ — so it
"always increases" (relevant) exactly when $|\lambda| > 1$, "always
decreases" (irrelevant) exactly when $|\lambda| < 1$, and is marginal exactly
when $\lambda = 1$. Part of the `RenormalizationGroup` namespace shared by
the whole mission.
-/

namespace RenormalizationGroup

/-- An **eigen-observable** of the RG step: an observable $A$ on coupling
space that reproduces under the step up to a scalar $\lambda$,
$A(\beta J) = \lambda \cdot A(J)$ for all couplings $J$. This is the
linearized notion underlying the article's classification table (obtained by
linearizing the flow around a fixed point, in Wilson's approach); for such
$A$ the running value is $A(\beta^{[m]} J) = \lambda^m A(J)$. -/
def IsEigenObservable {k : ℕ} (beta : Couplings k → Couplings k)
    (A : Couplings k → ℝ) (lam : ℝ) : Prop :=
  ∀ J : Couplings k, A (beta J) = lam * A J

/-- A **relevant** observable: one whose magnitude "always increases" as the
scale goes from small to large — for an eigen-observable, eigenvalue
$\lambda > 1$. "A relevant observable is needed to describe the macroscopic
behavior of the system." -/
def IsRelevant {k : ℕ} (beta : Couplings k → Couplings k) (A : Couplings k → ℝ) : Prop :=
  ∃ lam : ℝ, 1 < lam ∧ IsEigenObservable beta A lam

/-- An **irrelevant** observable: one whose magnitude "always decreases" —
for an eigen-observable, $|\lambda| < 1$. "Irrelevant observables are not
needed"; their decoupling along the flow is the RG explanation of
universality. -/
def IsIrrelevant {k : ℕ} (beta : Couplings k → Couplings k) (A : Couplings k → ℝ) : Prop :=
  ∃ lam : ℝ, |lam| < 1 ∧ IsEigenObservable beta A lam

/-- A **marginal** observable: one whose magnitude neither always increases
nor always decreases — for an eigen-observable, $\lambda = 1$. "Marginal
observables may or may not need to be taken into account." -/
def IsMarginal {k : ℕ} (beta : Couplings k → Couplings k) (A : Couplings k → ℝ) : Prop :=
  IsEigenObservable beta A 1

end RenormalizationGroup


