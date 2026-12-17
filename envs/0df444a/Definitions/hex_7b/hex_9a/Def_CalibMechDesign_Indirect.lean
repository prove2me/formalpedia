-- Prove2me | Definitions.hex_7b.hex_9a.Def_CalibMechDesign_Indirect
-- name    : CalibMechDesign_Indirect
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:53:00.220674+00:00
-- url     : https://prove2.me/theorems/7b9af537-3f71-5926-9f92-ede0d9824a8b
-- title:
--   Indirect calibrated mechanisms, calibrated information structures with strategies, and equilibrium
-- statement:
--   Appendix D.1 (PDF 61–62). Agents have measurable message spaces $M_i$.
--
--   1. **Mechanism**: $\{(M_J,\varphi_J):\varnothing\ne J\subseteq[N]\}$, $\varphi_J:M_J\times\Omega\times[0,1]\to\Delta(A_J)$, encoded by its extension $\varphi_J(m_J,\omega,\varepsilon_0)(a_J)\,\delta_{a_{-J,\varnothing}}$ to $\Delta(A)$ (PDF 62).
--   2. **Strategies** $(p_i,\sigma_i):\Theta_i\times\hat S_i\times[0,1]\to\{0,1\}\times M_i$, $\hat S_i=\Delta(A_i)^{M_i}$, using the agent's own device $\varepsilon_i\sim U[0,1]$; participants $J(\theta,\hat s,\varepsilon)$.
--   3. **Calibration**: an information structure $\pi:\Omega\times[0,1]\to\hat S$ is calibrated with the mechanism and the strategies if, whenever $\pi(\omega,\varepsilon_0)=\hat s$, $\hat s_i(\cdot\mid m_i)$ is the expectation over $\theta_{-i}\sim f_{-i}(\cdot\mid\omega)$ and $\varepsilon_{-i}$ of the $A_i$-marginal of $\varphi_{J_{-i}\cup\{i\}}(m_i,\sigma_{J_{-i}},\omega,\varepsilon_0)$.
--   4. **Equilibrium**: no agent of any type gains by a measurable deviation of her participation and report as a function of her menu and device (integrated Bayes–Nash form: optimality given the posterior for almost every signal).
--   5. The outcome distribution over $A\times\Theta\times\Omega$ of the mechanism under the strategies.
--
--   **Formalization Note** Message spaces are measurable (standard Borel in the theorem, the appendix's Polish convention); menus carry the product σ-algebra. The expectation over $\theta_{-i}$ is written with the full law $f(\cdot\mid\omega)$ because the integrand does not depend on $\theta_i$.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, arXiv:2512.17858v2, Appendix D.1, pp. 60–61 (PDF 61–62)

import Mathlib
import Definitions.hex_38.hex_e0.Def_CalibMechDesign_MultiAgent

/-!
# Indirect calibrated mechanisms, calibrated information structures and equilibrium

Doval and Smolin, *Calibrated Mechanism Design*, arXiv:2512.17858v2, Appendix D.1
(pp. 60–61, PDF 61–62): mechanisms `{(M_J, φ_J) : ∅ ≠ J ⊆ [N]}`, information structures
`(π, Ŝ)`, participation and reporting strategies `(p_i, σ_i)`, calibration with the mechanism
and the strategies, and equilibrium.

**Formalization Note.**
* Message spaces `Msg i` are measurable spaces (standard Borel in the theorem: the appendix
  takes every set Polish with its Borel σ-algebra). The menus `Ŝ_i = Δ(A_i)^{M_i}` are
  functions `Msg i → A i → ℝ` with the product σ-algebra.
* The family `φ_J : M_J × Ω × [0,1] → Δ(A_J)` is encoded, as on PDF 62, by its extension to
  `Δ(A)`: `φ J m ω ε0 : (∀ i, A i) → ℝ` depends on the messages `m j` of the participants `j ∈ J`
  only, and gives every non-participant `i ∉ J` her outside option `a∅_i`
  (`φ_J(m_J,ω,ε0)(a) = φ_J(m_J,ω,ε0)(a_J) × δ_{a∅_{-J}}`). For `J = ∅` this forces `δ_{a∅}`.
* Strategies are pure maps `(p_i, σ_i) : Θ_i × Ŝ_i × [0,1] → {0,1} × M_i` that use the agent's
  own device `ε_i ~ U[0,1]`, independent across agents (PDF 61); `p_i = true` is participation.
* Calibration is pointwise in `(ω,ε0)` as printed. The expectation over `θ_{-i} ~ f_{-i}(·|ω)`
  is written with the full type law `f(·|ω)`: the integrand does not depend on `θ_i`, and
  `f_i(·|ω)` sums to one.
* Equilibrium is stated in the integrated (Bayes–Nash) form: for every agent `i`, type `θ_i` and
  every measurable deviation `(ŝ_i, ε_i) ↦ (p', m')`, the expected payoff of `(p_i, σ_i)` under
  the joint law `µ0(ω) f_i(θ_i|ω) dε0 dε_i` is at least that of the deviation. This is optimality
  given the posterior `µ_i(θ_i, ŝ_i)` for almost every signal (posteriors are defined only
  almost everywhere; for a finite-support information structure, every signal in the support).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace CalibMechDesign

variable {ι Ω : Type*} {Θ A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
  [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- An indirect mechanism `{(M_J, φ_J)}` with message spaces `Msg i`, encoded by the extensions
`φ J : (∀ i, Msg i) → Ω → [0,1] → Δ(A)`. -/
def IsIndirectMech {Msg : ι → Type*} [∀ i, MeasurableSpace (Msg i)] (a0 : ∀ i, A i)
    (φ : Finset ι → (∀ i, Msg i) → Ω → unitInterval → (∀ i, A i) → ℝ) : Prop :=
  (∀ J m ω ε, φ J m ω ε ∈ stdSimplex ℝ (∀ i, A i)) ∧
  (∀ J m m' ω ε, (∀ j ∈ J, m j = m' j) → φ J m ω ε = φ J m' ω ε) ∧
  (∀ J m ω ε a, (∃ i ∉ J, a i ≠ a0 i) → φ J m ω ε a = 0) ∧
  (∀ J ω a, Measurable (fun p : (∀ i, Msg i) × unitInterval => φ J p.1 ω p.2 a))

/-- Participation and reporting strategies `(p_i, σ_i) : Θ_i × Ŝ_i × [0,1] → {0,1} × M_i`. -/
structure IndStrategies (ι : Type*) (Θ A Msg : ι → Type*) where
  part : (i : ι) → Θ i → (Msg i → A i → ℝ) → unitInterval → Bool
  msg : (i : ι) → Θ i → (Msg i → A i → ℝ) → unitInterval → Msg i

/-- The strategies are measurable in `(ŝ_i, ε_i)`. -/
def IndStrategies.IsMeasurable {Msg : ι → Type*} [∀ i, MeasurableSpace (Msg i)]
    (st : IndStrategies ι Θ A Msg) : Prop :=
  ∀ i (θi : Θ i), Measurable (fun p : (Msg i → A i → ℝ) × unitInterval => st.part i θi p.1 p.2) ∧
    Measurable (fun p : (Msg i → A i → ℝ) × unitInterval => st.msg i θi p.1 p.2)

/-- The set of participating agents `J(θ, ŝ, ε)`. -/
def IndStrategies.participants {Msg : ι → Type*} (st : IndStrategies ι Θ A Msg)
    (θ : ∀ i, Θ i) (s : ∀ i, Msg i → A i → ℝ) (e : ι → unitInterval) : Finset ι :=
  univ.filter (fun j => st.part j (θ j) (s j) (e j) = true)

/-- The message profile generated by the strategies. -/
def IndStrategies.messages {Msg : ι → Type*} (st : IndStrategies ι Θ A Msg)
    (θ : ∀ i, Θ i) (s : ∀ i, Msg i → A i → ℝ) (e : ι → unitInterval) : ∀ i, Msg i :=
  fun j => st.msg j (θ j) (s j) (e j)

/-- The information structure `π : Ω × [0,1] → Ŝ` is calibrated with the mechanism and the
strategies: whenever `π(ω,ε0) = ŝ`, for every `i` and `m_i`,
`ŝ_i(·|m_i) = E_{θ_{-i} ~ f_{-i}(·|ω), ε_{-i}}[marginal on `A_i` of
φ_{J_{-i} ∪ {i}}(m_i, σ_{J_{-i}}, ω, ε0)]`. -/
def IsCalibratedWith (M : MAModel ι Ω Θ A) {Msg : ι → Type*}
    (φ : Finset ι → (∀ i, Msg i) → Ω → unitInterval → (∀ i, A i) → ℝ)
    (st : IndStrategies ι Θ A Msg) (π : Ω → unitInterval → ∀ i, Msg i → A i → ℝ) : Prop :=
  ∀ ω ε0 (i : ι) (mi : Msg i) (ai : A i),
    π ω ε0 i mi ai = ∑ θ : (∀ j, Θ j), typeProb M ω θ *
      ∫ e : ι → unitInterval, ∑ a : (∀ j, A j),
        (if a i = ai then
          φ (insert i ((st.participants θ (π ω ε0) e).erase i))
            (Function.update (st.messages θ (π ω ε0) e) i mi) ω ε0 a
         else 0)

/-- Agent `i`'s payoff in state `ω` from action `(b, m_i)` given the menu `s`: participation
(`b = true`) yields the lottery `s(·|m_i)`, non-participation the outside option. -/
def actionPay (M : MAModel ι Ω Θ A) {Msg : ι → Type*} (i : ι) (θi : Θ i) (ω : Ω)
    (s : Msg i → A i → ℝ) (b : Bool) (mi : Msg i) : ℝ :=
  if b then ∑ ai, s mi ai * M.u i ai θi ω else M.u i (M.a0 i) θi ω

/-- `(p_i, σ_i)_i` is an equilibrium (integrated form): no agent, of any type, gains from a
measurable deviation of her participation and report as a function of her menu and device. -/
def IsIndEquilibrium (M : MAModel ι Ω Θ A) {Msg : ι → Type*} [∀ i, MeasurableSpace (Msg i)]
    (st : IndStrategies ι Θ A Msg) (π : Ω → unitInterval → ∀ i, Msg i → A i → ℝ) : Prop :=
  ∀ (i : ι) (θi : Θ i) (dev : (Msg i → A i → ℝ) × unitInterval → Bool × Msg i),
    Measurable dev →
      0 ≤ ∑ ω, M.μ0 ω * M.f i ω θi *
        ∫ p : unitInterval × unitInterval,
          (actionPay M i θi ω (π ω p.1 i) (st.part i θi (π ω p.1 i) p.2)
              (st.msg i θi (π ω p.1 i) p.2) -
            actionPay M i θi ω (π ω p.1 i) (dev (π ω p.1 i, p.2)).1 (dev (π ω p.1 i, p.2)).2)

/-- The outcome distribution over `A × Θ × Ω` of the indirect mechanism under the strategies:
`ϑ(a,θ,ω) = µ0(ω) f(θ|ω) ∫∫ φ_{J(θ,ŝ,ε)}(σ_J(θ,ŝ,ε), ω, ε0)(a) dε dε0` with `ŝ = π(ω,ε0)`. -/
noncomputable def indirectOutcome (M : MAModel ι Ω Θ A) {Msg : ι → Type*}
    (φ : Finset ι → (∀ i, Msg i) → Ω → unitInterval → (∀ i, A i) → ℝ)
    (st : IndStrategies ι Θ A Msg) (π : Ω → unitInterval → ∀ i, Msg i → A i → ℝ) :
    (∀ i, A i) → (∀ i, Θ i) → Ω → ℝ :=
  fun a θ ω => M.μ0 ω * typeProb M ω θ *
    ∫ ε0 : unitInterval, ∫ e : ι → unitInterval,
      φ (st.participants θ (π ω ε0) e) (st.messages θ (π ω ε0) e) ω ε0 a

end CalibMechDesign


