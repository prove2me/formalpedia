-- Prove2me | Definitions.hex_c2.hex_00.Def_StatDiscrimInfo_JointSelections
-- name    : StatDiscrimInfo_JointSelections
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:40:41.863108+00:00
-- url     : https://prove2.me/theorems/c200c476-d691-5e0c-9527-5215a8d6dca1
-- title:
--   Joint distributions µ_p, µ_q and surplus-maximizing selections (Section 3, pp. 9-10)
-- statement:
--   **Joint distributions and selections** (Section 3, pp. 9-10). For a garbling kernel $g$, $\mu_r(\theta,s,s'):=r(\theta)\pi'(s'\mid\theta)g(s\mid s')$ for $r\in\{p,q\}$, with marginals $\mu_r(s)$, $\mu_r(s')$, $\mu_r(s,s')$ and conditional $\mu_r(s'\mid s)=\mu_r(s,s')/\mu_r(s)$. A selection $s\mapsto\hat a_s$ is surplus-maximizing for $A$ at $q$ and $\langle S,\pi\rangle$ if $\hat a_s\in\arg\max_{a\in A}\sum_\theta q_{\langle S,\pi\rangle}(\theta\mid s)a(\theta)$ for every $s$.
--
--   **Formalization Note.** The paper fixes one kernel and one selection and states that its results hold whatever the choice (footnotes 22-24); here they are arguments, and theorems quantify over all of them. For a garbling kernel, $\mu_r(s)=\sum_\theta r(\theta)\pi(s\mid\theta)>0$.
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, pp. 9-10 (PDF 9-10)

import Mathlib
import Definitions.hex_02.hex_d4.Def_StatDiscrimInfo_AvgPay
import Definitions.hex_25.hex_6d.Def_StatDiscrimInfo_GarblingMLR

namespace StatDiscrimInfo

variable {Θ : Type*} [Fintype Θ] {S S' : Type*} [Fintype S] [Fintype S']

/-- The **joint distribution** of skill and both signals (arXiv:2508.20053v3, Section 3, p. 10):
for a distribution `r` (the true `p` or the perception `q`) and a garbling kernel `g` from
`⟨S',π'⟩` to `⟨S,π⟩`, `µ_r(θ, s, s') := r(θ) π'(s'|θ) g(s|s')`. -/
def mu (r : FullSupportDist Θ) (σ' : SignalStructure Θ S') (g : S → S' → ℝ)
    (θ : Θ) (s : S) (s' : S') : ℝ :=
  r.prob θ * σ'.π s' θ * g s s'

/-- The marginal `µ_r(s) = ∑_{θ, s'} µ_r(θ, s, s')` (p. 10). -/
def muS (r : FullSupportDist Θ) (σ' : SignalStructure Θ S') (g : S → S' → ℝ) (s : S) : ℝ :=
  ∑ θ, ∑ s', mu r σ' g θ s s'

/-- The marginal `µ_r(s') = ∑_{θ, s} µ_r(θ, s, s')` (p. 10). -/
def muS' (r : FullSupportDist Θ) (σ' : SignalStructure Θ S') (g : S → S' → ℝ) (s' : S') : ℝ :=
  ∑ θ, ∑ s, mu r σ' g θ s s'

/-- The marginal `µ_r(s, s') = ∑_θ µ_r(θ, s, s')` (p. 10). -/
def muSS' (r : FullSupportDist Θ) (σ' : SignalStructure Θ S') (g : S → S' → ℝ)
    (s : S) (s' : S') : ℝ :=
  ∑ θ, mu r σ' g θ s s'

/-- The conditional `µ_r(s'|s) = µ_r(s, s') / µ_r(s)` (p. 10). For a garbling kernel `g`,
`µ_r(s) = ∑_θ r(θ) π(s|θ) > 0`, so the quotient is a genuine conditional probability. -/
noncomputable def muCond (r : FullSupportDist Θ) (σ' : SignalStructure Θ S') (g : S → S' → ℝ)
    (s : S) (s' : S') : ℝ :=
  muSS' r σ' g s s' / muS r σ' g s

/-- `â` is a **surplus-maximizing task selection** for firm `A` under perception `q` and signal
structure `⟨S,π⟩` (pp. 10, footnotes 23-24): for each signal `s`,
`â_s ∈ argmax_{a ∈ A} ∑_θ q_⟨S,π⟩(θ|s) a(θ)`. The paper selects one arbitrarily and its results
hold for every selection; theorems take `â` as an argument with this hypothesis. -/
def IsSelection (A : Firm Θ) (q : FullSupportDist Θ) (σ : SignalStructure Θ S)
    (â : S → Θ → ℝ) : Prop :=
  ∀ s, â s ∈ A.tasks ∧ ∀ a ∈ A.tasks, ∑ θ, posterior q σ s θ * a θ ≤ ∑ θ, posterior q σ s θ * â s θ

end StatDiscrimInfo


