-- Prove2me | Definitions.hex_87.hex_98.Def_SelDisclosure_HasCredibleInclusiveAnnouncement
-- name    : SelDisclosure_HasCredibleInclusiveAnnouncement
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:27.538324+00:00
-- url     : https://prove2.me/theorems/87986bb5-1058-567d-9119-30865dd99d29
-- title:
--   Credible inclusive announcement (Definition B.1, repaired)
-- statement:
--   Relative to an equilibrium outcome $u_\sigma$, a **credible inclusive announcement** is a set of messages $M$ and a payoff $v$ such that the coalition $T=\{t\in U(M):u_\sigma(t)\le v\}$ of all types that can send a message of $M$ and weakly gain from payoff $v$ has positive prior mass, some $t\in T$ strictly gains ($u_\sigma(t)<v$), and there is a strategy $\hat\sigma_M$ under which every type of $T$ sends a feasible message of $M$ and every message of $M$ that is sent induces posterior mean exactly $v$. An equilibrium is **inclusive announcement-proof** if no such announcement exists.
--
--   **Formalization Note** Definition B.1 is garbled in the source: its normalization sums over types and the set $T$ lacks its condition. The condition $u_\sigma(t)\le v$ and positive measure are taken from the proof of Claim 20 (PDF 39); $\hat\sigma_M(\cdot\mid t)$ is a distribution over $M$. "Every message induces posterior mean $v$" is required almost surely: $\mathbb E[\theta;\,t\in T,\,m\in A]=v\Pr(t\in T,\,m\in A)$ for every measurable $A$.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Appendix B, Definition B.1, p. 37 (PDF 38), and proof of Claim 20, p. 38 (PDF 39)

import Mathlib
import Definitions.hex_9a.hex_d6.Def_SelDisclosure_typeLaw
import Definitions.hex_5b.hex_6b.Def_SelDisclosure_outcomeAt

open MeasureTheory ProbabilityTheory

namespace SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D]

/-- The announcing coalition `T = {t ∈ U(M) : u_σ(t) ≤ v}` of Definition B.1 (repaired from
the proof of Claim 20, p. 38 (PDF 39)). -/
def announcers (G : Game J D) (β : (D → ℝ) → Fin J → ℝ) (M : Set (D → ℝ)) (v : ℝ) :
    Set (ℝ × Fin J) :=
  {t | t ∈ upperSet G M ∧ outcomeAt G β (dataset G t) ≤ v}

/-- A credible inclusive announcement against the outcome of an equilibrium with beliefs `β`
(Gao, arXiv:2204.07191v3, Definition B.1, p. 37 (PDF 38), as repaired from the proof of
Claim 20, p. 38 (PDF 39)): a set of messages `M` and a payoff `v` such that the coalition
`T = {t ∈ U(M) : u_σ(t) ≤ v}` of all types that can send a message of `M` and weakly gain from
payoff `v` has positive prior mass, some `t ∈ T` strictly gains (`u_σ(t) < v`), and there is a
strategy `σ̂_M` (a Markov kernel) under which every type of `T` sends a feasible message of `M`
and every message of `M` sent induces posterior mean exactly `v` (almost surely: for every
measurable set `A` of messages, `E[θ ; t ∈ T, m ∈ A] = v · P(t ∈ T, m ∈ A)`). -/
def HasCredibleInclusiveAnnouncement (G : Game J D) (β : (D → ℝ) → Fin J → ℝ) : Prop :=
  ∃ (M : Set (D → ℝ)) (v : ℝ) (σh : Kernel (ℝ × Fin J) (D → ℝ)),
    0 < typeLaw G (announcers G β M v) ∧
    (∃ t ∈ announcers G β M v, outcomeAt G β (dataset G t) < v) ∧
    IsMarkovKernel σh ∧
    (∀ t ∈ announcers G β M v, σh t {m | m ∈ M ∧ CanSend (dataset G t) m}ᶜ = 0) ∧
    ∀ A : Set (D → ℝ), MeasurableSet A →
      ∑ j, G.θ j * (((typeLaw G).restrict (announcers G β M v) ⊗ₘ σh)
          {p | p.1.2 = j ∧ p.2 ∈ A}).toReal =
        v * (((typeLaw G).restrict (announcers G β M v) ⊗ₘ σh) {p | p.2 ∈ A}).toReal

end SelDisclosure


