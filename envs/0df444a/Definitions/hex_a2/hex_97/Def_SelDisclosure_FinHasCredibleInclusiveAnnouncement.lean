-- Prove2me | Definitions.hex_a2.hex_97.Def_SelDisclosure_FinHasCredibleInclusiveAnnouncement
-- name    : SelDisclosure_FinHasCredibleInclusiveAnnouncement
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:26.140064+00:00
-- url     : https://prove2.me/theorems/a297073b-bd63-50ed-8808-5d83a94354ed
-- title:
--   Credible inclusive announcement in the finite-data game 𝒢_N
-- statement:
--   Definition B.1 in $\mathcal G_N$: a set of messages $M\subseteq\mathcal M_N$ and a payoff $v$ such that the coalition $T=\{c\in U(M):u_\sigma(c)\le v\}$ has positive prior probability, some type of $T$ strictly gains, and there is a strategy $\hat\sigma_M$ under which each type of $T$ sends a feasible message of $M$ and every message of $M$ that is sent induces posterior mean exactly $v$.
--
--   **Formalization Note** The same repair of Definition B.1 as in the continuum (condition $u_\sigma(c)\le v$ from the proof of Claim 20), with finite sums.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Appendix B, Definition B.1, p. 37 (PDF 38), and Claim 21, p. 38 (PDF 39)

import Mathlib
import Definitions.hex_8f.hex_2b.Def_SelDisclosure_IsFinPBE

namespace SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D] [DecidableEq D]

open Classical in
/-- The announcing coalition `T = {c ∈ U(M) : u_σ(c) ≤ v}` in `𝒢_N`. -/
noncomputable def finAnnouncers (G : Game J D) (N : ℕ) (β : (D → ℕ) → Fin J → ℝ)
    (M : Finset (D → ℕ)) (v : ℝ) : Finset (D → ℕ) :=
  (countTypes D N).filter (fun c => (∃ m ∈ M, m ≤ c) ∧ finTypeOutcome G N β c ≤ v)

/-- A credible inclusive announcement in the finite-data game `𝒢_N` (Gao, arXiv:2204.07191v3,
Definition B.1, p. 37 (PDF 38), repaired as in the proof of Claim 20, p. 38 (PDF 39), with
finite sums): a set of messages `M ⊆ ℳ_N` and a payoff `v` such that the coalition
`T = {c ∈ U(M) : u_σ(c) ≤ v}` has positive prior probability, some type of `T` strictly gains
(`u_σ(c) < v`), and a strategy `σ̂_M` under which each `c ∈ T` sends a feasible message of `M`
and every message of `M` that is sent induces posterior mean exactly `v`. -/
def FinHasCredibleInclusiveAnnouncement (G : Game J D) (N : ℕ) (GN : ℕ → ℝ)
    (β : (D → ℕ) → Fin J → ℝ) : Prop :=
  ∃ (M : Finset (D → ℕ)) (v : ℝ) (σh : (D → ℕ) → (D → ℕ) → ℝ),
    M ⊆ countTypes D N ∧
    0 < ∑ c ∈ finAnnouncers G N β M v, finPrior G GN c ∧
    (∃ c ∈ finAnnouncers G N β M v, finTypeOutcome G N β c < v) ∧
    (∀ c ∈ finAnnouncers G N β M v, (∀ m, 0 ≤ σh c m) ∧
      (∀ m, σh c m ≠ 0 → m ∈ M ∧ m ≤ c) ∧ ∑ m ∈ M, σh c m = 1) ∧
    ∀ m ∈ M,
      ∑ c ∈ finAnnouncers G N β M v, ∑ j, finWeight G GN c j * σh c m * G.θ j =
        v * ∑ c ∈ finAnnouncers G N β M v, finPrior G GN c * σh c m

end SelDisclosure


