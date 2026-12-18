-- Prove2me | Definitions.hex_65.hex_bd.Def_SelectiveDisclosure_Environment
-- name    : SelectiveDisclosure_Environment
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:33:01.33551+00:00
-- url     : https://prove2.me/theorems/65bdb8c0-ee1e-5fbe-9174-acd243092040
-- title:
--   Selective-disclosure environment (Θ, A, π₀, uˢ, uʳ): A*(π), ū, u̲, u(θ), full-disclosure payoff V̲, Assumption 1, credible and strongly credible beliefs, monotone environments, a*(π)
-- statement:
--   **Environment** (Section 2, p. 5, PDF 6). Finite state set $\Theta$, finite action set $A$, a full-support prior $\pi_0\in\Delta(\Theta)$, the sender's payoff $u^s(a)$ (transparent motives) and the receiver's payoff $u^r(\theta,a)$.
--
--   **Payoffs** (Section 3.1, p. 8, PDF 9). $A^*(\pi)=\arg\max_{a}\sum_\theta\pi(\theta)u^r(\theta,a)$; $\overline u(\pi)=\max_{a\in A^*(\pi)}u^s(a)$; $\underline u(\pi)=\min_{a\in A^*(\pi)}u^s(a)$ (footnote 10, Appendix C); $u(\theta)$ is the sender's payoff when the receiver knows $\theta$, i.e. $\overline u(\delta_\theta)$ (the best reply is unique under Assumption 1); the full-disclosure payoff is $\underline V(\pi_0)=\sum_\theta\pi_0(\theta)u(\theta)$.
--
--   **Assumption 1** (p. 8). For every $a$ and $\pi\in\Delta(\Theta)$ with $a\in A^*(\pi)$ there is $\pi'\in\Delta(\Theta)$ with $\mathrm{supp}(\pi')\subseteq\mathrm{supp}(\pi)$ and $A^*(\pi')=\{a\}$.
--
--   **Definition 1** (p. 9). $\pi$ is credible if $\overline u(\pi)\ge u(\theta)$ for every $\theta\in\mathrm{supp}(\pi)$. **Strong credibility** (footnote 10): $\overline u(\pi)\ge\underline u(\pi')$ for every $\pi'\in\Delta(\Theta)$ with $\mathrm{supp}(\pi')\subseteq\mathrm{supp}(\pi)$.
--
--   **Definition 2** (p. 9). $(u^s,u^r)$ is monotone if there are total orders on $\Theta$ and $A$ (encoded by injective rank maps into $\mathbb R$) under which $u^s$ is strictly increasing and $u^r$ has strictly increasing differences.
--
--   $a$ is a **sender-preferred best response** at $\pi$ (the paper's $a^*(\pi)$, Appendix B) if $a\in A^*(\pi)$ and $u^s(a)=\overline u(\pi)$.
--
--   **Formalization Note.** $\overline u$, $\underline u$ are real `sSup`/`sInf` of the finite set $u^s(A^*(\pi))$; every result assumes `Nonempty A`, so they are the printed max/min.
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Section 2, p. 5 (PDF 6); Section 3.1, p. 8 (PDF 9); Definitions 1-2, p. 9 (PDF 10); footnote 10, p. 10 (PDF 11); Appendix B, p. 21 (PDF 22)

import Mathlib

namespace SelectiveDisclosure

/-- The primitives `(Θ, A, π₀, uˢ, uʳ)` of the selective-disclosure persuasion problem
(Dai, Fudenberg and Pei, *Bayesian Persuasion with Selective Disclosure*, arXiv:2601.05914v1,
Section 2, p. 5 (PDF 6)). The finite state set `Θ` and the finite action set `A` are the type
parameters. The prior `π₀ ∈ Δ(Θ)` has full support. The sender's payoff `uˢ(a)` depends only on
the receiver's action (transparent motives); the receiver's payoff is `uʳ(θ, a)`. -/
structure Environment (Θ A : Type*) where
  /-- the common prior `π₀ ∈ Δ(Θ)` -/
  prior : PMF Θ
  /-- `π₀` has full support -/
  prior_pos : ∀ θ, prior θ ≠ 0
  /-- the sender's payoff `uˢ(a)` -/
  us : A → ℝ
  /-- the receiver's payoff `uʳ(θ, a)` -/
  ur : Θ → A → ℝ

namespace Environment

variable {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A] (E : Environment Θ A)

/-- The prior as a real vector, `π₀(θ)`. -/
noncomputable def π0 (θ : Θ) : ℝ := (E.prior θ).toReal

/-- The receiver's expected payoff `Σ_θ π(θ) uʳ(θ, a)` at a belief `π`. -/
noncomputable def recvPayoff (π : Θ → ℝ) (a : A) : ℝ := ∑ θ, π θ * E.ur θ a

/-- `A*(π) = argmax_{a ∈ A} Σ_θ π(θ) uʳ(θ, a)`, the receiver's optimal actions at the belief `π`
(Section 3.1, p. 7-8, PDF 8-9). -/
def Astar (π : Θ → ℝ) : Set A := {a | ∀ a', E.recvPayoff π a' ≤ E.recvPayoff π a}

/-- `ū(π) = max_{a ∈ A*(π)} uˢ(a)`, the sender's highest payoff at the belief `π` (p. 8, PDF 9).

**Formalization Note.** A real `sSup` of the finite set `uˢ(A*(π))`; it is the maximum whenever
`A` is nonempty (then `A*(π)` is a nonempty finite set). Every result assumes `Nonempty A`. -/
noncomputable def uBar (π : Θ → ℝ) : ℝ := sSup (E.us '' E.Astar π)

/-- `u̲(π) = min_{a ∈ A*(π)} uˢ(a)` (footnote 10, p. 10, PDF 11; Appendix C, p. 24, PDF 25).
A real `sInf` of the finite set `uˢ(A*(π))`, the minimum whenever `A` is nonempty. -/
noncomputable def uLow (π : Θ → ℝ) : ℝ := sInf (E.us '' E.Astar π)

/-- `u(θ)`, the sender's payoff when the receiver knows the state is `θ` (p. 8, PDF 9): `ū` at the
degenerate belief `δ_θ`. Under Assumption 1 the receiver's best reply at `δ_θ` is unique, so this
is the payoff of that unique best reply, as on the page. -/
noncomputable def uState (θ : Θ) : ℝ := E.uBar (Pi.single θ 1)

/-- The full-disclosure payoff `V̲(π₀) = Σ_θ π₀(θ) u(θ)` (p. 8, PDF 9). -/
noncomputable def VLow : ℝ := ∑ θ, E.π0 θ * E.uState θ

/-- Assumption 1 (p. 8, PDF 9): for every `a ∈ A` and `π ∈ Δ(Θ)` with `a ∈ A*(π)` there is
`π' ∈ Δ(Θ)` with `supp(π') ⊆ supp(π)` and `A*(π') = {a}`. -/
def Assumption1 : Prop :=
  ∀ (a : A) (π : Θ → ℝ), π ∈ stdSimplex ℝ Θ → a ∈ E.Astar π →
    ∃ π' ∈ stdSimplex ℝ Θ, (∀ θ, π' θ ≠ 0 → π θ ≠ 0) ∧ E.Astar π' = {a}

/-- Definition 1 (p. 9, PDF 10): a belief `π` is credible if `ū(π) ≥ u(θ)` for every
`θ ∈ supp(π)`. -/
def Credible (π : Θ → ℝ) : Prop := ∀ θ, 0 < π θ → E.uState θ ≤ E.uBar π

/-- Strong credibility (footnote 10, p. 10, PDF 11): `ū(π) ≥ u̲(π')` for every `π' ∈ Δ(Θ)` with
`supp(π') ⊆ supp(π)`. -/
def StronglyCredible (π : Θ → ℝ) : Prop :=
  ∀ π' ∈ stdSimplex ℝ Θ, (∀ θ, 0 < π' θ → 0 < π θ) → E.uLow π' ≤ E.uBar π

/-- Definition 2 (p. 9, PDF 10): `(uˢ, uʳ)` is monotone if there are complete (total) orders on
`Θ` and on `A` under which `uˢ(a)` is strictly increasing in `a` and `uʳ(θ, a)` has strictly
increasing differences. A total order on a finite set is encoded by an injective rank map into
`ℝ` (`oΘ`, `oA`); every total order on a finite set arises this way. -/
def IsMonotone : Prop :=
  ∃ (oΘ : Θ → ℝ) (oA : A → ℝ), Function.Injective oΘ ∧ Function.Injective oA ∧
    (∀ a a', oA a < oA a' → E.us a < E.us a') ∧
    (∀ θ θ' a a', oΘ θ < oΘ θ' → oA a < oA a' →
      E.ur θ a' - E.ur θ a < E.ur θ' a' - E.ur θ' a)

/-- `a` is a sender-preferred receiver best response at `π` (Appendix B, p. 21, PDF 22): the
action `a*(π)` of the paper is any such `a`. -/
def IsSenderPreferred (π : Θ → ℝ) (a : A) : Prop := a ∈ E.Astar π ∧ E.us a = E.uBar π

end Environment

end SelectiveDisclosure


