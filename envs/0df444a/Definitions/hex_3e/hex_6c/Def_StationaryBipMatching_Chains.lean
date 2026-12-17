-- Prove2me | Definitions.hex_3e.hex_6c.Def_StationaryBipMatching_Chains
-- name    : StationaryBipMatching_Chains
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:17:04.194262+00:00
-- url     : https://prove2.me/theorems/3e6cde7e-aa1c-5e34-95a3-174b8a162340
-- title:
--   Stationary distributions and stochastic dominance of pure-jump Markov chains
-- statement:
--   For a finite-channel pure-jump system (the published `DynStochMatching.Reward.JumpSystem`), a stationary distribution is a probability mass function $\pi$ with global balance $\sum_z\pi(z)q(z,s)=\pi(s)q(s)$ for every state $s$ (as convergent sums).
--
--   Definition C.1: a process $A$ is stochastically dominated by a process $B$ (values in a partially ordered set) if there is a coupled Markov chain $(A'(t),B'(t))$, realised as a pure-jump system on the seed space, whose coordinates have the finite-dimensional distributions of $A$ and of $B$ and satisfy $A'(t)\le B'(t)$ for all $t\ge0$ almost surely.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Appendix A, Definition A.1 and Claims A.4, A.6, p. 27; Definition C.1, p. 30

import Definitions.hex_ec.hex_3e.Def_DynStochMatching_Reward_PureJump

/-!
# Stationary distributions and stochastic dominance of pure-jump Markov chains

General objects used by AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1:
the stationary distribution of a continuous-time Markov chain on a countable state space
(Appendix A, Definition A.1 and Claim A.4, p. 27; global balance as in the proof of Claim A.6),
and stochastic dominance of Markov chains on a partially ordered set (Definition C.1, p. 30).

Chains are the published finite-channel pure-jump systems `DynStochMatching.Reward.JumpSystem`
(rates clipped at `0`), generated on the published seed space with law `seedLaw`.
-/

open MeasureTheory
open scoped ENNReal Classical

namespace StationaryBipMatching

open DynStochMatching.Reward

variable {S : Type} {c : ℕ}

/-- Total rate of leaving state `s` (self-loops excluded). -/
noncomputable def outRate (J : JumpSystem S c) (s : S) : ℝ :=
  ∑ a, if J.next s a ≠ s then max 0 (J.rate s a) else 0

/-- Rate of moving from `z` to `s ≠ z`. -/
noncomputable def flowRate (J : JumpSystem S c) (z s : S) : ℝ :=
  ∑ a, if J.next z a = s ∧ z ≠ s then max 0 (J.rate z a) else 0

/-- `π` is a stationary distribution of the chain: a probability mass function satisfying global
balance, `Σ_z π(z) q(z,s) = π(s) q(s)` for every state `s` (sums as `HasSum`, so no junk value). -/
def IsStationaryPMF (J : JumpSystem S c) (π : S → ℝ) : Prop :=
  (∀ s, 0 ≤ π s) ∧ HasSum π 1 ∧ ∀ s, HasSum (fun z => π z * flowRate J z s) (π s * outRate J s)

/-- Two processes have the same finite-dimensional distributions. -/
def SameFDD {Ω₁ Ω₂ T : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace T]
    (P₁ : Measure Ω₁) (X : ℝ → Ω₁ → T) (P₂ : Measure Ω₂) (Y : ℝ → Ω₂ → T) : Prop :=
  ∀ ts : Finset ℝ, Measure.map (fun ω (t : ts) => X t ω) P₁ = Measure.map (fun ω (t : ts) => Y t ω) P₂

/-- Definition C.1 (p. 30): `A` (on `(Ω₁, P₁)`) is stochastically dominated by `B` (on
`(Ω₂, P₂)`) if there is a coupled Markov chain `(A'(t), B'(t))` — here a pure-jump system on
`T × T` run on the seed space — whose coordinates have the finite-dimensional laws of `A` and `B`
and which satisfies `A'(t) ≤ B'(t)` for all `t ≥ 0` almost surely. -/
def StochDominated {Ω₁ Ω₂ T : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace T]
    [Preorder T] (P₁ : Measure Ω₁) (A : ℝ → Ω₁ → T) (P₂ : Measure Ω₂) (B : ℝ → Ω₂ → T) : Prop :=
  ∃ (c : ℕ) (J : JumpSystem (T × T) c),
    (∀ t, Measurable (fun ω => (jumpAt J ω t).1)) ∧ (∀ t, Measurable (fun ω => (jumpAt J ω t).2)) ∧
    SameFDD seedLaw (fun t ω => (jumpAt J ω t).1) P₁ A ∧
    SameFDD seedLaw (fun t ω => (jumpAt J ω t).2) P₂ B ∧
    ∀ᵐ ω ∂seedLaw, ∀ t, 0 ≤ t → (jumpAt J ω t).1 ≤ (jumpAt J ω t).2

end StationaryBipMatching


