-- Prove2me | Definitions.hex_b1.hex_f6.Def_PayPersuade_Robust
-- name    : PayPersuade_Robust
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:45.712488+00:00
-- url     : https://prove2.me/theorems/b1f6f62d-7d23-5c84-b3fd-8e282a7a5898
-- title:
--   Existence conditions of Proposition 6, Blackwell dominance, bounded posets (Definition 10), limited-experiment contracts, Definition 11
-- statement:
--   The conditions of Proposition 6: M̄ is Feller, Ŝ is constant, M̄ is constant. Blackwell dominance of posterior laws, via a mean-preserving-spread kernel from the coarse to the fine posterior (the coupling of p. 56, footnote 33). A bounded poset with maximum ρ̄ (Definition 10). Weak-* closedness of a set of posterior laws (closed under weak-* sequential limits; Δ(Δ(Θ)) is compact metrizable) and its convexity. u_ρ = E_ρ[max_a E_μ u(a,θ)]. A least-informative ρ_ ∈ S. The §6.2 penal code (after a deviation run ρ_ and pay nothing). Contracts using only experiments in S. Definition 11 (transfers imply maximal informativeness: after a positive transfer, almost every later experiment equals ρ̄).
-- source:
--   Daniel Luo, Paying and Persuading, arXiv:2503.06007v6, §6, pp. 24–26, 44–45, 56

import Definitions.hex_2f.hex_8e.Def_PayPersuade_Recursive
set_option linter.unusedSectionVars false

/-!
# Robustness objects (arXiv:2503.06007v6, §6, pp. 22–26, 44–45, 55–57)

Sufficient conditions for existence (Proposition 6), and the limited-experimentation model of
§6.2: a feasible set `S ⊆ Δ(Δ(Θ))` of `μ₀`-Bayes-plausible posterior laws, Blackwell
dominance, bounded posets (Definition 10), the least-informative punishment experiment, and
"transfers imply maximal informativeness" (Definition 11).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace PayPersuade

variable {Θ A S : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
  [TopologicalSpace A] [MeasurableSpace A] [MeasurableSpace S]

/-! ## Conditions of Proposition 6 -/

namespace Env

variable (E : Env Θ A S)

/-- `M̄(θ)` as a belief. -/
noncomputable def transBelief (θ : Θ) : Belief Θ := ⟨E.trans θ, inferInstance⟩

/-- The underlying transition kernel `M̄ : Θ → Δ(Θ)` is Feller (weak-* continuous in `θ`). -/
def IsFeller [OpensMeasurableSpace Θ] : Prop := Continuous E.transBelief

/-- The public signal `Ŝ` is constant in the state. -/
def IsConstantSignal : Prop := ∃ q : Measure S, ∀ θ, E.sig θ = q

/-- The underlying transition `M̄` is constant in the state. -/
def IsConstantTransition : Prop := ∃ q : Measure Θ, ∀ θ, E.trans θ = q

end Env

/-! ## Experiments, Blackwell dominance and bounded posets -/

/-- `ρ̄` Blackwell dominates `ρ` (p. 25): there is a Markov kernel `κ` from coarse to fine
posteriors that reproduces `ρ̄` from `ρ` and is a mean-preserving spread (`E[μ̄ | μ] = μ`), the
coupling characterization used on p. 56 (footnote 33). -/
def BlackwellDominates (ρbar ρ : Measure (Belief Θ)) : Prop :=
  ∃ κ : Kernel (Belief Θ) (Belief Θ), IsMarkovKernel κ ∧ κ ∘ₘ ρ = ρbar ∧
    ∀ᵐ μ : Belief Θ ∂ρ, (beliefKernel Θ) ∘ₘ (κ μ) = (μ : Measure Θ)

/-- Definition 10: `S` is a bounded poset with maximal element `ρ̄`: `ρ̄ ∈ S` Blackwell
dominates every element of `S`. -/
def IsBoundedPosetWith (Sx : Set (ProbabilityMeasure (Belief Θ)))
    (ρbar : ProbabilityMeasure (Belief Θ)) : Prop :=
  ρbar ∈ Sx ∧ ∀ ρ ∈ Sx, BlackwellDominates (ρbar : Measure (Belief Θ)) (ρ : Measure (Belief Θ))

/-- `S` is weak-* closed in `Δ(Δ(Θ))`: closed under weak-* limits of sequences (`Δ(Δ(Θ))` is
compact metrizable, so this is closedness). -/
def WeakStarClosed [OpensMeasurableSpace Θ] (Sx : Set (ProbabilityMeasure (Belief Θ))) : Prop :=
  ∀ (ρs : ℕ → ProbabilityMeasure (Belief Θ)) (ρ : ProbabilityMeasure (Belief Θ)),
    (∀ n, ρs n ∈ Sx) →
    (∀ f : BoundedContinuousFunction (Belief Θ) ℝ,
      Tendsto (fun n => ∫ μ, f μ ∂(ρs n : Measure (Belief Θ))) atTop
        (𝓝 (∫ μ, f μ ∂(ρ : Measure (Belief Θ))))) →
    ρ ∈ Sx

/-- `S` is convex: closed under mixtures of posterior laws. -/
def ConvexExperiments (Sx : Set (ProbabilityMeasure (Belief Θ))) : Prop :=
  ∀ ρ₁ ∈ Sx, ∀ ρ₂ ∈ Sx, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ ρ ∈ Sx,
    (ρ : Measure (Belief Θ)) =
      ENNReal.ofReal t • (ρ₁ : Measure (Belief Θ)) + ENNReal.ofReal (1 - t) • (ρ₂ : Measure (Belief Θ))

/-- `u_ρ = E_ρ[max_a E_μ u(a, θ)]`, Receiver's value of `ρ` without transfers (p. 44). -/
noncomputable def Env.noTransferValue (E : Env Θ A S) (ρ : Measure (Belief Θ)) : ℝ :=
  ∫ μ, E.staticValue μ ∂ρ

/-- `ρ_` is a least-informative element of `S`: it minimizes `u_ρ` over `S` (p. 44). -/
def IsLeastInformative (E : Env Θ A S) (Sx : Set (ProbabilityMeasure (Belief Θ)))
    (ρlow : ProbabilityMeasure (Belief Θ)) : Prop :=
  ρlow ∈ Sx ∧ ∀ ρ ∈ Sx, E.noTransferValue (ρlow : Measure (Belief Θ)) ≤
    E.noTransferValue (ρ : Measure (Belief Θ))

/-- The §6.2 penal code: after a deviation Sender runs `ρ_` forever (and pays nothing). -/
noncomputable def constPenal (ρlow : ProbabilityMeasure (Belief Θ)) : PenalCode Θ A S where
  exper _ := Kernel.const _ (ρlow : Measure (Belief Θ))
  markov _ := inferInstance

/-- A contract only uses experiments in `S`, at every history. -/
def UsesOnly {E : Env Θ A S} {μ₀ : Belief Θ} (Sx : Set (ProbabilityMeasure (Belief Θ)))
    (c : Contract E μ₀) : Prop :=
  ∀ n (h : Hist Θ A S n), ∃ ρ ∈ Sx, (ρ : Measure (Belief Θ)) = c.experiment n h

section Play

variable [Nonempty A] [MeasurableEq A] {E : Env Θ A S} {μ₀ : Belief Θ}

/-- Definition 11: transfers imply maximal informativeness at `σ` if, for every `τ` and almost
every on-path `h_τ` and recommendation `(μ, a)`, `t(h_τ)(μ, a) > 0` implies `ρ(h_ς) = ρ̄` at
almost every on-path successor `h_ς`, `ς > τ`. -/
def TransfersImplyMaximal (c : Contract E μ₀) (pen : PenalCode Θ A S)
    (ρbar : ProbabilityMeasure (Belief Θ)) : Prop :=
  ∀ τ ς, τ < ς → ∀ᵐ x ∂pathLaw c pen RStrategy.obey,
    0 < transferFlow c τ x → c.experiment ς (x.hist ς) = (ρbar : Measure (Belief Θ))

end Play

end PayPersuade


