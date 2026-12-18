-- Prove2me | Definitions.hex_8c.hex_d9.Def_PayPersuade_PPA_Defs
-- name    : PayPersuade_PPA_Defs
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:05:05.624761+00:00
-- url     : https://prove2.me/theorems/8cd911e4-5a94-5930-9e26-f918bc59ea5e
-- title:
--   Paying and Persuading: shared auxiliary definitions
-- statement:
--   Shared auxiliary objects for the formal proof of Theorems 1-3 of *Paying and Persuading*.
--
--   1. The full-information pullback transfer $t^*(\mu,a)=\mathbb E_\mu[\max_b u(b,\theta)]-\mathbb E_\mu[u(a,\theta)]$ and the garbled pullback transfer $\hat t(\mu,a)=\max_b \mathbb E_\mu u(b,\theta)-\mathbb E_\mu u(a,\theta)$.
--   2. The deviation value $(1-\delta)\mathbb E_\mu u(b,\theta)+\delta\,\mathbb E[D_{n+1}]$ at a history for a recommendation $(\mu,a)$ and a deviation $b$, given a bound $D$ on off-path continuation values, and the interim (one-shot) obedience constraint.
--   3. An abstract interface (`PBData`) for *pullback* continuations used in the squeezing argument of Lemma 3: a family of stage kernels and transfers whose Receiver and Sender values are known in closed form and which are incentive compatible.
--   4. Objects of the recursive (promised-utility) formulation with i.i.d. states: martingale couplings of posterior laws, the choice space, feasibility of a choice at a promise $w$, its objective, and the structure of a solution of the functional equation.
--
--   **Formalization Note** Also registers the Borel and standard Borel instances on spaces of probability measures (from the platform theorems `ProbabilityMeasureSpace.borelSpace` / `standardBorelSpace`).
-- source:
--   Chen, Paying and Persuading (arXiv:2503.06007v6), Appendix A-B

import Definitions.hex_b1.hex_f6.Def_PayPersuade_Robust
import Theorems.hex_3e.hex_e0.Thm_ProbabilityMeasureSpace_borelSpace
import Theorems.hex_d6.hex_0a.Thm_ProbabilityMeasureSpace_standardBorelSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
namespace PayPersuade
namespace PPA
instance instBorelSpaceProbMeasurePPA {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] : BorelSpace (ProbabilityMeasure X) :=
  ProbabilityMeasureSpace.borelSpace
instance instStdBorelProbMeasurePPA {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] :
    StandardBorelSpace (ProbabilityMeasure X) :=
  ProbabilityMeasureSpace.standardBorelSpace
section General
variable {Θ A S : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MeasurableSpace S]
noncomputable def supU (E : Env Θ A S) (θ : Θ) : ℝ := ⨆ a : A, E.u a θ
noncomputable def tStar (E : Env Θ A S) (z : Belief Θ × A) : ℝ :=
  ∫ θ, supU E θ ∂(z.1 : Measure Θ) - E.expU z.1 z.2
noncomputable def tStat (E : Env Θ A S) (z : Belief Θ × A) : ℝ :=
  E.staticValue z.1 - E.expU z.1 z.2
noncomputable def diracB (θ : Θ) : Belief Θ := ⟨Measure.dirac θ, inferInstance⟩
def Extends {m s : ℕ} (hs : Hist Θ A S s) (h : Hist Θ A S m) : Prop :=
  ∃ hle : m ≤ s, Preorder.frestrictLe₂ (π := fun _ => Rec Θ A S) hle hs = h
variable {E : Env Θ A S} {μ₀ : Belief Θ}
noncomputable def devVal (E : Env Θ A S) (D : (n : ℕ) → Hist Θ A S n → ℝ) (n : ℕ)
    (h : Hist Θ A S n) (μ : Belief Θ) (a b : A) : ℝ :=
  (1 - E.δ) * E.expU μ b +
    E.δ * ∫ y, D (n + 1) (h.append (μ, a, b, y.1, y.2))
      ∂((E.signalKernel μ).prod (volume : Measure unitInterval))
noncomputable def senObey (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ)
    (h : Hist Θ A S n) (μ : Belief Θ) (a : A) : ℝ :=
  (1 - E.δ) * (E.expV μ a - E.k * c.transfer n (h, μ, a)) +
    E.δ * ∫ y, senValueAt c pen (n + 1) (h.append (μ, a, a, y.1, y.2))
      ∂((E.signalKernel μ).prod (volume : Measure unitInterval))
noncomputable def trObey (c : Contract E μ₀) (pen : PenalCode Θ A S) (n : ℕ)
    (h : Hist Θ A S n) (μ : Belief Θ) (a : A) : ℝ :=
  (1 - E.δ) * c.transfer n (h, μ, a) +
    E.δ * ∫ y, transferValueAt c pen (n + 1) (h.append (μ, a, a, y.1, y.2))
      ∂((E.signalKernel μ).prod (volume : Measure unitInterval))
def PenalBound (E : Env Θ A S) (μ₀ : Belief Θ) (pen : PenalCode Θ A S)
    (D : (n : ℕ) → Hist Θ A S n → ℝ) : Prop :=
  ∀ (c : Contract E μ₀) (σR : RStrategy Θ A S) (n : ℕ) (h : Hist Θ A S n), Deviated h →
    recValueAt c pen σR n h ≤ D n h
def PenalAttain (E : Env Θ A S) (μ₀ : Belief Θ) (pen : PenalCode Θ A S)
    (D : (n : ℕ) → Hist Θ A S n → ℝ) : Prop :=
  ∃ am : Belief Θ → A, Measurable am ∧ (∀ μ, E.expU μ (am μ) = E.staticValue μ) ∧
    ∀ (c : Contract E μ₀) (σR : RStrategy Θ A S),
      (∀ n (h : Hist Θ A S n) (z : Belief Θ × A), Deviated h →
        σR.act n (h, z) = Measure.dirac (am z.1)) →
      ∀ n (h : Hist Θ A S n), Deviated h → recValueAt c pen σR n h = D n h
def PenalBP (E : Env Θ A S) (μ₀ : Belief Θ) (pen : PenalCode Θ A S) : Prop :=
  ∀ n (h : Hist Θ A S n), (beliefKernel Θ) ∘ₘ (pen.exper n h) = (E.priorAt μ₀ n h : Measure Θ)
def IntIC (c : Contract E μ₀) (pen : PenalCode Θ A S) (D : (n : ℕ) → Hist Θ A S n → ℝ) :
    Prop :=
  ∀ n, ∀ᵐ h ∂histLaw c pen n, ∀ᵐ z ∂(c.stage n h), ∀ b : A, b ≠ z.2 →
    devVal E D n h z.1 z.2 b ≤ obeyValue c pen n h z.1 z.2
def FollowsPB (c' : Contract E μ₀)
    (stg : (m s : ℕ) → Kernel (Hist Θ A S m × Hist Θ A S s) (Belief Θ × A))
    (tr : Belief Θ × A → ℝ) (m : ℕ) (g h : Hist Θ A S m) (q : ℝ) : Prop :=
  ∀ s (hs : Hist Θ A S s), Extends hs h → ¬ Deviated hs →
    c'.stage s hs = stg m s (g, hs) ∧ ∀ z, c'.transfer s (hs, z) = tr z + q * (E.C - tr z)
structure PBData (E : Env Θ A S) (μ₀ : Belief Θ) (σ : Contract E μ₀) (pen : PenalCode Θ A S)
    (D : (n : ℕ) → Hist Θ A S n → ℝ) where
  stg : (m s : ℕ) → Kernel (Hist Θ A S m × Hist Θ A S s) (Belief Θ × A)
  stg_markov : ∀ m s, IsMarkovKernel (stg m s)
  tr : Belief Θ × A → ℝ
  tr_meas : Measurable tr
  tr_nonneg : ∀ z, 0 ≤ tr z
  tr_le : ∀ z, tr z ≤ E.C
  R : (m : ℕ) → Hist Θ A S m → ℝ
  R_meas : ∀ m, Measurable (R m)
  bp : ∀ m s (g : Hist Θ A S m) (h : Hist Θ A S s),
    (beliefKernel Θ) ∘ₘ ((stg m s (g, h)).map Prod.fst) = (E.priorAt μ₀ s h : Measure Θ)
  val : ∀ (c' : Contract E μ₀) (m : ℕ) (g h : Hist Θ A S m) (q : ℝ), 0 ≤ q → q ≤ 1 →
    ¬ Deviated g → ¬ Deviated h → E.priorAt μ₀ m h = E.priorAt μ₀ m g →
    FollowsPB c' stg tr m g h q →
    recValueAt c' pen RStrategy.obey m h =
        R m g + q * (E.C - (R m g - recValueAt σ pen RStrategy.obey m g +
          transferValueAt σ pen m g)) ∧
      senValueAt c' pen m h = senValueAt σ pen m g -
        E.k * (R m g - recValueAt σ pen RStrategy.obey m g) -
        E.k * q * (E.C - (R m g - recValueAt σ pen RStrategy.obey m g +
          transferValueAt σ pen m g))
  ic : ∀ (c' : Contract E μ₀) (m : ℕ) (g h : Hist Θ A S m) (q : ℝ), 0 ≤ q → q ≤ 1 →
    ¬ Deviated g → ¬ Deviated h → FollowsPB c' stg tr m g h q →
    ∀ s (hs : Hist Θ A S s), Extends hs h → ¬ Deviated hs →
      ∀ᵐ z ∂(stg m s (g, hs)), ∀ b : A, b ≠ z.2 →
        devVal E D s hs z.1 z.2 b ≤ obeyValue c' pen s hs z.1 z.2
  expP : Measure (Belief Θ) → Prop
  exp : ∀ m s (g : Hist Θ A S m) (h : Hist Θ A S s), expP ((stg m s (g, h)).map Prod.fst)
attribute [instance] PBData.stg_markov
end General
section FE
variable {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
abbrev Cpl (Θ : Type*) [MeasurableSpace Θ] := ProbabilityMeasure (Belief Θ × Belief Θ)
abbrev ChoicePt (Θ A : Type*) [MeasurableSpace Θ] :=
  (Cpl Θ × Belief Θ × A) × (unitInterval × unitInterval)
abbrev Choice (Θ A : Type*) [MeasurableSpace Θ] [MeasurableSpace A] :=
  ProbabilityMeasure (ChoicePt Θ A)
noncomputable def tval {S : Type*} [MeasurableSpace S] (E : Env Θ A S) (x : unitInterval) : ℝ :=
  E.C * (x : ℝ)
noncomputable def wlo {S : Type*} [MeasurableSpace S] (E : Env Θ A S) : ℝ := - supNorm E.u
noncomputable def whi {S : Type*} [MeasurableSpace S] (E : Env Θ A S)
    (ρbar : ProbabilityMeasure (Belief Θ)) : ℝ :=
  E.noTransferValue (ρbar : Measure (Belief Θ)) + E.C
noncomputable def wval {S : Type*} [MeasurableSpace S] (E : Env Θ A S)
    (ρbar : ProbabilityMeasure (Belief Θ)) (y : unitInterval) : ℝ :=
  wlo E + (whi E ρbar - wlo E) * (y : ℝ)
def CouplingOf (ρ : Measure (Belief Θ)) (ρbar : ProbabilityMeasure (Belief Θ)) (π : Cpl Θ) :
    Prop :=
  (π : Measure (Belief Θ × Belief Θ)).map Prod.fst = ρ ∧
  (π : Measure (Belief Θ × Belief Θ)).map Prod.snd = (ρbar : Measure (Belief Θ)) ∧
  ∀ (g : BoundedContinuousFunction (Belief Θ) ℝ) (f : BoundedContinuousFunction Θ ℝ),
    ∫ p, g p.1 * (∫ θ, f θ ∂(p.2 : Measure Θ) - ∫ θ, f θ ∂(p.1 : Measure Θ))
      ∂(π : Measure (Belief Θ × Belief Θ)) = 0
def MartCpl (Sx : Set (ProbabilityMeasure (Belief Θ))) (ρbar : ProbabilityMeasure (Belief Θ))
    (π : Cpl Θ) : Prop :=
  ∃ ρ ∈ Sx, CouplingOf (ρ : Measure (Belief Θ)) ρbar π
noncomputable def obeyPay (E : Env Θ A Unit) (ρbar : ProbabilityMeasure (Belief Θ))
    (c : ChoicePt Θ A) : ℝ :=
  (1 - E.δ) * (E.expU c.1.2.1 c.1.2.2 + tval E c.2.1) + E.δ * wval E ρbar c.2.2
def FeasC (E : Env Θ A Unit) (Sx : Set (ProbabilityMeasure (Belief Θ)))
    (ρbar ρlow : ProbabilityMeasure (Belief Θ)) (w : ℝ) (p : Choice Θ A) : Prop :=
  (∀ᵐ c ∂(p : Measure (ChoicePt Θ A)), MartCpl Sx ρbar c.1.1) ∧
  (∀ (g : BoundedContinuousFunction (Cpl Θ) ℝ) (f : BoundedContinuousFunction (Belief Θ) ℝ),
    ∫ c, g c.1.1 * (f c.1.2.1 -
      ∫ μ, f μ ∂((c.1.1 : Measure (Belief Θ × Belief Θ)).map Prod.fst))
      ∂(p : Measure (ChoicePt Θ A)) = 0) ∧
  (∀ g : BoundedContinuousFunction (Cpl Θ × Belief Θ × A) ℝ, (∀ x, 0 ≤ g x) →
    0 ≤ ∫ c, g c.1 * (obeyPay E ρbar c - (1 - E.δ) * E.staticValue c.1.2.1 -
      E.δ * E.noTransferValue (ρlow : Measure (Belief Θ))) ∂(p : Measure (ChoicePt Θ A))) ∧
  w ≤ ∫ c, obeyPay E ρbar c ∂(p : Measure (ChoicePt Θ A))
noncomputable def objC (E : Env Θ A Unit) (ρbar : ProbabilityMeasure (Belief Θ)) (V : ℝ → ℝ)
    (p : Choice Θ A) : ℝ :=
  ∫ c, ((1 - E.δ) * (E.expV c.1.2.1 c.1.2.2 - E.k * tval E c.2.1) +
    E.δ * V (wval E ρbar c.2.2)) ∂(p : Measure (ChoicePt Θ A))
structure FESol (E : Env Θ A Unit) (Sx : Set (ProbabilityMeasure (Belief Θ)))
    (ρbar ρlow : ProbabilityMeasure (Belief Θ)) where
  V : ℝ → ℝ
  pstar : ℝ → Choice Θ A
  w0 : ℝ
  V_meas : Measurable V
  pstar_meas : Measurable pstar
  V_bdd : ∃ B, ∀ w, |V w| ≤ B
  w0_mem : w0 ∈ Icc (wlo E) (whi E ρbar)
  feas : ∀ w ∈ Icc (wlo E) (whi E ρbar), FeasC E Sx ρbar ρlow w (pstar w)
  attain : ∀ w ∈ Icc (wlo E) (whi E ρbar), objC E ρbar V (pstar w) = V w
  upper : ∀ w ∈ Icc (wlo E) (whi E ρbar), ∀ p, FeasC E Sx ρbar ρlow w p → objC E ρbar V p ≤ V w
  w0_max : ∀ w ∈ Icc (wlo E) (whi E ρbar), V w ≤ V w0
def BPset (μ₀ : Belief Θ) : Set (ProbabilityMeasure (Belief Θ)) :=
  {ρ | IsBayesPlausible (ρ : Measure (Belief Θ)) μ₀}
noncomputable def rhoFI (μ₀ : Belief Θ) : ProbabilityMeasure (Belief Θ) :=
  ⟨(μ₀ : Measure Θ).map diracB,
    Measure.isProbabilityMeasure_map (Measurable.aemeasurable (by
      refine Measurable.subtype_mk ?_
      exact Measure.measurable_dirac))⟩
noncomputable def diracPM (μ₀ : Belief Θ) : ProbabilityMeasure (Belief Θ) :=
  ⟨Measure.dirac μ₀, inferInstance⟩
end FE
end PPA
end PayPersuade


