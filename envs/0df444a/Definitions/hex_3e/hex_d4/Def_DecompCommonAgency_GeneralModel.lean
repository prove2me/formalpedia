-- Prove2me | Definitions.hex_3e.hex_d4.Def_DecompCommonAgency_GeneralModel
-- name    : DecompCommonAgency_GeneralModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:59.413284+00:00
-- url     : https://prove2.me/theorems/3ed4b008-5805-5025-80b4-d8079985e3cd
-- title:
--   Interdependent payoffs, IIA, P3, P4, and extended mechanisms
-- statement:
--   The general-payoff model with nonempty compact outcome spaces, `(IIA-1)`, `(IIA-2)` on positive-probability surviving sets, `(P3)`, `(P3')`, `(MEN)`, `(P4)`, integrable conditional systems, and extended direct mechanisms with incentive compatibility on the equilibrium marginal support.
-- source:
--   arXiv:2604.23971v1, Section 6, pp. 25--27 (PDF 27--29)

import Definitions.hex_48.hex_4f.Def_DecompCommonAgency_Model

/-! Section 6: payoff interdependence, IIA, modified programs, and extended mechanisms. -/

namespace DecompCommonAgency

open MeasureTheory Set

universe uι uT uO

/-- The Section 6 environment, where each principal's payoff depends on the full outcome
profile. -/
structure GeneralModel (ι : Type uι) (T : Type uT) (O : ι → Type uO)
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)] where
  prior : Measure T
  prior_probability : IsProbabilityMeasure prior
  type_nonempty : Nonempty T
  type_compact : IsCompact (Set.univ : Set T)
  outcome_nonempty : ∀ i, Nonempty (O i)
  outcome_compact : ∀ i, IsCompact (Set.univ : Set (O i))
  agentUtility : OutcomeProfile ι O → T → ℝ
  principalUtility : (i : ι) → OutcomeProfile ι O → T → ℝ

/-- Agent optimality is unchanged in Section 6. -/
def GeneralAgentOptimal {ι : Type uι} {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (σ : AgentStrategy ι T O) : Prop :=
  ∀ M t, σ M t Set.univ = 1 ∧ (σ M t).support.Nonempty ∧
    ∀ o ∈ (σ M t).support,
      InMenuProfile M o ∧ ∀ o', InMenuProfile M o' → G.agentUtility o' t ≤ G.agentUtility o t

noncomputable def generalPayoffAt {ι : Type uι} {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (σ : AgentStrategy ι T O)
    (M : MenuProfile ι O) (i : ι) (t : T) : ℝ :=
  ∫ o, G.principalUtility i o t ∂σ M t

def GeneralPayoffIntegrable {ι : Type uι} {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (σ : AgentStrategy ι T O)
    (M : MenuProfile ι O) (i : ι) : Prop :=
  (∀ t, Integrable (fun o => G.principalUtility i o t) (σ M t)) ∧
  Integrable (fun t => generalPayoffAt G σ M i t) G.prior

noncomputable def generalValue {ι : Type uι} {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (σ : AgentStrategy ι T O)
    (M : MenuProfile ι O) (i : ι) : ℝ :=
  ∫ t, generalPayoffAt G σ M i t ∂G.prior

/-- PBE with payoff interdependence. -/
def IsGeneralPBE {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (M : MenuProfile ι O) (σ : AgentStrategy ι T O) : Prop :=
  GeneralAgentOptimal G σ ∧
  ∀ i (Mi' : Menu (O i)),
    GeneralPayoffIntegrable G σ M i ∧
    GeneralPayoffIntegrable G σ (replaceMenu M i Mi') i ∧
    generalValue G σ (replaceMenu M i Mi') i ≤ generalValue G σ M i

/-- The agent strategy is pure at every menu profile and type. -/
def IsPureAgentStrategy {ι : Type uι} {T : Type uT} {O : ι → Type uO}
    [MeasurableSpace ((i : ι) → O i)]
    (σ : AgentStrategy ι T O) : Prop :=
  ∀ M t, ∃ o, σ M t = Measure.dirac o

/-- Coordinatewise inclusion of menu profiles. -/
def MenuProfileLE {ι : Type uι} {O : ι → Type uO}
    (M' M : MenuProfile ι O) : Prop := ∀ i, (M' i).carrier ⊆ (M i).carrier

/-- `(IIA-1)`: removing options outside the support does not change a pure choice. -/
def IIA1 {ι : Type uι} {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (σ : AgentStrategy ι T O) : Prop :=
  ∀ t M M', MenuProfileLE M' M →
    (σ M t).support ⊆ {o | InMenuProfile M' o} → σ M' t = σ M t

/-- `(IIA-2)`, Luce conditioning on the surviving supported outcomes. -/
def IIA2 {ι : Type uι} {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (σ : AgentStrategy ι T O) : Prop :=
  ∀ t M M', MenuProfileLE M' M →
    let surviving := (σ M t).support ∩ {o | InMenuProfile M' o}
    (surviving.Nonempty → 0 < σ M t surviving) ∧
    ∀ E, MeasurableSet E → E.Nonempty → E ⊆ surviving →
      σ M' t E = σ M t E / σ M t surviving

/-- Attained indirect utility in the general-payoff model (the agent side is unchanged). -/
def IsGeneralIndirectValue {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (M : MenuProfile ι O) (i : ι)
    (oi : O i) (t : T) (value : ℝ) : Prop :=
  ∃ o, RivalCompletion M i oi o ∧ G.agentUtility o t = value ∧
    ∀ o', RivalCompletion M i oi o' → G.agentUtility o' t ≤ value

/-- IC shared by `(P3)`, `(P3')`, and `(P4)`. -/
def GeneralIC {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (M : MenuProfile ι O) (i : ι) (φ : T → O i) : Prop :=
  ∀ t t', ∃ v v', IsGeneralIndirectValue G M i (φ t) t v ∧
    IsGeneralIndirectValue G M i (φ t') t v' ∧ v' ≤ v

/-- `(P3)` for a pure agent strategy. -/
def P3Optimal {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (σ : AgentStrategy ι T O)
    (φstar : (j : ι) → T → O j) (i : ι) (φ : T → O i) : Prop :=
  let rivals := rangeProfile G.type_nonempty φstar
  let own := rangeMenu G.type_nonempty φ
  GeneralIC G rivals i φ ∧ GeneralPayoffIntegrable G σ (replaceMenu rivals i own) i ∧
  ∀ ψ : T → O i, GeneralIC G rivals i ψ →
    GeneralPayoffIntegrable G σ (replaceMenu rivals i (rangeMenu G.type_nonempty ψ)) i →
    generalValue G σ (replaceMenu rivals i (rangeMenu G.type_nonempty ψ)) i ≤
      generalValue G σ (replaceMenu rivals i own) i

/-- A stochastic direct mechanism is a probability measure at every type. -/
def IsStochasticMechanism {T : Type uT} {X : Type uO} [MeasurableSpace X]
    (φ : T → Measure X) : Prop := ∀ t, IsProbabilityMeasure (φ t)

/-- Indirect utility of a lottery over principal `i`'s outcomes. -/
def IsMixedIndirectValue {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (M : MenuProfile ι O) (i : ι)
    (μ : Measure (O i)) (t : T) (value : ℝ) : Prop :=
  ∃ v : O i → ℝ,
    (∀ oi, IsGeneralIndirectValue G M i oi t (v oi)) ∧ Integrable v μ ∧
    value = ∫ oi, v oi ∂μ

/-- IC for a stochastic direct mechanism. -/
def GeneralMixedIC {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (M : MenuProfile ι O) (i : ι)
    (φ : T → Measure (O i)) : Prop :=
  ∀ t t', ∃ v v', IsMixedIndirectValue G M i (φ t) t v ∧
    IsMixedIndirectValue G M i (φ t') t v' ∧ v' ≤ v

/-- Objective in `(P3')`: draw the proposed outcome and offer it as a singleton menu. -/
noncomputable def p3PrimeValue {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (σ : AgentStrategy ι T O)
    (φstar : (j : ι) → T → O j) (i : ι) (φ : T → Measure (O i)) : ℝ :=
  ∫ t, ∫ oi,
    generalPayoffAt G σ
      (replaceMenu (rangeProfile G.type_nonempty φstar) i ⟨{oi}, Set.singleton_nonempty oi⟩) i t
    ∂φ t ∂G.prior

/-- The deterministic `φ*_i` solves `(P3')` over all stochastic mechanisms. -/
def P3PrimeOptimal {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (σ : AgentStrategy ι T O)
    (φstar : (j : ι) → T → O j) (i : ι) : Prop :=
  let δφ := fun t => Measure.dirac (φstar i t)
  IsStochasticMechanism δφ ∧
  GeneralMixedIC G (rangeProfile G.type_nonempty φstar) i δφ ∧
  Integrable (fun t => ∫ oi,
    generalPayoffAt G σ
      (replaceMenu (rangeProfile G.type_nonempty φstar) i ⟨{oi}, Set.singleton_nonempty oi⟩) i t
    ∂δφ t) G.prior ∧
  ∀ ψ : T → Measure (O i), IsStochasticMechanism ψ →
    GeneralMixedIC G (rangeProfile G.type_nonempty φstar) i ψ →
    Integrable (fun t => ∫ oi,
      generalPayoffAt G σ
        (replaceMenu (rangeProfile G.type_nonempty φstar) i ⟨{oi}, Set.singleton_nonempty oi⟩) i t
      ∂ψ t) G.prior →
    p3PrimeValue G σ φstar i ψ ≤ p3PrimeValue G σ φstar i δφ

/-- Menu-expansion nonharmfulness `(MEN)`, retaining the type-dependent singleton from the
printed display. -/
def MEN {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (σ : AgentStrategy ι T O)
    (φstar : (j : ι) → T → O j) : Prop :=
  ∀ i,
    generalValue G σ (rangeProfile G.type_nonempty φstar) i ≥
      ∫ t, generalPayoffAt G σ
        (replaceMenu (rangeProfile G.type_nonempty φstar) i
          ⟨{φstar i t}, Set.singleton_nonempty _⟩) i t ∂G.prior

/-- `(P4)` inside a fixed PBE menu profile. -/
def P4Optimal {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (σ : AgentStrategy ι T O)
    (M : MenuProfile ι O) (i : ι) (φ : T → O i) : Prop :=
  GeneralIC G M i φ ∧ GeneralPayoffIntegrable G σ
      (replaceMenu M i (rangeMenu G.type_nonempty φ)) i ∧
  ∀ ψ : T → O i, GeneralIC G M i ψ →
    GeneralPayoffIntegrable G σ (replaceMenu M i (rangeMenu G.type_nonempty ψ)) i →
    generalValue G σ (replaceMenu M i (rangeMenu G.type_nonempty ψ)) i ≤
      generalValue G σ (replaceMenu M i (rangeMenu G.type_nonempty φ)) i

/-- A regular conditional system for the principal-coordinate conditionals used in (3). -/
structure ConditionalSystem {ι : Type uι} {T : Type uT} {O : ι → Type uO}
    [MeasurableSpace T] [(i : ι) → MeasurableSpace (O i)]
    (σ : AgentStrategy ι T O) where
  cond : MenuProfile ι O → T → (i : ι) → O i → Measure (OutcomeProfile ι O)
  probability : ∀ M t i oi, IsProbabilityMeasure (cond M t i oi)
  fiber : ∀ M t i oi, cond M t i oi {o | o i = oi} = 1
  disintegrates : ∀ M t i E, MeasurableSet E →
    σ M t E = ∫⁻ oi, ENNReal.ofReal ((cond M t i oi E).toReal) ∂Measure.map (fun o => o i) (σ M t)

/-- Condition (3) in Proposition 11. -/
def MixedAlignment {ι : Type uι} {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (σ : AgentStrategy ι T O) (M : MenuProfile ι O)
    (C : ConditionalSystem σ) : Prop :=
  ∀ i, ∃ chosen : T → O i,
    (∀ t oi, oi ∈ (Measure.map (fun o => o i) (σ M t)).support →
      Integrable (fun o => G.principalUtility i o t) (C.cond M t i oi)) ∧
    (∀ t, chosen t ∈ (Measure.map (fun o => o i) (σ M t)).support ∧
      ∀ oi ∈ (Measure.map (fun o => o i) (σ M t)).support,
        (∫ o, G.principalUtility i o t ∂C.cond M t i oi) ≤
          ∫ o, G.principalUtility i o t ∂C.cond M t i (chosen t)) ∧
    ∀ t t', chosen t ∈ (Measure.map (fun o => o i) (σ M t')).support →
      ∀ oi ∈ (Measure.map (fun o => o i) (σ M t')).support,
        (∫ o, G.principalUtility i o t' ∂C.cond M t' i oi) ≤
          ∫ o, G.principalUtility i o t' ∂C.cond M t' i (chosen t)

/-- Rival outcome reports `O_{-i}`. -/
abbrev RivalProfile {ι : Type uι} (O : ι → Type uO) (i : ι) :=
  (j : {j : ι // j ≠ i}) → O j.1

/-- An extended direct mechanism `T × O_{-i} → O_i`. -/
abbrev ExtendedMechanism {ι : Type uι} (T : Type uT) (O : ι → Type uO) (i : ι) :=
  T → RivalProfile O i → O i

/-- Range of an extended direct mechanism. -/
noncomputable def extendedRange {ι : Type uι} {T : Type uT} {O : ι → Type uO}
    {i : ι} (φ : ExtendedMechanism T O i) : Set (O i) :=
  {oi | ∃ t r, φ t r = oi}

/-- A nonempty range menu for an extended direct mechanism. -/
noncomputable def extendedRangeMenu {ι : Type uι} {T : Type uT}
    {O : ι → Type uO} {i : ι}
    (hT : Nonempty T) (hR : Nonempty (RivalProfile O i))
    (φ : ExtendedMechanism T O i) : Menu (O i) :=
  ⟨extendedRange φ, by
    let t := Classical.choice hT
    let r := Classical.choice hR
    exact ⟨φ t r, ⟨t, r, rfl⟩⟩⟩

/-- The extended IC inequalities against rival extended mechanisms. -/
def ExtendedIC {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (M : MenuProfile ι O) (i : ι)
    (φ : ExtendedMechanism T O i) : Prop :=
  ∀ t t' r r', ∃ v v', IsGeneralIndirectValue G M i (φ t r) t v ∧
    IsGeneralIndirectValue G M i (φ t' r') t v' ∧ v' ≤ v

/-- The extended IC constraints of Proposition 13.  The truthful rival report is restricted to
the marginal support of the equilibrium agent choice; the deviating report remains arbitrary. -/
def ExtendedICOnSupport {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (G : GeneralModel ι T O) (M : MenuProfile ι O) (σ : AgentStrategy ι T O) (i : ι)
    (φ : ExtendedMechanism T O i) : Prop :=
  ∀ t t' r', ∀ r ∈
      (Measure.map (fun o => fun j : {j : ι // j ≠ i} => o j.1) (σ M t)).support,
    ∃ v v', IsGeneralIndirectValue G M i (φ t r) t v ∧
      IsGeneralIndirectValue G M i (φ t' r') t v' ∧ v' ≤ v

/-- Cardinality condition `card(M_i) ≤ card(O_{-i})`. -/
def MenuCardLE {ι : Type uι} {O : ι → Type uO} (M : MenuProfile ι O) (i : ι) : Prop :=
  Cardinal.lift.{uι} (Cardinal.mk {x // x ∈ M i}) ≤ Cardinal.mk (RivalProfile O i)

end DecompCommonAgency


