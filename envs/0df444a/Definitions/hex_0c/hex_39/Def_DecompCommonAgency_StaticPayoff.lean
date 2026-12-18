-- Prove2me | Definitions.hex_0c.hex_39.Def_DecompCommonAgency_StaticPayoff
-- name    : DecompCommonAgency_StaticPayoff
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:26.023486+00:00
-- url     : https://prove2.me/theorems/0c39bc8a-68b7-5c66-a616-b59c67e6be07
-- title:
--   Intrinsic and delegated outside-option programs
-- statement:
--   The intrinsic-quit and delegated-outside-option variants `(P2-I)`, `(P2-D)`, `(UPR-I)`, and `(UPR-D)`.
-- source:
--   arXiv:2604.23971v1, Section 3.3, pp. 14--16 (PDF 16--18)

import Definitions.hex_48.hex_4f.Def_DecompCommonAgency_Model

/-! Outside-option variants `(P2)`, `(P2-I)`, `(P2-D)`, `(UPR-I)` and `(UPR-D)`. -/

namespace DecompCommonAgency

open MeasureTheory Set

universe uι uT uO

/-- A type-independent payoff function for each principal. -/
abbrev StaticPayoff (ι : Type uι) (O : ι → Type uO) := (i : ι) → O i → ℝ

/-- A mechanism in the intrinsic game either assigns an outcome or assigns the common quit
option. -/
abbrev IntrinsicMechanism (T : Type uT) (X : Type uO) := T → Option X

/-- The non-quit range of an intrinsic direct mechanism. -/
def nonQuitRange {T : Type uT} {X : Type uO} (φ : IntrinsicMechanism T X) : Set X :=
  {x | ∃ t, φ t = some x}

/-- The payoff from an intrinsic direct mechanism, with quit normalized to zero. -/
def intrinsicPayoff {X : Type uO} (u : X → ℝ) : Option X → ℝ
  | none => 0
  | some x => u x

/-- Indirect utility in `(P2-I)`: quit is worth zero; a non-quit outcome has the attained
indirect utility from Definition 2. -/
def IsIntrinsicIndirectValue {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (M : MenuProfile ι O) (i : ι) (oi : Option (O i))
    (t : T) (value : ℝ) : Prop :=
  match oi with
  | none => value = 0
  | some x => IsIndirectValue m M i x t value

/-- IC and participation in `(P2-I)`. -/
def P2IFeasible {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (i : ι) (M : MenuProfile ι O)
    (φ : IntrinsicMechanism T (O i)) : Prop :=
  ∀ t t', ∃ vTruth vDeviation,
    IsIntrinsicIndirectValue m M i (φ t) t vTruth ∧
    IsIntrinsicIndirectValue m M i (φ t') t vDeviation ∧
    0 ≤ vTruth ∧ vDeviation ≤ vTruth

/-- Expected revenue/payoff in `(P2-I)`. -/
noncomputable def p2iValue {ι : Type uι} {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (u : StaticPayoff ι O) (i : ι)
    (φ : IntrinsicMechanism T (O i)) : ℝ :=
  ∫ t, intrinsicPayoff (u i) (φ t) ∂m.prior

/-- A solution of `(P2-I)`, including every integrable IC/IR competitor. -/
def P2IOptimal {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (u : StaticPayoff ι O) (i : ι) (M : MenuProfile ι O)
    (φ : IntrinsicMechanism T (O i)) : Prop :=
  P2IFeasible m i M φ ∧
  Integrable (fun t => intrinsicPayoff (u i) (φ t)) m.prior ∧
  ∀ ψ : IntrinsicMechanism T (O i),
    P2IFeasible m i M ψ →
    Integrable (fun t => intrinsicPayoff (u i) (ψ t)) m.prior →
    p2iValue m u i ψ ≤ p2iValue m u i φ

/-- Every non-quit range is nonempty, so the paper's displayed maxima are attained over genuine
menu profiles. -/
def NonQuitRangesNonempty {ι : Type uι} {T : Type uT} {O : ι → Type uO}
    (φ : (i : ι) → IntrinsicMechanism T (O i)) : Prop :=
  ∀ i, (nonQuitRange (φ i)).Nonempty

/-- The menu profile obtained by deleting quit from every range. -/
noncomputable def intrinsicRangeProfile {ι : Type uι} {T : Type uT} {O : ι → Type uO}
    (φ : (i : ι) → IntrinsicMechanism T (O i))
    (h : NonQuitRangesNonempty φ) : MenuProfile ι O :=
  fun i => ⟨nonQuitRange (φ i), h i⟩

/-- `(UPR-I)`: below zero all mechanisms prescribe quit; otherwise an attained maximizing
profile preserves every principal's payoff. -/
def UPRI {ι : Type uι} {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (u : StaticPayoff ι O)
    (φ : (i : ι) → IntrinsicMechanism T (O i))
    (h : NonQuitRangesNonempty φ) : Prop :=
  let M := intrinsicRangeProfile φ h
  ∀ t,
    ((∃ o, InMenuProfile M o ∧
        (∀ o', InMenuProfile M o' → m.agentUtility o' t ≤ m.agentUtility o t) ∧
        m.agentUtility o t < 0) ∧ ∀ i, φ i t = none) ∨
    (∃ o, InMenuProfile M o ∧ 0 ≤ m.agentUtility o t ∧
        (∀ o', InMenuProfile M o' → m.agentUtility o' t ≤ m.agentUtility o t) ∧
        ∀ i, u i (o i) = intrinsicPayoff (u i) (φ i t))

/-- Definition 3 read with `(P2-I)`, `(UPR-I)`, and range minus quit. -/
def IsP2IInduced {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (u : StaticPayoff ι O) (M : MenuProfile ι O) : Prop :=
  ∃ (φ : (i : ι) → IntrinsicMechanism T (O i))
      (h : NonQuitRangesNonempty φ),
    (∀ i, P2IOptimal m u i (intrinsicRangeProfile φ h) (φ i)) ∧
    UPRI m u φ h ∧ M = intrinsicRangeProfile φ h

/-- Agent strategies in the intrinsic game may choose the global quit action. -/
abbrev IntrinsicAgentStrategy (ι : Type uι) (T : Type uT) (O : ι → Type uO)
    [MeasurableSpace (Option (OutcomeProfile ι O))] :=
  MenuProfile ι O → T → Measure (Option (OutcomeProfile ι O))

/-- Intrinsic agent optimality rule `(1I)` at every menu profile. -/
def IntrinsicAgentOptimal {ι : Type uι} {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    [TopologicalSpace (Option (OutcomeProfile ι O))]
    [MeasurableSpace (Option (OutcomeProfile ι O))]
    (m : Model ι T O) (σ : IntrinsicAgentStrategy ι T O) : Prop :=
  ∀ M t,
    σ M t Set.univ = 1 ∧ (σ M t).support.Nonempty ∧
    ((∃ o, InMenuProfile M o ∧ 0 ≤ m.agentUtility o t ∧
        ∀ o', InMenuProfile M o' → m.agentUtility o' t ≤ m.agentUtility o t) ∧
      ∀ z ∈ (σ M t).support, ∃ o, z = some o ∧ InMenuProfile M o ∧
        ∀ o', InMenuProfile M o' → m.agentUtility o' t ≤ m.agentUtility o t) ∨
    ((∀ o, InMenuProfile M o → m.agentUtility o t < 0) ∧
      ∀ z ∈ (σ M t).support, z = none)

/-- Principal payoff at one type in the intrinsic game. -/
noncomputable def intrinsicPayoffAt {ι : Type uι} {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    [MeasurableSpace (Option (OutcomeProfile ι O))]
    (u : StaticPayoff ι O) (σ : IntrinsicAgentStrategy ι T O)
    (M : MenuProfile ι O) (i : ι) (t : T) : ℝ :=
  ∫ z, match z with | none => 0 | some o => u i (o i) ∂σ M t

/-- Pure-menu PBE under intrinsic common agency. -/
def IsIntrinsicPBE {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    [TopologicalSpace (Option (OutcomeProfile ι O))]
    [MeasurableSpace (Option (OutcomeProfile ι O))]
    (m : Model ι T O) (u : StaticPayoff ι O) (M : MenuProfile ι O)
    (σ : IntrinsicAgentStrategy ι T O) : Prop :=
  IntrinsicAgentOptimal m σ ∧
  ∀ i (Mi' : Menu (O i)),
    Integrable (fun t => intrinsicPayoffAt u σ M i t) m.prior ∧
    Integrable (fun t => intrinsicPayoffAt u σ (replaceMenu M i Mi') i t) m.prior ∧
    (∫ t, intrinsicPayoffAt u σ (replaceMenu M i Mi') i t ∂m.prior) ≤
      ∫ t, intrinsicPayoffAt u σ M i t ∂m.prior

/-- Add each delegated outside option to its corresponding menu. -/
noncomputable def augmentMenus {ι : Type uι} {O : ι → Type uO}
    (M : MenuProfile ι O) (outside : (i : ι) → O i) : MenuProfile ι O :=
  fun i => ⟨insert (outside i) (M i).carrier, ⟨outside i, mem_insert _ _⟩⟩

/-- Feasibility in `(P2-D)`: IC and payoff at least that of the principal's outside option. -/
def P2DFeasible {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (outside : (i : ι) → O i) (i : ι)
    (M : MenuProfile ι O) (φ : T → O i) : Prop :=
  P1Feasible m i (augmentMenus M outside) φ ∧
  ∀ t, ∃ vTruth vOutside,
    IsIndirectValue m (augmentMenus M outside) i (φ t) t vTruth ∧
    IsIndirectValue m (augmentMenus M outside) i (outside i) t vOutside ∧
    vOutside ≤ vTruth

/-- A solution of `(P2-D)`. -/
def P2DOptimal {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (outside : (i : ι) → O i) (i : ι)
    (M : MenuProfile ι O) (φ : T → O i) : Prop :=
  P2DFeasible m outside i M φ ∧
  Integrable (fun t => m.principalUtility i (φ t) t) m.prior ∧
  ∀ ψ : T → O i, P2DFeasible m outside i M ψ →
    Integrable (fun t => m.principalUtility i (ψ t) t) m.prior →
    directValue m i ψ ≤ directValue m i φ

/-- `(UPR-D)`, with maxima over range menus augmented by delegated outside options. -/
def UPRD {ι : Type uι} {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (outside : (i : ι) → O i)
    (φ : (i : ι) → T → O i) : Prop :=
  ∀ t, ∃ o,
    InMenuProfile (augmentMenus (rangeProfile m.type_nonempty φ) outside) o ∧
    (∀ o', InMenuProfile (augmentMenus (rangeProfile m.type_nonempty φ) outside) o' →
      m.agentUtility o' t ≤ m.agentUtility o t) ∧
    ∀ i, m.principalUtility i (o i) t = m.principalUtility i (φ i t) t

/-- Agent optimality under delegated outside options `(1D)`. -/
def DelegatedAgentOptimal {ι : Type uι} {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (outside : (i : ι) → O i) (σ : AgentStrategy ι T O) : Prop :=
  ∀ M t, σ M t Set.univ = 1 ∧ (σ M t).support.Nonempty ∧
    ∀ o ∈ (σ M t).support,
      InMenuProfile (augmentMenus M outside) o ∧
      ∀ o', InMenuProfile (augmentMenus M outside) o' →
        m.agentUtility o' t ≤ m.agentUtility o t

/-- Pure-menu PBE in the delegated-outside-option game. -/
def IsDelegatedPBE {ι : Type uι} [DecidableEq ι]
    {T : Type uT} {O : ι → Type uO}
    [TopologicalSpace T] [MeasurableSpace T]
    [(i : ι) → TopologicalSpace (O i)] [(i : ι) → MeasurableSpace (O i)]
    (m : Model ι T O) (outside : (i : ι) → O i)
    (M : MenuProfile ι O) (σ : AgentStrategy ι T O) : Prop :=
  DelegatedAgentOptimal m outside σ ∧
  ∀ i (Mi' : Menu (O i)),
    PayoffIntegrable m σ M i ∧ PayoffIntegrable m σ (replaceMenu M i Mi') i ∧
    principalValue m σ (replaceMenu M i Mi') i ≤ principalValue m σ M i

end DecompCommonAgency


