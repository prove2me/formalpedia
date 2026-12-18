-- Prove2me | Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core
-- name    : PluralismPairwise_Main_Core
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:26.181667+00:00
-- url     : https://prove2.me/theorems/2aa6c48d-7467-5bea-8bab-84a699ce8962
-- title:
--   Core finite-task, priority-model, response, rationalization, and regret objects
-- statement:
--   This module defines the paper's finite dependent decision tasks, deterministic rules, local pairwise queries and four responses; raw priority models with separate simplex and utility-normalization predicates; aggregate utility, regret, projection gaps, rule aggregators, separability and nondegenerate perfect inseparability; directional scores, the fixed-tie latent state, link functions, baseline responses and S-RUM responses; uniform scale-free indistinguishability, perfect separable rationalizations, transcripts with empirical-frequency semantics and separable-consistent decoders; removed-priority and linear-priority models; the concrete two-input allocation utilities; and the box-regret and rule-level objects used in Appendix C.
--
--   The latent-state and rule-level definitions share the same deterministic tie-break. Priority-level inseparability is required only for genuine comparisons with distinct outputs. Utility normalization is not bundled into the model, so Theorem 2.3 can express footnote 8 without changing the other results.
-- source:
--   arXiv:2607.02672v2, Definitions 2.1--2.8, 3.1--3.8, 4.1, C.5, pp. 6--23 and 74 (PDF 7--24 and 75)

import Mathlib

open scoped BigOperators

noncomputable section

namespace PluralismPairwise.Main

/-! Core objects for Flanigan--Si, *Internal Pluralism and the Limits of Pairwise
Comparisons*, arXiv:2607.02672v2, Sections 2--4 and Appendices B--C. -/

/-- A deterministic decision rule on a finite dependent output family. -/
abbrev Rule (X : Type*) (Y : X → Type*) := (x : X) → Y x

/-- A local pairwise query `(y,y';x)`. Degenerate queries are retained. -/
structure Query (X : Type*) (Y : X → Type*) where
  x : X
  y : Y x
  y' : Y x

namespace Query

def swap {X : Type*} {Y : X → Type*} (q : Query X Y) : Query X Y :=
  ⟨q.x, q.y', q.y⟩

end Query

/-- The four possible pairwise responses and latent relations. -/
inductive Response
  | prefer | reverse | indifferent | conflict
  deriving DecidableEq

/-- Raw utilities and weights. Weight-simplex membership and utility normalization are
separate predicates, because Theorem 2.3's forward construction is explicitly unnormalized. -/
structure PriorityModel (I R : Type*) where
  utility : I → R → ℝ
  weight : I → ℝ

/-- The paper's simplex condition on priority weights. -/
def IsPriorityModel {I R : Type*} [Fintype I] (M : PriorityModel I R) : Prop :=
  (∀ i, 0 ≤ M.weight i) ∧ ∑ i, M.weight i = 1

/-- The paper's normalization `|u_j(F)-u_j(F')| ≤ 1`. -/
def IsNormalized {I R : Type*} (M : PriorityModel I R) : Prop :=
  ∀ i F F', |M.utility i F - M.utility i F'| ≤ 1

/-- Aggregate utility `U_M`. -/
def aggregateUtility {I R : Type*} [Fintype I] (M : PriorityModel I R) (F : R) : ℝ :=
  ∑ i, M.weight i * M.utility i F

/-- Maximizers of `f` over an arbitrary candidate set, including the empty set. -/
def argMaxOn {R : Type*} (S : Set R) (f : R → ℝ) : Set R :=
  {F | F ∈ S ∧ ∀ G ∈ S, f G ≤ f F}

/-- Regret on a finite nonempty rule type. The range is finite, hence nonempty and bounded. -/
def regret {I R : Type*} [Fintype I] [Fintype R] [Nonempty R]
    (M : PriorityModel I R) (F : R) : ℝ :=
  sSup (Set.range (aggregateUtility M)) - aggregateUtility M F

/-- Projection surgery `F_{x→y}`. -/
def project {X : Type*} [DecidableEq X] {Y : X → Type*}
    (F : Rule X Y) (x : X) (y : Y x) : Rule X Y :=
  Function.update F x y

/-- Projection gap `Δ_j^F(q)`. -/
def gap {X : Type*} [DecidableEq X] {Y : X → Type*} {I : Type*}
    (M : PriorityModel I (Rule X Y)) (j : I) (F : Rule X Y) (q : Query X Y) : ℝ :=
  M.utility j (project F q.x q.y) - M.utility j (project F q.x q.y')

/-- A rule aggregator `φ^rules`. -/
abbrev RuleAggregator (R : Type*) := (R → ℝ) → ℝ

def PermutationInvariant {R : Type*} (phi : RuleAggregator R) : Prop :=
  ∀ z (sigma : R ≃ R), phi (z ∘ sigma) = phi z

def Unanimous {R : Type*} (phi : RuleAggregator R) : Prop :=
  ∀ c : ℝ, phi (fun _ => c) = c

def PerfectlySeparableAt {X : Type*} [DecidableEq X] {Y : X → Type*} {I : Type*}
    (M : PriorityModel I (Rule X Y)) (j : I) (q : Query X Y) : Prop :=
  ∃ delta : ℝ, ∀ F, gap M j F q = delta

def PerfectlySeparablePriority {X : Type*} [DecidableEq X] {Y : X → Type*} {I : Type*}
    (M : PriorityModel I (Rule X Y)) (j : I) : Prop :=
  ∀ q, PerfectlySeparableAt M j q

def PerfectlySeparableModel {X : Type*} [DecidableEq X] {Y : X → Type*} {I : Type*}
    (M : PriorityModel I (Rule X Y)) : Prop :=
  ∀ j, PerfectlySeparablePriority M j

/-- Perfect inseparability at one query: the rules split into equal-cardinality positive and
negative halves. An equivalence with the complement expresses the equal-size partition. -/
def PerfectlyInseparableAt {X : Type*} [DecidableEq X] {Y : X → Type*} {I : Type*}
    (M : PriorityModel I (Rule X Y)) (j : I) (q : Query X Y) : Prop :=
  ∃ delta : ℝ, 0 < delta ∧ ∃ A : Set (Rule X Y),
    Nonempty (A ≃ {F // F ∉ A}) ∧
    (∀ F ∈ A, gap M j F q = delta) ∧
    (∀ F ∉ A, gap M j F q = -delta)

/-- Priority-level perfect inseparability is imposed only on genuine comparisons `y ≠ y'`;
the printed all-query wording is impossible on degenerate queries. -/
def PerfectlyInseparablePriority {X : Type*} [DecidableEq X] {Y : X → Type*} {I : Type*}
    (M : PriorityModel I (Rule X Y)) (j : I) : Prop :=
  ∀ q, q.y ≠ q.y' → PerfectlyInseparableAt M j q

def InseparableAt {X : Type*} [DecidableEq X] {Y : X → Type*}
    (u : Rule X Y → ℝ) (q : Query X Y) : Prop :=
  ∃ F G, 0 < u (project F q.x q.y) - u (project F q.x q.y') ∧
    u (project G q.x q.y) - u (project G q.x q.y') < 0

def posPart (a : ℝ) : ℝ := max a 0

def directionalPlus {X : Type*} [DecidableEq X] {Y : X → Type*}
    {I : Type*} [Fintype I] (phi : RuleAggregator (Rule X Y))
    (M : PriorityModel I (Rule X Y)) (q : Query X Y) : ℝ :=
  ∑ j, M.weight j * posPart (phi (fun F => gap M j F q))

def directionalMinus {X : Type*} [DecidableEq X] {Y : X → Type*}
    {I : Type*} [Fintype I] (phi : RuleAggregator (Rule X Y))
    (M : PriorityModel I (Rule X Y)) (q : Query X Y) : ℝ :=
  directionalPlus phi M q.swap

def valence {X : Type*} [DecidableEq X] {Y : X → Type*}
    {I : Type*} [Fintype I] (phi : RuleAggregator (Rule X Y))
    (M : PriorityModel I (Rule X Y)) (q : Query X Y) : ℝ :=
  directionalPlus phi M q + directionalMinus phi M q

def decisiveness {X : Type*} [DecidableEq X] {Y : X → Type*}
    {I : Type*} [Fintype I] (phi : RuleAggregator (Rule X Y))
    (M : PriorityModel I (Rule X Y)) (q : Query X Y) : ℝ :=
  directionalPlus phi M q - directionalMinus phi M q

/-- One fixed tie-break: when both decisive clauses overlap, choose `prefer`. -/
def classify (r kappa tauR tauK : ℝ) : Response :=
  if r - tauR < 0 then .indifferent
  else if |kappa| - tauK * r < 0 then .conflict
  else if 0 ≤ kappa - tauK * r then .prefer
  else .reverse

def latentState {X : Type*} [DecidableEq X] {Y : X → Type*}
    {I : Type*} [Fintype I] (phi : RuleAggregator (Rule X Y))
    (M : PriorityModel I (Rule X Y)) (tauR tauK : ℝ) (q : Query X Y) : Response :=
  classify (valence phi M q) (decisiveness phi M q) tauR tauK

/-- Definition 2.6, with codomain `(0,1)` expressed as a range field. -/
structure LinkFunction where
  toFun : ℝ → ℝ
  continuous_toFun : Continuous toFun
  strictMono_toFun : StrictMono toFun
  range_toFun : ∀ t, 0 < toFun t ∧ toFun t < 1
  tendsto_atBot : Filter.Tendsto toFun Filter.atBot (nhds 0)
  tendsto_atTop : Filter.Tendsto toFun Filter.atTop (nhds 1)
  symmetric : ∀ t, toFun (-t) = 1 - toFun t

instance : CoeFun LinkFunction (fun _ => ℝ → ℝ) := ⟨LinkFunction.toFun⟩

def scaledLink (h : LinkFunction) (beta t : ℝ) : ℝ := h (beta * t)

/-- Definition 2.7, including all four response coordinates. -/
def baselineResponse {X : Type*} [DecidableEq X] {Y : X → Type*}
    {I : Type*} [Fintype I] (h : LinkFunction) (beta tauR tauK : ℝ)
    (phi : RuleAggregator (Rule X Y)) (M : PriorityModel I (Rule X Y))
    (q : Query X Y) : Response → ℝ := fun w =>
  let r := valence phi M q
  let k := decisiveness phi M q
  match w with
  | .prefer => if 0 ≤ r - tauR then scaledLink h beta (k - tauK * r) else 0
  | .reverse => if 0 ≤ r - tauR then scaledLink h beta (-k - tauK * r) else 0
  | .conflict => if 0 ≤ r - tauR then
      1 - scaledLink h beta (k - tauK * r) - scaledLink h beta (-k - tauK * r) else 0
  | .indifferent => if r - tauR < 0 then 1 else 0

def zeroResponse {X : Type*} [DecidableEq X] {Y : X → Type*}
    {I : Type*} [Fintype I] (h : LinkFunction) (beta : ℝ)
    (phi : RuleAggregator (Rule X Y)) (M : PriorityModel I (Rule X Y))
    (q : Query X Y) : Response → ℝ :=
  baselineResponse h beta 0 0 phi M q

def NonnegativeScore {X : Type*} {Y : X → Type*} (V : (x : X) → Y x → ℝ) : Prop :=
  ∀ x y, 0 ≤ V x y

/-- Definition 2.8, with zero mass on indifference and conflict. -/
def srumResponse {X : Type*} {Y : X → Type*} (h : LinkFunction) (beta : ℝ)
    (V : (x : X) → Y x → ℝ) (q : Query X Y) : Response → ℝ := fun w =>
  match w with
  | .prefer => scaledLink h beta (V q.x q.y - V q.x q.y')
  | .reverse => 1 - scaledLink h beta (V q.x q.y - V q.x q.y')
  | .indifferent | .conflict => 0

/-- Definition 3.5 under the uniform-in-query reading used by all proofs. -/
def ScaleFreeIndistinguishable {X : Type*} [DecidableEq X] {Y : X → Type*}
    {I I' : Type*} [Fintype I] [Fintype I'] (h : LinkFunction)
    (phi : RuleAggregator (Rule X Y)) (M : PriorityModel I (Rule X Y))
    (M' : PriorityModel I' (Rule X Y)) : Prop :=
  (∀ beta, 0 < beta → ∃ beta', 0 < beta' ∧ ∀ q,
      zeroResponse h beta phi M q = zeroResponse h beta' phi M' q) ∧
  (∀ beta', 0 < beta' → ∃ beta, 0 < beta ∧ ∀ q,
      zeroResponse h beta phi M q = zeroResponse h beta' phi M' q)

def IsPerfectSeparableRationalization {X : Type*} [DecidableEq X] {Y : X → Type*}
    {I I' : Type*} [Fintype I] [Fintype I'] (h : LinkFunction)
    (phi : RuleAggregator (Rule X Y)) (M : PriorityModel I (Rule X Y))
    (M' : PriorityModel I' (Rule X Y)) : Prop :=
  IsPriorityModel M' ∧ IsNormalized M' ∧ PerfectlySeparableModel M' ∧
    ScaleFreeIndistinguishable h phi M M'

/-- Priority removal and renormalization. Theorems bind positivity of the denominator. -/
def remainingWeight {I R : Type*} [Fintype I] (M : PriorityModel I R) (J : Set I) : ℝ := by
  classical
  exact ∑ i with i ∉ J, M.weight i

def removePriorities {I R : Type*} [Fintype I] (M : PriorityModel I R) (J : Set I) :
    PriorityModel {i // i ∉ J} R where
  utility i := M.utility i.1
  weight i := M.weight i.1 / remainingWeight M J

/-- A transcript and its non-vacuous infinite-data semantics. -/
abbrev Transcript (X : Type*) (Y : X → Type*) := ℕ → Query X Y × Response

def Exhaustive {X : Type*} {Y : X → Type*} (T : Transcript X Y) : Prop :=
  ∀ q, Set.Infinite {t | (T t).1 = q}

def empiricalFrequency {X : Type*} [DecidableEq X] {Y : X → Type*}
    [∀ x, DecidableEq (Y x)] (T : Transcript X Y) (q : Query X Y) (w : Response)
    (n : ℕ) : ℝ := by
  classical
  let occ := (Finset.range n).filter (fun t => (T t).1 = q)
  let hit := occ.filter (fun t => (T t).2 = w)
  exact (hit.card : ℝ) / (occ.card : ℝ)

def GeneratedUnder {X : Type*} [DecidableEq X] {Y : X → Type*}
    [∀ x, DecidableEq (Y x)] (T : Transcript X Y)
    (R : Query X Y → Response → ℝ) : Prop :=
  ∀ q w, Filter.Tendsto (fun n => empiricalFrequency T q w n) Filter.atTop (nhds (R q w))

/-- A decoder maps a transcript to a priority model with some finite number `n` of
priorities (`[n]` indexed by `Fin n`); different transcripts may give different `n`. -/
abbrev Decoder (X : Type*) (Y : X → Type*) :=
  Transcript X Y → Σ n : ℕ, PriorityModel (Fin n) (Rule X Y)

/-- Definition 3.8: whenever `PSR_h(M*)` is nonempty (a rationalization with any finite
number of priorities exists), the decoder returns an element of `PSR_h(M*)` on every
exhaustive transcript generated under `R°_{h_β;0,0}(·; M*)`, for every `β > 0`. -/
def SeparableConsistent {X : Type*} [DecidableEq X] {Y : X → Type*}
    [∀ x, DecidableEq (Y x)]
    (h : LinkFunction) (phi : RuleAggregator (Rule X Y))
    (D : Decoder X Y) : Prop :=
  ∀ (I : Type) (_ : Fintype I) (M : PriorityModel I (Rule X Y)),
    IsPriorityModel M → IsNormalized M →
    (∃ (n : ℕ) (M' : PriorityModel (Fin n) (Rule X Y)),
      IsPerfectSeparableRationalization h phi M M') →
    ∀ beta, 0 < beta → ∀ T, Exhaustive T →
      GeneratedUnder T (zeroResponse h beta phi M) →
      IsPerfectSeparableRationalization h phi M (D T).2

/-- Coordinatewise feature bounds. -/
def FeatureBounded {X : Type*} {Y : X → Type*} {d : ℕ}
    (psi : (x : X) → Y x → Fin d → ℝ) : Prop :=
  ∀ x y j, psi x y j ∈ Set.Icc (0 : ℝ) 1

def dot {d : ℕ} (a b : Fin d → ℝ) : ℝ := ∑ j, a j * b j

def IsSimplex {d : ℕ} (w : Fin d → ℝ) : Prop :=
  (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1

def l1 {d : ℕ} (w : Fin d → ℝ) : ℝ := ∑ j, |w j|

/-- Definition 4.1. `X` is nonempty in every use, so the displayed denominator is positive. -/
def linearPriorityModel {X : Type*} [Fintype X] {Y : X → Type*} {d : ℕ}
    (psi : (x : X) → Y x → Fin d → ℝ) (w : Fin d → ℝ) :
    PriorityModel (Fin d) (Rule X Y) where
  utility j F := (1 / (Fintype.card X : ℝ)) * ∑ x, psi x (F x) j
  weight := w

def linearScore {X : Type*} {Y : X → Type*} {d : ℕ}
    (theta : Fin d → ℝ) (psi : (x : X) → Y x → Fin d → ℝ)
    (x : X) (y : Y x) : ℝ := dot theta (psi x y)

def IsLinearSelection {X : Type*} {Y : X → Type*} {d : ℕ}
    (F : Rule X Y) (w : Fin d → ℝ)
    (psi : (x : X) → Y x → Fin d → ℝ) : Prop :=
  ∀ x y, dot w (psi x y) ≤ dot w (psi x (F x))

/-! Concrete two-input allocation instance used by Proposition 3.2, B.1, Examples 3--4. -/

abbrev BinaryRule := Fin 2 → Fin 2

def Faa : BinaryRule := fun _ => 0
def Fab : BinaryRule := fun x => if x = 0 then 0 else 1
def Fba : BinaryRule := fun x => if x = 0 then 1 else 0
def Fbb : BinaryRule := fun _ => 1

def shareA (F : BinaryRule) : ℝ :=
  ((if F 0 = 0 then 1 else 0) + (if F 1 = 0 then 1 else 0)) / 2

def egalitarian2 (F : BinaryRule) : ℝ := 2 * min (shareA F) (1 - shareA F)
def family2 (F : BinaryRule) : ℝ := shareA F
def proportional2 (F : BinaryRule) : ℝ :=
  -((shareA F - (1 / 2 : ℝ)) ^ 2 + ((1 - shareA F) - (1 / 2 : ℝ)) ^ 2)
def biasedProportional2 (epsilon : ℝ) (F : BinaryRule) : ℝ :=
  -((shareA F - (1 / 2 + epsilon)) ^ 2 +
    ((1 - shareA F) - (1 / 2 - epsilon)) ^ 2)
def equalTreatment2 (F : BinaryRule) : ℝ := if F 0 = F 1 then 1 else 0

def example3Model (epsilon : ℝ) : PriorityModel (Fin 2) BinaryRule where
  utility j := if j = 0 then egalitarian2 else family2
  weight j := if j = 0 then 1 - epsilon else epsilon

def familyModel : PriorityModel (Fin 1) BinaryRule where
  utility _ := family2
  weight _ := 1

def example4Model (epsilon : ℝ) : PriorityModel (Fin 1) BinaryRule where
  utility _ := biasedProportional2 epsilon
  weight _ := 1

def recipientAModel : PriorityModel (Fin 1) BinaryRule where
  utility _ := family2
  weight _ := 1

def onePriorityModel {R : Type*} (u : R → ℝ) : PriorityModel (Fin 1) R where
  utility _ := u
  weight _ := 1

def Balanced {R : Type*} (z : R → ℝ) : Prop :=
  ∃ sigma : R ≃ R, ∀ F, z (sigma F) = -z F

def BalancedSignResponsive {R : Type*} (phi : RuleAggregator R) : Prop :=
  ∀ z, Balanced z → ∀ c, 0 < c → phi (fun F => z F + c) > 0

/-! Allocation encoding for Proposition 3.1. A Boolean output chooses the first or second
recipient in the ordered input pair. -/

abbrev AllocationInput (N K : Type*) := {p : N × N × K // p.1 ≠ p.2.1}

def chosenRecipient {N K : Type*} (x : AllocationInput N K) (y : Bool) : N :=
  if y then x.1.2.1 else x.1.1

def expectedBenefit {N K : Type*} [Fintype (AllocationInput N K)]
    (D : AllocationInput N K → ℝ) (v : N → AllocationInput N K → N → ℝ)
    (i : N) (F : AllocationInput N K → Bool) : ℝ :=
  ∑ x, D x * v i x (chosenRecipient x (F x))

def egalitarianAllocation {N K : Type*} [Fintype N] [Nonempty N]
    [Fintype (AllocationInput N K)] (D : AllocationInput N K → ℝ)
    (v : N → AllocationInput N K → N → ℝ)
    (F : AllocationInput N K → Bool) : ℝ :=
  2 * ⨅ i, expectedBenefit D v i F

/-! Worst-case simulation objects from Appendix C.5. -/

def InUnitCube {d : ℕ} (z : Fin d → ℝ) : Prop := ∀ j, z j ∈ Set.Icc (0 : ℝ) 1

abbrev CubePoint (d : ℕ) := {z : Fin d → ℝ // InUnitCube z}
abbrev WorstCaseInput (d k : ℕ) := {S : Finset (CubePoint d) // S.card = k}

def IsFixedMaxSelection {d k : ℕ}
    (select : (Fin d → ℝ) → WorstCaseInput d k → CubePoint d) : Prop :=
  ∀ w x, select w x ∈ x.1 ∧ ∀ z ∈ x.1, dot w z.1 ≤ dot w (select w x).1

def inputRegret {d k : ℕ}
    (select : (Fin d → ℝ) → WorstCaseInput d k → CubePoint d)
    (what wstar : Fin d → ℝ) (x : WorstCaseInput d k) : ℝ :=
  dot wstar (select wstar x).1 - dot wstar (select what x).1

def pairRegretSet {d : ℕ} (what wstar : Fin d → ℝ) : Set ℝ :=
  {r | ∃ z z' : CubePoint d, dot what z'.1 ≥ dot what z.1 ∧
    r = dot wstar (z.1 - z'.1)}

def lpRegretSet {d : ℕ} (what wstar : Fin d → ℝ) : Set ℝ :=
  {r | ∃ delta : Fin d → ℝ, (∀ j, delta j ∈ Set.Icc (-1 : ℝ) 1) ∧
    dot what delta ≤ 0 ∧ r = dot wstar delta}

abbrev SimulationInput (d : ℕ) := Fin 5 → CubePoint d

def simulationRange {d : ℕ} (w : Fin d → ℝ) (x : SimulationInput d) : ℝ :=
  sSup (Set.range (fun l => dot w (x l).1)) - sInf (Set.range (fun l => dot w (x l).1))

/-! Rule-level relation, Definition C.5. -/

def ruleDirectionalPlus {I R : Type*} [Fintype I]
    (M : PriorityModel I R) (F G : R) : ℝ :=
  ∑ j, M.weight j * posPart (M.utility j F - M.utility j G)

def ruleDirectionalMinus {I R : Type*} [Fintype I]
    (M : PriorityModel I R) (F G : R) : ℝ :=
  ∑ j, M.weight j * posPart (M.utility j G - M.utility j F)

def ruleLatentRelation {I R : Type*} [Fintype I]
    (M : PriorityModel I R) (tauR tauK : ℝ) (F G : R) : Response :=
  let sp := ruleDirectionalPlus M F G
  let sm := ruleDirectionalMinus M F G
  classify (sp + sm) (sp - sm) tauR tauK

end PluralismPairwise.Main


