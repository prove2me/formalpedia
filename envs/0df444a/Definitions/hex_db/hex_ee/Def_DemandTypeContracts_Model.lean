-- Prove2me | Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model
-- name    : DemandTypeContracts_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:56.105225+00:00
-- url     : https://prove2.me/theorems/dbeec6f4-a25b-5a16-ae11-6cc76d4829aa
-- title:
--   Contract, demand-type, facet, class, and value-oracle real-RAM model
-- statement:
--   The paper's finite-action contract model, demand sets, the classes of Definitions 2.1–2.3 (as classes of monotone set functions, except Δ-substitutes), geometric facet normals, demand covers and types, minimal and exact covers (over all nonnegative or over monotone set functions), the contract ray, critical values, facet-piercing costs, adjacent bundles, runs of Algorithm 1, a uniform unit-cost real-RAM with a value oracle (one step per executed instruction, including each query) with succinctness and polynomial-time demand algorithms in that model, optimal contracts, anonymous and dimensionally invariant families, ray–LIP crossings, and coverage and budget-additive functions.
-- source:
--   Elizabeth Baldwin, Paul Dütting, Michal Feldman and Maya Schlesinger, Combinatorial Contracts Through Demand Types, arXiv:2604.15125v1, Definitions 2.1–5.2, F.1–F.2 and G.1, pp. 6–19, 32, 35

import Mathlib

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace DemandTypeContracts

abbrev Bundle (n : ℕ) := Finset (Fin n)
abbrev Valuation (n : ℕ) := Bundle n → ℝ
abbrev Price (n : ℕ) := Fin n → ℝ
abbrev SignedVector (n : ℕ) := Fin n → ℤ
abbrev FunctionClass (n : ℕ) := Set (Valuation n)
abbrev ClassFamily := (n : ℕ) → FunctionClass n
abbrev Cover (n : ℕ) := Set (SignedVector n)
abbrev CoverFamily := (n : ℕ) → Cover n

def bundleCost {n : ℕ} (p : Price n) (S : Bundle n) : ℝ := ∑ i ∈ S, p i

def buyerUtility {n : ℕ} (f : Valuation n) (p : Price n) (S : Bundle n) : ℝ :=
  f S - bundleCost p S

def IsDemanded {n : ℕ} (f : Valuation n) (p : Price n) (S : Bundle n) : Prop :=
  ∀ T : Bundle n, buyerUtility f p T ≤ buyerUtility f p S

def demandSet {n : ℕ} (f : Valuation n) (p : Price n) : Set (Bundle n) :=
  {S | IsDemanded f p S}

def NonnegativeValuation {n : ℕ} (f : Valuation n) : Prop := ∀ S, 0 ≤ f S

def MonotoneValuation {n : ℕ} (f : Valuation n) : Prop :=
  ∀ S T : Bundle n, S ⊆ T → f S ≤ f T

def IsSuccessProbability {n : ℕ} (f : Valuation n) : Prop :=
  MonotoneValuation f ∧ ∀ S, f S ∈ Set.Icc (0 : ℝ) 1

def priceNonnegative {n : ℕ} (p : Price n) : Prop := ∀ i, 0 ≤ p i

def indicator {n : ℕ} (S : Bundle n) : SignedVector n := fun i => if i ∈ S then 1 else 0

def basisVector {n : ℕ} (i : Fin n) : SignedVector n := fun j => if j = i then 1 else 0

def IsTernary {n : ℕ} (v : SignedVector n) : Prop :=
  ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1

def positiveCount {n : ℕ} (v : SignedVector n) : ℕ :=
  (Finset.univ.filter fun i => v i = 1).card

def negativeCount {n : ℕ} (v : SignedVector n) : ℕ :=
  (Finset.univ.filter fun i => v i = -1).card

def supportCount {n : ℕ} (v : SignedVector n) : ℕ :=
  (Finset.univ.filter fun i => v i ≠ 0).card

def normalDot {n : ℕ} (p : Price n) (v : SignedVector n) : ℝ :=
  ∑ i, p i * (v i : ℝ)

def locus {n : ℕ} (f : Valuation n) : Set (Price n) :=
  {p | 1 < (demandSet f p).ncard}

/-- A geometric, local-hyperplane encoding of a facet normal. It is independent of the
two-demand characterization in Lemma D.2. -/
def IsFacetNormal {n : ℕ} (f : Valuation n) (v : SignedVector n) : Prop :=
  IsTernary v ∧ v ≠ 0 ∧
    ∃ p : Price n, ∃ ε : ℝ, 0 < ε ∧
      ∀ q : Price n, dist q p < ε →
        (q ∈ locus f ↔ normalDot (q - p) v = 0)

def facetNormals {n : ℕ} (f : Valuation n) : Cover n := {v | IsFacetNormal f v}

def IsDemandCover {n : ℕ} (V : Cover n) : Prop :=
  (∀ v ∈ V, IsTernary v) ∧ ∀ v ∈ V, (-v : SignedVector n) ∈ V

def demandType {n : ℕ} (V : Cover n) : FunctionClass n :=
  {f | NonnegativeValuation f ∧ facetNormals f ⊆ V}

def minimalCover {n : ℕ} (C : FunctionClass n) : Cover n :=
  {v | ∃ f ∈ C, v ∈ facetNormals f}

def IsMinimalCover {n : ℕ} (C : FunctionClass n) (V : Cover n) : Prop :=
  IsDemandCover V ∧ V = minimalCover C

def IsExactCover {n : ℕ} (C : FunctionClass n) (V : Cover n) : Prop :=
  IsMinimalCover C V ∧ C = demandType V

def IsDemandCoverFamily (V : CoverFamily) : Prop := ∀ n, 0 < n → IsDemandCover (V n)

def IsMinimalCoverFamily (C : ClassFamily) (V : CoverFamily) : Prop :=
  ∀ n, 0 < n → IsMinimalCover (C n) (V n)

def IsExactCoverFamily (C : ClassFamily) (V : CoverFamily) : Prop :=
  ∀ n, 0 < n → IsExactCover (C n) (V n)

/-- Exactness inside the paper's universe of monotone set functions (p. 7, "we focus on
monotone set functions"): `V` is the minimal cover of `C` and `C` is exactly the set of monotone
functions of the demand type `Ctype(V)`. Used for the classes whose defining price domain is
`ℝⁿ_{≥0}` (GS, gross complements, GSC, GSC+, ultra, ASC). -/
def IsMonotoneExactCover {n : ℕ} (C : FunctionClass n) (V : Cover n) : Prop :=
  IsMinimalCover C V ∧ C = {f | f ∈ demandType V ∧ MonotoneValuation f}

def IsMonotoneExactCoverFamily (C : ClassFamily) (V : CoverFamily) : Prop :=
  ∀ n, 0 < n → IsMonotoneExactCover (C n) (V n)

def onePriceIncrease {n : ℕ} (p : Price n) (i : Fin n) (delta : ℝ) : Price n :=
  fun j => p j + if j = i then delta else 0

def IsGrossSubstitutes {n : ℕ} (f : Valuation n) : Prop :=
  NonnegativeValuation f ∧ ∀ p i delta S, priceNonnegative p → 0 ≤ delta →
    IsDemanded f p S → ∃ T, IsDemanded f (onePriceIncrease p i delta) T ∧
      S \ {i} ⊆ T

def IsGrossComplements {n : ℕ} (f : Valuation n) : Prop :=
  NonnegativeValuation f ∧ ∀ p i delta S, priceNonnegative p → 0 ≤ delta →
    IsDemanded f p S → ∃ T, IsDemanded f (onePriceIncrease p i delta) T ∧ T ⊆ S

def IsSupermodular {n : ℕ} (f : Valuation n) : Prop :=
  NonnegativeValuation f ∧ ∀ (S T : Bundle n) (j : Fin n), S ⊆ T → j ∉ T →
    f (insert j S) - f S ≤ f (insert j T) - f T

def IsGSC {n : ℕ} (f : Valuation n) : Prop :=
  NonnegativeValuation f ∧ ∃ A : Bundle n, ∀ p a delta S, priceNonnegative p →
    0 ≤ delta → IsDemanded f p S →
      ∃ T, IsDemanded f (onePriceIncrease p a delta) T ∧
        (if a ∈ A then S ∩ (A \ {a}) ⊆ T ∧ T \ A ⊆ S
         else S \ (A ∪ {a}) ⊆ T ∧ T ∩ A ⊆ S)

def IsDeltaSubstitutes {n : ℕ} (Delta : ℕ) (f : Valuation n) : Prop :=
  NonnegativeValuation f ∧ 0 < Delta ∧ ∀ p i delta S, 0 ≤ delta →
    IsDemanded f p S → ∃ T, IsDemanded f (onePriceIncrease p i delta) T ∧
      (S \ T).card ≤ Delta ∧ (T \ S).card ≤ Delta

def IsUltra {n : ℕ} (f : Valuation n) : Prop :=
  NonnegativeValuation f ∧ ∀ (S T : Bundle n), S.card ≤ T.card →
    ∀ x ∈ S \ T, ∃ y ∈ T \ S,
      f S + f T ≤ f (insert y (S \ {x})) + f (insert x (T \ {y}))

def IsGSCPlus {n : ℕ} (f : Valuation n) : Prop :=
  NonnegativeValuation f ∧ ∀ p i delta S, priceNonnegative p → 0 ≤ delta →
    IsDemanded f p S → ∃ T, IsDemanded f (onePriceIncrease p i delta) T ∧
      (((S \ {i}) \ T) ∪ (T \ (S \ {i}))).card ≤ 1

def IsASC {n : ℕ} (f : Valuation n) : Prop :=
  NonnegativeValuation f ∧ ∀ p i delta S, priceNonnegative p → 0 ≤ delta →
    IsDemanded f p S → ∃ T, IsDemanded f (onePriceIncrease p i delta) T ∧
      ((((S \ {i}) \ T) ∪ (T \ (S \ {i}))).card ≤ 1 ∨ T ⊆ S)

/-- The classes as classes of the paper's monotone set functions (p. 7). The Δ-substitutes
class is defined over all prices `p ∈ ℝⁿ` and is kept over all nonnegative set functions. -/
def grossSubstitutesClass : ClassFamily :=
  fun _ => {f | MonotoneValuation f ∧ IsGrossSubstitutes f}
def grossComplementsClass : ClassFamily :=
  fun _ => {f | MonotoneValuation f ∧ IsGrossComplements f}
def deltaSubstitutesClass (Delta : ℕ) : ClassFamily := fun _ => {f | IsDeltaSubstitutes Delta f}
def gscClass : ClassFamily := fun _ => {f | MonotoneValuation f ∧ IsGSC f}
def gscPlusClass : ClassFamily := fun _ => {f | MonotoneValuation f ∧ IsGSCPlus f}
def ultraClass : ClassFamily := fun _ => {f | MonotoneValuation f ∧ IsUltra f}
def ascClass : ClassFamily := fun _ => {f | MonotoneValuation f ∧ IsASC f}

/-- The paper's named covers, with the zero vector removed because it cannot be a facet normal. -/
def gsCover (n : ℕ) : Cover n :=
  {v | IsTernary v ∧ v ≠ 0 ∧ positiveCount v ≤ 1 ∧ negativeCount v ≤ 1}

def gcCover (n : ℕ) : Cover n :=
  {v | IsTernary v ∧ v ≠ 0 ∧ (positiveCount v = 0 ∨ negativeCount v = 0)}

def deltaCover (Delta n : ℕ) : Cover n :=
  {v | IsTernary v ∧ v ≠ 0 ∧ positiveCount v ≤ Delta ∧ negativeCount v ≤ Delta}

def gscPlusCover (n : ℕ) : Cover n :=
  {v | IsTernary v ∧ v ≠ 0 ∧ supportCount v ≤ 2}

def ascCover (n : ℕ) : Cover n :=
  {v | IsTernary v ∧ v ≠ 0 ∧
    ((positiveCount v = 0 ∨ negativeCount v = 0) ∨
      (positiveCount v = 1 ∧ negativeCount v = 1))}

def agentUtility {n : ℕ} (f : Valuation n) (c : Price n) (alpha : ℝ) (S : Bundle n) : ℝ :=
  alpha * f S - bundleCost c S

def IsAgentBestResponse {n : ℕ} (f : Valuation n) (c : Price n) (alpha : ℝ)
    (S : Bundle n) : Prop := ∀ T, agentUtility f c alpha T ≤ agentUtility f c alpha S

def IsTieBrokenBestResponse {n : ℕ} (f : Valuation n) (c : Price n) (alpha : ℝ)
    (S : Bundle n) : Prop :=
  IsAgentBestResponse f c alpha S ∧
    ∀ T, IsAgentBestResponse f c alpha T → f T ≤ f S

def principalUtility {n : ℕ} (f : Valuation n) (alpha : ℝ) (S : Bundle n) : ℝ :=
  (1 - alpha) * f S

def criticalValues {n : ℕ} (f : Valuation n) (c : Price n) : Set ℝ :=
  {alpha | alpha ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∃ S T, IsAgentBestResponse f c alpha S ∧ IsAgentBestResponse f c alpha T ∧ f S ≠ f T}

def rayPrice {n : ℕ} (c : Price n) (alpha : ℝ) : Price n := fun i => c i / alpha

def IsFacetPiercing {n : ℕ} (f : Valuation n) (c : Price n) : Prop :=
  (∀ alpha ∈ Set.Ioo (0 : ℝ) 1, (demandSet f (rayPrice c alpha)).ncard ≤ 2) ∧
    {alpha : ℝ | alpha ∈ Set.Ioo (0 : ℝ) 1 ∧
      (demandSet f (rayPrice c alpha)).ncard = 2}.Finite

def adjacentBundles {n : ℕ} (V : Cover n) (S : Bundle n) : Set (Bundle n) :=
  {T | T = S ∨ (fun i => indicator T i - indicator S i) ∈ V}

def DifferInAtMostOneCoordinate {n : ℕ} (p q : Price n) : Prop :=
  ∃ i : Fin n, ∀ j, j ≠ i → p j = q j

/-! ### Unit-cost real-RAM with a value oracle

A program is one finite list of instructions, the same for every `n` (a uniform algorithm).
There are natural-number registers `N k` and real registers `R k`, all initially `0`. Every
executed instruction costs one step; a value query is one instruction. Natural registers admit
only literal constants, addition, truncated subtraction and comparison, so their bit length grows
at most linearly with the number of steps; reals admit field operations and comparisons, and
there is no conversion from reals to naturals, so real data influence control flow only through
comparisons. Bundles are passed to the oracle as bit masks held in a natural register. -/

inductive Instr where
  | natConst (d k : ℕ)
  | natAdd (d a b : ℕ)
  | natSub (d a b : ℕ)
  | realConst (d : ℕ) (q : ℚ)
  | realAdd (d a b : ℕ)
  | realSub (d a b : ℕ)
  | realMul (d a b : ℕ)
  | realDiv (d a b : ℕ)
  | natToReal (d a : ℕ)
  | jumpIfNatLt (a b target : ℕ)
  | jumpIfRealLt (a b target : ℕ)
  | readDim (d : ℕ)
  | readReal (d a : ℕ)
  | readNat (d a : ℕ)
  | query (d a : ℕ)
  | emit (a b : ℕ)
  | halt

abbrev Program := List Instr

/-- The input of a run: the value oracle for `f`, a list of real inputs (a price or cost
vector), and a list of natural-number inputs (an encoded demand cover). -/
structure OracleInput (n : ℕ) where
  oracle : Valuation n
  reals : List ℝ
  nats : List ℕ

structure MachineState where
  pc : ℕ
  natReg : ℕ → ℕ
  realReg : ℕ → ℝ
  output : List (ℕ × ℕ)

def MachineState.init : MachineState := ⟨0, fun _ => 0, fun _ => 0, []⟩

/-- The bundle whose characteristic bit mask is `m`. -/
def bundleOfMask (n m : ℕ) : Bundle n := Finset.univ.filter fun i => m.testBit i.val

/-- The vector with positive coordinates given by the mask `pm` and negative ones by `nm`. -/
def vectorOfMasks (n pm nm : ℕ) : SignedVector n := fun i =>
  (if pm.testBit i.val then 1 else 0) - (if nm.testBit i.val then 1 else 0)

def posMask {n : ℕ} (v : SignedVector n) : ℕ := ∑ i, if v i = 1 then 2 ^ i.val else 0

def negMask {n : ℕ} (v : SignedVector n) : ℕ := ∑ i, if v i = -1 then 2 ^ i.val else 0

/-- A demand cover given as a list: its length, then the two masks of each vector. -/
def encodeCover {n : ℕ} (L : List (SignedVector n)) : List ℕ :=
  L.length :: L.flatMap fun v => [posMask v, negMask v]

/-- The effect of one (non-halting) instruction. -/
def Instr.exec {n : ℕ} (inp : OracleInput n) (s : MachineState) : Instr → MachineState
  | .natConst d k => { s with pc := s.pc + 1, natReg := Function.update s.natReg d k }
  | .natAdd d a b =>
      { s with pc := s.pc + 1, natReg := Function.update s.natReg d (s.natReg a + s.natReg b) }
  | .natSub d a b =>
      { s with pc := s.pc + 1, natReg := Function.update s.natReg d (s.natReg a - s.natReg b) }
  | .realConst d q => { s with pc := s.pc + 1, realReg := Function.update s.realReg d (q : ℝ) }
  | .realAdd d a b =>
      { s with pc := s.pc + 1,
               realReg := Function.update s.realReg d (s.realReg a + s.realReg b) }
  | .realSub d a b =>
      { s with pc := s.pc + 1,
               realReg := Function.update s.realReg d (s.realReg a - s.realReg b) }
  | .realMul d a b =>
      { s with pc := s.pc + 1,
               realReg := Function.update s.realReg d (s.realReg a * s.realReg b) }
  | .realDiv d a b =>
      { s with pc := s.pc + 1,
               realReg := Function.update s.realReg d (s.realReg a / s.realReg b) }
  | .natToReal d a =>
      { s with pc := s.pc + 1, realReg := Function.update s.realReg d (s.natReg a : ℝ) }
  | .jumpIfNatLt a b t => { s with pc := if s.natReg a < s.natReg b then t else s.pc + 1 }
  | .jumpIfRealLt a b t => { s with pc := if s.realReg a < s.realReg b then t else s.pc + 1 }
  | .readDim d => { s with pc := s.pc + 1, natReg := Function.update s.natReg d n }
  | .readReal d a =>
      { s with pc := s.pc + 1,
               realReg := Function.update s.realReg d (inp.reals.getD (s.natReg a) 0) }
  | .readNat d a =>
      { s with pc := s.pc + 1,
               natReg := Function.update s.natReg d (inp.nats.getD (s.natReg a) 0) }
  | .query d a =>
      { s with pc := s.pc + 1,
               realReg := Function.update s.realReg d (inp.oracle (bundleOfMask n (s.natReg a))) }
  | .emit a b => { s with pc := s.pc + 1, output := s.output ++ [(s.natReg a, s.natReg b)] }
  | .halt => s

/-- A state is halted when the program counter is outside the program or on `halt`. -/
def Program.IsHalted (P : Program) (s : MachineState) : Prop :=
  P[s.pc]? = none ∨ P[s.pc]? = some Instr.halt

/-- Run at most `t` steps (one step per executed instruction); a halted state is kept. -/
def Program.run {n : ℕ} (P : Program) (inp : OracleInput n) : ℕ → MachineState → MachineState
  | 0, s => s
  | t + 1, s =>
      match P[s.pc]? with
      | none => s
      | some Instr.halt => s
      | some i => P.run inp t (i.exec inp s)

/-- The final state after a budget of `t` steps from the initial state. -/
def Program.after {n : ℕ} (P : Program) (inp : OracleInput n) (t : ℕ) : MachineState :=
  P.run inp t MachineState.init

/-- Definition 5.1: `C` has an exact demand-cover family `V` (exact over all nonnegative set
functions, or over the paper's monotone ones) and one program, given only `n`, halts within a
polynomial number of steps in `n` and emits (as mask pairs) exactly the vectors of `V n`. -/
def IsSuccinct (C : ClassFamily) (V : CoverFamily) : Prop :=
  (IsExactCoverFamily C V ∨ IsMonotoneExactCoverFamily C V) ∧
    ∃ (P : Program) (a d : ℕ), ∀ n, 0 < n →
      let s := P.after (⟨fun _ => 0, [], []⟩ : OracleInput n) (a * (n + 1) ^ d)
      P.IsHalted s ∧ {v | ∃ x ∈ s.output, vectorOfMasks n x.1 x.2 = v} = V n

/-- `P` answers demand queries for the class family `C` in polynomial time: on the value oracle of
any `f ∈ C n` and the price vector `p` (as the real inputs), it halts within `a (n+1)^d` steps
with a demanded bundle encoded in register `N 0`. -/
def IsPolyTimeDemandAlgorithm (C : ClassFamily) (P : Program) : Prop :=
  ∃ a d : ℕ, ∀ n, 0 < n → ∀ f ∈ C n, ∀ p : Price n,
    let s := P.after (⟨f, List.ofFn p, []⟩ : OracleInput n) (a * (n + 1) ^ d)
    P.IsHalted s ∧ IsDemanded f p (bundleOfMask n (s.natReg 0))

def IsMaximumOn {n : ℕ} (f : Valuation n) (X : Set (Bundle n)) (M : ℝ) : Prop :=
  (∃ S ∈ X, f S = M) ∧ ∀ S ∈ X, f S ≤ M

def stagedPrice {n : ℕ} (p : Price n) (M : ℝ) (i : ℕ) : Price n :=
  fun j => if j.val < i then p j else M

/-- A run of Algorithm 1 (p. 19) with an arbitrary resolution of the argmax ties in line 6:
`M` is the maximum of line 1, `trace i = S_i`, and `trace (i+1)` maximizes the buyer's utility at
the staged price `p^{i+1}` over the adjacent bundles of `trace i`. -/
structure AlgorithmOneRun {n : ℕ} (V : Cover n) (f : Valuation n) (p : Price n) where
  M : ℝ
  trace : ℕ → Bundle n
  initial : trace 0 = ∅
  maximum : IsMaximumOn f ({S | S ∈ adjacentBundles V ∅ ∧ S ≠ ∅}) M
  step : ∀ i, i < n →
    trace (i + 1) ∈ adjacentBundles V (trace i) ∧
      ∀ T ∈ adjacentBundles V (trace i),
        buyerUtility f (stagedPrice p M (i + 1)) T ≤
          buyerUtility f (stagedPrice p M (i + 1)) (trace (i + 1))

def AlgorithmOneRun.output {n : ℕ} {V : Cover n} {f : Valuation n} {p : Price n}
    (R : AlgorithmOneRun V f p) : Bundle n := R.trace n

def IsOptimalContract {n : ℕ} (f : Valuation n) (c : Price n) (alpha : ℝ) : Prop :=
  alpha ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ S, IsTieBrokenBestResponse f c alpha S ∧
    ∀ beta ∈ Set.Icc (0 : ℝ) 1, ∀ T, IsTieBrokenBestResponse f c beta T →
      principalUtility f beta T ≤ principalUtility f alpha S

def IsAnonymous (V : CoverFamily) : Prop :=
  ∀ n v, v ∈ V n → ∀ sigma : Equiv.Perm (Fin n), (fun i => v (sigma i)) ∈ V n

def extendVector {n : ℕ} (v : SignedVector n) : SignedVector (n + 1) :=
  fun i => if h : i.val < n then v ⟨i.val, h⟩ else 0

def IsDimensionallyInvariant (V : CoverFamily) : Prop :=
  ∀ n, 0 < n → ∀ v, v ∈ V n → extendVector v ∈ V (n + 1)

def CostlyOneSubstitution {n : ℕ} (S T : Bundle n) : Prop :=
  ∃ a b : Fin n, b.val < a.val ∧ T \ S = {a} ∧ S \ T = {b}

def CostlyTwoSubstitution {n : ℕ} (S T : Bundle n) : Prop :=
  ∃ a b c d : Fin n, b.val < a.val ∧ c.val < a.val ∧ d.val < a.val ∧
    T \ S = {a, b} ∧ S \ T = {c, d}

/-- Near `p`, the LIP of `f` is exactly the hyperplane through `p` normal to `v`: `p` lies in the
relative interior of a facet with normal `v`. -/
def IsFacetPointWithNormal {n : ℕ} (f : Valuation n) (p : Price n) (v : SignedVector n) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ q : Price n, dist q p < ε → (q ∈ locus f ↔ normalDot (q - p) v = 0)

/-- The parameters `α ∈ (0,1)` at which the contract ray `R(c)` meets the LIP of `f`. When this
set is finite and each of its points is a facet point, its points are in bijection with the
facets crossed by the ray (a facet is convex, so a ray not contained in its hyperplane meets it at
most once). -/
def rayLIPParameters {n : ℕ} (f : Valuation n) (c : Price n) : Set ℝ :=
  {alpha | alpha ∈ Set.Ioo (0 : ℝ) 1 ∧ rayPrice c alpha ∈ locus f}

def IsCoverage {n : ℕ} (f : Valuation n) : Prop := by
  classical
  exact ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (w : U → ℝ)
      (h : Fin n → Finset U),
    (∀ u, 0 < w u) ∧ ∀ S,
      f S = ∑ u, if ∃ i ∈ S, u ∈ h i then w u else 0

def IsBudgetAdditive {n : ℕ} (f : Valuation n) : Prop :=
  ∃ (w : Fin n → ℝ) (B : ℝ), (∀ i, 0 ≤ w i) ∧ 0 ≤ B ∧
    ∀ S, f S = min B (∑ i ∈ S, w i)

end DemandTypeContracts


