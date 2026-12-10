-- Prove2me | Definitions.hex_33.hex_9f.Def_AdaptiveRefresh_Main_ReductionSpecification
-- name    : AdaptiveRefresh_Main_ReductionSpecification
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-09T23:18:23.001109+00:00
-- url     : https://prove2.me/theorems/339fe14f-f1b7-59ec-9646-fb73661fcd79
-- title:
--   Adaptive Sparsifier Revisited — expander reduction specifications
-- statement:
--   Operational specifications for the four expander-reduction milestones. They define the decomposition edit stream and contraction maps, the finite online sparsification guarantees, the bounded polynomial weight interval, and the final upper-weight-only interface. Probabilities use the corrected continuous tape law.
-- source:
--   Bernstein et al., Fully-Dynamic Graph Sparsifiers Against an Adaptive Adversary, arXiv:2004.08432v3, §§5.3–5.4. https://arxiv.org/pdf/2004.08432v3#page=28

import Definitions.hex_c5.hex_e8.Def_AdaptiveRefresh_Main_ContinuousTapeLaw
import Definitions.hex_a1.hex_71.Def_AdaptiveRefresh_Main_OnlineMachine

set_option autoImplicit false

open MeasureTheory

namespace AdaptiveRefresh.Main.Reduction

/-!
Draft statements for the four Prove2Me milestones. Each named target is a
proposition awaiting a proof. The Bernstein statements specialize to explicitly
maintained spectral sparsifiers in the mission's finite online RAM model.
-/

def UnweightedInput (G : Graph) : Prop :=
  ∀ e ∈ G, e.weight = 1

/-- Normalize a known polynomial weight interval. The lower and upper
endpoints are computable from the vertex count and the fixed exponent. -/
def PolynomialWeightRange (r n : ℕ) (G : Graph) : Prop :=
  ∀ e ∈ G,
    (((max 2 n : ℕ) : ℝ) ^ r)⁻¹ ≤ e.weight ∧ e.weight ≤ ((max 2 n : ℕ) : ℝ) ^ r

/-- A piece has its own vertex labels. The parent array maps them to input
vertices. Its birth graph is retained in the specification for lifetime bounds. -/
structure ExpanderPiece where
  key : ℕ
  parent : List ℕ
  birth : Graph
  live : Graph

/-- The decomposition reports edits to existing pieces and whole new pieces. -/
inductive PieceEdit where
  | remove (key : ℕ)
  | eraseEdge (key edgeId : ℕ)
  | create (key : ℕ) (parent : List ℕ) (edges : Graph)

/-- Decode the RAM's output records. Tags 0 and 1 remove a piece or one
of its edges. Tag 2 is followed by a dimension record, parent records,
and the new piece's unweighted edges. -/
def decodeEdits : ℕ → Graph → Option (List PieceEdit)
  | 0, [] => some []
  | 0, _ :: _ => none
  | _ + 1, [] => some []
  | fuel + 1, row :: rows =>
    match row.id with
    | 0 => (decodeEdits fuel rows).map (PieceEdit.remove row.u :: ·)
    | 1 => (decodeEdits fuel rows).map (PieceEdit.eraseEdge row.u row.v :: ·)
    | 2 =>
      match rows with
      | [] => none
      | dims :: records =>
        if dims.id + dims.u ≤ records.length then
          let parents := (records.take dims.id).map Edge.id
          let edges := ((records.drop dims.id).take dims.u).map
            (fun e => {e with weight := 1})
          (decodeEdits fuel (records.drop (dims.id + dims.u))).map
            (PieceEdit.create row.u parents edges :: ·)
        else none
    | _ => none

def applyPieceEdit (pieces : List ExpanderPiece) : PieceEdit → Option (List ExpanderPiece)
  | .remove key =>
    if pieces.any (fun p => p.key == key) then
      some (pieces.filter fun p => p.key != key)
    else none
  | .eraseEdge key edgeId => do
    let piece ← pieces.find? fun p => p.key == key
    if piece.live.any (fun e => e.id == edgeId) then
      some (pieces.map fun p =>
        if p.key = key then {p with live := p.live.filter fun e => e.id != edgeId} else p)
    else none
  | .create key parent edges =>
    if pieces.any (fun p => p.key == key) then none
    else some ({key := key, parent := parent, birth := edges, live := edges} :: pieces)

def applyPieceEdits (pieces : List ExpanderPiece) :
    List PieceEdit → Option (List ExpanderPiece)
  | [] => some pieces
  | edit :: rest => do
    let next ← applyPieceEdit pieces edit
    applyPieceEdits next rest

/-- Contract the equal-parent fibres. Internal edges disappear and the
surviving edge identities are retained. -/
def contractPiece (p : ExpanderPiece) (H : Graph) : Graph :=
  H.filterMap fun e => do
    let u ← p.parent[e.u]?
    let v ← p.parent[e.v]?
    if u = v then none else some {e with u := u, v := v}

/-- The birth minimum and all live degree bounds concern active vertices.
Pruned vertices can keep their labels with degree zero. -/
noncomputable def PieceDegrees (C φ : ℝ) (p : ExpanderPiece) : Prop :=
  ∃ δ > 0,
    (∃ v : Fin p.parent.length, degree p.parent.length p.birth v = δ) ∧
    (∀ v : Fin p.parent.length,
      0 < degree p.parent.length p.birth v →
        δ ≤ degree p.parent.length p.birth v ∧
        degree p.parent.length p.birth v ≤ C * φ⁻¹ ^ 2 * δ) ∧
    (∀ v : Fin p.parent.length,
      0 < degree p.parent.length p.live v →
        φ * δ / C ≤ degree p.parent.length p.live v) ∧
    (∀ u v : Fin p.parent.length,
      0 < degree p.parent.length p.live v →
        degree p.parent.length p.live u ≤
          C * φ⁻¹ ^ 2 * degree p.parent.length p.live v)

noncomputable def ValidDecomposition (C φ : ℝ) (n m : ℕ) (G : Graph)
    (pieces : List ExpanderPiece) : Prop :=
  (pieces.flatMap fun p => contractPiece p p.live).Perm G ∧
  (pieces.map ExpanderPiece.key).Nodup ∧
  ((pieces.map fun p => p.parent.length).sum : ℝ) ≤ C * n * logCapacity m ^ 3 ∧
  ((pieces.map fun p => p.live.length).sum : ℝ) ≤ C * m ∧
  ∀ p ∈ pieces,
    (p.parent.length : ℝ) ≤ C * n ∧
    (∀ v ∈ p.parent, v < n) ∧
    ValidGraph p.parent.length p.birth ∧ ValidGraph p.parent.length p.live ∧
    UnweightedInput p.birth ∧ UnweightedInput p.live ∧ p.live.Sublist p.birth ∧
    PieceDegrees C φ p ∧ Expander p.parent.length φ p.live ∧
    Expander n φ (contractPiece p p.live)

noncomputable def ValidDecompositionTrace (C φ : ℝ) (n m : ℕ)
    (pieces : List ExpanderPiece) : List Snapshot → Prop
  | [] => True
  | frame :: rest =>
    ∃ edits next,
      decodeEdits frame.H.length frame.H = some edits ∧
      applyPieceEdits pieces edits = some next ∧
      ValidDecomposition C φ n m frame.G next ∧
      ValidDecompositionTrace C φ n m next rest

/-- A prefix can end at the first delivered graph outside the promise.
The preceding outputs, including the one that triggered that update, are checked. -/
noncomputable def SuccessfulDecomposition (P : OnlineProgram) (C φ : ℝ)
    (n m T : ℕ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) : Prop :=
  ∃ k : ℕ,
    let state := interaction P n m 0 T φ G false S ω k
    (state.done = true ∨ ¬ UnweightedInput state.G) ∧
    ∃ first rest, state.outputs = first :: rest ∧
      ValidDecompositionTrace C φ n m [] state.outputs ∧
      (first.work : ℝ) ≤ C * φ⁻¹ * (n + m + 1) * logCapacity n ^ 5 ∧
      (first.H.length : ℝ) ≤ C * φ⁻¹ * (n + m + 1) * logCapacity n ^ 5 ∧
      ∀ (j : ℕ) (o : Snapshot), state.outputs[j]? = some o →
        (o.work : ℝ) - first.work ≤ C * φ⁻¹ ^ 3 * (j + 1) * logCapacity n ^ 7 ∧
        (((rest.take j).map fun frame => frame.H.length).sum : ℝ) ≤
          C * φ⁻¹ ^ 3 * (j + 1) * logCapacity n ^ 7

/-- Theorem 5.8, specialized to the inverse-polylogarithmic conductance
regime used in the paper's composition. The program receives φ at init. -/
noncomputable def bernsteinTheorem58 : Prop :=
  ∀ (h : ℕ) (c : ℝ), 0 < c →
    ∃ (P : OnlineProgram) (C K : ℝ), 1 ≤ C ∧ 1 ≤ K ∧
      ∀ (n m T : ℕ) (G : Graph) (S : Strategy) (φ : ℝ),
        ValidGraph n G → G.length ≤ m → UnweightedInput G →
        T ≤ (n + m + 2) ^ h → Measurable S →
        0 < φ → φ ≤ (K * logCapacity m ^ 4)⁻¹ →
        successLowerBound m c ≤ continuousTapeLaw
          {ω | SuccessfulDecomposition P C φ n m T G S ω}

/-- The prefix variant of the mission's exact operational success condition. -/
noncomputable def SuccessfulOnInputs (P : OnlineProgram) (B : ResourceBounds)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (decremental : Bool) (S : Strategy)
    (admissible : Graph → Prop) (ω : ℕ → ℝ) : Prop :=
  ∃ k : ℕ,
    let state := interaction P n m b T ε G decremental S ω k
    (state.done = true ∨ ¬ admissible state.G) ∧
    ∃ first rest, state.outputs = first :: rest ∧
      (first.work : ℝ) ≤ initBudget B n m ε ∧
      ∀ j (o : Snapshot), state.outputs[j]? = some o →
        ReweightedSubgraph n o.G o.H ∧ SpectralApprox n ε o.G o.H ∧
        (o.H.length : ℝ) ≤ sizeBudget B n m ε ∧
        (o.work : ℝ) - first.work ≤ updateBudget B m j ε

/-- The expander subroutine may stop once conductance or the degree ratio
fails. Degrees of zero belong to isolated labels of the original piece. -/
noncomputable def ExpanderInputs (n : ℕ) (φ ρ : ℝ) (G : Graph) : Prop :=
  UnweightedInput G ∧ Expander n φ G ∧
  ∀ u v : Fin n, 0 < degree n G v → degree n G u ≤ ρ * degree n G v

/-- Uniform expander subroutines for arbitrary polynomial horizons and
failure exponents. The conductance and ratio promises have fixed log scales. -/
noncomputable def DecrementalExpanderSparsification : Prop :=
  ∀ (h : ℕ) (c K R : ℝ) (q : ℕ), 0 < c → 1 ≤ K → 1 ≤ R →
    ∃ (P : OnlineProgram) (B : ResourceBounds), PositiveBounds B ∧
      ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
        let ok := ExpanderInputs n (K * logCapacity m ^ 4)⁻¹ (R * logCapacity m ^ q)
        0 < ε → ε < 1 / 2 → ValidGraph n G → G.length ≤ m → ok G →
        T ≤ (n + m + 2) ^ h → Measurable S →
        successLowerBound m c ≤ continuousTapeLaw
          {ω | SuccessfulOnInputs P B n m 0 T ε G true S ok ω}

/-- Fully dynamic programs under an explicit input promise that may depend
on the fixed vertex count. Program and budgets are uniform over the graph. -/
noncomputable def FullyDynamicOnInputs (b : ℕ) (admissible : ℕ → Graph → Prop) :
    Prop :=
  ∀ (h : ℕ) (c : ℝ), 0 < c →
    ∃ (P : OnlineProgram) (B : ResourceBounds), PositiveBounds B ∧
      ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
        0 < ε → ε < 1 / 2 → ValidGraph n G → G.length ≤ m → WeightBound b n G →
        admissible n G → T ≤ (n + m + 2) ^ h → Measurable S →
        successLowerBound m c ≤ continuousTapeLaw
          {ω | SuccessfulOnInputs P B n m b T ε G false S (admissible n) ω}

noncomputable def FullyDynamicUnweighted : Prop :=
  FullyDynamicOnInputs 0 (fun _ => UnweightedInput)

noncomputable def FullyDynamicPolynomialWeightRange : Prop :=
  ∀ r : ℕ, FullyDynamicOnInputs r (PolynomialWeightRange r)

/-- Lemma 5.9 for the spectral-sparsifier case with explicitly maintained outputs. -/
noncomputable def bernsteinLemma59 : Prop :=
  bernsteinTheorem58 → DecrementalExpanderSparsification → FullyDynamicUnweighted

/-- The weighted step of Theorem 5.2. The known polynomial interval is the
bounded-ratio regime used here for polylogarithmic mission bounds. -/
noncomputable def bernsteinTheorem52 : Prop :=
  FullyDynamicUnweighted → FullyDynamicPolynomialWeightRange

/-- The headline from the mission, phrased with the corrected continuous tape. -/
noncomputable def FullyDynamicUpperWeightBound : Prop :=
  ∀ (h b : ℕ) (c : ℝ), 0 < c →
    ∃ (P : OnlineProgram) (B : ResourceBounds), PositiveBounds B ∧
      ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
        0 < ε → ε < 1 / 2 → ValidGraph n G → G.length ≤ m → WeightBound b n G →
        T ≤ (n + m + 2) ^ h → Measurable S →
        successLowerBound m c ≤ continuousTapeLaw
          {ω | Successful P B n m b T ε G false S (SpectralApprox n ε) ω}

/-- The mission-specific obligation for arbitrarily small positive weights. -/
noncomputable def weightRangeBridge : Prop :=
  FullyDynamicPolynomialWeightRange → FullyDynamicUpperWeightBound

end AdaptiveRefresh.Main.Reduction


