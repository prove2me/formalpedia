-- Prove2me | Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
-- name    : AdaptiveRefresh_Main_Reduction_PieceBatches
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T20:47:07.677806+00:00
-- url     : https://prove2.me/theorems/94202f99-d5b5-5b3e-8614-03cd6682bfef
-- title:
--   Piece batches, deletion delivery, and edit record accounting
-- statement:
--   A piece batch records an expander at birth and the edge deletions since birth. The definitions describe replaying edits, delivering deletion batches, and charging the stored records.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_33.hex_9f.Def_AdaptiveRefresh_Main_ReductionSpecification

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- A child starts at an existing piece or at a new piece introduced by this frame.
Deletions are accumulated in reverse arrival order. -/
structure PieceBatch where
  start : ExpanderPiece
  erasedRev : List ℕ

private def eraseFromPiece (p : ExpanderPiece) (id : ℕ) : ExpanderPiece :=
  {p with live := p.live.filter fun e => e.id != id}

def PieceBatch.checkpoint (batch : PieceBatch) : ExpanderPiece :=
  batch.erasedRev.foldr (fun id p => eraseFromPiece p id) batch.start

def initialPieceBatch (p : ExpanderPiece) : PieceBatch := ⟨p, []⟩

def newPiece (key : ℕ) (parent : List ℕ) (edges : Graph) : ExpanderPiece :=
  ⟨key, parent, edges, edges⟩

def advancePieceBatches (batches : List PieceBatch) : PieceEdit → List PieceBatch
  | .remove key => batches.filter fun batch => batch.start.key != key
  | .eraseEdge key id => batches.map fun batch =>
    if batch.start.key = key then {batch with erasedRev := id :: batch.erasedRev} else batch
  | .create key parent edges => initialPieceBatch (newPiece key parent edges) :: batches

def PieceEdit.isBirth : PieceEdit → Prop
  | .create _ _ _ => True
  | _ => False

noncomputable def deliverDeletionIDs (n m : ℕ) (G : Graph) :
    List ℕ → Option Graph
  | [] => some G
  | id :: ids => do
    let next ← deliver n m 0 true G ([1, id], [])
    deliverDeletionIDs n m next ids

noncomputable def deliverDeletionBatch (n m : ℕ) (G : Graph) (msg : EncodedUpdate) :
    Option Graph :=
  match msg with
  | (1 :: id :: ids, []) => deliverDeletionIDs n m G (id :: ids)
  | _ => none

noncomputable def batchOnlineStep (P : OnlineProgram) (n m T : ℕ) (ε : ℝ)
    (G₀ : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) : InteractionState :=
  let next := onlineStep P n m 0 T ε G₀ true (fun _ => ([], [])) ω s
  if next.outputs.length = s.outputs.length + 1 ∧ next.outputs.length < T + 1 then
    let msg := S next.history
    match deliverDeletionBatch n m s.G msg with
    | none => next
    | some graph =>
      { next with
        G := graph
        message := msg
        done := false
        history := (next.history.1 ++ msg.1, next.history.2.1 ++ msg.2, next.history.2.2)}
  else next

noncomputable def batchInteraction (P : OnlineProgram) (n m T : ℕ) (ε : ℝ)
    (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (k : ℕ) : InteractionState :=
  (batchOnlineStep P n m T ε G S ω)^[k] {G := G}

noncomputable def SuccessfulBatchedOnInputs (P : OnlineProgram) (B : ResourceBounds)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (admissible : Graph → Prop)
    (ω : ℕ → ℝ) : Prop :=
  ∃ k : ℕ,
    let state := batchInteraction P n m T ε G S ω k
    (state.done = true ∨ ¬ admissible state.G) ∧
    ∃ first rest, state.outputs = first :: rest ∧
      (first.work : ℝ) ≤ initBudget B n m ε ∧
      ∀ (j : ℕ) (o : Snapshot), state.outputs[j]? = some o →
        ReweightedSubgraph n o.G o.H ∧ SpectralApprox n ε o.G o.H ∧
        (o.H.length : ℝ) ≤ sizeBudget B n m ε ∧
        (o.work : ℝ) - first.work ≤ updateBudget B m (first.G.length - o.G.length) ε

noncomputable def BatchedDecrementalExpanderSparsification : Prop :=
  ∀ (h : ℕ) (c K R : ℝ) (q : ℕ), 0 < c → 1 ≤ K → 1 ≤ R →
    ∃ (P : OnlineProgram) (B : ResourceBounds), PositiveBounds B ∧
      ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
        let ok := ExpanderInputs n (K * logCapacity m ^ 4)⁻¹ (R * logCapacity m ^ q)
        0 < ε → ε < 1 / 2 → ValidGraph n G → G.length ≤ m → ok G →
        T ≤ (n + m + 2) ^ h → Measurable S →
        successLowerBound m c ≤ continuousTapeLaw
          {ω | SuccessfulBatchedOnInputs P B n m T ε G S ok ω}

def pieceEditRecords : PieceEdit → ℕ
  | .remove _ => 1
  | .eraseEdge _ _ => 1
  | .create _ parents edges => 2 + parents.length + edges.length

end AdaptiveRefresh.Main.Reduction


