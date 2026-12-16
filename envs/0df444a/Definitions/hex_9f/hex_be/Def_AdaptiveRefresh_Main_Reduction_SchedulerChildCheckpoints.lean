-- Prove2me | Definitions.hex_9f.hex_be.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildCheckpoints
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerChildCheckpoints
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T09:56:18.041489+00:00
-- url     : https://prove2.me/theorems/9fbebea7-e851-5232-bb39-2d7e367d44fb
-- title:
--   Additive child successes and checkpoints
-- statement:
--   Record the actual child output together with its tape, local capacity, and success guarantee. Record how the sampler's current piece corresponds to the decomposition.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_33.hex_9f.Def_AdaptiveRefresh_Main_ReductionSpecification
import Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
import Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Initialization is charged to the piece's own input length. The global
capacity supplies the logarithmic and confidence scales. -/
noncomputable def localAdditiveInitBudget (B : ResourceBounds) (n globalM : ℕ)
    (η : ℝ) (G : Graph) : ℝ :=
  B.initConstant * (n + G.length + 1) * logCapacity globalM ^ B.initLogExponent *
    η⁻¹ ^ B.initAccuracyExponent

noncomputable def AdditiveChildSuccess (P : OnlineProgram) (B : ResourceBounds)
    (n globalM T : ℕ) (η : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) : Prop :=
  ∃ k : ℕ,
    let state := interaction P n globalM 0 T η G true S ω k
    state.done = true ∧ ∃ first rest, state.outputs = first :: rest ∧
      (first.work : ℝ) ≤ localAdditiveInitBudget B n globalM η G ∧
      ∀ (j : ℕ) (o : Snapshot), state.outputs[j]? = some o →
        ReweightedSubgraph n o.G o.H ∧
        opNorm (laplacian n o.H - laplacian n o.G) ≤ η * initialMaxDegree n G ∧
        (o.H.length : ℝ) ≤ sizeBudget B n globalM η ∧
        (o.work : ℝ) - first.work ≤ updateBudget B globalM j η

/-- The scheduler needs the additive routine at global confidence with
local initialization cost. The usual capacity-based initialization bound
alone would charge the whole global capacity to each new piece. -/
noncomputable def GlobalCapacityAdditiveChild : Prop :=
  ∀ (h : ℕ) (c : ℝ), 0 < c →
    ∃ (P : OnlineProgram) (B : ResourceBounds), PositiveBounds B ∧
      ∀ (n globalM T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
        0 < η → η < 1 / 2 → ValidGraph n G → G.length ≤ globalM →
        UnweightedInput G → T ≤ (n + globalM + 2) ^ h → Measurable S →
        successLowerBound globalM c ≤ continuousTapeLaw
          {ω | AdditiveChildSuccess P B n globalM T η G S ω}

/-- A contraction uses the child output at the end of its deletion batch.
The successful execution may later receive further deletions. -/
structure ChildCheckpoint (P : OnlineProgram) (B : ResourceBounds) (m : ℕ) (η : ℝ)
    (p : ExpanderPiece) (H : Graph) where
  capacity : ℕ
  capacity_le : capacity ≤ m
  horizon : ℕ
  strategy : Strategy
  tape : ℕ → ℝ
  success : Successful P B p.parent.length capacity 0 horizon η p.birth true strategy
    (fun live H => opNorm (laplacian p.parent.length H - laplacian p.parent.length live) ≤
      η * initialMaxDegree p.parent.length p.birth) tape
  visible : ∃ ticks j w : ℕ,
    (interaction P p.parent.length capacity 0 horizon η p.birth true strategy tape ticks).outputs[j]? =
      some (⟨p.live,H,w⟩ : Snapshot)

def PieceBatch.initialSampler (b : PieceBatch) : PieceBatch :=
  initialPieceBatch (newPiece b.checkpoint.key b.checkpoint.parent b.checkpoint.live)

structure SamplerMatchesPiece (decomposition sampler : PieceBatch) : Prop where
  key : sampler.start.key = decomposition.start.key
  parent : sampler.checkpoint.parent = decomposition.checkpoint.parent
  live : sampler.checkpoint.live = decomposition.checkpoint.live
  birth : sampler.checkpoint.birth.Sublist decomposition.checkpoint.birth

def initialSamplerEdits (batches : List PieceBatch) : List PieceEdit :=
  batches.reverse.map fun b => .create b.checkpoint.key b.checkpoint.parent b.checkpoint.live

private def encodeInitialSampler (b : PieceBatch) : Graph :=
  let p := b.checkpoint
  ⟨2,p.key,0,1⟩ :: ⟨p.parent.length,p.live.length,0,1⟩ ::
    p.parent.map (fun v => ⟨v,0,0,1⟩) ++ p.live

def initialSamplerReport (batches : List PieceBatch) : Graph :=
  batches.reverse.flatMap encodeInitialSampler

end AdaptiveRefresh.Main.Reduction


