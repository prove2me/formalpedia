-- Prove2me | Definitions.hex_a6.hex_85.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseTimeline
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerDenseTimeline
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T07:47:25.18703+00:00
-- url     : https://prove2.me/theorems/a685e8f9-2245-55ac-9945-bc27bdfa28d1
-- title:
--   Scheduler frame path and dense execution driver
-- statement:
--   Specify a certified initial output, preservation at the next output, and the separate failure guarantees for a dense run.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_e3.hex_dd.Def_AdaptiveRefresh_Main_Reduction_CheckpointAccuracy
import Definitions.hex_29.hex_22.Def_AdaptiveRefresh_Main_Reduction_SchedulerTerminalEvent
import Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

def bernsteinFinished (s : InteractionState) : Prop :=
  s.done = true ∨ s.machine.halted = true ∧ ¬UnweightedInput s.G

structure DenseFrameAssembly (C φ ε A : ℝ) (n m : ℕ) (frame : Snapshot) where
  batches : List PieceBatch
  childOutput : PieceBatch → Graph
  validGraph : ValidGraph n frame.G
  decomposition : ValidDecomposition C φ n m frame.G (batches.map PieceBatch.checkpoint)
  packed : frame.H.Perm (batches.flatMap fun b => contractPiece b.checkpoint (childOutput b))
  childGuarantees : ∀ b ∈ batches,
    ReweightedSubgraph b.checkpoint.parent.length b.checkpoint.live (childOutput b) ∧
    opNorm (laplacian b.checkpoint.parent.length (childOutput b) -
      laplacian b.checkpoint.parent.length b.checkpoint.live) ≤
      (ε * φ ^ 5 / (2 * C ^ 2)) * initialMaxDegree b.checkpoint.parent.length b.checkpoint.birth ∧
    ((childOutput b).length : ℝ) ≤ A * b.checkpoint.parent.length

structure BernsteinFramePath (slots : ℕ) (P : OnlineProgram) (B : ResourceBounds)
    (C φ ε A : ℝ) (n m T : ℕ) (G : Graph) (S : Strategy) (tapes : Fin (slots+1) → BucketTape) where
  ready : Snapshot → (InteractionState × (Fin (slots+1) → BucketTape)) → Prop
  initial : ∃ ticks first,
    let s := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (({G := G} : InteractionState),tapes)
    s.1.outputs = [first] ∧ ready first s ∧ Nonempty (DenseFrameAssembly C φ ε A n m first) ∧
      (first.work : ℝ) ≤ initBudget B n m ε ∧ (0 : ℝ) ≤ updateBudget B m 0 ε
  advance : ∀ first s, ready first s → ¬bernsteinFinished s.1 →
    (∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] s
      bernsteinFinished t.1 ∧ t.1.outputs = s.1.outputs) ∨
    (s.1.outputs.length < T+1 ∧ ∃ ticks frame,
      let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] s
      t.1.outputs = s.1.outputs ++ [frame] ∧ ready first t ∧ Nonempty (DenseFrameAssembly C φ ε A n m frame) ∧
      (frame.work : ℝ)-first.work ≤ updateBudget B m s.1.outputs.length ε)

structure BernsteinScheduledRun (P : OnlineProgram) (B : ResourceBounds)
    (n m T : ℕ) (ε c : ℝ) (G : Graph) (S : Strategy) where
  slots : ℕ
  exponent : ℕ
  activationBound : slots+1 ≤ (max 2 m)^exponent
  badDecomposition : Set (Fin (slots+1) → BucketTape)
  badChild : Fin (slots+1) → Set (Fin (slots+1) → BucketTape)
  measurableChild : ∀ j, MeasurableSet (badChild j)
  decompositionBound : activationTapeLaw (slots+1) badDecomposition ≤
    ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-(c+1)))
  childSections : ∀ j, ∀ᵐ rest ∂activationTapeLaw slots,
    continuousTapeLaw {tape | (separateActivationTape j).symm (tape,rest) ∈ badChild j} ≤
      ENNReal.ofReal (((max 2 m : ℕ) : ℝ)^(-((c+1)+(exponent : ℝ))))
  checkpointPath :
    ∀ tapes, tapes ∉ badDecomposition → (∀ j, tapes ∉ badChild j) →
      ∃ k, (((bernsteinRoutedStep slots P n m T ε G S)^[k]) ({G := G},tapes)).1 ∈ schedulerTerminalEvent B n m ε

noncomputable def SchedulerDecomposerGuarantee (P : OnlineProgram) (C K h : ℕ) (c : ℝ) : Prop :=
  ∀ (n m T : ℕ) (G : Graph) (S : Strategy),
    ValidGraph n G → G.length ≤ m → UnweightedInput G →
    T ≤ (n+m+2)^h → Measurable S →
    successLowerBound m c ≤ continuousTapeLaw
      {ω | SuccessfulDecomposition P C (schedulerConductance K m) n m T G S ω}

/-- The executable obligation for the dense branch. The decomposer and
sampler strengths are chosen separately. Once fixed, the program and
its resource bounds are uniform in the input and the outer strategy. -/
noncomputable def BernsteinScheduledDriver
    (scheduled : ℕ → ℕ → ℕ → ℕ → OnlineProgram → OnlineProgram) : Prop :=
  ∀ (h : ℕ) (c : ℝ), 0 < c →
    ∀ (P : OnlineProgram) (C K : ℕ), 1 ≤ C → 1 ≤ K →
      SchedulerDecomposerGuarantee P C K h (c+1) →
      ∃ (samplingK d : ℕ) (B : ResourceBounds), PositiveBounds B ∧
        ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
          0 < n → n < m → 0 < ε → ε < 1/2 → ValidGraph n G → G.length ≤ m →
          WeightBound 0 n G → UnweightedInput G → T ≤ (n+m+2)^h → Measurable S →
          Nonempty (BernsteinScheduledRun (scheduled C K samplingK d P) B n m T ε c G S)

end AdaptiveRefresh.Main.Reduction


