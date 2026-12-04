-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.Uniform.SlotLayout.prepare_run_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:02:20.622993+00:00
-- url     : https://prove2.me/submissions/fd4e3132-465e-4507-8ad2-45aea33772dc

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_20.hex_8c.Def_OAIQ684N016

section
-- module Solutions.OAIQ684N.NearSquareRoot_CommonTapes
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extending a machine to a common set of physical tapes

Every extra head stays still and preserves the symbol under it. Thus embedding the old
tape indices preserves the exact step count. Each additional head contributes just its
initial position to the visited-cell count.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CommonTapes

open IntegerMultiplication TM
variable {A Q I J : Type} (e : I ↪ J)

theorem extend_off {B : Type} (f : I → B) (other : J → B) (j : J) (h : ¬ ∃ i, e i = j) :
    extend e f other j = other j := by simp [extend, h]

private theorem tape_skip (t : Tape A) : t.apply (t.view 0, .stay) = t := by
  cases t with
  | mk p v =>
    simp only [Tape.apply, Move.shift, add_zero, Tape.mk.injEq, true_and]
    funext i
    split <;> simp_all

theorem advance_config (m : Rule A Q I) (other : J → Tape A) (c : Config A Q I) :
    advance (rule e m) (config e other c) = (advance m c).map (config e other) := by
  simp only [advance, rule, config, Function.comp_def, extend_apply, Option.map_map]
  cases h : m c.pc (fun i => (c.tape i).view 0) with
  | none => rfl
  | some action =>
    rcases action with ⟨q, op⟩
    simp only [Option.map_some, Option.some.injEq, Config.mk.injEq, true_and]
    funext j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      simp only [extend_apply]
    · simp only [extend_off e _ _ _ h, tape_skip]

theorem trace (m : Rule A Q I) (other : J → Tape A) {c f : Config A Q I} {t : ℕ}
    (h : Trace (advance m) c t f) :
    Trace (advance (rule e m)) (config e other c) t (config e other f) := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (by rw [advance_config, h]; rfl) ih

end CommonTapes

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ShortWordSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prefix bounds for stack compilation

A uniform cap on the live height of a compiled stack gives one absolute
interval containing every physical head position, including the intermediate
step of the two-step compiler. Repeated visits consume no extra cells.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication

section
variable {A Q I : Type} {m : TM.Rule A Q I} {lo hi : I → ℤ}
  {x y z : TM.Config A Q I} {s t : ℕ}

/-- Sequential calls on the same physical tapes share all previously visited cells
inside their common fences. Their clocks add. -/
theorem FencedRun.trans (left : FencedRun m lo hi x s y)
    (right : FencedRun m lo hi y t z) : FencedRun m lo hi x (s + t) z := by
  refine ⟨left.1.trans right.1, fun u hu c hx i => ?_⟩
  by_cases h : u ≤ s
  · exact left.2 u h c hx i
  obtain ⟨mid, first, last⟩ := trace_split hx (k := s) (by omega)
  have e := trace_endpoint_unique first left.1
  subst mid
  exact right.2 (u - s) (by omega) c last i

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeSplitCompose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sequential fixed-tape machines

When the first rule halts, a single transition preserves all symbols and head
positions and enters the second machine. Both phases use the same tapes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace TapeSequence

open IntegerMultiplication

variable {A Q R I : Type}

private theorem stay_same (T : TM.Tape A) : T.apply (T.view 0, .stay) = T := by
  cases T with
  | mk p v =>
    simp only [TM.Tape.apply, TM.Move.shift, add_zero, TM.Tape.mk.injEq, true_and]
    funext i
    split_ifs with h
    · rw [h]
    · rfl

variable (m : TM.Rule A Q I) (n : TM.Rule A R I) (entry : R)

private theorem first_step {c d : TM.Config A Q I} (h : TM.advance m c = some d) :
    TM.advance (rule m n entry) (relabel Sum.inl c) = some (relabel Sum.inl d) := by
  unfold TM.advance at *
  cases e : m c.pc (fun i => (c.tape i).view 0) with
  | none => simp [e] at h
  | some action =>
    rcases action with ⟨q, op⟩
    simp only [e, Option.map_some, Option.some.injEq] at h
    subst d
    simp [relabel, rule, e]

theorem first_trace {c d : TM.Config A Q I} {t : ℕ} (h : Trace (TM.advance m) c t d) :
    Trace (TM.advance (rule m n entry)) (relabel Sum.inl c) t (relabel Sum.inl d) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (first_step m n entry hs) ih

/-- Account for the transition that passes control between phases. -/
theorem handoff {c : TM.Config A Q I} (h : TM.advance m c = none) :
    TM.advance (rule m n entry) (relabel Sum.inl c) =
      some ⟨Sum.inr entry, c.tape⟩ := by
  have e : m c.pc (fun i => (c.tape i).view 0) = none := by
    simpa [TM.advance] using h
  simp [TM.advance, rule, relabel, e, stay_same]

private theorem second_step (c : TM.Config A R I) :
    TM.advance (rule m n entry) (relabel Sum.inr c) =
      (TM.advance n c).map (relabel Sum.inr) := by
  unfold TM.advance
  cases e : n c.pc (fun i => (c.tape i).view 0) <;> simp [relabel, rule, e]

theorem second_trace {c d : TM.Config A R I} {t : ℕ} (h : Trace (TM.advance n) c t d) :
    Trace (TM.advance (rule m n entry)) (relabel Sum.inr c) t (relabel Sum.inr d) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (by rw [second_step, hs]; rfl) ih

/-- Transport a fence through a control-only relabeling that preserves traces
up to their original terminal time. -/
private theorem relabel_fenced {S T : Type} {lo hi : I → ℤ}
    {p : TM.Rule A S I} {p' : TM.Rule A T I} (f : S → T)
    (liftTrace : ∀ {x y t}, Trace (TM.advance p) x t y →
      Trace (TM.advance p') (relabel f x) t (relabel f y))
    {x y t} (h : FencedRun p lo hi x t y) :
    FencedRun p' lo hi (relabel f x) t (relabel f y) := by
  refine ⟨liftTrace h.1, fun u hu c hx i => ?_⟩
  obtain ⟨d, hd, _⟩ := trace_split h.1 hu
  rw [trace_endpoint_unique hx (liftTrace hd)]
  exact h.2 u hu d hd i

/-- A common fence for both phases also bounds the handoff and the whole
composite trace, so its cell count is independent of the number of passes. -/
theorem run_fenced {lo hi : I → ℤ} {a b : TM.Config A Q I} {c : TM.Config A R I} {s t : ℕ}
    (first : FencedRun m lo hi a s b) (haltFirst : TM.advance m b = none)
    (second : FencedRun n lo hi ⟨entry, b.tape⟩ t c) :
    FencedRun (rule m n entry) lo hi (relabel Sum.inl a) (s + 1 + t) (relabel Sum.inr c) := by
  have switched := Trace.single (handoff m n entry haltFirst)
  have handoffs : FencedRun (rule m n entry) lo hi (relabel Sum.inl b) 1
      (relabel Sum.inr ⟨entry, b.tape⟩) := by
    refine ⟨switched, fun u hu d h i => ?_⟩
    obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
    · rw [trace_endpoint_unique h (.nil _)]
      exact first.2 s (by omega) b first.1 i
    · rw [trace_endpoint_unique h switched]
      exact first.2 s (by omega) b first.1 i
  exact ((relabel_fenced Sum.inl (first_trace m n entry) first).trans handoffs).trans
    (relabel_fenced Sum.inr (second_trace m n entry) second)

end TapeSequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRoundExpose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exposing the round controller's head position as a unary word

Sweep the cursor left to its origin, writing one true bit per step. Then cross the
word in reverse while restoring the cursor. The blank just left of the word stops
the return sweep, leaving the unary output under its low-end head.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RoundExpose

open IntegerMultiplication TM

private theorem cursor_move (p : ℤ) (m : Move) :
    (cursor p).apply ((cursor p).view 0,m) = cursor (p+m.shift) := by
  simp only [cursor, RoundControl.cursor, Tape.apply, add_zero,Tape.mk.injEq,true_and]
  funext d
  split
  · rw [show p + m.shift + d = p by omega]
  · rw [show p + m.shift + d = p + (d + m.shift) by omega]

private theorem word_move (n : ℕ) (p : ℤ) (m : Move) :
    (word n p).apply ((word n p).view 0,m) = word n (p+m.shift) := by
  simp only [word,Tape.apply,add_zero,Tape.mk.injEq,true_and]
  funext d
  split
  · rw [show p + m.shift + d = p by omega]
  · rw [show p + m.shift + d = p + (d+m.shift) by omega]

private theorem push_right (k : ℕ) :
    (word k k).apply (some true,.right) = word (k+1) (k+1 : ℕ) := by
  simp only [word,Tape.apply,Move.shift,Nat.cast_add,Nat.cast_one,Tape.mk.injEq,true_and]
  funext d
  change (if d+1=0 then some true else
    if 0 ≤ (k:ℤ)+(d+1) ∧ (k:ℤ)+(d+1) < k then some true else none) =
    (if 0 ≤ (k:ℤ)+1+d ∧ (k:ℤ)+1+d < k+1 then some true else none)
  split_ifs <;> first | rfl | omega

private theorem run_step {q q'} {p k p' k' : ℤ} {n n' : ℕ} {mi ma : Move}
    {v : Option Bool} (hp : p + mi.shift = p')
    (hm : rule q (fun i => ((cfg q p k n).tape i).view 0) =
      some (q',ops mi ma ((cursor p).view 0) v))
    (hx : (word n k).apply (v,ma) = word n' k') :
    advance rule (cfg q p k n) = some (cfg q' p' k' n') := by
  unfold advance
  change Option.map _ (rule q _) = _
  rw [hm]
  simp only [Option.map_some, Option.some.injEq]
  apply congrArg (Config.mk q')
  funext i
  cases i
  · exact hp ▸ cursor_move _ _
  · exact hx

private theorem copy_step (i k : ℕ) :
    advance rule (cfg .scan (i+1 : ℕ) k k) = some (cfg .scan i (k+1 : ℕ) (k+1)) := by
  apply run_step (mi := .left) (ma := .right) (v := some true) (by simp [Move.shift])
  · simp [rule,cfg,cursor,letter,RoundControl.cursor]; omega
  · exact push_right _

private theorem turn_step (n : ℕ) :
    advance rule (cfg .scan 0 n n) = some (cfg .rewind 0 ((n : ℤ)-1) n) := by
  apply run_step (mi := .stay) (ma := .left) (v := (word n n).view 0) (by rfl)
  · simp [rule,cfg,cursor,letter,RoundControl.cursor]
  · exact word_move _ _ _

private theorem return_step (i k n : ℕ) (hk : k < n) :
    advance rule (cfg .rewind i k n) = some (cfg .rewind (i+1 : ℕ) ((k:ℤ)-1) n) := by
  apply run_step (mi := .right) (ma := .left) (v := (word n k).view 0) (by simp [Move.shift])
  · simp [rule,cfg,word,hk]
  · exact word_move _ _ _

private theorem finish_step (i n : ℕ) :
    advance rule (cfg .rewind i (-1) n) = some (cfg .done i 0 n) := by
  apply run_step (mi := .stay) (ma := .right) (v := (word n (-1)).view 0) (by simp [Move.shift])
  · simp [rule,cfg,word]
  · exact word_move _ _ _

private theorem single {q q'} {s n n' : ℕ} {p k p' k' : ℤ}
    (h : advance rule (cfg q p k n) = some (cfg q' p' k' n'))
    (lo : -1 ≤ p ∧ -1 ≤ k ∧ -1 ≤ p' ∧ -1 ≤ k')
    (hi : p ≤ s ∧ k ≤ s ∧ p' ≤ s ∧ k' ≤ s) :
    Bounded s (cfg q p k n) 1 (cfg q' p' k' n') := by
  refine ⟨.single h, ?_⟩
  intro j hj c hc i
  rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
  · have := trace_endpoint_unique hc (.nil _)
    subst c
    cases i <;> simp_all [cfg,word,cursor,RoundControl.cursor]
  · have := trace_endpoint_unique hc (.single h)
    subst c
    cases i <;> simp_all [cfg,word,cursor,RoundControl.cursor]

private theorem return_sweep (i k n : ℕ) (hi : i+k ≤ n) :
    Bounded n (cfg .rewind i ((k:ℤ)-1) n) (k+1) (cfg .done (i+k : ℕ) 0 n) := by
  induction k generalizing i with
  | zero =>
    simpa using single (s := n) (finish_step i n) (by omega) (by omega)
  | succ k ih =>
    have h := single (s := n) (return_step i k n (by omega)) (by omega) (by omega)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h.trans (ih (i+1) (by omega))

private theorem sweeps (i k n : ℕ) (hi : i+k=n) :
    Bounded n (cfg .scan i k k) (i+1+n+1) (cfg .done n 0 n) := by
  induction i generalizing k with
  | zero =>
    have eq : k = n := by omega
    subst k
    have h := single (s := n) (turn_step n) (by omega) (by omega)
    have ht := h.trans (return_sweep 0 n n (by omega))
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht
  | succ i ih =>
    have h := single (s := n) (copy_step i k) (by omega) (by omega)
    have ht := h.trans (ih (k+1) (by omega))
    convert ht using 1
    all_goals try with_reducible_and_instances rfl
    omega

/-- The persistent cursor is restored, and the output is the true-mark unary word
expected by the interpreter budget clock. Both heads stay in `[-1,n]`. -/
theorem expose (n : ℕ) :
    FencedRun rule (fun _ => -1) (fun _ => (n:ℤ))
      (cfg .scan n 0 0) (2*n+2) (cfg .done n 0 n) := by
  convert sweeps n 0 n (by omega) using 1
  all_goals try with_reducible_and_instances rfl
  omega

end RoundExpose

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRoundExposeBoth
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exposing both the candidate index and budget exponent in one physical call -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RoundExpose
open IntegerMultiplication TM

section
variable {A Q I : Type}

private theorem bank_advance (b : Bool) (m : Rule A Q I) (x : Config A Q I) (w : I → Tape A) :
    advance (bankRule b m) (bankConfig b x w) = (advance m x).map fun y => bankConfig b y w := by
  simp only [advance,bankRule,bankConfig,ite_true, if_true]
  cases op : m x.pc (fun i => (x.tape i).view 0) with
  | none => rfl
  | some a =>
    simp only [Option.map_some,Option.some.injEq,Config.mk.injEq,true_and]
    funext j
    by_cases hj : j.1 = b
    · simp [hj]
    · simp [hj]
      exact SM.Action.apply_stay _

private theorem bank_trace (b : Bool) (m : Rule A Q I) (w : I → Tape A) {x y t}
    (h : Trace (advance m) x t y) :
    Trace (advance (bankRule b m)) (bankConfig b x w) t (bankConfig b y w) := by
  induction h with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (by rw [bank_advance,step]; rfl) ih

private theorem bank_fenced (b : Bool) (m : Rule A Q I) (w : I → Tape A) {x y t} (l h : ℤ)
    (hw : ∀ j, l ≤ (w j).pos ∧ (w j).pos ≤ h)
    (r : FencedRun m (fun _ => l) (fun _ => h) x t y) :
    FencedRun (bankRule b m) (fun _ => l) (fun _ => h) (bankConfig b x w) t (bankConfig b y w) := by
  refine ⟨bank_trace b m w r.1, ?_⟩
  intro u hu c hc j
  obtain ⟨z,hz,_⟩ := trace_split r.1 hu
  rw [trace_endpoint_unique hc (bank_trace b m w hz)]
  by_cases hj : j.1 = b
  · simpa [bankConfig,hj] using r.2 u hu z hz j.2
  · simpa [bankConfig,hj] using hw j.2

end

private theorem widen {s s' : ℕ} {x y t} (hle : s ≤ s')
    (h : FencedRun rule (fun _ => -1) (fun _ => (s:ℤ)) x t y) :
    FencedRun rule (fun _ => -1) (fun _ => (s':ℤ)) x t y :=
  ⟨h.1, fun u hu c r j => ⟨(h.2 u hu c r j).1, (h.2 u hu c r j).2.trans (by change (s:ℤ) ≤ s'; exact_mod_cast hle)⟩⟩

/-- The four-tape call restores both persistent heads and prepares both unary words.
Its time includes the transition between banks. Its fences are common to all phases. -/
theorem expose_both (i a : ℕ) :
    FencedRun bothRule (fun _ => -1) (fun _ => (max i a : ℕ)) (bothStart i a)
      (2*(i+a)+5) (bothDone i a) := by
  let x := cfg .scan i 0 0
  let x' := cfg .done i 0 i
  let y := cfg .scan a 0 0
  have first := bank_fenced false rule y.tape (-1) (max i a : ℕ) (by
    intro j; cases j <;> simp [y,cfg,cursor,RoundControl.cursor,word]) (widen (le_max_left i a) (expose i))
  have second := bank_fenced true rule x'.tape (-1) (max i a : ℕ) (by
    intro j; cases j <;> simp [x',cfg,cursor,RoundControl.cursor,word]) (widen (le_max_right i a) (expose a))
  have middle : bankConfig true y x'.tape =
      (⟨.scan, (bankConfig false x' y.tape).tape⟩ : Config _ _ _) := by
    unfold bankConfig
    congr 1
    funext j
    obtain ⟨b,k⟩ := j
    cases b <;> rfl
  rw [middle] at second
  have halt : advance (bankRule false rule) (bankConfig false x' y.tape) = none := by
    rw [bank_advance]
    rfl
  have h := TapeSequence.run_fenced (bankRule false rule) (bankRule true rule) .scan first halt second
  have init : bothStart i a = TapeSequence.relabel Sum.inl (bankConfig false x y.tape) := by
    apply congrArg (Config.mk _)
    funext j
    rcases j with ⟨b,k⟩
    cases b <;> cases k <;> rfl
  have fin : bothDone i a = TapeSequence.relabel Sum.inr (bankConfig true (cfg .done a 0 a) x'.tape) := by
    apply congrArg (Config.mk _)
    funext j
    rcases j with ⟨b,k⟩
    cases b <;> cases k <;> rfl
  rw [init,fin,show 2*(i+a)+5 = 2*i+2+1+(2*a+2) by omega]
  exact h

theorem both_halt (i a : ℕ) : advance bothRule (bothDone i a) = none := rfl

end RoundExpose

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotTracks
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running a physical transition table with a stationary auxiliary track

A cell's logical symbol is stored alongside address-dependent fence and snapshot
information. A local write updates both components, preserving any immutable
marks at the old address. Extending the rule to more heads costs no transitions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotTracks
open IntegerMultiplication TM
variable {A D Q J : Type}

private theorem update (write : A → D → D) (code : ℤ → A → D)
    (law : ∀ p a b, write b (code p a) = code p b) (t : Tape A) (a : A) (d : Move) :
    (tape code t).apply ((a,write a ((tape code t).view 0).2),d) = tape code (t.apply (a,d)) := by
  simp only [tape,Tape.apply,Tape.mk.injEq,true_and,add_zero]
  funext k
  split_ifs with h
  · rw [law]
    congr 2
    omega
  · congr 2
    omega

theorem advance_cfg (write : J → A → D → D) (m : Rule A Q J) (code : J → ℤ → A → D)
    (law : ∀ j p a b, write j b (code j p a) = code j p b) (x : Config A Q J) :
    advance (rule write m) (cfg code x) = (advance m x).map (cfg code) := by
  simp only [advance,rule,cfg,tape,Option.map_map]
  cases h : m x.pc (fun j => (x.tape j).view 0) with
  | none => rfl
  | some act =>
    obtain ⟨q,ops⟩ := act
    simp only [Option.map_some,Option.some.injEq,Function.comp_apply,cfg,Config.mk.injEq,true_and]
    funext i
    exact update (write i) (code i) (law i) (x.tape i) (ops i).1 (ops i).2

theorem trace (write : J → A → D → D) (m : Rule A Q J) (code : J → ℤ → A → D)
    (law : ∀ j p a b, write j b (code j p a) = code j p b) {x y t}
    (h : Trace (advance m) x t y) :
    Trace (advance (rule write m)) (cfg code x) t (cfg code y) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (by rw [advance_cfg write m code law,hs]; rfl) ih

end Uniform.SlotTracks

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotLayout
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_background _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_output _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scheduler cursor, unary candidate input, and binary clock tape layout -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotLayout
open IntegerMultiplication TM Timed
open _root_.OAI.Computability.NearSquareRoot.Uniform.Timed (mapTape)
variable {A Q I : Type} [DecidableEq I]

theorem write_code (blank mark : A) (lit : PublishedAttempt.Symbol A) (l r : ℤ)
    (j : Bool × Bool) (p : ℤ) (u v : Option Bool) :
    write blank mark j v (code blank mark lit l r j p u) = code blank mark lit l r j p v := by
  obtain ⟨b,c⟩ := j
  cases b <;> cases c <;> rfl

section
variable (start : Q) (input : I → Tape A) (idx : I) (blank mark : A) (lit : PublishedAttempt.Symbol A)
    (lo hi : I → ℤ)
local notation "F" => frame start input idx blank mark lit lo hi
local notation "C" => code blank mark lit (lo idx) (hi idx)

theorem cursor_eq (i a u v : ℕ) (b : Bool) :
    F i a u v (.inl b) = SlotTracks.tape (C (b,false)) (RoundExpose.cursor (if b then a else i)) := by
  cases b <;> apply congrArg (Tape.mk _) <;> funext d
  · change (if decide ((i : ℤ)+d=0) then (some true,lit) else (none,lit)) =
      ((if decide ((i : ℤ)+d=0) then some true else none),lit)
    cases decide ((i : ℤ)+d=0) <;> rfl
  · change (if decide ((a : ℤ)+d=0) then (some true,lit) else (none,lit)) =
      ((if decide ((a : ℤ)+d=0) then some true else none),lit)
    cases decide ((a : ℤ)+d=0) <;> rfl

theorem tally_eq (i a u v : ℕ) (b : Bool) :
    F i a u v (.inr (tally idx b)) = SlotTracks.tape (C (b,true)) (RoundExpose.word (if b then v else u) 0) := by
  cases b <;>
    simp [frame,ScheduleMachine.counters,ScheduleMachine.mount,work,SlotTracks.dataCfg,SlotTracks.dataTape,
      tags,published,Release.active,Copy.beginCopy,Restart.start,Restart.active,Frontier.config,Frontier.tape,
      Rollback.snapshot,Rollback.origins,Tape.absolute,Attempt.entry,Timed.pack,Fence.marked,Fence.markedTape,
      tally,raw,clock,SlotTracks.tape,code,snapshotCell,mapTape,Tape.loaded]

theorem off_eq (i a u v u' v' : ℕ) (j : Axis I)
    (h : ¬ ∃ b : Bool, .inr (tally idx b) = j) : F i a u v j = F i a u' v' j := by
  cases j with
  | inl => rfl
  | inr j =>
    cases j with
    | none => rfl
    | some j =>
      cases j with
      | inl k =>
        have hne : k ≠ idx := fun e => h ⟨false, by rw [e]; rfl⟩
        simp [frame,ScheduleMachine.counters,ScheduleMachine.mount,work,SlotTracks.dataCfg,
          SlotTracks.dataTape,tags,published,Release.active,Copy.beginCopy,Restart.start,Restart.active,
          Frontier.config,Frontier.tape,Rollback.snapshot,Rollback.origins,Tape.absolute,Attempt.entry,
          Timed.pack,Fence.marked,raw,hne]
      | inr b =>
        cases b with
        | false => rfl
        | true => exact False.elim (h ⟨true,rfl⟩)

end
end Uniform.SlotLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSlotPreparation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical preparation and retraction of both unary slot parameters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.SlotLayout
open IntegerMultiplication TM
variable {A Q I : Type} [DecidableEq I]

theorem extend_eq {B J K : Type} (e : J ↪ K) (f : J → B) (other g : K → B)
    (onPort : ∀ j, f j = g (e j)) (offPort : ∀ k, (¬∃ j, e j=k) → other k=g k) :
    CommonTapes.extend e f other = g := by
  funext k
  by_cases h : ∃ j, e j = k
  · obtain ⟨j,rfl⟩ := h
    rw [CommonTapes.extend_apply,onPort]
  · rw [CommonTapes.extend_off e _ _ _ h,offPort _ h]

variable (start : Q) (input : I → Tape A) (idx : I) (blank mark : A) (lit : PublishedAttempt.Symbol A)
    (lo hi : I → ℤ)
local notation "F" => frame start input idx blank mark lit lo hi
local notation "C" => code blank mark lit (lo idx) (hi idx)

private theorem prepare_mount (i a : ℕ) (filled : Bool) :
    let u := if filled then i else 0
    let v := if filled then a else 0
    let x := if filled then RoundExpose.bothDone i a else RoundExpose.bothStart i a
    (CommonTapes.config (port idx) (F i a 0 0) (SlotTracks.cfg C x)).tape = F i a u v := by
  dsimp only
  apply extend_eq
  · rintro ⟨b,c⟩
    cases c
    · rw [show port idx (b,false) = Sum.inl b by rfl,cursor_eq]
      cases filled <;> cases b <;> rfl
    · rw [show port idx (b,true) = Sum.inr (tally idx b) by rfl,tally_eq]
      cases filled <;> cases b <;> rfl
  · intro j hj
    apply off_eq
    rintro ⟨b,rfl⟩
    exact hj ⟨(b,true),rfl⟩

theorem prepare_run_q684_oai (i a : ℕ) :
    Trace (advance (prepare idx blank mark)) ⟨.inl .scan,F i a 0 0⟩ (2*(i+a)+5)
      ⟨.inr .done,F i a i a⟩ ∧ advance (prepare idx blank mark) ⟨.inr .done,F i a i a⟩ = none := by
  let x := RoundExpose.bothStart i a
  let y := RoundExpose.bothDone i a
  let lift := fun (z : Config _ Prep _) =>
    CommonTapes.config (port idx) (F i a 0 0) (SlotTracks.cfg C z)
  have hx : lift x = ⟨.inl .scan,F i a 0 0⟩ :=
    congrArg (Config.mk _) (prepare_mount start input idx blank mark lit lo hi i a false)
  have hy : lift y = ⟨.inr .done,F i a i a⟩ :=
    congrArg (Config.mk _) (prepare_mount start input idx blank mark lit lo hi i a true)
  rw [←hx,←hy]
  refine ⟨CommonTapes.trace _ _ _ (SlotTracks.trace _ _ _
    (write_code blank mark lit (lo idx) (hi idx)) (RoundExpose.expose_both i a).1),?_⟩
  unfold lift prepare
  rw [CommonTapes.advance_config,SlotTracks.advance_cfg _ _ _ (write_code blank mark lit (lo idx) (hi idx)),RoundExpose.both_halt]
  rfl

end Uniform.SlotLayout

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.Uniform.SlotLayout.prepare_run_q684_oai := @OAI.Computability.NearSquareRoot.Uniform.SlotLayout.prepare_run_q684_oai
