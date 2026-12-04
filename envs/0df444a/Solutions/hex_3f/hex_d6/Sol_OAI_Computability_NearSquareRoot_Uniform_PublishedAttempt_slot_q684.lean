-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.Uniform.PublishedAttempt.slot_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:02:19.378913+00:00
-- url     : https://prove2.me/submissions/4d1f355a-2132-4da2-96c6-37879ac2ef7c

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
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_20.hex_8c.Def_OAIQ684N016

section
-- module Solutions.OAIQ684N.NearSquareRoot_ShortWordStack
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Positions of compiled stack-machine heads

The P192 stack compiler keeps the bottom (the address just beyond the last
symbol) fixed, even when an empty stack is popped. Thus restoring a stack
also restores its physical tape and head. A time bound on one call confines
the heads throughout that call, so successive calls can reuse the same cells.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication
open IntegerMultiplication.SM
open IntegerMultiplication.TM (Tape)

variable {A Q I : Type}

/-- When two endpoints have the same stack and bottom, both the tape contents and the
head position agree at the endpoints. -/
theorem tape_eq_of_stack_restored {s t : List A} {S T : Tape (Option A)}
    (hs : S.view = display s) (ht : T.view = display t)
    (bottom : S.pos + (s.length : ℤ) = T.pos + (t.length : ℤ)) (restored : s = t) :
    S = T := by
  subst t
  have p : S.pos = T.pos := by omega
  cases S
  cases T
  simp_all

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleClock
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interpreter budget clock

The clock uses two binary stacks compiled by P192’s two-step physical tape simulation.
The second stack first carries the unary exponent. The first stack then stores the
little-endian integer one less than the remaining number of ticks. Crossing a zero
moves one marker to the second stack. Rewind restores one bit at a time. Underflow
signals expiration, including when the clock has zero bits (a budget of one).
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ScheduleClock

open IntegerMultiplication

private theorem step_eq (q q' : State) (x y x' y' : List Bool) (a b : SM.Action Bool)
    (h : rule q (SM.tops (cfg q x y)) = some (q', pair a b))
    (hx : a.perform x = x') (hy : b.perform y = y') :
    Step (cfg q x y) = some (cfg q' x' y') := by
  unfold Step SM.advance
  change Option.map _ (rule q _) = _
  rw [h]
  simp only [Option.map_some, Option.some.injEq]
  change SM.Config.mk q' _ = SM.Config.mk q' _
  congr 1
  funext i
  cases i
  · exact hx
  · exact hy

private theorem init_aux (s b : List Bool) :
    Trace Step (cfg .initialize_ b s) (s.length + 1)
      (cfg .ready (List.replicate s.length true ++ b) []) := by
  induction s generalizing b with
  | nil => exact Trace.single (step_eq _ _ _ _ _ _ .skip .skip rfl rfl rfl)
  | cons x s ih =>
    have h := Trace.cons
      (step_eq .initialize_ .initialize_ b (x :: s) (true :: b) s
        (.push true) .pop rfl rfl rfl) (ih (true :: b))
    simpa [List.replicate_succ', Nat.add_comm, Nat.add_left_comm] using h

/-- Initializing reads one exponent marker per step. -/
theorem initialize_run (exponent : List Bool) :
    Trace Step (cfg .initialize_ [] exponent) (exponent.length + 1)
      (cfg .ready (List.replicate exponent.length true) []) := by
  simpa using init_aux exponent []

private theorem rewind_aux (k : ℕ) (x : List Bool) :
    Trace Step (cfg .rewind x (List.replicate k true)) (k + 1)
      (cfg .ready (List.replicate k true ++ x) []) := by
  induction k generalizing x with
  | zero => exact Trace.single (step_eq _ _ _ _ _ _ .skip .skip rfl rfl rfl)
  | succ k ih =>
    rw [List.replicate_succ]
    have h := Trace.cons
      (step_eq .rewind .rewind x (true :: List.replicate k true)
        (true :: x) (List.replicate k true) (.push true) .pop rfl rfl rfl)
      (ih (true :: x))
    have e : true :: List.replicate k true = List.replicate k true ++ [true] :=
      (List.replicate_succ ..).symm.trans (List.replicate_succ' ..)
    simpa only [e, List.append_assoc, List.singleton_append, Nat.add_comm 1] using h

private theorem borrow_aux (k : ℕ) (x scratch : List Bool) :
    Trace Step (cfg .borrow (List.replicate k false ++ x) scratch) k
      (cfg .borrow x (List.replicate k true ++ scratch)) := by
  induction k generalizing scratch with
  | zero => exact Trace.nil _
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    have h := Trace.cons
      (step_eq .borrow .borrow (false :: (List.replicate k false ++ x)) scratch
        (List.replicate k false ++ x) (true :: scratch) .pop (.push true) rfl rfl rfl)
      (ih (true :: scratch))
    simpa [List.replicate_succ', Nat.add_comm] using h

/-- A successful tick traverses the initial string of zero bits and rewinds across it. -/
theorem tick (k : ℕ) (x : List Bool) :
    Trace Step (cfg .ready (List.replicate k false ++ true :: x) []) (2*k + 4)
      (cfg .ready (List.replicate k true ++ false :: x) []) := by
  let b := List.replicate k false ++ true :: x
  let t := List.replicate k true
  have h₁ := Trace.single (step_eq .ready .borrow b [] b [] .skip .skip rfl rfl rfl)
  have h₂ : Trace Step (cfg .borrow b []) k (cfg .borrow (true :: x) t) := by
    simpa [b, t] using borrow_aux k (true :: x) []
  have h₃ := Trace.single
    (step_eq .borrow .writeZero (true :: x) t x t .pop .skip rfl rfl rfl)
  have h₄ := Trace.single
    (step_eq .writeZero .rewind x t (false :: x) t (.push false) .skip rfl rfl rfl)
  convert (((h₁.trans h₂).trans h₃).trans h₄).trans (rewind_aux k (false :: x)) using 1
  all_goals try with_reducible_and_instances rfl
  omega

/-- The final tick of a clock with `k` bits signals expiration. -/
theorem timeout (k : ℕ) :
    Trace Step (cfg .ready (List.replicate k false) []) (k+2)
      (cfg .expired [] (List.replicate k true)) := by
  let b := List.replicate k false
  let t := List.replicate k true
  have h₁ := Trace.single (step_eq .ready .borrow b [] b [] .skip .skip rfl rfl rfl)
  have h₂ : Trace Step (cfg .borrow b []) k (cfg .borrow [] t) := by
    simpa [b, t] using borrow_aux k [] []
  have h₃ := Trace.single (step_eq .borrow .expired [] t [] t .skip .skip rfl rfl rfl)
  convert (h₁.trans h₂).trans h₃ using 1
  all_goals try with_reducible_and_instances rfl
  omega

theorem zero_value (b : List Bool) (hb : value b = 0) :
    b = List.replicate b.length false := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
    cases x
    · simp [value] at hb
      simpa only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and] using ih (by omega)
    · simp [value] at hb

private theorem decompose_nonzero (b : List Bool) (hb : 0 < value b) :
    ∃ k x, b = List.replicate k false ++ true :: x := by
  induction b with
  | nil => simp [value] at hb
  | cons q xs ih =>
    cases q
    · obtain ⟨k,x,e⟩ := ih (by simpa [value] using hb)
      exact ⟨k+1, x, by rw [List.replicate_succ]; simp [e]⟩
    · exact ⟨0, xs, rfl⟩

private theorem pred_value (k : ℕ) (x : List Bool) :
    value (List.replicate k true ++ false :: x) + 1 =
      value (List.replicate k false ++ true :: x) := by
  induction k with
  | zero => simp [value]
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ]
    simp only [List.cons_append, value, Bool.toNat_true, Bool.toNat_false, Nat.add_zero]
    omega

private theorem tick_potential (k : ℕ) (x : List Bool) :
    2*k + 4 + 2 * (List.replicate k true ++ false :: x).count false =
      6 + 2 * (List.replicate k false ++ true :: x).count false := by
  simp [List.count_replicate]
  omega

/-- For an arbitrary prefix the potential is twice the number of zero bits.
This pays for both outward and return motion on a borrow run. -/
theorem ticks (v : ℕ) (b : List Bool) (hb : v ≤ value b) :
    ∃ t b', Trace Step (cfg .ready b []) t (cfg .ready b' []) ∧
      b'.length = b.length ∧ value b' + v = value b ∧
      t + 2*b'.count false ≤ 6*v + 2*b.count false := by
  induction v generalizing b with
  | zero => exact ⟨0, b, Trace.nil _, rfl, by omega, by omega⟩
  | succ v ih =>
    obtain ⟨k,x,rfl⟩ := decompose_nonzero b (by omega)
    have hv := pred_value k x
    have hc := tick_potential k x
    obtain ⟨t,b',ht,hlen,hval,htime⟩ :=
      ih (List.replicate k true ++ false :: x) (by omega)
    refine ⟨2*k+4+t, b', (tick k x).trans ht, ?_, by omega, by omega⟩
    simpa using hlen

theorem initial_value (a : ℕ) :
    value (List.replicate a true) + 1 = 2^a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [pow_succ, List.replicate_succ]; simp [value]; omega

private theorem mass_step {x y : SM.Config Bool State Bool} (h : Step x = some y) :
    mass y = mass x := by
  obtain ⟨q,f⟩ := x
  cases q <;> cases h₁ : f false <;> cases h₂ : f true <;>
    simp [Step, SM.advance, SM.tops, rule, h₁, h₂] at h <;>
    first
    | (subst y; simp [mass, SM.perform, pair, SM.Action.perform, h₁, h₂] <;> omega)
    | skip
  case borrow.cons.nil b bs =>
    cases b <;> simp at h <;> subst y <;>
      simp [mass, SM.perform, pair, SM.Action.perform, h₁, h₂]
  case borrow.cons.cons b bs c cs =>
    cases b <;> simp at h <;> subst y <;>
      simp [mass, SM.perform, pair, SM.Action.perform, h₁, h₂] <;> omega

private theorem mass_trace {x y : SM.Config Bool State Bool} {n : ℕ} (r : Trace Step x n y) :
    mass y = mass x := by
  induction r with
  | nil => rfl
  | cons h _ ih => exact ih.trans (mass_step h)

/-- All prefixes of the compiled clock occupy at most two intervals of `a+3` cells
each, with fixed bottoms set by the input tape positions. -/
theorem physical_space {e : List Bool} {y : SM.Config Bool State Bool} {n : ℕ}
    (r : Trace Step (cfg .initialize_ [] e) n y) (T : Bool → TM.Tape (Option Bool))
    (hf : SM.faithful (cfg .initialize_ [] e).stack T) :
    VisitsAtMost PhysicalRule ⟨.inl .initialize_,T⟩ (2*n) (2*(e.length+3)) := by
  let bottom (i : Bool) := (T i).pos + (((cfg .initialize_ [] e).stack i).length : ℤ)
  let cells := (Finset.univ (α := Bool) ×ˢ Finset.range (e.length + 3)).image
    (fun p : Bool × ℕ => (p.1, bottom p.1 - e.length - 1 + p.2))
  refine ⟨cells, Finset.card_image_le.trans ?_, ?_⟩
  · simp
  intro t ht z hz i
  have space {k u} (_ : k ≤ n) (h : Trace Step (cfg .initialize_ [] e) k u) :
      (u.stack i).length ≤ e.length := by
    have M := mass_trace h
    simp [mass, cfg, pair] at M
    cases i <;> omega
  have ⟨l,h⟩ := stack_fence r T hf i e.length space ht hz
  change bottom i - e.length - 1 ≤ (z.tape i).pos at l
  change (z.tape i).pos ≤ bottom i + 1 at h
  let offset := (z.tape i).pos - (bottom i - e.length - 1)
  have hoff : 0 ≤ offset := by dsimp [offset]; omega
  refine Finset.mem_image.mpr ⟨(i,offset.toNat), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · apply Finset.mem_range.mpr
    dsimp [offset]
    omega
  · simp only [Int.toNat_of_nonneg hoff, Prod.mk.injEq, true_and]
    dsimp [offset]
    omega

end ScheduleClock

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreter
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Space fences on simulated multitape steps

A fence attaches two read-only bits to each symbol. At an endpoint an outward move
of any head causes the whole attempted transition to abort. The aborted state is
distinguishable from an ordinary halt. The test is performed by finite control
on the symbols under the physical heads and costs one transition.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Fence

open IntegerMultiplication TM

variable {A Q I : Type}

private theorem permits_iff {lo hi p : ℤ} (hl : lo ≤ p) (hr : p ≤ hi) (d : Move) :
    permits (bits lo hi p) d = true ↔ lo ≤ p + d.shift ∧ p + d.shift ≤ hi := by
  cases d <;> simp [permits, bits, Move.shift] <;> omega

private theorem markedTape_apply (lo hi : ℤ) (x : Tape A) (o : A × Move) :
    (markedTape lo hi x).apply ((o.1, bits lo hi x.pos), o.2) =
      markedTape lo hi (x.apply o) := by
  unfold markedTape Tape.apply
  congr 1
  funext k
  by_cases h : k + o.2.shift = 0
  · have hp : x.pos + o.2.shift + k = x.pos := by omega
    simp [h, hp]
  · have hp : x.pos + o.2.shift + k = x.pos + (k + o.2.shift) := by omega
    simp [h, hp]

private theorem stay_put {B : Type} (x : Tape B) :
    x.apply (x.view 0, Move.stay) = x := by
  cases x with
  | mk p f =>
    simp [Tape.apply, Move.shift]
    funext k
    split <;> simp_all

/-- Physical transition equation in absolute coordinates. The coordinate test
in the specification is implemented by the local two-bit guard. -/
theorem advance_marked [Fintype I] (m : Rule A Q I) (lo hi : I → ℤ)
    (x : Config A Q I) (hx : within lo hi x) :
    advance (guard m) (marked lo hi false x) =
      (advance m x).map (fun y =>
        if within lo hi y then marked lo hi false y else marked lo hi true x) := by
  cases ht : m x.pc (fun i => (x.tape i).view 0) with
  | none => simp [advance, guard, marked, markedTape, ht]
  | some qo =>
    rcases qo with ⟨q, o⟩
    let y : Config A Q I := ⟨q, fun i => (x.tape i).apply (o i)⟩
    have hcond :
        (∀ i, permits (bits (lo i) (hi i) (x.tape i).pos) (o i).2 = true) ↔
          within lo hi y :=
      forall_congr' fun i => permits_iff (hx i).1 (hx i).2 _
    change (guard m (false, x.pc) (fun i => ((x.tape i).view 0,
      bits (lo i) (hi i) ((x.tape i).pos + 0)))).map _ = _
    by_cases hy : within lo hi y
    · have hall := hcond.mpr hy
      dsimp only [y] at hy
      simp [guard, ht, advance, hall, hy]
      congr 2
      funext i
      exact markedTape_apply _ _ _ _
    · have hfail := mt hcond.mp hy
      dsimp only [y] at hy
      simp [guard, ht, advance, hfail, hy]
      congr 2
      funext i
      simpa [marked, markedTape] using stay_put (markedTape (lo i) (hi i) (x.tape i))

/-- Each reachable head, even of an unsuccessful timed-out attempt, remains
inside its tape's closed integer interval. -/
theorem trace_within [Fintype I] (m : Rule A Q I) (lo hi : I → ℤ)
    {x : Config A Q I} (hx : within lo hi x) {b : Bool} {n : ℕ}
    {w : Config (Symbol A) (Bool × Q) I}
    (h : Trace (advance (guard m)) (marked lo hi b x) n w) :
    ∃ (z : Config A Q I) (tag : Bool), within lo hi z ∧ w = marked lo hi tag z := by
  generalize heq : marked lo hi b x = initial at h
  induction h generalizing x b with
  | nil init => exact ⟨x, b, hx, heq.symm⟩
  | @cons init u w n step _ ih =>
    subst init
    cases b with
    | true => simp at step
    | false =>
      rw [advance_marked m lo hi x hx] at step
      cases hm : advance m x with
      | none => simp [hm] at step
      | some z =>
        by_cases hz : within lo hi z
        · exact ih hz (by simpa [hm, hz] using step)
        · exact ih hx (by simpa [hm, hz] using step)

/-- Successful guarded execution cannot contain an abort. Removing the two
marker tracks and the flag recovers the original physical execution. -/
theorem reflect_trace [Fintype I] (m : Rule A Q I) (lo hi : I → ℤ)
    {x : Config A Q I} (hx : within lo hi x) {b : Bool} {n : ℕ}
    {w : Config (Symbol A) (Bool × Q) I}
    (h : Trace (advance (guard m)) (marked lo hi b x) n w) (ok : w.pc.1 = false) :
    b = false ∧ ∃ z, within lo hi z ∧ w = marked lo hi false z ∧ Trace (advance m) x n z := by
  generalize heq : marked lo hi b x = initial at h
  induction h generalizing x b with
  | nil init =>
    subst init
    change b = false at ok
    subst b
    exact ⟨rfl, x, hx, rfl, .nil _⟩
  | @cons init u w n step _ ih =>
    subst init
    cases b with
    | true => simp at step
    | false =>
      rw [advance_marked m lo hi x hx] at step
      cases hm : advance m x with
      | none => simp [hm] at step
      | some z =>
        by_cases hz : within lo hi z
        · obtain ⟨_, t, ht, hw, hist⟩ := ih hz ok
            (by simpa [hm, hz] using step : marked lo hi false z = u)
          exact ⟨rfl, t, ht, hw, .cons hm hist⟩
        · obtain ⟨bad, _⟩ := ih hx ok
            (by simpa [hm, hz] using step : marked lo hi true x = u)
          contradiction

theorem reflect_halt [Fintype I] (m : Rule A Q I) (lo hi : I → ℤ)
    {x : Config A Q I} (hx : within lo hi x) {n : ℕ}
    {w : Config (Symbol A) (Bool × Q) I}
    (h : Trace (advance (guard m)) (marked lo hi false x) n w) (ok : w.pc.1 = false)
    (halt : advance (guard m) w = none) :
    ∃ z, w = marked lo hi false z ∧ Trace (advance m) x n z ∧ advance m z = none := by
  obtain ⟨_, z, hz, rfl, hist⟩ := reflect_trace m lo hi hx h ok
  exact ⟨z, rfl, hist, by simpa [advance_marked m lo hi z hz] using halt⟩

end Uniform.Fence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterClockPulse
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ticks issued by the binary budget clock

A visit to the ready state marks one interpreter step. We count the outgoing
transition from that state. The intermediate write phase in the stack-to-tape
simulation issues no tick.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ScheduleClock

open IntegerMultiplication

private theorem remaining_step {x y : SM.Config Bool State Bool} (h : Step x = some y) :
    remaining y + (physicalPulse (.inl x.pc)).toNat = remaining x := by
  obtain ⟨q,f⟩ := x
  cases q <;> cases h₁ : f false <;> cases h₂ : f true <;>
    simp [Step, SM.advance, SM.tops, rule, h₁, h₂] at h <;>
    first
    | (subst y
       simp [remaining, physicalPulse, SM.perform, pair, SM.Action.perform, h₁, h₂, value, pow_succ]
       done)
    | (subst y
       simp [remaining, physicalPulse, SM.perform, pair, SM.Action.perform, h₁, h₂, value, pow_succ]
       ring)
    | skip
  case borrow.cons.nil b bs =>
    cases b <;> simp at h <;> subst y <;>
      simp [remaining, physicalPulse, SM.perform, pair, SM.Action.perform, h₁, h₂, value, pow_succ]
  case borrow.cons.cons b bs c cs =>
    cases b <;> simp at h <;> subst y <;>
      simp [remaining, physicalPulse, SM.perform, pair, SM.Action.perform, h₁, h₂, value, pow_succ]
    ring

private theorem counted_simulate {x y : SM.Config Bool State Bool} {n : ℕ}
    (hx : Trace Step x n y) (T : Bool → TM.Tape (Option Bool)) (he : SM.faithful x.stack T)
    (a : ℕ) :
    ∃ T' b, SM.faithful y.stack T' ∧ b + remaining y = a + remaining x ∧
      Trace countedStep (⟨.inl x.pc,T⟩,a) (2*n) (⟨.inl y.pc,T'⟩,b) := by
  induction hx generalizing T a with
  | nil => exact ⟨T, a, he, rfl, by simp only [Nat.mul_zero]; exact .nil _⟩
  | @cons x u z n h _ ih =>
    have hrem := remaining_step h
    cases hy : rule x.pc (SM.tops x) with
    | none => simp [Step, SM.advance, hy] at h
    | some y =>
      simp only [SM.advance, hy, Option.map_some, Option.some.injEq] at h
      subst u
      have ht : (fun i => (T i).view 0) = SM.tops x := by funext i; rw [he]; simp [SM.tops]
      let T₁ : Bool → TM.Tape (Option Bool) := fun i => (T i).apply ((y.2 i).first ((T i).view 0))
      let T₂ : Bool → TM.Tape (Option Bool) := fun i => (T₁ i).apply ((y.2 i).second ((T₁ i).view 0))
      have h₁ : TM.advance PhysicalRule ⟨.inl x.pc, T⟩ = some ⟨.inr y, T₁⟩ := by
        simp [TM.advance, PhysicalRule, SM.toTM, ht, hy, T₁]
      have h₂ : TM.advance PhysicalRule ⟨.inr y, T₁⟩ = some ⟨.inl y.1, T₂⟩ := rfl
      let a' := a + (physicalPulse (.inl x.pc)).toNat
      obtain ⟨T', b, he', hb, hh⟩ := ih T₂
        (fun i => (y.2 i).represent_perform (T i) (x.stack i) (he i)) a'
      refine ⟨T',b,he', ?_, ?_⟩
      · dsimp [a'] at hb
        omega
      · rw [show 2*(1+n) = 1+(1+2*n) by omega]
        exact Trace.cons (y := (⟨.inr y,T₁⟩,a')) (by simp [countedStep, h₁, a'])
          (Trace.cons (by simp only [countedStep, h₂, Option.map_some, physicalPulse,
                           Bool.toNat_false, Nat.add_zero]; rfl) hh)

/-- Forgetting the pulse observer preserves the actual physical transition sequence. -/
theorem counted_trace_forget {x y : ClockConfiguration × ℕ} {n}
    (h : Trace countedStep x n y) : Trace (TM.advance PhysicalRule) x.1 n y.1 := by
  induction h with
  | nil => exact .nil _
  | @cons x z y n hx _ ih =>
    apply Trace.cons (y := z.1) _ ih
    cases h' : TM.advance PhysicalRule x.1 with
    | none => simp [countedStep, h'] at hx
    | some d =>
      simp only [countedStep, h', Option.map_some, Option.some.injEq] at hx
      subst z
      rfl

/-- Exactly the prescribed number of ready-state transitions occurs by expiration. -/
private theorem expiration_and_restore (e : List Bool) (T : Bool → TM.Tape (Option Bool))
    (hf : SM.faithful (cfg .initialize_ [] e).stack T) :
    ∃ t T', Trace countedStep (⟨.inl .initialize_,T⟩,0) t (⟨.inl .expired,T'⟩,2^e.length) ∧
      (e = List.replicate e.length true → T' = T) ∧
      TM.advance PhysicalRule ⟨.inl .expired,T'⟩ = none ∧
      t ≤ 2*(e.length + 1 + 6*2^e.length) ∧
      VisitsAtMost PhysicalRule ⟨.inl .initialize_,T⟩ t (2*(e.length+3)) := by
  let b := List.replicate e.length true
  have hval : value b + 1 = 2^e.length := initial_value _
  obtain ⟨t,b',ht,hlen,hv,htime⟩ := ticks (value b) b (le_refl _)
  have hval' : value b' = 0 := by omega
  have hlen' : b'.length = e.length := by simpa [b] using hlen
  rw [(zero_value b' hval').trans (congrArg (List.replicate · false) hlen')] at ht htime
  have hc := ((initialize_run e).trans ht).trans (timeout e.length)
  obtain ⟨T',c,hf',hb,hm⟩ := counted_simulate hc T hf 0
  simp [remaining, cfg, pair, value] at hb
  subst c
  have restored (markers : e = List.replicate e.length true) : T' = T := by
    obtain ⟨U,hu,hbottom,unobserved⟩ := simulateWithBottom hc T hf
    have ee := trace_endpoint_unique (counted_trace_forget hm) unobserved
    have eTU : T' = U := congrArg TM.Config.tape ee
    rw [eTU]
    funext i
    apply tape_eq_of_stack_restored (hu i) (hf i) (hbottom i)
    cases i with
    | false => rfl
    | true => exact markers.symm
  refine ⟨_,T',hm,restored,SM.simulate_halt (m := rule) (x := cfg .expired [] (List.replicate e.length true)) rfl hf',?_,physical_space hc T hf⟩
  simp [List.count_replicate,b] at htime
  dsimp [b] at hval ⊢
  omega

/-- Exactly the prescribed number of ready-state transitions occurs by expiration. -/
theorem physical_expiration_pulses (e : List Bool) (T : Bool → TM.Tape (Option Bool))
    (hf : SM.faithful (cfg .initialize_ [] e).stack T) :
    ∃ t T', Trace countedStep (⟨.inl .initialize_,T⟩,0) t (⟨.inl .expired,T'⟩,2^e.length) ∧
      TM.advance PhysicalRule ⟨.inl .expired,T'⟩ = none ∧
      t ≤ 2*(e.length + 1 + 6*2^e.length) ∧
      VisitsAtMost PhysicalRule ⟨.inl .initialize_,T⟩ t (2*(e.length+3)) := by
  obtain ⟨t,T',run,_,rest⟩ := expiration_and_restore e T hf
  exact ⟨t,T',run,rest⟩

end ScheduleClock

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterTrial
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The geometric scheduler's bounded trial on physical tape configurations

A tick consults the finite transition rule once. A stopped run is returned only
when the terminal control state indicates success. The returned configuration
contains the tentative output already written on tape by the candidate.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform

open IntegerMultiplication TM

variable {A Q I : Type}

/-- A successful clocked trial contains an actual halting trace. The one
additional tick consults the transition table at its endpoint. -/
theorem tapeTrial_iff (m : Rule A Q I) (accept : Q → Bool) (b : ℕ) (x y : Config A Q I) :
    Schedule.tryFor (tapeTick m accept) b x = some y ↔
      ∃ t < b, Trace (advance m) x t y ∧ advance m y = none ∧ accept y.pc = true := by
  induction b generalizing x with
  | zero => simp [Schedule.tryFor]
  | succ b ih =>
    cases step : advance m x with
    | none =>
      constructor
      · intro h
        cases hg : accept x.pc with
        | false => simp [Schedule.tryFor, tapeTick, step, hg] at h
        | true =>
          obtain rfl : x = y := by simpa [Schedule.tryFor, tapeTick, step, hg] using h
          exact ⟨0, by omega, .nil _, step, hg⟩
      · rintro ⟨t, _, run, halt, ok⟩
        cases run with
        | nil => simp [Schedule.tryFor, tapeTick, step, ok]
        | cons hs => simp [step] at hs
    | some u =>
      simp only [Schedule.tryFor, tapeTick, step, ih]
      constructor
      · rintro ⟨k, hk, hrun, hhalt, hok⟩
        exact ⟨1+k, by omega, .cons step hrun, hhalt, hok⟩
      · rintro ⟨k, hk, hrun, hhalt, hok⟩
        cases hrun with
        | nil => simp [step] at hhalt
        | @cons _ v _ j h' tail =>
          obtain rfl : v = u := Option.some.inj (h'.symm.trans step)
          exact ⟨j, by omega, tail, hhalt, hok⟩

namespace Fence

/-- Crossing a fence can never supply an answer to the scheduler. -/
theorem trial_sound [Fintype I] (m : Rule A Q I) (lo hi : I → ℤ) {x : Config A Q I}
    (hx : within lo hi x) {w : Config (Symbol A) (Bool × Q) I} {b : ℕ}
    (done : Schedule.tryFor (tapeTick (guard m) (fun q => !q.1)) b (marked lo hi false x) =
      some w) :
    ∃ t < b, ∃ y, w = marked lo hi false y ∧ Trace (advance m) x t y ∧ advance m y = none := by
  obtain ⟨t, ht, run, halt, ok⟩ := (tapeTrial_iff _ _ _ _ _).1 done
  exact ⟨t, ht, reflect_halt m lo hi hx run (by simpa using ok) halt⟩

/-- The uniform space charge holds for arbitrary cutoffs including rejected
and unfinished trials. It does not depend on the candidate or its time. -/
theorem trial_visited [Fintype I] (m : Rule A Q I) (lo hi : I → ℤ) (x : Config A Q I)
    (hx : within lo hi x) (b : ℕ) :
    VisitsAtMost (guard m) (marked lo hi false x) b (∑ i : I, (hi i + 1 - lo i).toNat) := by
  apply visitsAtMost_of_tape_fences lo hi
  intro k _ w run
  obtain ⟨z, tag, hz, rfl⟩ := trace_within m lo hi hx run
  exact hz

end Fence

end Uniform

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterTimed
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical time slicing of a fixed multitape interpreter

The clock runs on its own tapes. At an outgoing pulse the executor advances
on its own tapes in the very same transition. Its heads and symbols otherwise
stay put. A halt consulted at a pulse finishes the trial immediately. Reaching
the clock's halt without a finished trial signals timeout.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Timed

open IntegerMultiplication TM

variable {A Q I B R J : Type}

private theorem map_apply {D E : Type} (f : D → E) (x : Tape D) (a : D) (d : Move) :
    (mapTape f x).apply (f a, d) = mapTape f (x.apply (a, d)) := by
  unfold mapTape Tape.apply
  congr 1
  funext k
  simp only [Function.comp_apply]
  split <;> rfl

private theorem stay_put {D : Type} (t : Tape D) : t.apply (t.view 0, Move.stay) = t := by
  cases t with
  | mk p f =>
    simp [Tape.apply, Move.shift]
    funext k
    split <;> simp_all

/-- A single transition implements simultaneous updates on a pulse and a
clock step with a read-only stationary work head between pulses. -/
theorem advance_pack (a₀ : A) (b₀ : B) (m : Rule A Q I) (p : Rule B R J)
    (pulse : R → Bool) (x : Config A Q I) (c : Config B R J) :
    advance (rule a₀ b₀ m p pulse) (pack x c) =
      (advance p c).bind (fun d =>
        if pulse c.pc then (advance m x).map (fun y => pack y d)
        else some (pack x d)) := by
  cases hc : p c.pc (fun j => (c.tape j).view 0) with
  | none => simp [advance, rule, pack, mapTape, hc]
  | some co =>
    obtain ⟨r, u⟩ := co
    cases hp : pulse c.pc with
    | false =>
      simp [advance, rule, pack, mapTape, hc, hp]
      funext i
      cases i with
      | inl i => exact stay_put _
      | inr j => exact map_apply Sum.inr _ _ _
    | true =>
      cases ha : m x.pc (fun i => (x.tape i).view 0) with
      | none => simp [advance, rule, pack, mapTape, hc, hp, ha]
      | some wo =>
        obtain ⟨q, w⟩ := wo
        simp [advance, rule, pack, mapTape, hc, hp, ha]
        funext i
        cases i with
        | inl i => exact map_apply Sum.inl _ _ _
        | inr j => exact map_apply Sum.inr _ _ _

private theorem count_mono {p : Rule B R J} {pulse : R → Bool} {u v : Config B R J × ℕ}
    {k : ℕ} (run : Trace (countStep p pulse) u k v) : u.2 ≤ v.2 := by
  induction run with
  | nil => rfl
  | @cons u w v n hs _ ih =>
    unfold countStep at hs
    cases hp : advance p u.1 with
    | none => simp [hp] at hs
    | some d =>
      simp [hp] at hs
      subst w
      exact (Nat.le_add_right ..).trans ih

/-- A trace of the clock with `v.2-u.2` pulses gives the exact bounded-trial
answer. Every counted transition on the clock is a physical transition on the
combined tapes. An early executor halt may shorten the physical trace. -/
theorem execute (a₀ : A) (b₀ : B) (m : Rule A Q I) (p : Rule B R J)
    (pulse : R → Bool) (accept : Q → Bool) (x : Config A Q I)
    {u v : Config B R J × ℕ} {k : ℕ} (clock : Trace (countStep p pulse) u k v)
    (expired : advance p v.1 = none) :
    ∃ t ≤ k, ∃ y c,
      Trace (advance (rule a₀ b₀ m p pulse)) (pack x u.1) t (pack y c) ∧
      advance (rule a₀ b₀ m p pulse) (pack y c) = none ∧
      answer p accept y c = Schedule.tryFor (tapeTick m accept) (v.2-u.2) x := by
  induction clock generalizing x with
  | nil z =>
    exact ⟨0, le_rfl, x, z.1, .nil _, by simp [advance_pack, expired],
      by simp [answer, expired, Schedule.tryFor]⟩
  | @cons s w v k hstep tail ih =>
    cases hp : advance p s.1 with
    | none => simp [countStep, hp] at hstep
    | some d =>
      have he : (d, s.2+(pulse s.1.pc).toNat) = w := by simpa [countStep, hp] using hstep
      subst w
      have hcount := count_mono tail
      cases hPulse : pulse s.1.pc with
      | false =>
        obtain ⟨t, ht, y, c, run, halt, out⟩ := ih x expired
        refine ⟨1+t, by omega, y, c, .cons ?_ run, halt, ?_⟩
        · simp [advance_pack, hp, hPulse]
        · simpa [hPulse] using out
      | true =>
        simp only [hPulse, Bool.toNat_true] at hcount
        have heq : v.2-s.2 = (v.2-(s.2+1))+1 := by omega
        cases hw : advance m x with
        | none =>
          refine ⟨0, Nat.zero_le _, x, s.1, .nil _, ?_, ?_⟩
          · simp [advance_pack, hp, hPulse, hw]
          · cases ok : accept x.pc <;> simp [answer, hp, heq, Schedule.tryFor, tapeTick, hw, ok]
        | some x' =>
          obtain ⟨t, ht, y, c, run, halt, out⟩ := ih x' expired
          refine ⟨1+t, by omega, y, c, .cons ?_ run, halt, ?_⟩
          · simp [advance_pack, hp, hPulse, hw]
          · simpa [heq, Schedule.tryFor, tapeTick, hw, hPulse] using out

/-- Project any physical prefix onto clock steps and work steps. This lets the
space bounds for the two component tape families be charged separately. -/
theorem project_prefix (a₀ : A) (b₀ : B) (m : Rule A Q I) (p : Rule B R J) (pulse : R → Bool)
    {x : Config A Q I} {c : Config B R J} {k : ℕ} {w : Config (A ⊕ B) (Q × R) (I ⊕ J)}
    (h : Trace (advance (rule a₀ b₀ m p pulse)) (pack x c) k w) :
    ∃ y d, w = pack y d ∧ Trace (advance p) c k d ∧ ∃ j ≤ k, Trace (advance m) x j y := by
  generalize hw : pack x c = z at h
  induction h generalizing c x with
  | nil z => exact ⟨x, c, hw.symm, .nil _, 0, le_rfl, .nil _⟩
  | @cons z u w k hs _ ih =>
    subst z
    rw [advance_pack] at hs
    cases hp : advance p c with
    | none => simp [hp] at hs
    | some d =>
      cases hPulse : pulse c.pc with
      | false =>
        have he : pack x d = u := by simpa [hp, hPulse] using hs
        obtain ⟨y, d', hpack, hc, j, hj, hx⟩ := ih he
        exact ⟨y,d',hpack,.cons hp hc,j,by omega,hx⟩
      | true =>
        cases hm : advance m x with
        | none => simp [hp, hm, hPulse] at hs
        | some x' =>
          have he : pack x' d = u := by simpa [hp, hm, hPulse] using hs
          obtain ⟨y, d', hpack, hc, j, hj, hx⟩ := ih he
          exact ⟨y,d',hpack,.cons hp hc,1+j,by omega,.cons hm hx⟩

/-- Disjoint physical tape banks contribute their numbers of distinct visited
cells additively. This applies to unsuccessful trials and to any prefix. -/
theorem visits (a₀ : A) (b₀ : B) (m : Rule A Q I) (p : Rule B R J) (pulse : R → Bool)
    {x : Config A Q I} {c : Config B R J} {n sx sc : ℕ}
    (hx : VisitsAtMost m x n sx) (hc : VisitsAtMost p c n sc) :
    VisitsAtMost (rule a₀ b₀ m p pulse) (pack x c) n (sx+sc) := by
  classical
  obtain ⟨X, hX, pX⟩ := hx
  obtain ⟨C, hC, pC⟩ := hc
  let l : (I × ℤ) ↪ ((I ⊕ J) × ℤ) :=
    ⟨fun a => (.inl a.1,a.2), fun a b h => by cases a; cases b; simpa using h⟩
  let r : (J × ℤ) ↪ ((I ⊕ J) × ℤ) :=
    ⟨fun a => (.inr a.1,a.2), fun a b h => by cases a; cases b; simpa using h⟩
  refine ⟨X.map l ∪ C.map r, (Finset.card_union_le ..).trans ?_, ?_⟩
  · simpa using Nat.add_le_add hX hC
  · intro k hk w hw i
    obtain ⟨y,d,rfl,clk,j,hj,work⟩ := project_prefix a₀ b₀ m p pulse hw
    cases i with
    | inl i =>
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_, pX j (hj.trans hk) _ work i, rfl⟩)
    | inr i =>
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_, pC k hk _ clk i, rfl⟩)

end Uniform.Timed

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterBudget
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_pop _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_push _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.action_skip _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fenced interpreter trial including its physical budget clock

Two additional physical tape heads maintain the binary clock. At an allotted
tick they execute one transition of the interpreter protected by the common
fences. The terminal code distinguishes ordinary output, rejection and timeout.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Budget

open IntegerMultiplication TM

variable {A Q I : Type}

/-- Starting with a unary budget exponent and canonical marked work tapes, the
combined machine reaches a terminal configuration. Decoding it agrees exactly
with the scheduler's bounded trial for this exponent. -/
theorem run [Fintype I] (m : Rule A Q I) (blank : A) (lo hi : I → ℤ) (x : Config A Q I)
    (hx : Fence.within lo hi x) (e : List Bool) (T : Bool → Tape (Option Bool))
    (hf : SM.faithful (ScheduleClock.cfg .initialize_ [] e).stack T) :
    let start := Timed.pack (Fence.marked lo hi false x) (⟨.inl .initialize_,T⟩ :
      ScheduleClock.ClockConfiguration)
    ∃ t ≤ 2*(e.length+1+6*2^e.length), ∃ y c,
      Trace (advance (controller blank m)) start t (Timed.pack y c) ∧
      advance (controller blank m) (Timed.pack y c) = none ∧
      Timed.answer ScheduleClock.PhysicalRule (fun q => !q.1) y c =
        Schedule.tryFor (tapeTick (Fence.guard m) (fun q => !q.1)) (2^e.length)
          (Fence.marked lo hi false x) ∧
      VisitsAtMost (controller blank m) start t
        ((∑ i : I, (hi i+1-lo i).toNat) + 2*(e.length+3)) := by
  obtain ⟨k,T',clk,halt,kBound,cSpace⟩ := ScheduleClock.physical_expiration_pulses e T hf
  obtain ⟨t, ht, y, c, hist, done, out⟩ := Timed.execute (blank,false,false) none (Fence.guard m)
    ScheduleClock.PhysicalRule ScheduleClock.physicalPulse (fun q => !q.1)
    (Fence.marked lo hi false x) clk halt
  refine ⟨t,ht.trans kBound,y,c,hist,done,by simpa using out,?_⟩
  apply Timed.visits
  · exact Fence.trial_visited m lo hi x hx t
  · obtain ⟨cells, hc, ps⟩ := cSpace
    exact ⟨cells, hc, fun u hu st hu' i => ps u (hu.trans ht) st hu' i⟩

end Uniform.Budget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterReset
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact erase-and-rewind trace on a marked visited interval. Static tracks
(such as previously installed fences) are carried unchanged. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Reset

open IntegerMultiplication IntegerMultiplication.TM

variable {A F : Type}

theorem atHead_apply {C : Type} (p : ℤ) (f : ℤ → C) (v : C) (d : Move) :
    (atHead p f).apply (v, d) =
      atHead (p + d.shift) (Function.update f p v) := by
  unfold atHead Tape.apply
  congr 1
  funext i
  simp only [Function.update_apply]
  by_cases h : i + d.shift = 0
  · simp [h, show p + d.shift + i = p by omega]
  · simp [h, show p + d.shift + i ≠ p by omega, show p + (i + d.shift) = p + d.shift + i by omega]

private theorem step (base : F → A) {q q' : Phase} {p : ℤ} {f : ℤ → Cell A F}
    {v : Cell A F} {d : Move}
    (h : restoringRule base q (fun _ => f p) = some (q', fun _ => (v, d))) :
    advance (restoringRule base) (config q p f) =
      some (config q' (p + d.shift) (Function.update f p v)) := by
  unfold advance
  change (restoringRule base q (fun _ => f (p + 0))).map _ = _
  rw [add_zero, h]
  change some (⟨q', fun _ => (atHead p f).apply (v, d)⟩ : Config (Cell A F) Phase Unit) = _
  rw [atHead_apply]
  rfl

private theorem unchanged (base : F → A) {q q' : Phase} {p : ℤ} {f : ℤ → Cell A F}
    {d : Move}
    (h : restoringRule base q (fun _ => f p) = some (q', fun _ => (f p, d))) :
    advance (restoringRule base) (config q p f) = some (config q' (p + d.shift) f) := by
  simpa using step base h

private theorem swept_update (base : F → A) {l p : ℤ} (hl : l ≤ p) (f : ℤ → Cell A F) :
    Function.update (restoringSweep base l p f) p ((f p).restore base) =
      restoringSweep base l (p+1) f := by
  funext i
  by_cases hi : i = p
  · subst i
    simp [restoringSweep, hl]
  · simp only [Function.update_of_ne hi, restoringSweep]
    have heq : (l ≤ i ∧ i < p) ↔ (l ≤ i ∧ i < p+1) := by omega
    simp [heq]

private theorem checked_step (base : F → A) {l r p : ℤ} {f : ℤ → Cell A F} {q : Phase}
    {y : Config (Cell A F) Phase Unit}
    (h : advance (restoringRule base) (config q p f) = some y) (hl : l ≤ p) (hr : p ≤ r) :
    checked base l r (config q p f) = some y := by
  simpa [checked, config, atHead, hl, hr] using h

private theorem seek (base : F → A) {l r : ℤ} (f : ℤ → Cell A F)
    (leftMark : ∀ i, (f i).leftEnd = decide (i = l)) (d : ℕ) (hr : l + d ≤ r) :
    Trace (checked base l r) (config .seekLeft (l + d) f) (d+1)
      (config .erase l f) := by
  induction d with
  | zero =>
    simpa [Move.shift] using (Trace.single (checked_step base (l := l) (r := r) (unchanged base
      (q := .seekLeft) (q' := .erase) (d := .stay) (p := l) (f := f) (by simp [restoringRule, leftMark])) le_rfl (by omega)))
  | succ d ih =>
    have hs := unchanged base (q := .seekLeft) (q' := .seekLeft) (d := .left)
      (p := l + ((d+1 : ℕ) : ℤ)) (f := f) (by
        simp [restoringRule, leftMark]; omega)
    have hm : l + ((d+1 : ℕ) : ℤ) + Move.left.shift = l + (d : ℤ) := by
      simp only [Move.shift]; omega
    rw [hm] at hs
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      Trace.cons (checked_step base hs (by omega) hr) (ih (by omega))

private theorem erase (base : F → A) {l r : ℤ} (f : ℤ → Cell A F)
    (rightMark : ∀ i, (f i).rightEnd = decide (i = r)) (d : ℕ) :
    ∀ p : ℤ, l ≤ p → p + d = r →
    Trace (checked base l r) (config .erase p (restoringSweep base l p f)) (d+1)
      (config .rewind r (restoringSweep base l (r+1) f)) := by
  induction d with
  | zero =>
    intro p hp hr
    have : p = r := by omega
    subst p
    have hs := step base (q := .erase) (q' := .rewind) (d := .stay)
      (p := r) (f := restoringSweep base l r f) (v := (f r).restore base) (by
        simp [restoringRule, restoringSweep, rightMark])
    simpa [Move.shift, swept_update base hp] using Trace.single (checked_step base hs hp le_rfl)
  | succ d ih =>
    intro p hp hr
    have hs := step base (q := .erase) (q' := .erase) (d := .right)
      (p := p) (f := restoringSweep base l p f) (v := (f p).restore base) (by
        simp [restoringRule, restoringSweep, rightMark, show p ≠ r by omega])
    rw [swept_update base hp] at hs
    have ht := ih (p+1) (by omega) (by omega)
    simpa [Move.shift, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      Trace.cons (checked_step base hs hp (by omega)) ht

private theorem rewind (base : F → A) {l r o : ℤ} (f : ℤ → Cell A F)
    (originMark : ∀ i, (f i).origin = decide (i = o)) (d : ℕ) (hl : l ≤ o) (hr : o + d ≤ r) :
    Trace (checked base l r) (config .rewind (o + d) f) (d+1)
      (config .done o f) := by
  induction d with
  | zero =>
    simpa [Move.shift] using (Trace.single (checked_step base (l := l) (r := r) (unchanged base
      (q := .rewind) (q' := .done) (d := .stay) (p := o) (f := f) (by simp [restoringRule, originMark])) hl (by omega)))
  | succ d ih =>
    have hs := unchanged base (q := .rewind) (q' := .rewind) (d := .left)
      (p := o + ((d+1 : ℕ) : ℤ)) (f := f) (by
        simp [restoringRule, originMark]; omega)
    have hm : o + ((d+1 : ℕ) : ℤ) + Move.left.shift = o + (d : ℤ) := by
      simp only [Move.shift]; omega
    rw [hm] at hs
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      Trace.cons (checked_step base hs (by omega) hr) (ih (by omega))

/-- Erase exactly a visited interval, preserve every immutable track, restore
the singleton frontier at the origin, and halt with the head there. This works
also for a singleton interval and for an origin at either endpoint. -/
private theorem checked_cleanup (base : F → A) (l r o p : ℤ) (data : ℤ → A) (persist : ℤ → F)
    (hlp : l ≤ p) (hpr : p ≤ r) (hlo : l ≤ o) (hor : o ≤ r) :
    let src := marked l r o data persist
    let dst := marked o o o (fun i => if l ≤ i ∧ i ≤ r then base (persist i) else data i) persist
    let t := (p-l).toNat + (r-l).toNat + (r-o).toNat + 3
    Trace (checked base l r) (config .seekLeft p src) t (config .done o dst) ∧
      advance (restoringRule base) (config .done o dst) = none ∧ t ≤ 3 * ((r-l).toNat + 1) := by
  let f := marked l r o data persist
  let g := restoringSweep base l (r+1) f
  have h1 := seek base (r := r) f (fun _ => rfl) (p-l).toNat (by omega)
  have h2 := erase base f (fun _ => rfl) (r-l).toNat l le_rfl (by omega)
  have h3 := rewind base g (o := o) (by
    intro i
    simp only [g, restoringSweep]
    split <;> rfl) (r-o).toNat hlo (by omega : o + ((r-o).toNat : ℤ) ≤ r)
  have hs : restoringSweep base l l f = f := by
    funext i
    simp [restoringSweep, show ¬(l ≤ i ∧ i < l) by omega]
  rw [show l + ((p-l).toNat : ℤ) = p by omega] at h1
  rw [hs] at h2
  rw [show o + ((r-o).toNat : ℤ) = r by omega] at h3
  have hg : g = marked o o o (fun i => if l ≤ i ∧ i ≤ r then base (persist i) else data i) persist := by
    funext i
    dsimp [g, restoringSweep, f, marked, Cell.restore]
    by_cases h : l ≤ i ∧ i ≤ r
    · simp [h, show l ≤ i ∧ i < r+1 by omega]
    · simp [h, show ¬(l ≤ i ∧ i < r+1) by omega,
        show i ≠ o by omega, show i ≠ l by omega, show i ≠ r by omega]
  have ht := (h1.trans h2).trans h3
  rw [hg] at ht
  refine ⟨?_, rfl, ?_⟩
  · rw [show (p-l).toNat + (r-l).toNat + (r-o).toNat + 3 =
          ((p-l).toNat+1 + ((r-l).toNat+1)) + ((r-o).toNat+1) by omega]
    exact ht
  · omega

private theorem checked_sound {base : F → A} {l r : ℤ} {x z : Config (Cell A F) Phase Unit}
    {t : ℕ} (h : Trace (checked base l r) x t z) :
    Trace (advance (restoringRule base)) x t z := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih =>
    unfold checked at hs
    split at hs
    · exact .cons hs ih
    · cases hs

private theorem checked_prefix {base : F → A} {l r : ℤ} {x z : Config (Cell A F) Phase Unit}
    {t : ℕ} (h : Trace (checked base l r) x t z)
    (hz : l ≤ (z.tape ()).pos ∧ (z.tape ()).pos ≤ r) :
    ∀ {k y}, k ≤ t → Trace (advance (restoringRule base)) x k y →
      l ≤ (y.tape ()).pos ∧ (y.tape ()).pos ≤ r := by
  induction h with
  | nil =>
    intro k y hk hy
    cases hy with
    | nil => exact hz
    | cons => omega
  | cons hs _ ih =>
    unfold checked at hs
    split at hs
    · rename_i hx
      intro k y hk hy
      cases hy with
      | nil => exact hx
      | cons hstep ht =>
        rw [hs] at hstep
        cases hstep
        exact ih hz (by omega) ht
    · cases hs

/-- The physical rule restores the singleton frontier and returns to the origin
in at most three times the visited interval size. -/
theorem cleanup_restore (base : F → A) (l r o p : ℤ) (data : ℤ → A) (persist : ℤ → F)
    (hlp : l ≤ p) (hpr : p ≤ r) (hlo : l ≤ o) (hor : o ≤ r) :
    let src := marked l r o data persist
    let dst := marked o o o (fun i => if l ≤ i ∧ i ≤ r then base (persist i) else data i) persist
    let t := (p-l).toNat + (r-l).toNat + (r-o).toNat + 3
    Trace (advance (restoringRule base)) (config .seekLeft p src) t (config .done o dst) ∧
      advance (restoringRule base) (config .done o dst) = none ∧ t ≤ 3 * ((r-l).toNat + 1) := by
  obtain ⟨ht, hh, hb⟩ := checked_cleanup base l r o p data persist hlp hpr hlo hor
  exact ⟨checked_sound ht, hh, hb⟩

/-- Every prefix of the actual cleanup trace is confined to the marked interval. -/
theorem cleanup_restore_prefix (base : F → A) (l r o p : ℤ) (data : ℤ → A) (persist : ℤ → F)
    (hlp : l ≤ p) (hpr : p ≤ r) (hlo : l ≤ o) (hor : o ≤ r)
    {k : ℕ} {y : Config (Cell A F) Phase Unit}
    (hk : k ≤ (p-l).toNat + (r-l).toNat + (r-o).toNat + 3)
    (hy : Trace (advance (restoringRule base)) (config .seekLeft p (marked l r o data persist)) k y) :
    l ≤ (y.tape ()).pos ∧ (y.tape ()).pos ≤ r :=
  checked_prefix (checked_cleanup base l r o p data persist hlp hpr hlo hor).1 ⟨hlo, hor⟩ hk hy

end Reset

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterFrontier
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recording visited tape intervals during execution

Each simulated transition takes two physical transitions. The first updates the
data track, clears each endpoint being crossed, and moves every head. The second
sets the carried endpoint bits at the new heads. Origin bits and the fixed track
are preserved at every address. No extra tape is scanned.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Frontier

open IntegerMultiplication TM Reset

variable {A F Q I : Type}

private theorem update_tape (fix : ℤ → F) (o l r : ℤ) (t : Tape A)
    (hl : l ≤ t.pos) (hr : t.pos ≤ r) (v : A) (d : Move) :
    let old := tape fix o l r t
    let moved := old.apply (depart v d (old.view 0), d)
    moved.apply (arrive (carry d (old.view 0)) (moved.view 0), .stay) =
      tape fix o (min l (t.pos + d.shift)) (max r (t.pos + d.shift)) (t.apply (v,d)) := by
  dsimp only
  unfold tape Tape.apply
  congr 1
  · simp [Move.shift]
  · funext k
    cases d <;> simp only [Move.shift, Int.add_zero]
    all_goals
      split_ifs <;> simp_all [depart, arrive, carry, min_def, max_def]
    all_goals grind

/-- Two transitions reproduce one simulated write and move on every tape,
and enlarge exactly the endpoints crossed by the simulated heads. -/
theorem simulate_step (m : Rule A Q I) (fixed : I → ℤ → F) (origin lo hi : I → ℤ)
    {x y : Config A Q I} (h : advance m x = some y)
    (hpos : ∀ i, lo i ≤ (x.tape i).pos ∧ (x.tape i).pos ≤ hi i) :
    Trace (advance (rule m)) (config fixed origin lo hi x) 2
      (config fixed origin (extendLeft lo y) (extendRight hi y) y) := by
  unfold advance at h
  cases hm : m x.pc (fun i => (x.tape i).view 0) with
  | none => simp [hm] at h
  | some z =>
    obtain ⟨q, ops⟩ := z
    simp [hm] at h
    subst y
    let old := (config fixed origin lo hi x).tape
    let mid : Config (Cell A F) (Control Q I) I :=
      ⟨.inr (q, fun i => carry (ops i).2 ((old i).view 0)),
       fun i => (old i).apply (depart (ops i).1 (ops i).2 ((old i).view 0), (ops i).2)⟩
    refine Trace.cons (y := mid) ?_ (Trace.single ?_)
    · simp [mid, old, advance, rule, config, tape, hm]
    · unfold advance
      simp only [mid, rule, Option.map_some]
      congr 2
      funext i
      exact update_tape (fixed i) (origin i) (lo i) (hi i) (x.tape i)
        (hpos i).1 (hpos i).2 (ops i).1 (ops i).2

/-- In one transition of a one-dimensional tape machine the new head is
at most one cell beyond the current interval. -/
private theorem width_step (m : Rule A Q I) (lo hi : I → ℤ) {x y : Config A Q I}
    (step : advance m x = some y)
    (hpos : ∀ i, lo i ≤ (x.tape i).pos ∧ (x.tape i).pos ≤ hi i) (i : I) :
    extendRight hi y i - extendLeft lo y i ≤ hi i - lo i + 1 := by
  unfold advance at step
  cases hm : m x.pc (fun i => (x.tape i).view 0) with
  | none => simp [hm] at step
  | some z =>
    obtain ⟨q, ops⟩ := z
    simp [hm] at step
    subst y
    have h := hpos i
    simp only [extendRight, extendLeft, Tape.apply]
    cases (ops i).2 <;> simp [Move.shift, max_def, min_def] <;> grind

/-- Any whole simulated trace is reproduced in twice the number of physical
steps. Each final interval includes the initial one and has grown by at most
one cell per simulated step, independently on each tape. -/
theorem simulate_trace (m : Rule A Q I) (fixed : I → ℤ → F) (origin lo hi : I → ℤ)
    {x y : Config A Q I} {n : ℕ} (run : Trace (advance m) x n y)
    (hpos : ∀ i, lo i ≤ (x.tape i).pos ∧ (x.tape i).pos ≤ hi i) :
    ∃ lo' hi' : I → ℤ,
      Trace (advance (rule m)) (config fixed origin lo hi x) (2*n)
        (config fixed origin lo' hi' y) ∧
      ∀ i, lo' i ≤ lo i ∧ hi i ≤ hi' i ∧ lo' i ≤ (y.tape i).pos ∧
        (y.tape i).pos ≤ hi' i ∧ hi' i - lo' i ≤ hi i - lo i + n := by
  induction run generalizing lo hi with
  | nil x =>
    refine ⟨lo, hi, .nil _, ?_⟩
    intro i
    exact ⟨le_rfl, le_rfl, (hpos i).1, (hpos i).2, by simp⟩
  | @cons x u y n step _ ih =>
    let l := extendLeft lo u
    let r := extendRight hi u
    obtain ⟨lo', hi', rest, hr⟩ := ih l r (fun i => ⟨min_le_right _ _, le_max_right _ _⟩)
    refine ⟨lo', hi', ?_, ?_⟩
    · simpa [Nat.mul_add] using (simulate_step m fixed origin lo hi step hpos).trans rest
    · intro i
      obtain ⟨hl', hh', h₁, h₂, hw⟩ := hr i
      refine ⟨hl'.trans (min_le_left _ _), (le_max_left _ _).trans hh', h₁, h₂, ?_⟩
      have hstep : r i - l i ≤ _ := width_step m lo hi step hpos i
      omega

/-- The tape at an instruction boundary has precisely the marked absolute
contents required by the cleanup subroutine. -/
theorem tape_eq_reset (fixed : ℤ → F) (o l r : ℤ) (t : Tape A) :
    tape fixed o l r t = Reset.atHead t.pos (Reset.marked l r o t.absolute fixed) := by
  unfold tape Reset.atHead Reset.marked Tape.absolute
  congr 1
  funext k
  simp

private theorem propagate {X : Type*} {s : X → Option X} (P : ℕ → X → Prop)
    (next : ∀ {t u v}, P t u → s u = some v → P (t+1) v)
    {x y : X} {n : ℕ} (run : Trace s x n y) (k : ℕ) (hp : P k x) : P (k+n) y := by
  induction run generalizing k with
  | nil => simpa using hp
  | @cons x u y n h _ ih =>
    simpa [Nat.add_assoc] using ih (k+1) (next hp h)

private theorem finish_pair {X : Type*} {s : X → Option X} {x y z : X}
    (h : Trace s x 2 z) (step : s x = some y) : s y = some z := by
  have inv : ∀ {u v} {k : ℕ}, Trace s u k v → k ≠ 0 →
      ∃ u', s u = some u' ∧ Trace s u' (k-1) v := by
    rintro _ _ _ run hn
    cases run with
    | nil => contradiction
    | @cons _ u' _ n h ht => exact ⟨u', h, by simpa using ht⟩
  obtain ⟨u, hu, tail⟩ := inv h (by decide)
  have eu := Option.some.inj (hu.symm.trans step)
  subst u
  obtain ⟨w, hw, last⟩ := inv tail (by decide)
  have same : ∀ {u v : X} {k : ℕ}, Trace s u k v → k = 0 → u = v := by
    rintro _ _ _ run hn
    cases run with
    | nil => rfl
    | cons => omega
  simpa [same last rfl] using hw

private theorem frame_step (m : Rule A Q I) {x y : Config A Q I}
    (step : advance m x = some y) (i : I) (p : ℤ) (h : p ≠ (x.tape i).pos) :
    (y.tape i).absolute p = (x.tape i).absolute p := by
  unfold advance at step
  cases hm : m x.pc (fun i => (x.tape i).view 0) with
  | none => simp [hm] at step
  | some z =>
    obtain ⟨q, ops⟩ := z
    simp [hm] at step
    subst y
    simpa [h] using Tape.absolute_apply (ops i) (x.tape i) p

/-- Settling a timeout retains all cells outside the final interval on each
simulated tape. Final frontier marks stay in every interval covering the
initial markers and all reachable original head positions. -/
theorem settle_timeout_cover (m : Rule A Q I) (fixed : I → ℤ → F) (origin lo hi : I → ℤ)
    (x : Config A Q I) (hpos : ∀ i, lo i ≤ (x.tape i).pos ∧ (x.tape i).pos ≤ hi i)
    {t : ℕ} {w : Config (Cell A F) (Control Q I) I}
    (run : Trace (advance (rule m)) (config fixed origin lo hi x) t w) :
    ∃ k y lo' hi', Trace (advance m) x k y ∧
      (∀ i, lo' i ≤ lo i ∧ hi i ≤ hi' i ∧ lo' i ≤ (y.tape i).pos ∧
        (y.tape i).pos ≤ hi' i ∧ hi' i - lo' i ≤ hi i - lo i + k) ∧
      (∀ i p, p < lo' i ∨ hi' i < p → (y.tape i).absolute p = (x.tape i).absolute p) ∧
      (∀ L R : I → ℤ, (∀ i, L i ≤ lo i ∧ hi i ≤ R i) →
        (∀ {j z}, Trace (advance m) x j z → ∀ i, L i ≤ (z.tape i).pos ∧ (z.tape i).pos ≤ R i) →
        ∀ i, L i ≤ lo' i ∧ hi' i ≤ R i) ∧
      ((t = 2*k ∧ w = config fixed origin lo' hi' y) ∨
       (t+1 = 2*k ∧ advance (rule m) w = some (config fixed origin lo' hi' y))) := by
  let P (t : ℕ) (w : Config (Cell A F) (Control Q I) I) :=
    ∃ k y lo' hi', Trace (advance m) x k y ∧
      (∀ i, lo' i ≤ lo i ∧ hi i ≤ hi' i ∧ lo' i ≤ (y.tape i).pos ∧
        (y.tape i).pos ≤ hi' i ∧ hi' i - lo' i ≤ hi i - lo i + k) ∧
      (∀ i p, p < lo' i ∨ hi' i < p → (y.tape i).absolute p = (x.tape i).absolute p) ∧
      (∀ L R : I → ℤ, (∀ i, L i ≤ lo i ∧ hi i ≤ R i) →
        (∀ {j z}, Trace (advance m) x j z → ∀ i, L i ≤ (z.tape i).pos ∧ (z.tape i).pos ≤ R i) →
        ∀ i, L i ≤ lo' i ∧ hi' i ≤ R i) ∧
      ((t = 2*k ∧ w = config fixed origin lo' hi' y) ∨
       (t+1 = 2*k ∧ advance (rule m) w = some (config fixed origin lo' hi' y)))
  have init : P 0 (config fixed origin lo hi x) :=
    ⟨0, x, lo, hi, .nil _, fun i => ⟨le_rfl, le_rfl, (hpos i).1, (hpos i).2, by simp⟩,
      fun _ _ _ => rfl, fun _ _ h _ => h, .inl ⟨rfl, rfl⟩⟩
  suffices P (0+t) w by simpa [P] using this
  refine propagate P ?_ run 0 init
  intro t u w hp phys
  obtain ⟨k, y, l, r, subrun, bounds, frame, cover, hd | hd⟩ := hp
  · obtain ⟨ht, rfl⟩ := hd
    cases step : advance m y with
    | none =>
      rw [(halt_iff m fixed origin l r y).2 step] at phys
      contradiction
    | some z =>
      have head (i : I) := And.intro (bounds i).2.2.1 (bounds i).2.2.2.1
      refine ⟨k+1, z, extendLeft l z, extendRight r z, subrun.trans (.single step), ?_, ?_, ?_,
        .inr ⟨by omega, finish_pair (simulate_step m fixed origin l r step head) phys⟩⟩
      · intro i
        obtain ⟨hl, hr, _, _, hw⟩ := bounds i
        refine ⟨(min_le_left _ _).trans hl, hr.trans (le_max_left _ _),
          min_le_right _ _, le_max_right _ _, ?_⟩
        have := width_step m l r step head i
        omega
      · intro i p outside
        have prev : p < l i ∨ r i < p :=
          outside.imp (fun h => h.trans_le (min_le_left _ _)) (fun h => (le_max_left _ _).trans_lt h)
        have hx := head i
        exact (frame_step m step i p (by omega)).trans (frame i p prev)
      · intro L R init inside i
        have ih := cover L R init inside i
        have hz := inside (subrun.trans (.single step)) i
        exact ⟨le_min ih.1 hz.1, max_le ih.2 hz.2⟩
  · obtain ⟨ht, hnext⟩ := hd
    exact ⟨k, y, l, r, subrun, bounds, frame, cover, .inl ⟨ht, Option.some.inj (phys.symm.trans hnext)⟩⟩

/-- Settling a timeout retains all cells outside the final interval on each
simulated tape, including during the last write-and-move transition. -/
theorem settle_timeout_frame (m : Rule A Q I) (fixed : I → ℤ → F) (origin lo hi : I → ℤ)
    (x : Config A Q I) (hpos : ∀ i, lo i ≤ (x.tape i).pos ∧ (x.tape i).pos ≤ hi i)
    {t : ℕ} {w : Config (Cell A F) (Control Q I) I}
    (run : Trace (advance (rule m)) (config fixed origin lo hi x) t w) :
    ∃ k y lo' hi', Trace (advance m) x k y ∧
      (∀ i, lo' i ≤ lo i ∧ hi i ≤ hi' i ∧ lo' i ≤ (y.tape i).pos ∧
        (y.tape i).pos ≤ hi' i ∧ hi' i - lo' i ≤ hi i - lo i + k) ∧
      (∀ i p, p < lo' i ∨ hi' i < p → (y.tape i).absolute p = (x.tape i).absolute p) ∧
      ((t = 2*k ∧ w = config fixed origin lo' hi' y) ∨
       (t+1 = 2*k ∧ advance (rule m) w = some (config fixed origin lo' hi' y))) := by
  obtain ⟨k, y, l, r, subrun, bounds, frame, _, status⟩ :=
    settle_timeout_cover m fixed origin lo hi x hpos run
  exact ⟨k, y, l, r, subrun, bounds, frame, status⟩

end Frontier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterParallel
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Running independent scratch routines on all physical tapes

The finite state keeps one local control state per tape. Finished heads
remain still while the other heads finish. A common upper bound on the
individual running times therefore bounds the entire physical trace.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Parallel

open IntegerMultiplication TM

variable {A Q I : Type}

private theorem stationary (t : Tape A) : t.apply (t.view 0, Move.stay) = t := by
  cases t with
  | mk p v =>
    simp [Tape.apply, Move.shift]
    funext j
    split <;> simp_all

private theorem pad_eq (m : Rule A Q Unit) (c : Config A Q Unit) :
    padded m c = ⟨(action m c.pc ((c.tape ()).view 0)).1,
      fun _ => (c.tape ()).apply (action m c.pc ((c.tape ()).view 0)).2⟩ := by
  cases c with
  | mk q t =>
    have h : (fun i => (t i).view 0) = fun _ => (t ()).view 0 := by
      funext i
      cases i
      rfl
    unfold padded advance
    rw [h]
    cases hm : m q (fun _ => (t ()).view 0) with
    | none =>
      simp [action, hm, stationary]
    | some qo =>
      obtain ⟨q', ops⟩ := qo
      simp [action, hm]

theorem advance_pack [Fintype I] (m : I → Rule A Q Unit) (x : I → Config A Q Unit) :
    advance (rule m) (pack x) =
      if ∀ i, (advance (m i) (x i)).isNone then none
      else some (pack (fun i => padded (m i) (x i))) := by
  have h : ∀ i, (fun j => ((x i).tape j).view 0) = fun _ => ((x i).tape ()).view 0 := by
    intro i
    funext j
    cases j
    rfl
  simp only [advance, h, Option.isNone_map]
  simp only [rule, pack]
  split <;> rename_i hg
  · simp only [hg, show (∀ _ : I, True) ↔ True from iff_true_intro (fun _ => trivial), ite_true, if_true, Option.map_none]
  · simp only [hg, ite_false, if_false, Option.map_some, pad_eq]

private theorem drop (m : Rule A Q Unit) {c d : Config A Q Unit} {k n : ℕ}
    (run : Trace (advance m) c k d) (hn : k ≤ n+1) (stop : advance m d = none) :
    ∃ j ≤ n, Trace (advance m) (padded m c) j d := by
  cases run with
  | nil => exact ⟨0, Nat.zero_le _, by simp [padded, stop]; exact .nil _⟩
  | @cons _ u _ k ht tail => exact ⟨k, by omega, by simpa [padded, ht] using tail⟩

private theorem eq_if_zero {D : Type} {step : D → Option D} {c d : D} {k : ℕ}
    (h : Trace step c k d) (hk : k = 0) : c = d := by
  cases h with
  | nil => rfl
  | cons => omega

private theorem eq_if_halted {D : Type} (step : D → Option D) {c d : D} {k : ℕ}
    (run : Trace step c k d) (stop : step c = none) : c = d := by
  cases run with
  | nil => rfl
  | cons ht => simp [stop] at ht

/-- Unequal local run lengths are allowed. No absence test on distant cells
or local rewind distance is built into the joint control. -/
theorem trace [Fintype I] (m : I → Rule A Q Unit) (x y : I → Config A Q Unit) (n : ℕ)
    (runs : ∀ i, ∃ k ≤ n, Trace (advance (m i)) (x i) k (y i))
    (halts : ∀ i, advance (m i) (y i) = none) :
    ∃ t ≤ n, Trace (advance (rule m)) (pack x) t (pack y) ∧
      advance (rule m) (pack y) = none := by
  have hfinal : advance (rule m) (pack y) = none := by simp [advance_pack, halts]
  induction n generalizing x with
  | zero =>
    have eq : x = y := by
      funext i
      obtain ⟨k, hk, ht⟩ := runs i
      obtain rfl : k = 0 := by omega
      exact eq_if_zero ht rfl
    subst x
    exact ⟨0, by omega, .nil _, hfinal⟩
  | succ n ih =>
    by_cases hs : ∀ i, (advance (m i) (x i)).isNone
    · have eq : x = y := by
        funext i
        obtain ⟨k, _, ht⟩ := runs i
        exact eq_if_halted _ ht (by simpa using hs i)
      subst x
      exact ⟨0, by omega, .nil _, hfinal⟩
    · obtain ⟨t, ht, tail, halt⟩ := ih (fun i => padded (m i) (x i)) (fun i => by
        obtain ⟨k, hk, htr⟩ := runs i
        exact drop _ htr hk (halts i))
      exact ⟨1+t, by omega, .cons (by simp only [advance_pack, hs, ite_false, if_false]) tail, halt⟩

/-- Project any prefix of the physical simultaneous execution to a prefix of
each constituent trace. After a local halt a head only stutters. -/
theorem project_prefix [Fintype I] (m : I → Rule A Q Unit) (x : I → Config A Q Unit)
    {k : ℕ} {w : Config A (I → Q) I} (h : Trace (advance (rule m)) (pack x) k w) :
    ∃ y : I → Config A Q Unit, w = pack y ∧
      ∀ i, ∃ j ≤ k, Trace (advance (m i)) (x i) j (y i) := by
  generalize heq : pack x = init at h
  induction h generalizing x with
  | nil init => exact ⟨x, heq.symm, fun i => ⟨0, le_rfl, .nil _⟩⟩
  | @cons init u w n step _ ih =>
    subst init
    rw [advance_pack] at step
    split at step
    · cases step
    · have hc := Option.some.inj step
      obtain ⟨z, hzc, hz⟩ := ih _ hc
      refine ⟨z, hzc, fun i => ?_⟩
      obtain ⟨j, hj, tr⟩ := hz i
      cases hi : advance (m i) (x i) with
      | none => exact ⟨j, by omega, by simpa [padded, hi] using tr⟩
      | some v =>
        exact ⟨1+j, by omega, .cons hi (by simpa [padded, hi] using tr)⟩

end Uniform.Parallel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterRollback
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Timed-out attempts and physical rollback

On timeout the clock dispatches the current finite control to `entry`.
The rollback rule settles a pending frontier update, then erases all tapes
concurrently. Immutable tracks can contain fence bits or read-only input.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Rollback

open IntegerMultiplication TM Reset

variable {A F Q I : Type}

private theorem cleaning_step [Fintype I] (m : Rule A Q I) (base : F → A)
    (x : Config (Cell A F) (I → Phase) I) :
    advance (restoringRule m base) (cleaning x) =
      (advance (Parallel.rule (fun _ => Reset.restoringRule base)) x).map cleaning := by
  unfold advance
  cases h : Parallel.rule (fun _ => @Reset.restoringRule A F base) x.pc
      (fun i => (x.tape i).view 0) <;> simp [cleaning, restoringRule, h]

private theorem cleaning_trace [Fintype I] (m : Rule A Q I) (base : F → A)
    {x y : Config (Cell A F) (I → Phase) I} {k : ℕ}
    (h : Trace (advance (Parallel.rule (fun _ => Reset.restoringRule base))) x k y) :
    Trace (advance (restoringRule m base)) (cleaning x) k (cleaning y) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (by simp [cleaning_step, hs]) ih

private theorem settle_step [Fintype I] (m : Rule A Q I) (base : F → A)
    (fixed : I → ℤ → F) (origin lo hi : I → ℤ)
    (w : Config (Cell A F) (Frontier.Control Q I) I) (y : Config A Q I)
    (h : advance (Frontier.rule m) w = some (Frontier.config fixed origin lo hi y)) :
    advance (restoringRule m base) (entry w) = some (entry (Frontier.config fixed origin lo hi y)) := by
  obtain ⟨q, tp⟩ := w
  cases q with
  | inl q =>
    unfold advance at h
    cases hm : m q (fun i => ((tp i).view 0).val) with
    | none => simp [Frontier.rule, hm] at h
    | some z => simp [Frontier.rule, Frontier.config, hm] at h
  | inr pending =>
    change advance (restoringRule m base) ⟨.inl pending, tp⟩ = _
    unfold advance at h ⊢
    simp only [Frontier.rule, Option.map_some, Frontier.config,
      Option.some.injEq, Config.mk.injEq] at h
    simp [restoringRule, Frontier.rule, entry, Frontier.config, h.2]

/-- A settled frontier can be erased in three times the largest visited
interval size, independently of the number of tapes. -/
theorem from_settled_restore [Fintype I] (m : Rule A Q I) (base : F → A)
    (fixed : I → ℤ → F) (origin lo hi : I → ℤ) (y : Config A Q I)
    (bounds : ∀ i, lo i ≤ origin i ∧ origin i ≤ hi i ∧
      lo i ≤ (y.tape i).pos ∧ (y.tape i).pos ≤ hi i)
    (outside : ∀ i p, p < lo i ∨ hi i < p → (y.tape i).absolute p = base (fixed i p))
    (B : ℕ) (width : ∀ i, hi i - lo i ≤ B) :
    ∃ u ≤ 3*(B+1), Trace (advance (restoringRule m base)) (entry (Frontier.config fixed origin lo hi y))
      u (restored base fixed origin) ∧ advance (restoringRule m base) (restored base fixed origin) = none := by
  let x i := Reset.config .seekLeft (y.tape i).pos
    (Reset.marked (lo i) (hi i) (origin i) (y.tape i).absolute (fixed i))
  let z i := Reset.config .done (origin i)
    (Reset.marked (origin i) (origin i) (origin i) (fun p => base (fixed i p)) (fixed i))
  obtain ⟨u, hu, ht, halt⟩ := Parallel.trace (fun _ => Reset.restoringRule base) x z (3*(B+1)) (by
    intro i
    obtain ⟨ho₁, ho₂, hp₁, hp₂⟩ := bounds i
    obtain ⟨h, _, hb⟩ := Reset.cleanup_restore base (lo i) (hi i) (origin i) (y.tape i).pos
      (y.tape i).absolute (fixed i) hp₁ hp₂ ho₁ ho₂
    have heq : (fun p => if lo i ≤ p ∧ p ≤ hi i then base (fixed i p) else (y.tape i).absolute p) =
        fun p => base (fixed i p) := by
      funext p
      split
      · rfl
      · exact outside i p (by omega)
    rw [heq] at h
    exact ⟨_, by have := width i; omega, h⟩) (fun _ => rfl)
  have hstart : entry (Frontier.config fixed origin lo hi y) = cleaning (Parallel.pack x) := by
    unfold entry Frontier.config cleaning Parallel.pack
    congr 1
    funext i
    exact Frontier.tape_eq_reset _ _ _ _ _
  rw [hstart]
  exact ⟨u, hu, cleaning_trace m base ht, by
    change advance (restoringRule m base) (cleaning (Parallel.pack z)) = none
    simp [cleaning_step, halt]⟩

private theorem length_le_halt {D : Type} {step : D → Option D}
    {x y : D} {n : ℕ} (h : Trace step x n y) (hh : step y = none)
    {z : D} {k : ℕ} (pref : Trace step x k z) : k ≤ n := by
  induction h generalizing k with
  | nil =>
    cases pref with
    | nil => exact le_rfl
    | cons hs => rw [hh] at hs; cases hs
  | cons hs _ ih =>
    cases pref with
    | nil => exact Nat.zero_le _
    | cons hs' ht =>
      rw [hs] at hs'
      cases hs'
      exact Nat.add_le_add_left (ih hh ht) _

private theorem project_cleaning [Fintype I] (m : Rule A Q I) (base : F → A)
    (x : Config (Cell A F) (I → Phase) I)
    {k : ℕ} {w : Config (Cell A F) (Control Q I) I}
    (h : Trace (advance (restoringRule m base)) (cleaning x) k w) :
    ∃ y, w = cleaning y ∧ Trace (advance (Parallel.rule (fun _ => Reset.restoringRule base))) x k y := by
  generalize he : cleaning x = s at h
  induction h generalizing x with
  | nil => exact ⟨x, he.symm, .nil _⟩
  | cons hs _ ih =>
    subst_vars
    rw [cleaning_step] at hs
    cases hm : advance (Parallel.rule (fun _ => @Reset.restoringRule A F base)) x with
    | none => simp [hm] at hs
    | some y =>
      obtain ⟨z, hzw, hz⟩ := ih _ (by simpa [hm] using hs)
      exact ⟨z, hzw, .cons hm hz⟩

/-- The parallel rollback from completed marks stays inside the individually
observed intervals on every tape, even after some of the heads have finished. -/
theorem from_settled_prefix_restore [Fintype I] (m : Rule A Q I) (base : F → A)
    (fixed : I → ℤ → F) (origin lo hi : I → ℤ) (y : Config A Q I)
    (bounds : ∀ i, lo i ≤ origin i ∧ origin i ≤ hi i ∧
      lo i ≤ (y.tape i).pos ∧ (y.tape i).pos ≤ hi i)
    {k : ℕ} {z : Config (Cell A F) (Control Q I) I}
    (h : Trace (advance (restoringRule m base)) (entry (Frontier.config fixed origin lo hi y)) k z) :
    ∀ i, lo i ≤ (z.tape i).pos ∧ (z.tape i).pos ≤ hi i := by
  let x i := Reset.config .seekLeft (y.tape i).pos
    (Reset.marked (lo i) (hi i) (origin i) (y.tape i).absolute (fixed i))
  have hs : entry (Frontier.config fixed origin lo hi y) = cleaning (Parallel.pack x) := by
    unfold entry Frontier.config cleaning Parallel.pack
    congr 1
    funext i
    exact Frontier.tape_eq_reset _ _ _ _ _
  rw [hs] at h
  obtain ⟨z', rfl, hpar⟩ := project_cleaning m base (Parallel.pack x) h
  obtain ⟨xs, rfl, hx⟩ := Parallel.project_prefix _ x hpar
  intro i
  obtain ⟨j, _, ht⟩ := hx i
  obtain ⟨ho₁, ho₂, hp₁, hp₂⟩ := bounds i
  have hh := Reset.cleanup_restore base (lo i) (hi i) (origin i) (y.tape i).pos
    (y.tape i).absolute (fixed i) hp₁ hp₂ ho₁ ho₂
  exact Reset.cleanup_restore_prefix base _ _ _ _ _ _ hp₁ hp₂ ho₁ ho₂ (length_le_halt hh.1 hh.2.1 ht) ht

/-- A timeout may occur after either half of a simulated transition. The
finite-control dispatch to `entry` first completes a pending marker installation
(if any) and then clears all scratch, including writes of the interrupted step.
The bound includes all physical steps of the interrupted trace and rollback. -/
theorem timeout_restore [Fintype I] (m : Rule A Q I) (base : F → A)
    (fixed : I → ℤ → F) (origin : I → ℤ) (x : Config A Q I)
    (head : ∀ i, (x.tape i).pos = origin i)
    (scratch : ∀ i p, (x.tape i).absolute p = base (fixed i p))
    {t : ℕ} {w : Config (Cell A F) (Frontier.Control Q I) I}
    (physical : Trace (advance (Frontier.rule m)) (Frontier.config fixed origin origin origin x)
      t w) :
    ∃ (k : ℕ) (y : Config A Q I) (u : ℕ), Trace (advance m) x k y ∧
      t ≤ 2*k ∧ 2*k ≤ t+1 ∧
      Trace (advance (restoringRule m base)) (entry w) u (restored base fixed origin) ∧
      advance (restoringRule m base) (restored base fixed origin) = none ∧
      t+u ≤ 2*k + 3*(k+1) := by
  obtain ⟨k, y, l, r, run, bounds, frame, phase⟩ :=
    Frontier.settle_timeout_frame m fixed origin origin origin x (by simp [head]) physical
  obtain ⟨d, hd, reset, hh⟩ := from_settled_restore m base fixed origin l r y
    (fun i => ⟨(bounds i).1, (bounds i).2.1, (bounds i).2.2.1, (bounds i).2.2.2.1⟩)
    (fun i p hp => (frame i p hp).trans (scratch i p)) k (fun i => by
      simpa using (bounds i).2.2.2.2)
  rcases phase with ⟨ht, rfl⟩ | ⟨ht, next⟩
  · exact ⟨k, y, d, run, by omega, by omega, reset, hh, by omega⟩
  · exact ⟨k, y, 1+d, run, by omega, by omega,
      .cons (settle_step m base fixed origin l r w y next) reset, hh, by omega⟩

private theorem settle_positions (m : Rule A Q I)
    (fixed : I → ℤ → F) (origin lo hi : I → ℤ)
    (w : Config (Cell A F) (Frontier.Control Q I) I) (y : Config A Q I)
    (h : advance (Frontier.rule m) w = some (Frontier.config fixed origin lo hi y)) :
    ∀ i, (w.tape i).pos = (y.tape i).pos := by
  obtain ⟨q, tp⟩ := w
  cases q with
  | inl q =>
    unfold advance at h
    cases hm : m q (fun i => ((tp i).view 0).val) with
    | none => simp [Frontier.rule, hm] at h
    | some z => simp [Frontier.rule, Frontier.config, hm] at h
  | inr pending =>
    simp only [advance, Frontier.rule, Option.map_some, Frontier.config,
      Option.some.injEq, Config.mk.injEq] at h
    intro i
    simpa [Tape.apply, Move.shift, Frontier.tape] using
      congrArg (fun f : I → Tape (Cell A F) => (f i).pos) h.2

/-- Every head in every rollback prefix stays inside the fences on the
source interpreter. This applies at a timeout after either physical phase,
and the bound is independent of the attempt's duration. -/
theorem timeout_prefix_restore [Fintype I] (m : Rule A Q I) (base : F → A)
    (fixed : I → ℤ → F) (origin L R : I → ℤ) (x : Config A Q I)
    (head : ∀ i, (x.tape i).pos = origin i)
    (fits : ∀ {j z}, Trace (advance m) x j z → ∀ i, L i ≤ (z.tape i).pos ∧ (z.tape i).pos ≤ R i)
    {t : ℕ} {w : Config (Cell A F) (Frontier.Control Q I) I}
    (physical : Trace (advance (Frontier.rule m)) (Frontier.config fixed origin origin origin x) t w)
    {j : ℕ} {c : Config (Cell A F) (Control Q I) I}
    (initialTrace : Trace (advance (restoringRule m base)) (entry w) j c) :
    ∀ i, L i ≤ (c.tape i).pos ∧ (c.tape i).pos ≤ R i := by
  obtain ⟨k, y, l, r, _, bounds, _, cover, phase⟩ :=
    Frontier.settle_timeout_cover m fixed origin origin origin x (by simp [head]) physical
  have outer := cover L R (by simpa [head] using fits (.nil x)) fits
  have inner := fun i => And.intro (bounds i).1 (And.intro (bounds i).2.1
    (And.intro (bounds i).2.2.1 (bounds i).2.2.2.1))
  have extend {z : Config (Cell A F) (Control Q I) I}
      (h : ∀ i, l i ≤ (z.tape i).pos ∧ (z.tape i).pos ≤ r i) :
      ∀ i, L i ≤ (z.tape i).pos ∧ (z.tape i).pos ≤ R i :=
    fun i => ⟨(outer i).1.trans (h i).1, (h i).2.trans (outer i).2⟩
  rcases phase with ⟨_, rfl⟩ | ⟨_, hs⟩
  · exact extend (from_settled_prefix_restore m base fixed origin l r y inner initialTrace)
  · generalize he : entry w = start at initialTrace
    cases initialTrace with
    | nil =>
      subst_vars
      apply extend
      intro i
      change l i ≤ (w.tape i).pos ∧ (w.tape i).pos ≤ r i
      rw [settle_positions m fixed origin l r w y hs i]
      exact ⟨(bounds i).2.2.1, (bounds i).2.2.2.1⟩
    | cons step tail =>
      subst_vars
      rw [settle_step m base fixed origin l r w y hs] at step
      cases step
      exact extend (from_settled_prefix_restore m base fixed origin l r y inner tail)

end Uniform.Rollback

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterFencedRollback
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing immutable restart data and rolling back fenced attempts

During preparation each ordinary write sets both copies of a symbol. A final
stationary transition marks all origins. No snapshot of the initialized tapes
is taken between attempts. The candidate reads and writes one copy during
execution; the rollback rule restores it from the other copy.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Rollback

open IntegerMultiplication TM Reset

variable {A Q U I : Type}

/-- The preparation starts on genuinely loaded tapes in the new alphabet,
and the same marked tape contents are present after every complete rollback. -/
theorem restored_tapes (x : Config A Q I) :
    (restored (Q := Q) id (snapshot x) (origins x)).tape = (prepared x).tape := by
  funext i
  exact (Frontier.tape_eq_reset _ _ _ _ _).symm

end Uniform.Rollback

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterSpace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.instDecidableWithinOfFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Frontier.halt_iff _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.Fence.aborted_halts _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Uniform.FenceInit.tapeAt_read _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From distinct visited cells to fences for repeated attempts

Unit head movements force every intermediate address between the start and
current position to have been visited. A cardinal space bound thus gives fixed
intervals about the initial heads even when the individual visited sets differ
between attempts or input values.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform

open IntegerMultiplication TM

variable {A Q I : Type}

/-- No execution prefix extends beyond a halting execution. -/
theorem before_halt {X : Type} {f : X → Option X} {x y z : X} {k t : ℕ}
    (run : Trace f x t y) (halt : f y = none) (sub : Trace f x k z) : k ≤ t := by
  induction run generalizing k z with
  | nil =>
    cases sub with
    | nil => rfl
    | cons hs => simp [halt] at hs
  | @cons x u y n step _ ih =>
    cases sub with
    | nil => exact Nat.zero_le _
    | @cons _ v _ j hs rest =>
      obtain rfl : v = u := Option.some.inj (hs.symm.trans step)
      exact Nat.add_le_add_left (ih halt rest) 1

/-- A unit head visits every address between its initial and final positions. -/
theorem crosses {m : Rule A Q I} {x y : Config A Q I} {t : ℕ}
    (run : Trace (advance m) x t y) (i : I) (p : ℤ)
    (left : min (x.tape i).pos (y.tape i).pos ≤ p)
    (right : p ≤ max (x.tape i).pos (y.tape i).pos) :
    ∃ j ≤ t, ∃ z, Trace (advance m) x j z ∧ (z.tape i).pos = p := by
  induction run with
  | nil x => exact ⟨0, le_rfl, x, .nil _, by simpa using le_antisymm left right⟩
  | @cons x u y n step _ ih =>
    by_cases he : (x.tape i).pos = p
    · exact ⟨0,Nat.zero_le _,x,.nil _,he⟩
    · have hd := head_excursion (Trace.single step) i
      simp only [Nat.cast_one] at hd
      obtain ⟨k,hk,z,sub,hp⟩ := ih (by omega) (by omega)
      exact ⟨1+k,by omega,z,.cons step sub,hp⟩

/-- If at most `space` cells were visited, then each individual tape head
is always within that distance of its initial position. -/
theorem radius_of_visits {m : Rule A Q I} {x y : Config A Q I} {t k space : ℕ}
    (budget : VisitsAtMost m x t space) (hk : k ≤ t) (run : Trace (advance m) x k y) (i : I) :
    (x.tape i).pos - space ≤ (y.tape i).pos ∧ (y.tape i).pos ≤ (x.tape i).pos + space := by
  classical
  obtain ⟨v,hv,cover⟩ := budget
  let a := (x.tape i).pos
  let b := (y.tape i).pos
  let e := Function.Embedding.sectR i ℤ
  have hsub : (Finset.Icc (min a b) (max a b)).map e ⊆ v := by
    intro z hz
    obtain ⟨p,hp,hpz⟩ := Finset.mem_map.mp hz
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hp
    obtain ⟨j,hj,c,hc,hpos⟩ := crosses run i p hlo hhi
    subst z
    exact hpos ▸ cover j (hj.trans hk) c hc i
  have hc := (Finset.card_le_card hsub).trans hv
  rw [Finset.card_map, Int.card_Icc] at hc
  change a - space ≤ b ∧ b ≤ a + space
  omega

private theorem frame {m : Rule A Q I} {x y : Config A Q I} {t : ℕ}
    (run : Trace (advance m) x t y) (i : I) (p : ℤ)
    (outside : ∀ {j c}, j ≤ t → Trace (advance m) x j c → p ≠ (c.tape i).pos) :
    (y.tape i).absolute p = (x.tape i).absolute p := by
  induction run with
  | nil => rfl
  | @cons x u y n step _ ih =>
    rw [ih (fun hj hs => outside (by omega) (.cons step hs))]
    have hne := outside (Nat.zero_le _) (.nil x)
    unfold advance at step
    cases hop : m x.pc (fun z => (x.tape z).view 0) with
    | none => simp [hop] at step
    | some data =>
      obtain ⟨q,o⟩ := data
      simp only [hop, Option.map_some, Option.some.injEq] at step
      subst u
      exact (Tape.absolute_apply _ _ _).trans (ite_eq_right hne)

/-- Every location whose symbol changed lies inside the radius supplied by the
physical space bound. This applies to written endpoint marks as well as payload. -/
theorem changed_in_radius {m : Rule A Q I} {x y : Config A Q I} {t space : ℕ}
    (budget : VisitsAtMost m x t space) (run : Trace (advance m) x t y) (i : I) (p : ℤ)
    (changed : (y.tape i).absolute p ≠ (x.tape i).absolute p) :
    (x.tape i).pos - space ≤ p ∧ p ≤ (x.tape i).pos + space := by
  by_contra not_mem
  apply changed
  apply frame run i p
  intro j c hj tr he
  exact not_mem (he ▸ radius_of_visits budget hj tr i)

/-- A changed symbol lies at most as many cells from the initial head as
there have been transitions. -/
theorem changed_in_time {m : Rule A Q I} {x y : Config A Q I} {t : ℕ}
    (run : Trace (advance m) x t y) (i : I) (p : ℤ)
    (changed : (y.tape i).absolute p ≠ (x.tape i).absolute p) :
    (x.tape i).pos - t ≤ p ∧ p ≤ (x.tape i).pos + t := by
  by_contra h
  apply changed
  apply frame run i p
  intro j c hj sub he
  have hh := head_excursion sub i
  omega

/-- A string of nonblank digits on an initially empty output has its last
digit within the clock radius. This charges final publication to the trial. -/
theorem literal_length {m : Rule A Q I} {x y : Config A Q I} {t : ℕ} (i : I)
    (run : Trace (advance m) x t y) (origin : (x.tape i).pos = 0)
    (blank : A) (bit : Bool → A) (nonblank : ∀ b, bit b ≠ blank)
    (init : (x.tape i).absolute = fun _ => blank) (z : List Bool)
    (out : whole blank (z.map bit) (y.tape i)) : z.length ≤ t+1 := by
  by_cases hz : z.length = 0
  · omega
  let j := z.length - 1
  have hj : j < z.length := by dsimp [j]; omega
  have he : (y.tape i).absolute (j:ℤ) = bit z[j] := by
    rw [show (y.tape i).absolute = _ from out]
    simp [Tape.absolute,Tape.loaded,List.getElem?_eq_getElem hj]
  have changed : (y.tape i).absolute (j:ℤ) ≠ (x.tape i).absolute j := by
    rw [he,init]
    exact nonblank _
  have H := (changed_in_time run i _ changed).2
  dsimp only [j] at H
  rw [origin] at H
  omega

end Uniform

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterRestart
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Returning from an unsuccessful physical attempt

The trial and its rollback run on the same heads. A halting control recognized
as a success retains the tentative output. At rejection or timeout, a physical
transition to the eraser restores the original contents and head positions of
all tapes. Only cells visited by this attempt are scanned.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Restart

open IntegerMultiplication TM

open Rollback (snapshot origins)

variable {A Q I : Type}

private theorem stay {D : Type} (t : Tape D) : t.apply (t.view 0, Move.stay) = t := by
  cases t with
  | mk p f =>
    simp [Tape.apply, Move.shift]
    funext k
    split <;> simp_all

private theorem active_step [Fintype I] (m : Rule A Q I) (ok : Q → Bool)
    (x : Config (Reset.Cell A A) (Frontier.Control Q I) I) :
    advance (rule m ok) (active x) =
      match advance (Frontier.rule m) x with
      | some y => some (active y)
      | none => if accepted ok x.pc then none else some (cleaning (Rollback.entry x)) := by
  cases hs : Frontier.rule m x.pc (fun i => (x.tape i).view 0) with
  | none =>
    cases ho : accepted ok x.pc <;>
      simp [advance, rule, active, hs, cleaning, stay, ho]
    exact ⟨rfl,rfl⟩
  | some z =>
    obtain ⟨q,o⟩ := z
    simp [active, advance, rule, hs]

private theorem cleaning_step [Fintype I] (m : Rule A Q I) (ok : Q → Bool)
    (x : Config (Reset.Cell A A) (Rollback.Control Q I) I) :
    advance (rule m ok) (cleaning x) = (advance (Rollback.restoringRule m id) x).map cleaning := by
  cases h : Rollback.restoringRule m id x.pc (fun i => (x.tape i).view 0) with
  | none => simp [advance, cleaning, rule, h]
  | some z => obtain ⟨q,o⟩ := z; simp [advance, cleaning, rule, h]

private theorem run_active [Fintype I] (m : Rule A Q I) (ok : Q → Bool)
    {x y : Config (Reset.Cell A A) (Frontier.Control Q I) I} {t : ℕ}
    (h : Trace (advance (Frontier.rule m)) x t y) :
    Trace (advance (rule m ok)) (active x) t (active y) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (by simp [active_step, hs]) ih

private theorem run_cleaning [Fintype I] (m : Rule A Q I) (ok : Q → Bool)
    {x y : Config (Reset.Cell A A) (Rollback.Control Q I) I} {t : ℕ}
    (h : Trace (advance (Rollback.restoringRule m id)) x t y) :
    Trace (advance (rule m ok)) (cleaning x) t (cleaning y) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (by simp [cleaning_step, hs]) ih

/-- A caller can restart with one finite-control change: after an unsuccessful
attempt even volatile data, scratch head locations, and the frontier markers
are identical to their values at entry. -/
theorem retry_tapes (x : Config A Q I) : (retry x).tape = (start x).tape :=
  Rollback.restored_tapes x

/-- The time bound covers simulated writes, frontier maintenance, dispatch
and restoration. A successful trial halts while its product is still present. -/
theorem finish [Fintype I] (m : Rule A Q I) (ok : Q → Bool)
    {x y : Config A Q I} {k : ℕ} (run : Trace (advance m) x k y) (stop : advance m y = none) :
    ∃ l r t w, (∀ i, l i ≤ (x.tape i).pos ∧ (x.tape i).pos ≤ r i ∧
      l i ≤ (y.tape i).pos ∧ (y.tape i).pos ≤ r i ∧ r i - l i ≤ (k : ℤ)) ∧
      t ≤ 5*k+4 ∧ Trace (advance (rule m ok)) (start x) t w ∧
      advance (rule m ok) w = none ∧
      w = if ok y.pc then active (Frontier.config (snapshot x) (origins x) l r y) else retry x := by
  obtain ⟨l,r,tr,interval⟩ := Frontier.simulate_trace m (snapshot x) (origins x) (origins x) (origins x) run
    (fun _ => ⟨le_rfl,le_rfl⟩)
  simp only [sub_self, zero_add] at interval
  let z := Frontier.config (snapshot x) (origins x) l r y
  have hz : advance (Frontier.rule m) z = none := (Frontier.halt_iff ..).2 stop
  have hr : Trace (advance (rule m ok)) (start x) (2*k) (active z) := run_active m ok tr
  cases hok : ok y.pc with
  | true =>
    exact ⟨l,r,2*k,active z,interval,by omega,hr,by rw [active_step, hz]; change (if ok y.pc then _ else _) = _; simp [hok],
      by simp [z]⟩
  | false =>
    obtain ⟨j,_,u,_,ht₁,ht₂,cleanup,hh,bound⟩ := Rollback.timeout_restore m id (snapshot x)
      (origins x) x (fun _ => rfl) (fun _ _ => rfl) tr
    have first : advance (rule m ok) (active z) = some (cleaning (Rollback.entry z)) := by
      rw [active_step, hz]
      change (if ok y.pc then _ else _) = _
      simp [hok]
    refine ⟨l,r,2*k+(1+u),retry x,interval,by omega,hr.trans (.cons first (run_cleaning m ok cleanup)),?_,?_⟩
    · exact (cleaning_step m ok _).trans (by simp [hh])
    · simp

private theorem invariant {D : Type} {f : D → Option D} (P : D → Prop)
    (next : ∀ {u v}, P u → f u = some v → P v) {u v : D} {k : ℕ}
    (h : Trace f u k v) (initial : P u) : P v := by
  induction h with
  | nil => exact initial
  | cons hs _ ih => exact ih (next initial hs)

/-- The combined dispatch, including rollback, never crosses a fence that
confines the underlying trial. -/
theorem stays_within [Fintype I] (m : Rule A Q I) (ok : Q → Bool) (x : Config A Q I)
    (lo hi : I → ℤ)
    (fits : ∀ {j z}, Trace (advance m) x j z → ∀ i, lo i ≤ (z.tape i).pos ∧ (z.tape i).pos ≤ hi i)
    {w : Config (Reset.Cell A A) (Control Q I) I} {t : ℕ}
    (run : Trace (advance (rule m ok)) (start x) t w) :
    ∀ i, lo i ≤ (w.tape i).pos ∧ (w.tape i).pos ≤ hi i := by
  let init := Frontier.config (snapshot x) (origins x) (origins x) (origins x) x
  let P (z : Config (Reset.Cell A A) (Control Q I) I) :=
    ∃ n u, Trace (advance (Frontier.rule m)) init n u ∧
      (z = active u ∨ ∃ d v, Trace (advance (Rollback.restoringRule m id)) (Rollback.entry u) d v ∧
        z = cleaning v)
  have hstart : P (start x) := ⟨0, init, .nil _, .inl rfl⟩
  have hp : P w := by
    refine invariant P ?_ run hstart
    rintro z w ⟨n,u,tr,rfl | ⟨d,v,cl,rfl⟩⟩ hs
    · rw [active_step] at hs
      cases hu : advance (Frontier.rule m) u with
      | some u' => exact ⟨_,u',tr.trans (.single hu),.inl (by simpa [hu] using hs.symm)⟩
      | none =>
        cases hok : accepted ok u.pc with
        | true => simp [hu, hok] at hs
        | false =>
          exact ⟨n,u,tr,.inr ⟨0,_,.nil _,by simpa [hu, hok] using hs.symm⟩⟩
    · rw [cleaning_step] at hs
      cases hv : advance (Rollback.restoringRule m id) v with
      | none => simp [hv] at hs
      | some v' =>
        exact ⟨n,u,tr,.inr ⟨_,v',cl.trans (.single hv),by simpa [hv] using hs.symm⟩⟩
  obtain ⟨n,u,tr,rfl | ⟨d,v,cl,rfl⟩⟩ := hp
  · exact Rollback.timeout_prefix_restore m id (snapshot x) (origins x) lo hi x
      (fun _ => rfl) fits tr (.nil _)
  · exact Rollback.timeout_prefix_restore m id (snapshot x) (origins x) lo hi x
      (fun _ => rfl) fits tr cl

/-- Even when only the cardinal space bound on the underlying halting trial
is known, rollback has a fixed linear-space allowance about the same heads. -/
theorem visits [Fintype I] (m : Rule A Q I) (ok : Q → Bool)
    {x y : Config A Q I} {t space : ℕ} (run : Trace (advance m) x t y)
    (halt : advance m y = none) (budget : VisitsAtMost m x t space) (k : ℕ) :
    VisitsAtMost (rule m ok) (start x) k (Fintype.card I * (2*space+1)) := by
  let lo i := (x.tape i).pos - space
  let hi i := (x.tape i).pos + space
  have h := visitsAtMost_of_tape_fences (m := rule m ok) (init := start x) (steps := k) lo hi
    (fun _ _ _ h => stays_within m ok x lo hi (fun sub i =>
      radius_of_visits budget (before_halt run halt sub) sub i) h)
  have len (i) : (hi i + 1 - lo i).toNat = 2*space+1 := by dsimp [hi,lo]; omega
  simpa [len] using h

/-- The endpoint markers in a successful return are within the space radius
of its own attempt. This bounds the final scans even when the lookup clock is
far longer than the input. -/
theorem endpoint_radius {m : Rule (Reset.Cell A A) (Control Q I) I}
    (x y : Config A Q I) (l r : I → ℤ) {t s : ℕ}
    (run : Trace (advance m) (start x) t (active (Frontier.config (snapshot x) (origins x) l r y)))
    (space : VisitsAtMost m (start x) t s) (i : I) :
    (x.tape i).pos-s ≤ l i ∧ r i ≤ (x.tape i).pos+s := by
  have key (p : ℤ) (h : p ≠ (x.tape i).pos →
      ((active (Frontier.config (snapshot x) (origins x) l r y)).tape i).absolute p ≠
        ((start x).tape i).absolute p) :
      (x.tape i).pos-s ≤ p ∧ p ≤ (x.tape i).pos+s := by
    by_cases he : p = (x.tape i).pos
    · omega
    · exact changed_in_radius space run i p (h he)
  refine ⟨(key (l i) ?_).1,(key (r i) ?_).2⟩
  · intro he h
    have z := congrArg Reset.Cell.leftEnd h
    simp [active, start, Frontier.config, Frontier.tape, Tape.absolute, origins] at z
    omega
  · intro he h
    have z := congrArg Reset.Cell.rightEnd h
    simp [active, start, Frontier.config, Frontier.tape, Tape.absolute, origins] at z
    omega

end Uniform.Restart

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterAttempt
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.SM.Action.instFinite _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A clocked and restartable physical attempt

One fixed transition function performs the guarded interpreter trial and its
physical rollback. On any unsuccessful trial the contents, heads and frontier
bits of every tape, including the clock tapes, return to their entry values.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Attempt

open IntegerMultiplication TM

variable {A Q I : Type}

private theorem clock_isSome (c : ScheduleClock.ClockConfiguration) :
    (advance ScheduleClock.PhysicalRule c).isSome = clockAlive c.pc := by
  obtain ⟨q,T⟩ := c
  cases q with
  | inr pend => rfl
  | inl q =>
    cases q <;> simp only [advance, SM.toTM, ScheduleClock.rule, clockAlive, Option.isSome_map]
    all_goals first | rfl | split <;> rfl

/-- Exact branch semantics, a bound for the entire physical execution, and
a bound on cells visited through all prefixes. Only a successful branch
leaves tentative output on the working tapes. -/
theorem run [Fintype I] (m : Rule A Q I) (blank : A) (lo hi : I → ℤ) (x : Config A Q I)
    (hx : Fence.within lo hi x) (e : List Bool) (T : Bool → Tape (Option Bool))
    (hf : SM.faithful (ScheduleClock.cfg .initialize_ [] e).stack T) :
    let src := entry lo hi x T
    let B := Schedule.tryFor (tapeTick (Fence.guard m) (fun q => !q.1))
      (2^e.length) (Fence.marked lo hi false x)
    let space := (∑ i : I, (hi i+1-lo i).toNat) + 2*(e.length+3)
    ∃ t ≤ 10*(e.length+1+6*2^e.length)+4, ∃ w,
      Trace (advance (rule blank m)) (Restart.start src) t w ∧
      advance (rule blank m) w = none ∧
      VisitsAtMost (rule blank m) (Restart.start src) t
        (Fintype.card (I ⊕ Bool) * (2*space+1)) ∧
      ((B = none ∧ w = Restart.retry src) ∨
        ∃ y c l r, B = some y ∧
          w = Restart.active (Frontier.config (Rollback.snapshot src) (Rollback.origins src) l r
            (Timed.pack y c)) ∧
          ∀ i, l i ≤ (src.tape i).pos ∧ (src.tape i).pos ≤ r i ∧
            l i ≤ ((Timed.pack y c).tape i).pos ∧ ((Timed.pack y c).tape i).pos ≤ r i ∧
            r i - l i ≤ ((2*(e.length+1+6*2^e.length) : ℕ) : ℤ)) := by
  obtain ⟨k,kbound,y,c,hist,done,out,space⟩ := Budget.run m blank lo hi x hx e T hf
  obtain ⟨l,r,t,w,interval,ht,physical,halt,whereAt⟩ :=
    Restart.finish (Budget.controller blank m) accept hist done
  refine ⟨t,by omega,w,physical,halt,Restart.visits (Budget.controller blank m) accept hist done space t,?_⟩
  have ok : Timed.answer ScheduleClock.PhysicalRule (fun q : Bool × Q => !q.1) y c =
      if accept (Timed.pack y c).pc then some y else none := by
    simp only [Timed.answer, Timed.pack, accept, clock_isSome]
    rfl
  rw [ok] at out
  cases h : accept (Timed.pack y c).pc with
  | false =>
    exact .inl ⟨by simpa only [h, Bool.false_eq_true, ite_false, if_false] using out.symm,
      by simpa only [entry,h,Bool.false_eq_true,ite_false, if_false] using whereAt⟩
  | true =>
    refine .inr ⟨y,c,l,r,by simpa only [h, ite_true, if_true] using out.symm,
      by simpa only [entry,h,ite_true, if_true] using whereAt,?_⟩
    intro i
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := interval i
    exact ⟨h₁,h₂,h₃,h₄,h₅.trans (by exact_mod_cast kbound)⟩

end Uniform.Attempt

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterCopy
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Copying the successful tentative product to the literal output tape

The source has frontier and origin marks. Its head first finds the left frontier,
then the original zero position. From there both heads move to the right once per
decoded product bit. Other work tapes stay still. The dedicated output tape
starts blank and ends with the exact bit string at addresses starting at zero.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Copy

open IntegerMultiplication TM

variable {A I : Type} [DecidableEq I]

private theorem stay (t : Tape A) : t.apply (t.view 0, Move.stay) = t := by
  cases t with
  | mk p f =>
    simp [Tape.apply, Move.shift]
    funext k
    split <;> simp_all

section
variable (src : I) (other : I → Tape A) (left origin : A → Bool)
    (decode : A → Option Bool) (bit : Bool → A) (f : ℤ → A)

private theorem step {q q' : Phase} {p h : ℤ} {g : ℤ → A} (v : A) (d o : Move)
    (expected : ∀ heads : Option I → A, heads (some src) = f p → heads none = g h →
      rule src left origin decode bit q heads = some (q', ops src heads v d o)) :
    advance (rule src left origin decode bit) (config src other q p h f g) =
      some (config src other q' (p+d.shift) (h+o.shift) f (Function.update g h v)) := by
  let old := config src other q p h f g
  let heads := fun i => (old.tape i).view 0
  have hr : heads (some src) = f p := by simp [heads, old, config, Reset.atHead]
  have ho : heads none = g h := by simp [heads, old, config, Reset.atHead]
  change (rule src left origin decode bit q heads).map _ = _
  rw [expected _ hr ho]
  simp only [Option.map_some, Option.some.injEq]
  congr 1
  funext i
  cases i with
  | none => exact Reset.atHead_apply h g v o
  | some i =>
    by_cases he : i = src
    · subst i
      simpa [config, ops, hr, Function.update_eq_self] using Reset.atHead_apply p f (f p) d
    · simp [config, ops, he, heads, old, stay]

private theorem move {q q' : Phase} {p h : ℤ} {g : ℤ → A} (d : Move)
    (expected : ∀ heads : Option I → A, heads (some src) = f p →
      rule src left origin decode bit q heads = some (q', ops src heads (heads none) d .stay)) :
    advance (rule src left origin decode bit) (config src other q p h f g) =
      some (config src other q' (p+d.shift) h f g) := by
  have unchanged : Function.update g h (g h) = g := by
    funext i
    by_cases he : i = h <;> simp [Function.update,he]
  calc
    _ = _ := step src other left origin decode bit f (g h) d .stay (fun hs hin hout => hout ▸ expected hs hin)
    _ = _ := by
      change some (config src other q' (p+d.shift) (h+0) f (Function.update g h (g h))) = _
      rw [add_zero, unchanged]

private theorem seek (l : ℤ) (k : ℕ) (g : ℤ → A)
    (mark : ∀ i, left (f i) = decide (i = l)) :
    Trace (advance (rule src left origin decode bit)) (config src other .seek (l+k) 0 f g) (k+1)
      (config src other .rewind l 0 f g) := by
  induction k with
  | zero =>
    simpa [Move.shift] using Trace.single
      (move src other left origin decode bit f (p := l) (h := 0) (g := g)
        (q := .seek) (q' := .rewind) .stay (by intro r hread; simp [rule,hread,mark]))
  | succ k ih =>
    have h := move src other left origin decode bit f (p := l+(k+1:ℕ)) (h := 0) (g := g)
      (q := .seek) (q' := .seek) .left (by intro r hread; simp [rule,hread,mark]; omega)
    have he : l+(k+1:ℕ) + Move.left.shift = l+k := by simp [Move.shift]; omega
    simpa only [Nat.add_comm 1] using Trace.cons (by simpa only [he] using h) ih

private theorem rewind (k : ℕ) (g : ℤ → A)
    (mark : ∀ i, origin (f i) = decide (i = 0)) :
    Trace (advance (rule src left origin decode bit)) (config src other .rewind (-(k:ℤ)) 0 f g) (k+1)
      (config src other .copy 0 0 f g) := by
  induction k with
  | zero =>
    simpa [Move.shift] using Trace.single
      (move src other left origin decode bit f (p := 0) (h := 0) (g := g)
        (q := .rewind) (q' := .copy) .stay (by intro r hread; simp [rule,hread,mark]))
  | succ k ih =>
    have h := move src other left origin decode bit f (p := -((k+1:ℕ):ℤ)) (h := 0) (g := g)
      (q := .rewind) (q' := .rewind) .right (by intro r hread; simp [rule,hread,mark]; omega)
    have he : -((k+1:ℕ):ℤ) + Move.right.shift = -(k:ℤ) := by simp [Move.shift]
    simpa only [Nat.add_comm 1] using Trace.cons (by simpa only [he] using h) ih

end

theorem written_zero (blank : A) (bit : Bool → A) (z : List Bool) :
    written blank bit z 0 = fun _ => blank := by
  funext p
  cases p <;> simp [written, rendering, Tape.absolute, Tape.loaded]

theorem written_succ (blank : A) (bit : Bool → A) (z : List Bool) (k : ℕ) (hk : k < z.length) :
    Function.update (written blank bit z k) (k:ℤ) (bit z[k]) = written blank bit z (k+1) := by
  funext p
  by_cases he : p = k
  · subst p
    simp [written, rendering, Tape.absolute, Tape.loaded, Function.update, List.getElem?_eq_getElem hk]
  · by_cases hl : p < k
    · simp [written, Function.update, he, hl, show p ≤ (k : ℤ) by omega]
    · simp [written, Function.update, he, hl, show ¬p ≤ (k : ℤ) by omega]

theorem written_all (blank : A) (bit : Bool → A) (z : List Bool) :
    written blank bit z z.length = rendering blank bit z := by
  funext p
  by_cases hl : p < z.length
  · simp [written,hl]
  · have hp := (Nat.cast_nonneg z.length : (0:ℤ) ≤ z.length)
    lift p to ℕ using (by omega)
    simp [written, hl, rendering, Tape.absolute, Tape.loaded,
      List.getElem?_eq_none (by omega : z.length ≤ p)]

private theorem writes (src : I) (other : I → Tape A) (left origin : A → Bool)
    (decode : A → Option Bool) (blank : A) (bit : Bool → A) (z : List Bool)
    (f : ℤ → A) (read : ∀ j : ℕ, decode (f j) = z[j]?) :
    ∀ k ≤ z.length, Trace (advance (rule src left origin decode bit))
      (config src other .copy 0 0 f (fun _ => blank)) k
      (config src other .copy k k f (written blank bit z k)) := by
  intro k hk
  induction k with
  | zero => simpa only [written_zero, Nat.cast_zero] using
      Trace.nil (step := advance (rule src left origin decode bit)) (config src other .copy 0 0 f (fun _ => blank))
  | succ k ih =>
    have hl : k < z.length := by omega
    have hs := step src other left origin decode bit f (p := k) (h := k) (g := written blank bit z k)
      (q := .copy) (q' := .copy) (bit z[k]) .right .right
      (by intro r hr _; simp only [rule,hr,read,List.getElem?_eq_getElem hl,Option.map_some])
    exact (ih (by omega)).trans (.single (by simpa [Move.shift, written_succ blank bit z k hl] using hs))

theorem run (src : I) (other : I → Tape A) (left origin : A → Bool) (decode : A → Option Bool)
    (blank : A) (bit : Bool → A) (z : List Bool) (f : ℤ → A) (l p : ℤ)
    (left_mark : ∀ i, left (f i) = decide (i = l))
    (origin_mark : ∀ i, origin (f i) = decide (i = 0))
    (hl : l ≤ p) (hz : l ≤ 0) (read : ∀ j : ℕ, decode (f j) = z[j]?) :
    let stop := config src other .copy z.length z.length f (rendering blank bit z)
    let t := (p-l).toNat+(-l).toNat+z.length+2
    Trace (advance (rule src left origin decode bit)) (config src other .seek p 0 f (fun _ => blank)) t stop ∧
      advance (rule src left origin decode bit) stop = none ∧
      whole blank (z.map bit) (stop.tape none) := by
  have h₁ := seek src other left origin decode bit f l (p-l).toNat (fun _ => blank) left_mark
  have h₂ := rewind src other left origin decode bit f (-l).toNat (fun _ => blank) origin_mark
  have h₃ := writes src other left origin decode blank bit z f read z.length le_rfl
  rw [show l+((p-l).toNat : ℤ)=p by omega] at h₁
  rw [show -((-l).toNat : ℤ)=l by omega] at h₂
  rw [written_all] at h₃
  refine ⟨?_, ?_, ?_⟩
  · convert (h₁.trans h₂).trans h₃ using 1 <;> first | (with_reducible_and_instances rfl) | (omega)
  · simp [advance, rule, config, Reset.atHead, read]
  · funext i
    simp [Tape.absolute, Reset.atHead, config, rendering, Tape.loaded]

private theorem literal_read {D : Type} (blank : D) (bit : Bool → D) (decode : D → Option Bool)
    (t : Tape D) (z : List Bool) (output : whole blank (z.map bit) t)
    (db : decode blank = none) (di : ∀ b, decode (bit b) = some b) (j : ℕ) :
    decode (t.absolute j) = z[j]? := by
  rw [show t.absolute = (Tape.loaded blank (z.map bit)).absolute from output]
  simp only [Tape.absolute, Tape.loaded, sub_zero, List.getElem?_map]
  cases e : z[j]? <;> simp [db,di]

/-- Specialization at the successful frontier-marked configuration. The copied
bits can use any literal alphabet embedding, including the same embedding that
encoded the original input. The frontier width bounds all extra rewind time. -/
theorem release_of_decode {D F Q : Type} (src : I) (fixed : I → ℤ → F) (orig lo hi : I → ℤ)
    (x : Config D Q I) (z : List Bool)
    (decode : D → Option Bool) (blank : Reset.Cell D F) (bit : Bool → Reset.Cell D F)
    (read : ∀ j : ℕ, decode ((x.tape src).absolute j) = z[j]?)
    (start_zero : orig src = 0) (pos_lo : lo src ≤ (x.tape src).pos)
    (pos_hi : (x.tape src).pos ≤ hi src) (zero_lo : lo src ≤ 0) (zero_hi : 0 ≤ hi src) :
    let old := Frontier.config fixed orig lo hi x
    let m := rule src Reset.Cell.leftEnd Reset.Cell.origin (fun v => decode v.val) bit
    let t := ((x.tape src).pos-lo src).toNat+(-(lo src)).toNat+z.length+2
    ∃ w, Trace (advance m) (beginCopy blank old.tape) t w ∧ advance m w = none ∧
      whole blank (z.map bit) (w.tape none) ∧ t ≤ 2*(hi src-lo src).toNat+z.length+2 := by
  let old := Frontier.config fixed orig lo hi x
  let f := Reset.marked (lo src) (hi src) 0 (x.tape src).absolute (fixed src)
  have ready : beginCopy blank old.tape =
      config src old.tape .seek (x.tape src).pos 0 f (fun _ => blank) := by
    unfold beginCopy config
    congr 1
    funext i
    cases i with
    | none =>
      simp only [Tape.loaded,Reset.atHead,Tape.mk.injEq,true_and]
      funext j
      cases j <;> simp
    | some i =>
      by_cases he : i = src
      · subst i
        simp only [ite_true, if_true]
        change Frontier.tape (fixed src) (orig src) (lo src) (hi src) (x.tape src) = _
        rw [Frontier.tape_eq_reset, start_zero]
      · simp [he]
  obtain ⟨hist,halt,full⟩ := run src old.tape Reset.Cell.leftEnd Reset.Cell.origin
    (fun v => decode v.val) blank bit z f (lo src) (x.tape src).pos (fun _ => rfl) (fun _ => rfl)
    pos_lo zero_lo read
  exact ⟨_,ready ▸ hist,halt,full,by omega⟩

/-- On the successful branch of the guarded clocked trial all three encodings
(work/clock, tape fences, and frontier) decode to the literal output bits. -/
theorem release_clocked {D Q : Type} (src : I) (fixed : (I ⊕ Bool) → ℤ → (Fence.Symbol D ⊕ Option Bool))
    (orig left right : (I ⊕ Bool) → ℤ) (lo hi : I → ℤ)
    (x : Config D Q I) (c : ScheduleClock.ClockConfiguration) (z : List Bool)
    (rawBlank : D) (rawBit : Bool → D) (decode : D → Option Bool)
    (blank : Reset.Cell (Fence.Symbol D ⊕ Option Bool) (Fence.Symbol D ⊕ Option Bool))
    (bit : Bool → Reset.Cell (Fence.Symbol D ⊕ Option Bool) (Fence.Symbol D ⊕ Option Bool))
    (db : decode rawBlank = none) (di : ∀ b, decode (rawBit b) = some b)
    (output : whole rawBlank (z.map rawBit) (x.tape src)) (start_zero : orig (.inl src) = 0)
    (left_pos : left (.inl src) ≤ (x.tape src).pos) (right_pos : (x.tape src).pos ≤ right (.inl src))
    (left_zero : left (.inl src) ≤ 0) (right_zero : 0 ≤ right (.inl src)) :
    let old := Frontier.config fixed orig left right (Timed.pack (Fence.marked lo hi false x) c)
    let m := rule (.inl src) Reset.Cell.leftEnd Reset.Cell.origin (fun v => readWork decode v.val) bit
    let t := ((x.tape src).pos-left (.inl src)).toNat+(-left (.inl src)).toNat+z.length+2
    ∃ w, Trace (advance m) (beginCopy blank old.tape) t w ∧ advance m w = none ∧
      whole blank (z.map bit) (w.tape none) ∧
      t ≤ 2*(right (.inl src)-left (.inl src)).toNat+z.length+2 := by
  refine release_of_decode (I := I ⊕ Bool) (Sum.inl src) fixed orig left right (Timed.pack (Fence.marked lo hi false x) c)
    z (readWork decode) blank bit ?_ start_zero left_pos right_pos left_zero right_zero
  intro j
  change decode ((x.tape src).absolute j) = _
  exact literal_read rawBlank rawBit decode (x.tape src) z output db di j

end Uniform.Copy

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterRelease
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.CommonAlphabet.Align.side_step _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical dispatch from a completed attempt to the output tape

A separate output tape is stationary until a trial reports success. On success
a charged transition selects the three-state copy table. A rejected trial halts
with exactly the tapes required for the next slot.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.Release

open IntegerMultiplication TM

variable {A Q I : Type}

private theorem stay (t : Tape A) : t.apply (t.view 0,.stay) = t := by
  cases t with
  | mk p f =>
    simp [Tape.apply,Move.shift]
    funext k
    split <;> simp_all

private theorem active_step (m : Rule A Q I) (ok : Q → Bool) (out : Rule A Copy.Phase (Option I))
    (blank : A) (x : Config A Q I) :
    advance (rule m ok out) (active blank x) =
      match advance m x with
      | some y => some (active blank y)
      | none => if ok x.pc then some (copying (Copy.beginCopy blank x.tape)) else none := by
  cases h : m x.pc (fun i => (x.tape i).view 0) with
  | none =>
    cases ho : ok x.pc <;> simp [advance, rule, active, Copy.beginCopy, h, ho, copying, stay]
  | some v =>
    obtain ⟨q,o⟩ := v
    simp [advance, rule, active, Copy.beginCopy, h]
    funext i
    cases i with
    | none => exact stay _
    | some => rfl

private theorem copying_step (m : Rule A Q I) (ok : Q → Bool) (out : Rule A Copy.Phase (Option I))
    (x : Config A Copy.Phase (Option I)) :
    advance (rule m ok out) (copying x) = (advance out x).map copying := by
  cases h : out x.pc (fun i => (x.tape i).view 0) with
  | none => simp [advance, rule, copying, h]
  | some z => obtain ⟨q,o⟩ := z; simp [advance, rule, copying, h]

private theorem run_trial (m : Rule A Q I) (ok : Q → Bool) (out : Rule A Copy.Phase (Option I))
    (blank : A) {x y : Config A Q I} {k : ℕ} (h : Trace (advance m) x k y) :
    Trace (advance (rule m ok out)) (active blank x) k (active blank y) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (by simp [active_step,hs]) ih

private theorem run_copy (m : Rule A Q I) (ok : Q → Bool) (out : Rule A Copy.Phase (Option I))
    {x y : Config A Copy.Phase (Option I)} {k : ℕ} (h : Trace (advance out) x k y) :
    Trace (advance (rule m ok out)) (copying x) k (copying y) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (by simp [copying_step,hs]) ih

theorem rejected (m : Rule A Q I) (ok : Q → Bool) (out : Rule A Copy.Phase (Option I))
    (blank : A) {x y : Config A Q I} {t : ℕ} (h : Trace (advance m) x t y)
    (halt : advance m y = none) (flag : ok y.pc = false) :
    Trace (advance (rule m ok out)) (active blank x) t (active blank y) ∧
      advance (rule m ok out) (active blank y) = none :=
  ⟨run_trial m ok out blank h, by simp [active_step, halt, flag]⟩

theorem accepted (m : Rule A Q I) (ok : Q → Bool) (out : Rule A Copy.Phase (Option I))
    (blank : A) {x y : Config A Q I} {t s : ℕ} (h : Trace (advance m) x t y)
    (halt : advance m y = none) (flag : ok y.pc = true)
    {w : Config A Copy.Phase (Option I)} (copy : Trace (advance out) (Copy.beginCopy blank y.tape) s w)
    (done : advance out w = none) :
    Trace (advance (rule m ok out)) (active blank x) (t+(1+s)) (copying w) ∧
      advance (rule m ok out) (copying w) = none :=
  ⟨(run_trial m ok out blank h).trans (.cons (by simp [active_step, halt, flag]) (run_copy m ok out copy)),
    by simp [copying_step, done]⟩

/-- Along the running trial the output tape only visits its starting cell. -/
theorem work_space (m : Rule A Q I) (ok : Q → Bool) (out : Rule A Copy.Phase (Option I))
    (blank : A) {x y : Config A Q I} {t s : ℕ} (h : Trace (advance m) x t y)
    (hs : VisitsAtMost m x t s) : VisitsAtMost (rule m ok out) (active blank x) t (s+1) := by
  classical
  obtain ⟨cells,cap,cover⟩ := hs
  let embed : (I × ℤ) ↪ (Option I × ℤ) :=
    ⟨fun a => (some a.1,a.2), fun a b h => by cases a; cases b; simpa using h⟩
  refine ⟨insert (none,0) (cells.map embed), (Finset.card_insert_le ..).trans ?_, ?_⟩
  · simpa using Nat.add_le_add_right cap 1
  · intro u hu c tr i
    obtain ⟨z,pre,_⟩ := trace_split h hu
    obtain rfl := trace_endpoint_unique tr (run_trial m ok out blank pre)
    cases i with
    | none => exact Finset.mem_insert_self _ _
    | some i =>
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, cover u hu z pre i, rfl⟩)

private theorem append_space {D P J : Type} {w : Rule D P J}
    {x y : Config D P J} {t n s d : ℕ} (h : Trace (advance w) x t y)
    (pre : VisitsAtMost w x t s) (post : VisitsAtMost w y n d) :
    VisitsAtMost w x (t+n) (s+d) := by
  classical
  obtain ⟨left,capL,L⟩ := pre
  obtain ⟨right,capR,R⟩ := post
  refine ⟨left ∪ right,(Finset.card_union_le ..).trans (Nat.add_le_add capL capR),?_⟩
  intro u hu z run i
  by_cases early : u ≤ t
  · exact Finset.mem_union_left _ (L u early z run i)
  · obtain ⟨w',first,rest⟩ := trace_split run (k := t) (by omega)
    obtain rfl := trace_endpoint_unique h first
    exact Finset.mem_union_right _ (R _ (by omega) z rest i)

private theorem time_space {D P J : Type} [Fintype J] (w : Rule D P J)
    (x : Config D P J) (d : ℕ) :
    VisitsAtMost w x d (Fintype.card J*(2*d+1)) := by
  let lo j := (x.tape j).pos - d
  let hi j := (x.tape j).pos + d
  have h := visitsAtMost_of_tape_fences (m := w) (init := x) (steps := d) lo hi (by
    intro u hu z run i
    have hh := head_excursion run i
    dsimp [lo,hi]
    omega)
  have len (j) : (hi j+1-lo j).toNat = 2*d+1 := by dsimp [lo,hi]; omega
  simpa [len] using h

/-- Bound the running trial by its own visited set. Only the linear-time final
dispatch and copy are charged by their elapsed time in the space estimate. -/
theorem with_copy_space [Fintype I]
    (m : Rule A Q I) (ok : Q → Bool) (out : Rule A Copy.Phase (Option I))
    (blank : A) {x y : Config A Q I} {t s : ℕ} (h : Trace (advance m) x t y)
    (hs : VisitsAtMost m x t s) (d : ℕ) :
    VisitsAtMost (rule m ok out) (active blank x) (t+d)
      (s+1+Fintype.card (Option I)*(2*d+1)) :=
  append_space (run_trial m ok out blank h) (work_space m ok out blank h hs) (time_space _ _ d)

end Uniform.Release

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleInterpreterOutput
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkGuard.data_markedTape _root_.OAI.Computability.NearSquareRoot.Generator.StackRows.pc_size _root_.OAI.Computability.NearSquareRoot.RoundExpose.word_at_zero _root_.OAI.Computability.NearSquareRoot.StagingCopy.done_halts _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_head _root_.OAI.Computability.NearSquareRoot.StagingCopy.zip_left_blank _root_.OAI.Computability.NearSquareRoot.StagingReset.markedTape_absolute _root_.OAI.Computability.NearSquareRoot.Uniform.InstallPass.layout_zero_tape _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_background _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_cursor _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.perm_output _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBlank.tape_refl _root_.OAI.Computability.NearSquareRoot.Uniform.SlotBoot.halt _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_bank _root_.OAI.Computability.NearSquareRoot.Uniform.SlotLift.mount_pc _root_.OAI.Computability.NearSquareRoot.Universal.Loader.ready_tapes _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_relabel _root_.OAI.Computability.NearSquareRoot.Universal.Reindex.inverse_rule _root_.OAI.Computability.NearSquareRoot.Universal.rowAddress_first _root_.OAI.Computability.NearSquareRoot.Universal.read_conf _root_.OAI.Computability.NearSquareRoot.Universal.tag_conf
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clocked attempt with physical product publication

All internal passes, the binary clock, rollback and the final literal output
copy execute in one transition table. The caller supplies a unary slot budget
and an already fenced trial. The space estimate for the final scan uses the
actual displacement of its frontier marks.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Uniform.PublishedAttempt

open IntegerMultiplication TM

variable {A Q I : Type} [Fintype I] [DecidableEq I]

theorem run (m : Rule A Q I) (rawBlank : A) (rawBit : Bool → A) (src : I)
    (lo hi : I → ℤ) (x : Config A Q I) (hx : Fence.within lo hi x)
    (origin : (x.tape src).pos = 0) (e : List Bool) (T : Bool → Tape (Option Bool))
    (hf : SM.faithful (ScheduleClock.cfg .initialize_ [] e).stack T)
    (decode : A → Option Bool) (empty : decode rawBlank = none) (digits : ∀ b, decode (rawBit b) = some b)
    (blank : Symbol A) (bit : Bool → Symbol A) (P : List Bool → Prop) (N : ℕ)
    (correct : ∀ {t y}, t < 2^e.length → Trace (advance m) x t y → advance m y = none →
      ∃ z : List Bool, z.length ≤ N ∧ P z ∧ whole rawBlank (z.map rawBit) (y.tape src)) :
    let init := Attempt.entry lo hi x T
    let start := Release.active blank (Restart.start init)
    let M := rule m rawBlank src decode bit
    let B := Schedule.tryFor (tapeTick (Fence.guard m) (fun q => !q.1)) (2^e.length) (Fence.marked lo hi false x)
    let clock := 2*(e.length+1+6*2^e.length)
    let space := Fintype.card (I ⊕ Bool) * (2*((∑ i : I, (hi i+1-lo i).toNat)+2*(e.length+3))+1)
    ∃ t ≤ 7*clock+N+7, ∃ w,
      Trace (advance M) start t w ∧ advance M w = none ∧
      VisitsAtMost M start t (space+1+Fintype.card (Option (I ⊕ Bool))*(8*space+2*N+7)) ∧
      ((B = none ∧ accepted w.pc = false ∧ w.tape = start.tape) ∨
        (B.isSome ∧ accepted w.pc = true ∧ ∃ z, P z ∧ whole blank (z.map bit) (w.tape none))) := by
  let init := Attempt.entry lo hi x T
  let trial := Attempt.rule rawBlank m
  let out := outputRule src decode bit
  let M := Release.rule trial finished out
  let cap := Fintype.card (I ⊕ Bool) * (2*((∑ i : I, (hi i+1-lo i).toNat)+2*(e.length+3))+1)
  obtain ⟨t,ht,w,hist,stop,space,rejected | success⟩ := Attempt.run m rawBlank lo hi x hx e T hf
  · obtain ⟨hb,rfl⟩ := rejected
    obtain ⟨run,halt⟩ := Release.rejected trial finished out blank hist stop rfl
    refine ⟨t,by omega,_,run,halt,?_,.inl ⟨hb,rfl,?_⟩⟩
    · obtain ⟨cells,hc,cover⟩ := Release.work_space trial finished out blank hist space
      exact ⟨cells,hc.trans (Nat.le_add_right ..),cover⟩
    · exact congrArg (fun s => (Copy.beginCopy blank s).tape) (Restart.retry_tapes init)
  · obtain ⟨ym,c,l,r,hb,rfl,range⟩ := success
    obtain ⟨j,hj,y,rfl,hraw,hstop⟩ := Fence.trial_sound m lo hi hx hb
    obtain ⟨z,hlen,hP,word⟩ := correct hj hraw hstop
    let idx : I ⊕ Bool := .inl src
    let y' := Timed.pack (Fence.marked lo hi false y) c
    let u := ((y.tape src).pos - l idx).toNat + (-l idx).toNat + z.length + 2
    have ho : Rollback.origins init idx = 0 := origin
    have bounds := range idx
    change l idx ≤ (x.tape src).pos ∧ (x.tape src).pos ≤ r idx ∧ l idx ≤ (y.tape src).pos ∧
      (y.tape src).pos ≤ r idx ∧ _ at bounds
    obtain ⟨hl₀,hr₀,hl,hr,width⟩ := bounds
    rw [origin] at hl₀ hr₀
    obtain ⟨endCopy,copy,done,product,time⟩ := Copy.release_clocked src (Rollback.snapshot init)
      (Rollback.origins init) l r lo hi y c z rawBlank rawBit decode blank bit empty digits word
      ho hl hr hl₀ hr₀
    change u ≤ 2*(r idx-l idx).toNat+z.length+2 at time
    obtain ⟨run,halt⟩ := Release.accepted trial finished out blank hist stop rfl copy done
    refine ⟨t+(1+u),by omega,_,run,halt,?_,.inr ⟨by rw [hb]; rfl,rfl,z,hP,product⟩⟩
    have bound := Restart.endpoint_radius init y' l r hist space idx
    change (x.tape src).pos - (cap : ℤ) ≤ l idx ∧ r idx ≤ (x.tape src).pos + (cap : ℤ) at bound
    have hu : 2*(1+u)+1 ≤ 8*cap+2*N+7 := by omega
    obtain ⟨cells,hc,cover⟩ := Release.with_copy_space trial finished out blank hist space (1+u)
    exact ⟨cells,hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hu) _),cover⟩

/-- If the tentative output tape starts empty, the entire slot (including
publication on success) costs an absolute constant times its budget. -/
theorem slot_q684_oai (m : Rule A Q I) (rawBlank : A) (rawBit : Bool → A) (src : I)
    (lo hi : I → ℤ) (x : Config A Q I) (hx : Fence.within lo hi x)
    (origin : (x.tape src).pos = 0) (e : List Bool) (T : Bool → Tape (Option Bool))
    (pristine : (x.tape src).absolute = fun _ => rawBlank)
    (hf : SM.faithful (ScheduleClock.cfg .initialize_ [] e).stack T)
    (decode : A → Option Bool) (empty : decode rawBlank = none) (digits : ∀ b, decode (rawBit b) = some b)
    (blank : Symbol A) (bit : Bool → Symbol A) (P : List Bool → Prop) (N : ℕ)
    (correct : ∀ {t y}, Trace (advance m) x t y → advance m y = none →
      ∃ z : List Bool, z.length ≤ N ∧ P z ∧ whole rawBlank (z.map rawBit) (y.tape src)) :
    let init := Attempt.entry lo hi x T
    let start := Release.active blank (Restart.start init)
    let M := rule m rawBlank src decode bit
    let B := Schedule.tryFor (tapeTick (Fence.guard m) (fun q => !q.1)) (2^e.length) (Fence.marked lo hi false x)
    let space := Fintype.card (I ⊕ Bool) * (2*((∑ i : I, (hi i+1-lo i).toNat)+2*(e.length+3))+1)
    ∃ t ≤ 106*2^e.length, ∃ w,
      Trace (advance M) start t w ∧ advance M w = none ∧
      VisitsAtMost M start t (space+1+Fintype.card (Option (I ⊕ Bool))*(8*space+2*N+7)) ∧
      ((B = none ∧ accepted w.pc = false ∧ w.tape = start.tape) ∨
        (B.isSome ∧ accepted w.pc = true ∧ ∃ z, P z ∧ whole blank (z.map bit) (w.tape none))) := by
  let B := 2^e.length
  have nonblank (b : Bool) : rawBit b ≠ rawBlank := by
    intro he
    have eq := congrArg decode he
    simp [empty,digits] at eq
  obtain ⟨t,ht,w,hist,halt,space,branch⟩ := run m rawBlank rawBit src lo hi x hx origin e T hf
    decode empty digits blank bit P (min N B) (fun hk raw done => by
      obtain ⟨z,hn,hp,whole⟩ := correct raw done
      have hlen := literal_length src raw origin rawBlank rawBit nonblank pristine z whole
      exact ⟨z,le_min hn (by dsimp [B]; omega),hp,whole⟩)
  have he : e.length+1 ≤ B := Nat.lt_two_pow_self
  have h₁ : 1 ≤ B := by omega
  refine ⟨t,?_,w,hist,halt,?_,branch⟩
  · change t ≤ 106*B
    change t ≤ 7*(2*(e.length+1+6*B))+min N B+7 at ht
    omega
  · obtain ⟨cells,hc,cover⟩ := space
    refine ⟨cells,hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _),cover⟩
    omega

end Uniform.PublishedAttempt

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.Uniform.PublishedAttempt.slot_q684_oai := @OAI.Computability.NearSquareRoot.Uniform.PublishedAttempt.slot_q684_oai
