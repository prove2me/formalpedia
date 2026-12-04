-- Prove2me | Definitions.hex_80.hex_b5.Def_OAIQ684N011
-- name    : OAIQ684N011
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:28:22.941678+00:00
-- url     : https://prove2.me/theorems/80b5fc92-cea9-517e-97e8-c38884777e7e
-- title:
--   Definitions bundle OAIQ684N011 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 531 declarations of OpenAI's Lean: 148 definitions, 6 inductive types or structures and 377 theorems. The definitions and types are `OAI.Computability.IntegerMultiplication.Atoll.glean`, `OAI.Computability.IntegerMultiplication.Atoll.grade`, `OAI.Computability.IntegerMultiplication.Atoll.tribute`, `OAI.Computability.IntegerMultiplication.Brief.city`, `OAI.Computability.IntegerMultiplication.Bureau.Wood`, `OAI.Computability.IntegerMultiplication.Bureau.close`, `OAI.Computability.IntegerMultiplication.Bureau.gSlice`, `OAI.Computability.IntegerMultiplication.Bureau.stageL`, `OAI.Computability.IntegerMultiplication.Cap.rank`, `OAI.Computability.IntegerMultiplication.Curtain.Φ`, `OAI.Computability.IntegerMultiplication.Earth.vis`, `OAI.Computability.IntegerMultiplication.Grid.call`, `OAI.Computability.IntegerMultiplication.Grid.mercy`, `OAI.Computability.IntegerMultiplication.Halo.Hz`, `OAI.Computability.IntegerMultiplication.Haze.color`, `OAI.Computability.IntegerMultiplication.Hook.complete_`, `OAI.Computability.IntegerMultiplication.Hook.cost_`, `OAI.Computability.IntegerMultiplication.Hook.crate`, `OAI.Computability.IntegerMultiplication.Hook.down'`, `OAI.Computability.IntegerMultiplication.Hook.drift`, `OAI.Computability.IntegerMultiplication.Hook.forecast`, `OAI.Computability.IntegerMultiplication.Hook.gesture`, `OAI.Computability.IntegerMultiplication.Hook.member`, `OAI.Computability.IntegerMultiplication.Hook.rain`, `OAI.Computability.IntegerMultiplication.Hook.rowS`, `OAI.Computability.IntegerMultiplication.Hook.stairs`, `OAI.Computability.IntegerMultiplication.Loom.Boll`, `OAI.Computability.IntegerMultiplication.Loom.Canopy`, `OAI.Computability.IntegerMultiplication.Loom.Design.laced`, `OAI.Computability.IntegerMultiplication.Loom.Design.path`, `OAI.Computability.IntegerMultiplication.Loom.Hopto`, `OAI.Computability.IntegerMultiplication.Loom.Quest`, `OAI.Computability.IntegerMultiplication.Loom.SmallBase`, `OAI.Computability.IntegerMultiplication.Loom.SubZone`, `OAI.Computability.IntegerMultiplication.Loom.Where`, `OAI.Computability.IntegerMultiplication.Loom.Where.cap`, `OAI.Computability.IntegerMultiplication.Loom.Where.current`, `OAI.Computability.IntegerMultiplication.Loom.Where.government`, `OAI.Computability.IntegerMultiplication.Loom.Where.plates`, `OAI.Computability.IntegerMultiplication.Loom.Where.site` and 114 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `IntegerMultiplication_Atoll_Braid`, `IntegerMultiplication_Atoll_Cord`, `IntegerMultiplication_Atoll_Dye`, `IntegerMultiplication_Atoll_Opera`, `IntegerMultiplication_Atoll_Port`, `IntegerMultiplication_Atoll_Rafter`, `IntegerMultiplication_Atoll_Rank`, `IntegerMultiplication_Atoll_Shuffle`, `IntegerMultiplication_Atoll_Squall`, `IntegerMultiplication_Atoll_Tariff`, `IntegerMultiplication_Axon_Tuple`, `IntegerMultiplication_Base`, `IntegerMultiplication_Binary`, `IntegerMultiplication_Brief_Launch`, `IntegerMultiplication_Brief_News`, `IntegerMultiplication_Bureau_Alcove`, `IntegerMultiplication_Bureau_Radar`, `IntegerMultiplication_Bureau_Remark`, `IntegerMultiplication_Bureau_Valor`, `IntegerMultiplication_Cap_Mix`, `IntegerMultiplication_Curtain_Choice`, `IntegerMultiplication_Curtain_Flux`, `IntegerMultiplication_Curtain_Freedom`, `IntegerMultiplication_Curtain_Produce`, `IntegerMultiplication_Curtain_Reflection`, `IntegerMultiplication_Earth_Climate`, `IntegerMultiplication_Earth_Fire`, `IntegerMultiplication_Earth_Sea`, `IntegerMultiplication_Grid_Stage`, `IntegerMultiplication_Halo_Lyric`, `IntegerMultiplication_Haze_Algebra`, `IntegerMultiplication_Haze_Column`, `IntegerMultiplication_Haze_Padding`, `IntegerMultiplication_Haze_Paradigm`, `IntegerMultiplication_Haze_Sin`, `IntegerMultiplication_Haze_Song`, `IntegerMultiplication_Haze_Spruce`, `IntegerMultiplication_Hook_Drive`, `IntegerMultiplication_Hook_Epos`, `IntegerMultiplication_Hook_Frequency`, `IntegerMultiplication_Hook_Gather`, `IntegerMultiplication_Hook_Inlet`, `IntegerMultiplication_Hook_Plain`, `IntegerMultiplication_Hook_Pulse`, `IntegerMultiplication_Hook_Swap`, `IntegerMultiplication_Hook_Test`, `IntegerMultiplication_Loom_Arrivals`, `IntegerMultiplication_Loom_Canal`, `IntegerMultiplication_Loom_Concert`, `IntegerMultiplication_Loom_Cube`, `IntegerMultiplication_Loom_Fare`, `IntegerMultiplication_Loom_Final`, `IntegerMultiplication_Loom_Graduate`, `IntegerMultiplication_Loom_Horizon`, `IntegerMultiplication_Loom_Image`, `IntegerMultiplication_Loom_Network`, `IntegerMultiplication_Loom_Priority`, `IntegerMultiplication_Loom_Rotor`, `IntegerMultiplication_Loom_Shuttling`, `IntegerMultiplication_Loom_Skein`, `IntegerMultiplication_Loom_Thread`, `IntegerMultiplication_Moira_Cube`, `IntegerMultiplication_Net_Account`, `IntegerMultiplication_Net_Bank`, `IntegerMultiplication_Net_Beat`, `IntegerMultiplication_Net_Butter`, `IntegerMultiplication_Net_Contract`, `IntegerMultiplication_Net_Festival`, `IntegerMultiplication_Net_First`, `IntegerMultiplication_Net_Itinerary`, `IntegerMultiplication_Net_Local`, `IntegerMultiplication_Net_NetworkBasic`, `IntegerMultiplication_Net_Parallel`, `IntegerMultiplication_Net_Scalar`, `IntegerMultiplication_Net_Schedule`, `IntegerMultiplication_Net_Special`, `IntegerMultiplication_Net_Spectrum`, `IntegerMultiplication_Net_Triple`, `IntegerMultiplication_Packed_Badger`, `IntegerMultiplication_Packed_Column`, `IntegerMultiplication_Packed_Rank`, `IntegerMultiplication_Packed_Route`, `IntegerMultiplication_Packed_Tower`, `IntegerMultiplication_Param_Costs`, `IntegerMultiplication_Param_Cut`, `IntegerMultiplication_Param_Payout`, `IntegerMultiplication_Param_Saves`, `IntegerMultiplication_Param_Shape`, `IntegerMultiplication_Param_Wage`, `IntegerMultiplication_Phase_Align`, `IntegerMultiplication_Phase_Cam`, `IntegerMultiplication_Phase_Coast`, `IntegerMultiplication_Phase_Dawn`, `IntegerMultiplication_Phase_Frontier`, `IntegerMultiplication_Phase_Guild`, `IntegerMultiplication_Phase_Hammer`, `IntegerMultiplication_Phase_Moment`, `IntegerMultiplication_Phase_Morning`, `IntegerMultiplication_Phase_Plateau`, `IntegerMultiplication_Phase_Room`, `IntegerMultiplication_Phase_Rows`, `IntegerMultiplication_Phase_Son`, `IntegerMultiplication_Phase_Stamp`, `IntegerMultiplication_Phase_Uturn`, `IntegerMultiplication_Phase_Venue`, `IntegerMultiplication_Phase_Wing`, `IntegerMultiplication_Short`, `IntegerMultiplication_Spindle_All`, `IntegerMultiplication_Spindle_Cycle`, `IntegerMultiplication_Spindle_Frame`, `IntegerMultiplication_Spindle_Orbit`, `IntegerMultiplication_Spindle_Parcel`, `IntegerMultiplication_Spindle_Power`, `IntegerMultiplication_Spindle_Silver`, `IntegerMultiplication_Strip_Adopt`, `IntegerMultiplication_Strip_Breeze`, `IntegerMultiplication_Strip_Halo`, `IntegerMultiplication_Strip_Kernel`, `IntegerMultiplication_Strip_Narrow`, `IntegerMultiplication_Strip_Pacing`, `IntegerMultiplication_Strip_Pastry`, `IntegerMultiplication_Strip_Rails`, `IntegerMultiplication_Thin_Edge`, `IntegerMultiplication_Thin_Exchange`, `IntegerMultiplication_Thin_Flight`, `IntegerMultiplication_Thin_Mirror`, `IntegerMultiplication_Thin_Rank`, `IntegerMultiplication_Thin_Rift`, `IntegerMultiplication_Thin_Wisp`, `IntegerMultiplication_Well_Mist`.
--
--   **Imports.** It imports the published bundles `Def_OAIQ684E000`, `Def_OAIQ684E001` and `Def_OAIQ684E003`; the bundles `OAIQ684N005` and `OAIQ684N006` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N017`, `OAIQ684N018`, `OAIQ684N020` and `OAIQ684N021`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory at commit 3344da5

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.PowersetCard
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_dc.hex_68.Def_OAIQ684N005
import Definitions.hex_93.hex_de.Def_OAIQ684N006

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_NetworkBasic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Loom.copy_inr _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Loom.copy_pos _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Loom.inj_inr _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Loom.inj_pos _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Touch.invert_false _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Touch.invert_none _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Touch.readAux_neg _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Touch.readSrc_neg _root_.OAI.Computability.IntegerMultiplication.Net.Triple.read_spot _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Linear network semantics. A step transitions all the labels (an edge on each role),
then executes one inclusive update y_w += sum_v coeff w v y_v. Wires absent from the
update have all coefficients zero. Gates and labels are fixed independent of R
(cf. the complex motif executes over a varying finite modulus). -/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net
open Finset

namespace Hop
variable {W L R : Type}

-- inclusive add
variable [Fintype W] [Ring R]

/-- Coefficientwise (on any address set) -/
noncomputable def point {O : Type} (a : Hop W L) (h : R) (x : W → O → R) : W → O → R :=
  fun w o => a.run h (fun u => x u o) w

variable {O : Type}

theorem point_asfun (a : Hop W L) (h : R) (x : W → O → R) (w : W) :
    a.point h x w =
    x w + ∑ v, (fun o => Amount.read h (a.coeff w v) * x v o) := by
  ext
  simp [point, run]

theorem framed (a : Hop W L) (ha : a.ok) (D : Frames L O R) (h : R) (x : W → O → R)
    (w : W) :
    a.point h (fun v => D.act (a.label v) (x v)) w =
    D.act (a.label w) (a.point h x w) := by
  rw [point_asfun, point_asfun, D.add, D.sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro v _
  by_cases n : a.coeff w v = Amount.none
  · rw [n, D.scale]; simp
  rw [← ha _ _ n, D.scale]
end Hop

namespace Circuit
variable {W L R : Type}

variable [Fintype W] [Ring R] {O : Type}

noncomputable def thread (D : Hop.Frames L O R) (h : R) : (W → L) → List (Hop W L) →
    (W → O → R) → W → O → R
| _, [], x => x
| i, a::ops, x => thread D h a.label ops (a.point h (edges i a.label D x))

noncomputable def physical (c : Circuit W L) (D : Hop.Frames L O R) (h : R) := thread D h c.init c.ops

-- common frame invariant
theorem telescope (D : Hop.Frames L O R) (h : R) (i : W → L) (as : List (Hop W L))
    (x : W → O → R) (hc : ∀ a ∈ as, Hop.ok a) :
    thread D h i as (fun v => D.act (i v) (x v)) =
    (fun v => D.act (sinkOf i as v)
      (fun y => as.foldl (fun b e => e.run h b) (fun w => x w y) v)) := by
  induction as generalizing i x with
  | nil => rfl
  | cons a as ih =>
    simp only [thread]
    have eq : a.point h (edges i a.label D (fun v => D.act (i v) (x v))) =
        (fun v => D.act (a.label v) (a.point h x v)) := by
      unfold edges
      simp only [Equiv.symm_apply_apply]
      exact funext (fun v => a.framed (hc _ (by simp)) D h x v)
    rw [eq, ih a.label (a.point h x) (fun u hu => hc u (by simp [hu]))]
    rfl

theorem endpoint (c : Circuit W L) (hc : c.ok) (D : Hop.Frames L O R) (h : R)
    (route : W ≃ W) (s : W → R)
    (hr : ∀ a w, c.logical h a (route w) = s w * a w)
    (x : W → O → R) (w : W) :
    c.physical D h x (route w) = (fun y => s w *
      D.act (c.sink (route w)) ((D.act (c.init w)).symm (x w)) y) := by
  let u := fun v => (D.act (c.init v)).symm (x v)
  have t := congrFun (telescope D h c.init c.ops u hc) (route w)
  simp only [u, Equiv.apply_symm_apply] at t
  change c.physical D h x (route w) = D.act (c.sink (route w))
    (fun y => c.logical h (fun v => u v y) (route w)) at t
  rw [t]
  simp_rw [hr]
  exact D.scale _ _ _
end Circuit
end Net

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Parallel
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Loom.copy_inr _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Loom.copy_pos _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Loom.inj_inr _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Loom.inj_pos _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Touch.invert_false _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Touch.invert_none _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Touch.readAux_neg _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Touch.readSrc_neg _root_.OAI.Computability.IntegerMultiplication.Net.Triple.read_spot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Execute one list of plane sequences simultaneously on a reindexed collection
of roles. Idle labels passed through on each lifted hop. -/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net
open Finset
namespace Parallel
variable {P W G B L : Type}

variable [DecidableEq P]

theorem ok (a : P → Hop W L) (idle : G → L) (h : ∀ p, Hop.ok (a p)) :
    Hop.ok (hop a idle) := by
  rintro (⟨p,w⟩|_) (⟨p',w'⟩|_) n
  all_goals try contradiction
  by_cases e : p=p'
  · subst p'
    exact h p w w' (by simpa [hop, upC] using n)
  simp [hop, upC, e] at n

omit [DecidableEq P] in
theorem shift_ok (i : B ≃ W) (a : Hop W L) (h : a.ok) : (shift i a).ok :=
  fun _ _ n => h _ _ n

namespace Job
variable (j : Job P W G L)
theorem weave_ok (i : B ≃ Row P W G) (hj : j.ok) : (j.weave i).ok := by
  rintro x hx
  rcases List.mem_map.mp hx with ⟨a,ha,rfl⟩
  apply shift_ok
  exact Parallel.ok a j.idle (fun p => hj p (a p) (List.mem_map_of_mem ha))

end Job

variable {R : Type} [Ring R] [Fintype P] [Fintype W] [Fintype G] [Fintype B]
theorem shift_run (i : B ≃ W) (a : Hop W L) (h : R) (x : W → R) :
    (shift i a).run h (x ∘ i) = a.run h x ∘ i := by
  funext b
  simp only [Hop.run, shift, Function.comp_apply]
  congr 1
  exact Equiv.sum_comp i (fun w => Amount.read h (a.coeff (i b) w) * x w)

theorem hop_run (a : P → Hop W L) (h : R) (idle : G → L) (x : P → W → R) (g : G → R) :
    (hop a idle).run h (join x g) = join (fun p => (a p).run h (x p)) g := by
  funext w
  rcases w with ⟨p,w⟩ | s
  · simp only [Hop.run, join_l, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [hop, upC, Amount.read_none, zero_mul, sum_const_zero, add_zero]
    congr 1
    rw [Finset.sum_eq_single p]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    simp
  simp [hop, upC, join, Hop.run]

namespace Job
theorem weave_run (j : Job P W G L) (h : R) (i : B ≃ Row P W G) (x : P → W → R) (g : G → R) :
    (j.weave i).logical h (join x g ∘ i) =
      join (fun p => (j.child p).logical h (x p)) g ∘ i := by
  unfold Circuit.logical weave child
  dsimp only
  generalize j.prog = o
  induction o generalizing x with
  | nil => rfl
  | cons b t ih =>
    simp_rw [List.map_cons, List.foldl_cons, shift_run, hop_run]
    exact ih _
end Job
end Parallel
end Net

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Local
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Cancellation motif at a single stage plane. T are triple indices (vary current
tensor factor), C labels central scratch. Side scratch for all pairs of triples,
though only neighbors will be touched between terminals. -/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net
open Finset
namespace Motif
variable (T C : Type)
variable {T C} {R : Type}

/-- Gate compatibility lifted from the data/scratch contact set. -/
theorem quadrant_ok {L} (p : PhysicalBank) (receive : Bool) (Q : T → Aux T C → Amount)
    (l : Local T C → L)
    (hc : ∀ t a, Q t a ≠ .none → l (role p t) = l (aux a)) :
    Hop.ok { label := l, coeff := quadrant p receive Q } := by
  rintro (xt|yt|a) (xu|yu|b) hv
  all_goals
    cases p <;> cases receive <;> try contradiction
  -- simplify nongoals
  all_goals first | contradiction | exact hc _ _ hv | exact (hc _ _ hv).symm

end Motif
end Net

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Schedule
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Motif
open Finset

namespace Touch
variable {T C R : Type}

theorem ok {L} (e : Touch T C) (l : Local T C → L)
    (h : ∀ t a, e.weight t a ≠ .none → l (role e.which t) = l (aux a)) : (e.hop l).ok :=
  quadrant_ok _ _ _ _ h

variable [Fintype T] [Fintype C] [Ring R]

theorem step_io (p : PhysicalBank) (b : Bool) (q : T → Aux T C → Amount) (z : View T C R) (h : R) :
    step ⟨p,b,q⟩ h z =
    if b then View.store p z (View.bank p z + readAux h q z.scratch)
    else { z with scratch := z.scratch + readSrc h q (View.bank p z) } := rfl

end Touch

namespace Pairing
variable {T C : Type}
open PhysicalBank (x y)
open Touch

variable [Fintype T] [Fintype C] {R : Type} [Ring R]

set_option maxRecDepth 1500 in
theorem fwd_run (q : Pairing T C) (h : R) (neat : q.acts h) (z : View T C R) :
    q.fwd.foldl (evalStep h) z = { z with y := z.y + z.x } := by
  have ch : readAux h q.scatter (readSrc h q.copy z.x) +
      readAux h q.scatter (readSrc h q.gather z.x) +
      (readAux h q.inj (readSrc h q.copy z.x) +
        readAux h q.inj (readSrc h q.gather z.x)) = z.x := by
    simpa only [readAux_add] using (neat z.x)
  simp only [fwd, List.foldl_cons, List.foldl_nil, evalStep, step_io, ite_true, if_true,
    Bool.false_eq_true, ite_false, if_false, View.store, View.bank, readAux_neg, readSrc_neg, readAux_add]
  -- structure with two differing fields
  congr 1
  · conv_rhs => rw [← ch]
    abel
  abel

set_option maxRecDepth 1500 in
theorem back_run (q : Pairing T C) (h : R) (neat : q.acts h) (z : View T C R) :
    q.back.foldl (evalStep h) z = { z with x := z.x - z.y } := by
  have ch : readAux h q.scatter (readSrc h q.copy z.y) +
      readAux h q.scatter (readSrc h q.gather z.y) +
      (readAux h q.inj (readSrc h q.copy z.y) +
        readAux h q.inj (readSrc h q.gather z.y)) = z.y := by
    simpa only [readAux_add] using (neat z.y)
  simp only [back, List.foldl_cons, List.foldl_nil, evalStep, step_io, ite_true, if_true,
    Bool.false_eq_true, ite_false, if_false, View.store, View.bank, readAux_neg, readSrc_neg, readAux_add,
    readAux_negative]
  congr 1
  · conv_rhs => rw [← ch]
    abel
  abel

end Pairing
end Net.Motif

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Bank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Motif
variable {T : Type}
variable {C : Type}

namespace Pad
variable {L : Type}

variable [DecidableEq T] [Fintype T] [Fintype C] {R : Type} [Ring R]

omit [DecidableEq T] [Fintype T] [Fintype C] [Ring R] in
theorem toSeq (j : S) (w : Bank T C → R) :
    w = Parallel.join (fun p => (actSeq j w p).val) (sleepSeq j w) ∘ (parcel j) := by
  funext a
  obtain ⟨b,rfl⟩ := (parcel j).symm.surjective a
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  simp only [parcel_rev, actSeq, View.val_load]
  rcases b with ⟨_,_⟩|_
  all_goals rfl

theorem job_run (j : S) (J : Parallel.Job (Sub T) (Local T C) (Idler T C j) L)
    (h : R) (w : Bank T C → R) :
    (J.weave (parcel j)).logical h w =
      Parallel.join (fun p => (J.child p).logical h (actSeq j w p).val)
        (sleepSeq j w) ∘ parcel j := by
  conv_lhs => rw [toSeq j w]
  exact Parallel.Job.weave_run ..

end Pad
end Net.Motif

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Beat
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm' _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm'' _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.tail_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Motif
open Touch _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Loom Place
namespace Beat
variable {C T : Type} (z : Loom T C) (j : S) (p : Sub T)

variable [DecidableEq T]

theorem plans_ok (b : Bool) (sym : ∀ a b, z.near a b = z.near b a) : (plans z j b).ok := by
  intro p e h
  cases b
  · simp [Parallel.Job.child, plans, march, rhythm, Pairing.fwd] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals try apply Touch.ok
    any_goals
      rintro t (⟨u,v⟩|i) n
      -- weights
      all_goals
        simp [pairs, copy, inj] at n
    -- check
    all_goals try rfl -- repr uniform
    any_goals exact fun w v hn => (hn rfl).elim
    all_goals
      rcases n with ⟨ht,hn⟩
      try replace hn := hn.1
      subst t
      first | simp [repr, r0, r7, r5, r2, role, lx, ly, hn]
  · simp [Parallel.Job.child, plans, march, rhythm, Pairing.back] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals try apply Touch.ok
    any_goals
      rintro t (⟨u,v⟩|i) n
      all_goals
        simp [pairs, copy, inj] at n
    all_goals try rfl
    any_goals exact fun w v hn => (hn rfl).elim
    all_goals
      rcases n with ⟨ht,hn⟩
      try replace hn := hn.1
      subst t
      first | simp [repr, r0, r7, r5, r2, role, lx, ly]
      all_goals simp_all only

variable {R : Type} [Fintype T] [Fintype C] [Ring R]
theorem stage_moves (h : R) (hz : z.good h) (b : Bool) (w : View T C R) :
    ((plans z j b).child p).logical h w.val =
      if b then ({w with x:= w.x - w.y} : View T C R).val
      else ({w with y:= w.y + w.x} : View T C R).val := by
  unfold Circuit.logical
  change (((List.zipWith .. ++ [Pad.nothing _]).map _).foldl (fun t e => _) _) = _
  rw [Pad.ops_eval (march z b) (rhythm z j) (by simp)]
  cases b
  · simpa only [march, Bool.false_eq_true, ite_false, if_false] using congrArg View.val ((z.pairs false).fwd_run h (z.pairs_act h false hz) w)
  simpa only [march, Bool.true_eq, ite_true, if_true] using congrArg View.val ((z.pairs true).back_run h (z.pairs_act h true hz) w)

end Beat
end Net.Motif

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Itinerary
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Circuit
variable {W L A : Type}

theorem con_ok (c d : Circuit W L) (hc : c.ok) (hd : d.ok) : (c.con d).ok := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hc a) (hd a)

theorem con_smooth (c d : Circuit W L) (h : c.sink=d.init)
    (r) (hc : c.smooth r) (hd : d.smooth r) : (c.con d).smooth r := by
  intro w
  specialize hd w
  unfold smooth at hc -- fine?
  rw [← h] at hd -- doesn't rewrite inside smooth
  let g : ∀ (i : W → L) (u : List (Hop W L)),
    (i w :: u.map (fun e => e.label w)).IsChain r →
    (sinkOf i u w :: d.trail w).IsChain r →
    (i w :: (u++d.ops).map (fun e => e.label w)).IsChain r := by
    intro i u
    induction u generalizing i with
    | nil => exact fun _ hz => hz
    | cons a t ih =>
      simp only [List.map_cons, List.cons_append, List.isChain_cons_cons, sinkOf, List.foldl_cons]
      exact fun hc hd => ⟨hc.1, ih a.label hc.2 hd⟩
  apply g
  · exact hc w
  exact hd

open Parallel
variable {P G B : Type} [DecidableEq P]
theorem weave_trail_l (j : Job P W G L) (i : B ≃ Row P W G) (b : B) (p w)
    (h : i b = .inl (p,w)) :
    trail (j.weave i) b = trail (j.child p) w := by
  simp [trail, Job.weave, shift, Parallel.hop, Function.comp_def, h, Job.child]
theorem weave_trail_r (j : Job P W G L) (i : B ≃ Row P W G) (b : B) (g)
    (h : i b = .inr g) :
    trail (j.weave i) b =
      j.prog.map (fun _ => j.idle g) := by
  simp [trail, Job.weave, shift, Parallel.hop, Function.comp_def, h]
theorem weave_smooth (j : Job P W G L) (i : B ≃ Row P W G) (r : L → L → Prop)
    (hc : ∀ p, (j.child p).smooth r) (ref : ∀ l, r l l) :
    (j.weave i).smooth r := by
  intro b
  cases hb : i b with
  | inl t =>
    rcases t with ⟨p,w⟩
    rw [weave_trail_l j i b p w hb]
    simp only [Job.weave, Function.comp_apply, hb, join_l]
    exact hc p w
  | inr g =>
    rw [weave_trail_r j i b g hb]
    simp only [Job.weave, Function.comp_apply, hb, join_r]
    induction j.prog with
    | nil => simp
    | cons t u ih => exact List.IsChain.cons_cons (ref _) ih

end Net.Circuit

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Account
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Motif.Beat
open Finset Place
variable {T C : Type} (z : Loom T C) (j : S) (p : Sub T) [DecidableEq T] (b : Bool)

theorem simple : ((plans z j b).child p).smooth (road (fun x y => z.near x y = true)) := by
  intro w
  rw [trail_eq, start_eq]
  rcases w with x|y|⟨u,v⟩|i
  all_goals
    (simp only [st, r0, r1, r2, r3, r4, r5, r6, r7, climax, repr])
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  · exact ⟨.still _, .still _, .entry .., .growX .., .still _, .still _, .still _, .still _, .finishX ..⟩
  · exact ⟨.still _, .fromY .., .still _, .still _, .still _, .growY .., .still _, .still _, .still _⟩
  · cases e : z.near u v
    · simp only [Bool.false_eq_true, ite_false, if_false]
      exact ⟨.still _, .still _, .still _, .still _, .still _, .still _, .still _, .still _, .skip⟩
    simp only [ite_true, if_true]
    exact ⟨.sideStart .., .still _, .side0 _ _ _ _ e, .still _, .still _, .core _ _ _ _ e, .still _, .sideDone .., .finishQ ..⟩
  exact ⟨.still _, .centerStart .., .still _, .centerGo .., .centerDrop .., .still _, .centerGo .., .still _, .finishQ ..⟩

end Net.Motif.Beat

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Festival
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm' _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm'' _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.tail_none
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Motif
open Finset Circuit
namespace Carnival
variable {T C : Type} (z : Loom T C) [DecidableEq T]
open Place Beat Parallel

theorem stage_ok (j : S) (b : Bool) (sym : ∀ a b, z.near a b = z.near b a) : (stage z j b).ok :=
  (plans z j b).weave_ok _ (plans_ok z j b sym)
theorem stage_smooth (j : S) (b : Bool) :
    (stage z j b).smooth (road (fun x y => z.near x y)) := weave_smooth _ _ _
      (fun p => Beat.simple z j p b) (fun _ => road.still _)

variable [Fintype T] [Fintype C] {R : Type} [Ring R]

theorem stage_run (j : S) (b : Bool) (h : R) (hz : z.good h) (w : Bank T C → R) :
    (stage z j b).logical h w = update b w := by
  rw [stage, Pad.job_run]
  simp_rw [Beat.stage_moves z _ _ h hz]
  funext a
  rcases a with a|a|⟨k,p,s⟩
  · cases b <;> simp [splitBank, Pad.actSeq, View.load, update, lx, mixBank, View.val, xW, yW]
  · cases b <;> simp [splitBank, Pad.actSeq, View.load, update, mixBank, View.val, ly, xW, yW]
  by_cases e : k=j
  · subst k
    cases b <;> simp [splitBank, Pad.actSeq, View.load, update, mixBank, View.val, aux, qW]
  simp [splitBank, Pad.sleepSeq, e, update, mixBank, qW]

omit [Fintype T] [Fintype C] in
theorem ok_net (sym : ∀ a b, z.near a b = z.near b a) : (net z).ok :=
  con_ok _ _ (con_ok _ _ (stage_ok _ _ _ sym) (stage_ok _ _ _ sym)) (stage_ok _ _ _ sym)
omit [Fintype T] [Fintype C] in
theorem smooth_net :
    (net z).smooth (road (fun a b => z.near a b)) :=
  con_smooth _ _ (bridge1 z) _ (con_smooth _ _ (bridge0 z) _ (stage_smooth z _ _)
    (stage_smooth z _ _)) (stage_smooth z _ _)

theorem run_net (h : R) (hz : z.good h) (w : Bank T C → R) (u : Bank T C) :
    (net z).logical h w (route u) = sign u * w u := by
  change (net z).logical h w (perm u) = sign u * w u
  unfold net
  simp_rw [con_logical, stage_run z _ _ h hz]
  rcases u with x|y|_
  all_goals simp [perm, update, sign, xW, yW]

end Carnival
end Net.Motif

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Triple
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Beat.march_len _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Beat.rhythm_len
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net
open Finset Motif
namespace Triple
variable {J : Type} [Fintype J] [DecidableEq J]

variable {R : Type} [Ring R]

theorem bit_good (h : R) (hc : (1:R) + 1 = 0) : (bit (J:=J)).good h := by
  have h2 : (2:R) = 0 := by rw [← one_add_one_eq_two]; exact hc
  have h3 : (3:R) = 1 := by rw [show (3:R) = 2+1 by norm_num, h2, zero_add]
  intro e g
  show (∑ c : J, Amount.read h (spot g c) * Amount.read h (spot e c)) + _ = _
  simp_rw [read_spot, dotinc]
  change common g e • (1:R) +
    (if bit.near e g then 1 else 0) = _
  simp only [bit, ← common_symm g e, decide_eq_true_eq, show (e=g) ↔ common g e = 3 from Eq.comm.trans (max_iff g e).symm] -- might rewrite eq constants!
  generalize he : common g e = n
  have : n ≤ 3 := he ▸ common_le g e
  interval_cases n <;> simp [h2, h3, hc]

end Triple
end Net

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_First
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Shuttle
open Finset Matrix Motif Carnival Tensor _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo
theorem ok : circuit.ok := ok_net _ Triple.bit_near_symm
theorem smooth : circuit.smooth (Place.road align) := smooth_net _

theorem exchange (y : FPbit → ZMod 2) (w : FPbit) :
    circuit.logical 0 y (route w) = y w := by
  rw [circuit, run_net (Triple.bit) (0:ZMod 2) (Triple.bit_good _ (by decide))]
  rcases w with _|_|⟨_,_⟩
  all_goals exact one_mul _

theorem terminals (w : FPbit) :
    addressFrame (circuit.sink (route w)) - addressFrame (circuit.init w) = 1 := by
  rw [circuit, sink_net, init_net]
  rcases w with a|a|⟨j,p,k⟩
  · change directionQ Triple.rational (.ybox 3 a) -
      directionQ Triple.rational (.opening a) = 1
    simp [directionQ, Place.isOp, operator]
  · change directionQ Triple.rational (.box 3 a) -
      directionQ Triple.rational (.ybox 0 a) = 1
    simp [directionQ, Place.isOp, operator]
  · have hj : j.val < 3 := j.isLt
    change directionQ Triple.rational (if j.val < 3 then .full else .clear) -
      directionQ Triple.rational (if j.val < 0 then .full else .clear) = 1
    simp [directionQ, Place.isOp, operator, hj]

end Net.Shuttle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Scalar
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Dusk.halve _root_.OAI.Computability.IntegerMultiplication.Dusk.joined _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.common _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.kernel_at _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.osc_zero _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Walsh
open Finset
namespace Quarter
variable {R : Type} [CommRing R] (c : Quarter R)

theorem offOn (v : B) (k : Clock) (h : k=1 ∨ k=(-1:Clock)) :
    c.ph (k*digit v) = c.glaze (decide (k ≠ 1)) +
      c.streak (decide (k≠1)) * raySign v := by
  have n : (-1:Clock) ≠ 1 := by decide
  rcases h with h|h <;> rcases bit_value v with hv|hv <;> subst k <;> subst v
  all_goals
    simp [glaze,streak, digit,n,back]
  all_goals
    simp only [mul_add,mul_sub,mul_one]
    have h1 := c.two
    have h2 := c.twice c.i
    have h3 := c.twice (-c.i)
    simp only [mul_neg] at *
    abel_nf at *
    first | exact h1.symm | exact h2.symm | exact h3.symm
end Quarter
end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Butter
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Dusk.halve _root_.OAI.Computability.IntegerMultiplication.Dusk.joined _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm' _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm'' _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.orthog _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.pins _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Notch.pins _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.common _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.kernel_at _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.osc_zero _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Walsh
open Finset Matrix Tensor Quarter
variable {R : Type} [CommRing R] (c : Quarter R)

theorem burn (inv : Bool) : F * Violet c inv * Fb c = A c inv := by
  have no : (-1:Clock) ≠ 1 := by decide
  ext i j; rcases bit_value i with e|e <;> rcases bit_value j with h|h <;> subst i <;> subst j
  all_goals cases inv
  all_goals
    simp (config := {decide:=true}) [F,Fb,Violet,A,glaze,streak,Matrix.diagonal_apply,
      Matrix.mul_apply, duo, digit, c.back] <;> ring

-- forward/inverse wrappers and ordinary Walsh gate
theorem adjust (inv : Bool) :
    (if inv then -c.i else c.i) • (Z * A c (!inv) * Z) = A c inv := by
  ext i j
  have sq : c.i^2 = -1 := by rw [pow_two,c.ii]
  rcases bit_value i with a|a <;> rcases bit_value j with b|b
  all_goals cases inv; all_goals
    subst_vars
    simp (config := {decide:=true}) [Z,A,glaze,streak,Matrix.diagonal_apply,Matrix.mul_apply,duo,
      raySign]
  all_goals first | linear_combination c.half*sq | linear_combination -c.half*sq

theorem ordinary : c.streak false • (Violet c false * A c false * Violet c false) = Fb c := by
  have sq : c.i^2 = -1 := by rw [pow_two,c.ii]
  ext i j
  rcases bit_value i with a|a <;> rcases bit_value j with b|b
  all_goals
    subst_vars
    simp (config := {decide:=true}) [Violet,A,Fb,F,glaze,streak,Matrix.diagonal_apply,Matrix.mul_apply,
      duo,digit]
  -- derive algebra
  all_goals
    have h1 : (1-c.i)*(1+c.i) = 2 := by linear_combination -sq
    have h2 : (1-c.i)*(1-c.i)*c.i = 2 := by linear_combination (c.i-2)*sq
  · calc
      _ = c.half*(c.half*((1-c.i)*(1+c.i))) := by ring
      _ = _ := by rw [h1,mul_comm _ 2,c.twice'',mul_one]
  · calc
      _ = c.half*(c.half*((1-c.i)*(1-c.i)*c.i)) := by ring
      _ = _ := by rw [h2,mul_comm _ 2,c.twice'',mul_one]
  · calc
      _ = c.half*(c.half*((1-c.i)*(1-c.i)*c.i)) := by ring
      _ = _ := by rw [h2,mul_comm _ 2,c.twice'',mul_one]
  calc
    _ = c.half*(c.half*((1-c.i)*(1+c.i)))*(c.i*c.i) := by ring
    _ = _ := by rw [h1,mul_comm _ 2,c.twice'',mul_one,c.ii]; simp
end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Spectrum
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Walsh
open Finset Matrix Tensor Quarter
variable {J R : Type} [Fintype J] [DecidableEq J] [CommRing R] (c : Quarter R)

theorem kernel_osc (a : Clock) (h : a=1 ∨ a=(-1:Clock)) (v : Addr J) :
    oscillate c (fun x => a*digit (v ⬝ᵥ x)) = kernel c (decide (a≠1)) v := by
  let b := decide (a≠1)
  unfold oscillate
  rw [show c.ph ∘ (fun x => a*digit (v ⬝ᵥ x)) =
    (fun (_ : Addr J) => c.glaze b) + c.streak b • modulate v by
      funext; exact c.offOn _ _ h,
      through_add,through_scale,common,through_cover]
  rfl
end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Special
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Dusk.halve _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm' _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm'' _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.orthog _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.pins _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Notch.pins _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Walsh
open Matrix Tensor Finset Quarter
variable {J R : Type} [Fintype J] [DecidableEq J] [CommRing R] (c : Quarter R)

omit [DecidableEq J] in
theorem amber (x q : Addr J) : tint q x =
    ∑ j, (if q j = 0 then (1:Clock) else -1)*digit (x j) := by
  unfold tint weight
  rw [dotProduct,map_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  have d : ∀ a b : B, digit a + exp2 (b*a) =
      (if b=0 then (1:Clock) else -1)*digit a := by decide
  intro j _; exact d _ _

-- no assumption even on q's norm
theorem prism (q : Addr J) :
    oscillate c (tint q) = mat (fun j : J => A c (decide (q j ≠ 0))) := by
  let d := fun j x => c.ph ((if q j=0 then (1:Clock) else -1)*digit x)
  rw [oscillate, show c.ph ∘ tint q = Tensor.vec d by funext; rw [Function.comp_apply, amber,c.of_sum]; rfl,
    through_sep]
  congr 1; funext j
  by_cases h : q j = 0
  · simpa [d,h,Violet] using burn c false
  simpa [d,h,Violet] using burn c true

theorem extract (q : Addr J) :
    oscillate c (tint q) = allC c (fun j => decide (q j≠0)) := prism c _

-- correct mixed inverse A outputs to forward A
theorem wrap (hit : J → Bool) :
    (pack c hit) • (Matrix.diagonal (swapSignVec hit) *
      allC c hit * Matrix.diagonal (swapSignVec hit)) = allC c (fun _ => false) := by
  let ss := fun j : J => if hit j then (Z : Mat B R) else 1
  have se : Matrix.diagonal (swapSignVec (R:=R) hit) = mat ss := by
    let g : J → B → R := fun j x => if hit j then raySign x else 1
    rw [show (swapSignVec (R:=R) hit) = Tensor.vec g from rfl, ← Tensor.diag g]
    congr 1; funext j
    cases e : hit j <;> simp [g,e,ss,Z]
  rw [allC,allC,se,multiply,multiply,pack, ← combine_scale]
  congr 1
  funext i
  cases e : hit i
  · simp [ss,e]
  simpa [ss,e] using adjust c false

-- Wrapper for computing inverse from forward
theorem unwrap :
    (∏ _ : J, (-c.i)) •
      (Matrix.diagonal (swapSignVec (fun _ : J => true)) *
      allC c (fun _ => false) * Matrix.diagonal (swapSignVec (fun _ => true))) =
      allC c (fun _ => true) := by
  have se : Matrix.diagonal (swapSignVec (R:=R) (fun _ : J => true)) = mat (fun _ : J => (Z : Mat B R)) := by
    let g : J → B → R := fun _ => raySign
    rw [show swapSignVec (fun _ : J => true) = Tensor.vec g from rfl, ← Tensor.diag g]; rfl
  rw [allC,allC,se,multiply,multiply,← combine_scale]
  congr 1; funext j
  simpa using adjust c true

theorem ordinary_layer :
    (c.streak false ^ Fintype.card J) •
      (Matrix.diagonal (bow c) * allC c (fun _ : J => false) * Matrix.diagonal (bow c)) =
      WalshI c := by
  have be : Matrix.diagonal (bow (J:=J) c) = mat (fun _ : J => Violet c false) := by
    let g : J → B → R := fun _ x => c.ph (digit x)
    rw [show bow c = Tensor.vec g by funext x; unfold bow weight; rw [c.of_sum]; rfl,
      ← Tensor.diag]
    congr 1; funext j
    simp [g,Violet]
  rw [be,allC,multiply,multiply,show c.streak false ^ Fintype.card J = ∏ _ : J, c.streak false by simp,
    ← combine_scale,WalshI]
  congr 1; funext j; exact ordinary c

end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Adopt
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
/-! Lexicographic compatibility. -/
variable {I J K C O : Type}
open Code
namespace Fleet
variable {A B M N : I→Type} {s : (i:I)→Series (A i)} {d : (i:I)→Series (B i)}
variable {t : (i:I)→Series (M i)} {u : (i:I)→Series (N i)}
variable {l : I → ℕ} {r : Regime I}

-- version convenient for specializing data=payload original on logical target via hs
theorem access (f : (i:I)→M i→Tree) (g : (i:I)→N i→Tree)
    (hs : ∀ i,Adopt (s i) (t i)) (hd : ∀ i,Adopt (d i) (u i))
    (h : Fleet r l s d (fun i => f i ∘ (hs i).cast)
        (fun i => g i ∘ (hd i).cast)) :
    Fleet r l t u f g :=
  align _ _ (fun i => (hs i).back) (fun i => (hd i).back) h
end Fleet
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Thread
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Dims
variable {X J : Type} [DecidableEq J] {n : ℕ} (x : Series X) (f : J ≃ Fin n)

theorem replaced {w : J→X} (i : J) (a : X) :
    (pullback x f).cast (Function.update w i a) =
    Function.update ((pullback x f).cast w) (f i) a := by
  ext j
  obtain ⟨j,rfl⟩ := f.surjective j
  change Function.update w i a _ = _
  have hz (w : J→X) : (pullback x f).cast w = (fromOrder f X).symm w := rfl
  by_cases e : j=i
  · simp [hz,e]
  have y : f j≠f i := fun h => e (f.injective h)
  -- goal ?m after change?
  simp [hz,y,e]

theorem monoRay {d : Tape} (e : Seal x d) (i : J) :
    ∃ (q : Slot (threads x f) (Rack d (f i).val) x (Rack d (n-(f i).val-1))),
      ∀ z v,q.read z=z i ∧ q.alter z v=Function.update z i v := by
  let s := pick x d e (f i)
  have hi := s.pos; have hs := s.size
  have hu : s.after = n-(f i).val-1 := by omega
  rw [← hu,← hi]
  refine ⟨s.shape.arrive (pullback x f),fun w v => ⟨?_,?_⟩⟩
  · rw [Slot.pull,s.who]
    change (fromOrder f X).symm w _=_
    simp
  · apply (pullback x f).cast.injective; rw [Slot.endorse,s.put,replaced]

theorem doubleRay {d : Tape} (e : Seal x d) (i j : J) (h : (f i)<f j) :
    ∃ (q : Axis (threads x f) (Rack d (f i).val) x (Rack d ((f j).val-(f i).val-1))
      x (Rack d (n-(f j).val-1))), ∀ z v,q.pair z=(z i,z j) ∧
      q.bridge z v=Function.update (Function.update z i v.1) j v.2 := by
  let s := pickTwo x d e (f i) (f j) h
  have hi := s.pos; have ht := s.through; have hs := s.size
  have hg : s.middle=(f j).val-(f i).val-1 := by omega
  have hu : s.after = n-(f j).val-1 := by omega
  rw [← hg,← hu,← hi]
  refine ⟨s.shape.arrive (pullback x f),fun w v => ⟨?_,?_⟩⟩
  · rw [Axis.pull,s.who]
    change ((fromOrder f X).symm w _,(fromOrder f X).symm w _)=_
    simp
  · apply (pullback x f).cast.injective; rw [Axis.endorse,s.put,replaced,replaced]
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Shuttling
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Dims Port
variable {J T : Type} [DecidableEq J] {n : ℕ} (f : J ≃ Fin n) (t : Series T)
variable (P G B : Tape)
noncomputable abbrev arrays := Path P (threads t f) G (threads t f) B

variable (d : Tape)

theorem atSlot (h : Seal t d) (s : Spot J) :
    ∃ v : Slot (arrays f t P G B) (preamble f P G d s) t (appendix f G B d s),
      ∀ x w,v.read x=ask x s ∧ v.alter x w=give x s w := by
  cases s with
  | mk wing i =>
    obtain ⟨q,u⟩ := monoRay t f h i
    cases wing
    · simp only [preamble_false,appendix_false,leftF,rightF,ranking,arrays,Path,Board]
      let full := couple (Adopt.same (layout G)) (couple (undye t f h) (Adopt.same (layout B)))
      refine ⟨(q.exit full).enter (Adopt.same (layout P)),?_⟩
      rintro ⟨p,m,g,l,b⟩ w
      simp only [Slot.enter_read,Slot.exit_read,Slot.enter_alter,Slot.exit_alter]
      simp [ask,give,(u m w).1,(u m w).2]
    simp only [preamble_true,appendix_true,leftF,rightF,ranking,arrays,Path,Board]
    refine ⟨(((q.exit (Adopt.same (layout B))).enter (Adopt.same (layout G))).enter
      (undye t f h)).enter (Adopt.same (layout P)),?_⟩
    rintro ⟨p,m,g,l,b⟩ w
    simp only [Slot.enter_read,Slot.exit_read,Slot.enter_alter,Slot.exit_alter]
    simp [ask,give,(u l w).1,(u l w).2]

theorem crossing (h : Seal t d) (s q : Spot J) (g : Lag.early (ranking f) s q) :
    ∃ v : Axis (arrays f t P G B) (preamble f P G d s) t (silence f G d s q) t
        (appendix f G B d q),
      ∀ x a b,v.pair x=(ask x s,ask x q) ∧ v.bridge x (a,b)=give (give x s a) q b := by
  cases s with
  | mk i x =>
    cases q with
    | mk j y =>
      cases i <;> cases j
      · obtain ⟨v,u⟩ := doubleRay t f h x y (show (f x).val<(f y).val from
          (g.elim (fun h => Bool.noConfusion h.2) (fun h => h.2)))
        simp only [preamble_false,appendix_false,silence_false_false,leftF,rightF,ranking,midF,arrays,Path,Board]
        let full := couple (Adopt.same (layout G)) (couple (undye t f h) (Adopt.same (layout B)))
        refine ⟨(v.exit full).enter (Adopt.same (layout P)),?_⟩
        rintro ⟨p,m,z,l,b⟩ c k
        simp only [Axis.enter_pair,Axis.enter_bridge,Axis.exit_pair,Axis.exit_bridge]
        simp [ask,give,(u m (c,k)).1,(u m (c,k)).2]
      · obtain ⟨a,u⟩ := monoRay t f h x
        obtain ⟨w,i⟩ := monoRay t f h y
        simp only [preamble_false,appendix_true,silence_false_true,leftF,rightF,ranking,arrays,Path,Board]
        refine ⟨(Axis.both a ((w.exit (Adopt.same (layout B))).enter (Adopt.same (layout G)))).enter
          (Adopt.same (layout P)),?_⟩
        rintro ⟨p,m,z,l,b⟩ c k
        simp only [Axis.enter_pair,Axis.enter_bridge,Axis.both_bridge,Axis.both_pair,
          Slot.enter_read,Slot.enter_alter,Slot.exit_read,Slot.exit_alter,(u m c).2,(u m c).1,(i l k).2,(i l k).1]
        simp [ask,give]
      · simp [Lag.early] at g
      obtain ⟨v,u⟩ := doubleRay t f h x y (show (f x).val<(f y).val from
        g.elim (fun h => Bool.noConfusion h.1) (fun h => h.2))
      simp only [preamble_true,appendix_true,silence_true_true,leftF,rightF,ranking,midF,arrays,Path,Board]
      refine ⟨(((v.exit (Adopt.same (layout B))).enter (Adopt.same (layout G))).enter
        (undye t f h)).enter (Adopt.same (layout P)),?_⟩
      rintro ⟨p,m,z,l,b⟩ c k
      simp only [Axis.enter_pair,Axis.enter_bridge,Axis.exit_pair,Axis.exit_bridge,(u l (c,k)).1,(u l (c,k)).2]
      simp [ask,give]

omit [DecidableEq J] in
theorem length_cross (s q : Spot J) (g : Lag.early (ranking f) s q) :
    (preamble f P G d s).length + (silence f G d s q).length + (appendix f G B d q).length +
        2*d.length = P.length+G.length+B.length+2*d.length*n := by
  rcases s with ⟨_ | _,i⟩ <;> rcases q with ⟨_ | _,j⟩
  all_goals
    simp only [appendix,preamble,silence,Bool.true_eq_false,Bool.false_eq_true,ite_false, if_false,ite_true, if_true,
      leftF, midF,rightF,List.length_append,pieces]
    have a := edge f i; have b := edge f j
    simp [Lag.early] at g
  · have v : ranking f i+(ranking f j-ranking f i-1)+(n-ranking f j-1)+2=n := by omega
    have := congrArg (d.length * ·) v
    simp only [Nat.mul_add] at this
    grind
  · have v : ranking f i+(n-ranking f i-1)+ranking f j+(n-ranking f j-1)+2=2*n := by omega
    have := congrArg (d.length * ·) v
    simp only [Nat.mul_add] at this
    grind
  · have v : ranking f i+(ranking f j-ranking f i-1)+(n-ranking f j-1)+2=n := by omega
    have := congrArg (d.length * ·) v
    simp only [Nat.mul_add] at this
    grind
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Arrivals
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Loom.field_length _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Port.Lag.active_iff _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Dims Adic Port Code
variable {I : Type} {q : ℕ} [NeZero q] (hq : 2 ≤ q)
variable {r : Regime I} {l : I→ℕ}
namespace Told
variable {s t : I→Tape}

variable {J : Type} {n : ℕ} (f : J ≃ Fin n) {P G B d : I→Tape} (T_ : Told r d)
variable (a : Told r P) (b : Told r G) (c : Told r B)
include T_
include a b in
theorem stair (s : Spot J) :
    Told r (fun i => preamble f (P i) (G i) (d i) s) := by
  obtain ⟨_ | _,j⟩ := s
  · exact a.append (T_.stacked _)
  exact a.append ((T_.stacked n).append (b.append (T_.stacked _)))
include c b in
theorem lounge (s : Spot J) :
    Told r (fun i => appendix f (G i) (B i) (d i) s) := by
  obtain ⟨_ | _,j⟩ := s
  · exact (T_.stacked _).append (b.append ((T_.stacked n).append c))
  exact (T_.stacked _).append c
include b in
theorem corridor (s v : Spot J) :
    Told r (fun i => silence f (G i) (d i) s v) := by
  obtain ⟨_ | _,i⟩ := s <;> obtain ⟨_ | _,j⟩ := v
  · exact T_.stacked _
  · exact (T_.stacked _).append (b.append (T_.stacked _))
  · exact (T_.stacked _).append (b.append (T_.stacked _))
  exact T_.stacked _
end Told

variable (j : I→ℕ) {A : I→Type} {a : (i:I)→Series (A i)}
variable {P G B : I→Tape}
include hq

theorem sizeUp (e : ∀ i,Slot (a i) (P i) (line q (j i)) (B i)) (s : Span q)
    (hj : r.Has (tally ∘ j)) (p : Told r P) (b : Told r B)
    (v : (i:I)→A i→Tree) (h : Manifest A l v) :
    Fleet r l a a v (fun i => v i ∘ ((e i).tune (sweep s (j i))).symm) := by
  let t i := line q (j i)
  let d := fun i => (e i).view
  let shape i := Board (P i) (t i) (B i)
  let w (i:I) := v i ∘ (d i).cast.symm
  have m := h.shift (fun i => ((d i).cast.symm : _ → _))
  change Manifest _ l w at m
  let u (i:I) (z : Pin (P i) × Block q (j i) × Pin (B i)) :=
    w i (z.1,(sweep s (j i)).symm z.2.1,z.2.2)
  let X := Sigma (fun i => Pin (P i))
  have k := within (r:=r.pull (Sigma.fst : X → I)) (l:=l ∘ Sigma.fst) hq (j ∘ (Sigma.fst : X → I)) (Task.BT.map hj (Sigma.fst : X → I) : Regime.Has (r.pull (Sigma.fst : X → I)) _)
    (b.station.pull _) (fun (x:X) y => w x.1 (x.2,y)) (Manifest.localize (s:=fun (x:I) c y => w x (c,y)) m) s
  have z : Fleet r l shape shape w u := Fleet.wind p.station ((terminal hq j hj).product b.station) m k
  have huv : u = (fun i => ((v i ∘ ((e i).tune (sweep s (j i))).symm)) ∘ (d i).cast.symm) := by
    funext i x
    obtain ⟨x,y,b⟩ := x
    change v i _ = v i _
    congr 1
    simp [Slot.tune, Slot.alter,Slot.read,d] -- inside x → ?
  exact Fleet.align v _ d d (huv ▸ z)

theorem shiftUp (e : ∀ i,Axis (a i) (P i) (line q (j i)) (G i) (line q (j i)) (B i))
    (s : Pinpoint q) (hj : r.Has (tally ∘ j)) (p : Told r P) (g : Told r G) (b : Told r B)
    (v : (i:I)→A i→Tree) (h : Manifest A l v) :
    Fleet r l a a v (fun i => v i ∘ ((e i).tune
      (slideOver (fun x => glide (s.stamp (j i) * index q (j i) x)))).symm) := by
  let t i := line q (j i)
  let d := fun i => (e i).view
  let sh i := Path (P i) (t i) (G i) (t i) (B i)
  let w (i:I) := v i ∘ (d i).cast.symm
  have m := h.shift (fun i => ((d i).cast.symm : _ → _))
  change Manifest _ l w at m
  let u (i:I)
      (z : Pin (P i) × Block q (j i) × Pin (G i) × Block q (j i) × Pin (B i)) :=
    w i (z.1,z.2.1,z.2.2.1,(glide (s.stamp (j i) * index q (j i) z.2.1)).symm z.2.2.2.1,z.2.2.2.2)
  let X := Sigma (fun i => Pin (P i))
  have k := Adic.along (r:=r.pull (Sigma.fst : X → I)) (l:=l ∘ Sigma.fst) hq (j ∘ (Sigma.fst : X → I)) (Task.BT.map hj (Sigma.fst : X → I) : Regime.Has (r.pull (Sigma.fst : X → I)) _)
    (g.station.pull _) (b.station.pull _) (fun (x:X) y => w x.1 (x.2,y))
    (Manifest.localize (s:=fun (x:I) c y => w x (c,y)) m) s
  have vl := terminal hq j hj
  have z : Fleet r l sh sh w u := Fleet.wind p.station (vl.product (g.station.product (vl.product b.station))) m k
  have huv : u = (fun i => ((v i ∘ ((e i).tune
      (slideOver (fun x => glide (s.stamp (j i) * index q (j i) x)))).symm)) ∘ (d i).cast.symm) := by
    funext i x
    obtain ⟨x,y,g,t,b⟩ := x
    change v i _ = v i _
    congr 1
    simp [Axis.tune,Axis.bridge,Axis.pair,slideOver,d]
  exact Fleet.align v _ d d (huv ▸ z)

end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Image
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Loom.field_length _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Port.Lag.active_iff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Dims Port Adic
variable {p : ℕ} {J T : Type} [DecidableEq J] {j : ℕ} [NeZero p]
variable {n : ℕ} (f : J ≃ Fin n)
variable {P G B : Tape}

noncomputable section
noncomputable abbrev fieldSlot (s : Spot J) {p j : ℕ} {P G B : Tape} :=
  Slot (arrays f (line p j) P G B) (preamble f P G (field p j) s) (line p j)
    (appendix f G B (field p j) s)
noncomputable abbrev fieldAxis (s q : Spot J) {p j : ℕ} {P G B : Tape} :=
  Axis (arrays f (line p j) P G B) (preamble f P G (field p j) s) (line p j)
    (silence f G (field p j) s q) (line p j) (appendix f G B (field p j) q)

noncomputable def oneStop (s : Spot J) {p j P G B} : fieldSlot f s (p:=p) (j:=j) (P:=P) (G:=G) (B:=B) :=
  Classical.choose (atSlot f _ _ _ _ _ (Adopt.same _) s)
theorem one_use (s : Spot J) {p j} (x : Keys P G B J (Block p j)) (v) :
    (oneStop f s).read x=ask x s ∧ (oneStop f s).alter x v=give x s v :=
  Classical.choose_spec (atSlot f _ _ _ _ _ (Adopt.same _) s) x v

noncomputable def twoStops (s q : Spot J) (h : Lag.early (ranking f) s q) {p j P G B} :
    fieldAxis f s q (p:=p) (j:=j) (P:=P) (G:=G) (B:=B) :=
  Classical.choose (crossing f _ _ _ _ _ (Adopt.same _) s q h)
theorem two_use (s q : Spot J) (h : Lag.early (ranking f) s q) {p j}
    (x : Keys P G B J (Block p j)) (a b) :
    (twoStops f s q h).pair x=(ask x s,ask x q) ∧ (twoStops f s q h).bridge x (a,b) =
      give (give x s a) q b :=
  Classical.choose_spec (crossing f _ _ _ _ _ (Adopt.same _) s q h) x a b

noncomputable def reflect (r : Lag J p) (e : r.legal (ranking f))
    (P G B : Tape) (j : ℕ) : Keys P G B J (Block p j) ≃ Keys P G B J (Block p j) :=
  match r with
  | .width i a => (oneStop f i).tune (sweep a j)
  | .gather i k b => (twoStops f k i e).tune (grab b j)
  | .pivot i k => (twoStops f (false,i) (true,k) (Or.inl ⟨rfl,rfl⟩)).tune (Equiv.prodComm _ _)

include f in
-- number of labels?
theorem walk (r : Lag J p) (e : Lag.legal (ranking f) r)
    (x : Keys P G B J (Block p j)) :
    watcher (reflect f r e _ _ _ j x) = watcher x ∧
    chase (reflect f r e _ _ _ j x) = Lag.fire j (chase x) r := by
  have same (x : Keys P G B J (Block p j)) (a : Spot J) v :
      watcher (give x a v)=watcher x := by unfold give; split <;> rfl
  have listen (x : Keys P G B J (Block p j)) (s : Spot J) :
      hear (chase x) s=index p j (ask x s) := by obtain ⟨_ | _,i⟩ := s <;> rfl
  cases r with
  | width i a =>
    change watcher ((oneStop f i).alter x _) = _ ∧ chase ((oneStop f i).alter x _) = _
    rw [(one_use f i x (ask x i)).1,(one_use f i x _).2, Lag.fire, same]
    refine ⟨rfl,hear_all (fun k => ?_)⟩
    rw [listen, listen, Port.placed, got]
    split
    next eq => subst k; rw [Adic.inj]
    next eq => rw [listen]
  | gather i k b =>
    have ok : Lag.early (ranking f) k i := e
    change watcher ((twoStops f k i e).bridge x _) = _ ∧ chase ((twoStops f k i e).bridge x _) = _
    have d := two_use f k i ok x (ask x k) (grab b j (ask x k,ask x i)).2
    simp only [d.1,grab,slideOver,Equiv.coe_fn_mk] -- simplify pair; maybe no d.2 due DSL
    rw [ (two_use f k i ok x _ _).2,Lag.fire,same,same]
    refine ⟨rfl,hear_all (fun m => ?_)⟩
    rw [listen,listen (x:=x), Port.placed,got]
    by_cases g : m=i
    · subst m
      simp only [ite_true, if_true, listen, Adic.move_nat]
    rw [got]
    by_cases hk : m=k
    · subst m
      simp [listen,g]
    simp [g,hk,listen]
  | pivot i k =>
    let a : Spot J := (false,i)
    let b : Spot J := (true,k)
    have d := two_use f a b (Or.inl ⟨rfl,rfl⟩) x (ask x b) (ask x a)
    change watcher ((twoStops f a b _).bridge x _) = _ ∧ chase ((twoStops f a b _).bridge x _) = _
    simp only [show Axis.pair (twoStops f (false,i) (true,k) _) x = _ from d.1, Equiv.prodComm_apply]
    change watcher ((twoStops f a b _).bridge x (ask x b,ask x a)) = _ ∧
      chase ((twoStops f a b _).bridge x (ask x b,ask x a)) = place (place (chase x) a _) b _
    rw [d.2, same,same]
    refine ⟨rfl,hear_all (fun m => ?_)⟩
    rw [listen,placed,placed,got,got,listen (x:=x)]
    simp_rw [listen]
    by_cases g : m=b <;> by_cases d : m=a <;> simp [g,d] <;> rfl
end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Contract
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Shuttle
open Motif _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo IntegerMultiplication.Port Matrix Finset Tensor
noncomputable section

variable {T : Type} [DecidableEq T] [Fintype T]
attribute [local irreducible] fixture

open Carnival
theorem corridor (w : FPbit) : live (circuit.init w) ∧ live (circuit.sink (route w)) := by
  rw [circuit,init_net,sink_net]
  rcases w with a|a|⟨j,k,r⟩
  · change live (.opening a) ∧ live (.ybox 3 a)
    simp [live, limit]
  · change live (.ybox 0 a) ∧ live (.box 3 a)
    simp [live, limit]
  · have hj : j.val < 3 := j.isLt
    change live (if j.val < 0 then .full else .clear) ∧
      live (if j.val < 3 then .full else .clear)
    simp [live, limit, hj]

theorem flowEnds (j : ℕ) (w : FPbit) :
    deck j (circuit.sink (route w)) - deck j (circuit.init w) = 1 := by
  have ⟨a,b⟩ := corridor w
  ext i k
  have hs := Token.sub (base_record (cited _ b i k) j).1 (base_record (cited _ a i k) j).1
  change Token ((addressFrame _ - addressFrame _) i k)
      ((deck j (circuit.sink (route w)) - deck j _) i k) at hs
  rw [terminals,Matrix.one_apply] at hs
  rw [Matrix.one_apply]
  split_ifs with e
  · rw [ite_eq_left e] at hs; exact hs.unique Token.unit
  rw [ite_eq_right e] at hs; exact hs.unique Token.zero

end
end Net.Shuttle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Horizon
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Dims Optic IntegerMultiplication.Port Adic Net Net.Shuttle
open Matrix
variable {J : Type} [DecidableEq J] [Fintype J] {p j : ℕ} [NeZero p] {P G B : Tape}

noncomputable section

-- abelian group of address actions
variable (M N : Matrix J J (Tower p j))

variable {R L : Type} [Ring R]
variable {n : ℕ} (f : J ≃ Fin n)

noncomputable def recreation (P G B : Tape) (j : ℕ) :
    (l : List (Lag J p)) → (h : ∀ i∈l,i.legal (ranking f)) →
      Equiv.Perm (Keys P G B J (Block p j))
| [],_ => Equiv.refl _
| r::l,h =>
  (reflect f r (h _ List.mem_cons_self) _ _ _ _).trans
    (recreation _ _ _ _ l (fun i ih => h i (List.mem_cons_of_mem _ ih)))
omit [Fintype J] in
theorem fore (l : List (Lag J p)) (h : ∀ i∈l,i.legal (ranking f))
    (x : Keys P G B J (Block p j)) :
    square (recreation f _ _ _ _ l h x) = (l.foldl (Lag.fire j) (chase x),watcher x) := by
  induction l generalizing x with
  | nil => rfl
  | cons r l ih =>
    rw [recreation, Equiv.trans_apply, ih, List.foldl_cons]
    rw [(walk f r _ x).2,(walk f r _ x).1]

theorem outward (l : List (Lag J p)) (h : ∀ i∈l,i.legal (ranking f))
    (flight : ∀ x,l.foldl (Lag.fire j) x=Rank.shear M x) :
    recreation f P G B j l h = tide M P G B := by
  apply Equiv.ext
  intro x
  apply square.injective
  rw [fore,forward,flight]
end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Network
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Net IntegerMultiplication.Port Matrix Finset Strip Optic Dims Adic
variable (J W L : Type) [DecidableEq J] [Fintype J] [Fintype W]

-- certificate amount converts to #calls
namespace Design
open Circuit
noncomputable section
variable {J W L} {p j : ℕ} {discount : ℝ} (d : Design J W L p discount)
variable {P G B : Tape}
noncomputable def path (l k : L) (x : d.way l k) :=
  Classical.choice (d.curve _ _ x)
include d
theorem shape [NeZero p]
    (v : W→Keys P G B J (Block p j)→ZMod 2) (w : W) :
    d.train.physical (breath (d.face j) _ _ _ (ZMod 2)) 0 v (d.route w) =
      travel (tide (1:Matrix J J (Tower p j)) ..) (v w) := by
  rw [endpoint d.train d.polite _ _ _ (fun _ => (1:ZMod 2))
    (by intro a q; rw [one_mul,d.arrived])]
  change (fun y => 1 * ((breath ..).act _ _ y)) = _ -- cannot infer implicit?
  rw [undulate,d.ascend]
  simp

theorem extGate [NeZero p] (l : W→L) (a : Hop W L)
    (v : W→Keys P G B J (Block p j)→ZMod 2) (w : W) :
    Circuit.edges l a.label (breath (d.face j) _ _ _ (ZMod 2)) v w =
    travel (tide (d.face j (a.label w)-d.face j (l w)) ..) (v w) :=
  undulate _ _ _ _

open Net.Shuttle
noncomputable def laced : Design Point FPbit Mark base Net.Motif.sigma := by
  classical
  let f := Fintype.equivFin Point
  refine {
    large := base_large.le
    occupancy := by rw [dim,volume]; norm_num [Motif.radix]
    roles := by
      let : Nonempty Motif.Piece := Shuttle.pieces
      let a : Motif.Piece := Classical.arbitrary _
      exact Fintype.card_pos_iff.mpr (Nonempty.intro (Sum.inl fun _ => a))
    order := f
    train := circuit
    face := deck
    way := Motif.Place.road align
    quota := allow
    curve := ?_
    assigned := smooth
    polite := ok
    route := Motif.Carnival.route
    arrived := exchange
    ascend := flowEnds
    saved := bound }
  intro l k e
  obtain ⟨z,v,g,t⟩ := choiceSchedule l k (ranking f) (well f) e
  exact ⟨⟨z,v,g,t⟩⟩
end
end Design
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Rails
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Code.Task
variable {I K : Type} {w : I→ℝ} {input : I→Tree}

theorem unzip_fixed (D : List K) {A : I→Type} (s : (i:I)→Series (A i))
    (v : (i:I)→K→A i→Tree)
    (h : Carries w input (stackRun s (fun i p => forest (fun k => v i k p) D))) :
    Carries w input (fun i => forest (fun k => stripe (s i) (v i k)) D) := by
  have g := h.small; have t := h.budget
  induction D generalizing input with
  | nil => exact fixture g t _
  | cons a D ih =>
    simp only [forest_cons]
    have e := unpair s _ _ h
    have i := e.out
    let tail := Carries.dropLeft t (Volume.left i) (Volume.right i)
    let acc := Carries.dropRight t (Volume.left i) (Volume.right i)
    have he := e.chain acc; have ht := e.chain tail
    exact he.twice (ih ht g)

/-- narrow transpose in terms of already grouped streams -/
theorem unlay (r : Series K) {A : I→Type} (s : (i:I)→Series (A i)) (v : (i:I)→K→A i→Tree)
    (h : Carries w input (stackRun s fun i p => stripe r (fun k => v i k p))) :
    Carries w input (fun i => stripe r fun k => stripe (s i) (v i k)) := by
  simp_rw [stripe_simple] at h ⊢ -- unfold? nested eta stackRun
  -- slash
  simpa only [stripe_simple] using (unzip_fixed r.explore s v h)
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Fare
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open IntegerMultiplication.Code Strip
variable {I X Y : Type} {r : Regime I} {n l : I→ℕ} {p q v u : I → Tree}

structure Quest (j : Job X) (r : Regime I) (n l : I→ℕ) (use : I → List X) (p q : I → Tree) :
    Prop where
  eligible : ∃ k,∀ e,Tunnel ⟨e,j.issue,j.reply⟩ (mass r n l k) use p q

namespace Quest
variable {j : Job X} {Z : Type} {a b : I → List X}
theorem seam (h : Quest j r n l a p q) (f : Quest j r n l b q v) :
    Quest j r n l (fun i => a i ++ b i) p v := by
  obtain ⟨k,h⟩ := h.eligible; obtain ⟨u,f⟩ := f.eligible
  exact ⟨k+u,fun g => IntegerMultiplication.Code.Tunnel.join (Tunnel.monoT (h g) (mass_le (by omega : k≤k+u)))
    (Tunnel.monoT (f g) (mass_le (by omega : u≤k+u)))⟩

theorem entry (h : Rip r n l p q) :
    Quest j r n l (fun _ => []) p q := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,fun _ => Code.Tunnel.walkway h.runs⟩

theorem board (k : I → X) (h : ∀ i,1≤n i) :
    Quest j r n l (fun i => [k i]) (j.issue ∘ k) (j.reply ∘ k) :=
  ⟨0,fun _ => Code.Tunnel.summon k (unit_mass h 0)⟩
theorem pack (h : Quest j r n l a p q) (v : I→Tree) :
    Quest j r n l a (together p v) (together q v) := by
  obtain ⟨k,h⟩ := h.eligible
  exact ⟨k,fun _ => (h _).surround _⟩
theorem hand (h : Quest j r n l a p q) (i : Rip r n l v p) :
    Quest j r n l a v q := by simpa using (entry i).seam h

end Quest

-- Counted requests, any in address neighborhood γ
structure Hopto (j : Job X) (r : Regime I) (n l : I→ℕ) (zone : I → X → Prop)
    (limit : ℤ) (p q : I→Tree) : Prop where
  safe : ∃ uses : I → List X, (∀ i,∀x∈uses i,zone i x) ∧
    (∀ i, (uses i).length ≤ limit) ∧ Quest j r n l uses p q
namespace Hopto
variable {j : Job X} {e : I → X → Prop} {h f : ℤ}
theorem chain (a : Hopto j r n l e h p q) (b : Hopto j r n l e f q v) :
    Hopto j r n l e (h+f) p v := by
  obtain ⟨c,A,E,K⟩ := a.safe; obtain ⟨d,B,F,L⟩ := b.safe
  exact ⟨fun i => c i ++ d i,fun i x t =>
    Or.elim (List.mem_append.mp t) (A i x) (B i x),fun i => by dsimp; rw [List.length_append]; push_cast; exact add_le_add (E i) (F i),
    K.seam L⟩
theorem monotone (a : Hopto j r n l e h p q) (w : h≤f) :
    Hopto j r n l e f p q := by
  obtain ⟨c,A,E,K⟩ := a.safe
  exact ⟨c,A,fun i => (E i).trans w,K⟩
theorem tarry (a : Rip r n l p q) :
    Hopto j r n l e 0 p q := ⟨fun _ => [],by simp,by simp,Quest.entry a⟩
theorem pack (a : Hopto j r n l e h p q) (v : I→Tree) :
    Hopto j r n l e h (together p v) (together q v) := by
  obtain ⟨c,A,E,K⟩ := a.safe
  exact ⟨c,A,E,K.pack v⟩
theorem preceded (a : Hopto j r n l e h p q) (g : Rip r n l v p) :
    Hopto j r n l e h v q := by simpa using (tarry g).chain a
theorem afterTask (a : Hopto j r n l e h p q) (g : Rip r n l q v) :
    Hopto j r n l e h p v := by simpa using a.chain (tarry g)
theorem doubleg (a : Hopto j r n l e h p q) (b : Hopto j r n l e f p v)
    (o : Alive r n l p) (d : Alive r n l q) (pv : Alive r n l v) :
    Hopto j r n l e (h+f) p (together q v) := by
  have swap (p q : I → Tree) (hp : Alive r n l p) (hc : Alive r n l q) :
      Rip r n l (together p q) (together q p) :=
    (Rip.split (Rip.alivePair hp hc)).2.twice (Rip.split (Rip.alivePair hp hc)).1
  exact (((a.pack p).afterTask (swap q p d o)).chain
    ((b.pack q).afterTask (swap v q pv d))).preceded (o.twice o)

-- fork conserving given sum, include output bounds separately
variable {W : Type} [Fintype W]
theorem finite (s : Series W) (b : W → ℤ) (_h : ∀ w,0≤b w) (v : I → W→Tree)
    (f : ∀ w,Hopto j r n l e (b w) p (fun i => v i w))
    (pv : Alive r n l p) (a : ∀ w, Alive r n l (fun i => v i w))
    (_hn : ∀ i,1≤n i) :
    Hopto j r n l e (∑ w,b w) p (stackRun (fun _ => s) v) := by
  classical
  have L : ∀ k : List W, k.Nodup →
      Alive r n l (fun i => Task.forest (v i) k) ∧
      Hopto j r n l e (k.toFinset.sum b) p (fun i => Task.forest (v i) k) := by
    intro k hk
    induction k with
    | nil =>
      have u : Rip r n l p (fun i => Task.forest (v i) []) := by
        obtain ⟨k,d⟩ := pv; exact ⟨k,fixture d.out d.budget _⟩
      exact ⟨u.idle,by simpa using (tarry u : Hopto j r n l e 0 _ _)⟩
    | cons t k ih =>
      rw [List.nodup_cons] at hk
      obtain ⟨H,Q⟩ := ih hk.2
      refine ⟨Rip.alivePair (a t) H,?_⟩
      simpa only [Task.forest_cons,together,List.toFinset_cons,Finset.sum_insert (show t ∉ k.toFinset by simpa using hk.1)] using
        (f t).doubleg Q pv (a t) H
  unfold stackRun
  simp_rw [stripe_simple]
  have ha : s.explore.toFinset=Finset.univ := by ext; simp [s.complete]
  simpa [ha] using (L s.explore s.nodup).2
end Hopto
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Skein
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Net.Triple.read_spot _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Code Strip
noncomputable section
variable {I J W : Type} [Fintype W] {A T : I→Type} {r : Regime I} {n l : I→ℕ} {p : I→Tree}
variable (s : (i:I)→Series (A i)) (t : (i:I)→Series (T i))
variable (R : Series W) (v : (i:I)→W→A i→T i→Bead)

theorem paint (a : W→Bead)
    (q : Rip r n l p (swatch s t R v)) (d : W) :
    Rip r n l p (cloth s t (fun i x y => ∑ w:W,a w*v i w x y)) := by
  have cells := Fatigue.drill R (fun i w => cloth s t (fun i => v i w) i) q
  classical
  generalize (Finset.univ:Finset W)=S
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      map_open s t (fun i => v i d) (fun _ => (0:Bead)) (Easy.const _) (cells _)
  | insert x S h ih =>
    simp only [Finset.sum_insert h]
    exact duo_open s t (fun i => v i x) _ (fun p => a x*p.1+p.2) (cells x) ih
      (Easy.finite _) (0:Bead) (0:Bead)
theorem pallet (a : W→W→Bead)
    (q : Rip r n l p (swatch s t R v)) :
    Rip r n l p (swatch s t R (fun i w x y => ∑ d:W,a w d*v i d x y)) :=
  Fatigue.dry R _ q.again fun w => paint s t R v (a w) q w

open Net
noncomputable def coat {L O U : Type} (a : Hop W L) (v : W→O→U→Bead) : W→O→U→Bead :=
  fun w x u => a.point 0 (fun k o => v k o u) w x
theorem bright {L} (a : Hop W L)
    (q : Rip r n l p (swatch s t R v)) :
    Rip r n l p (swatch s t R (fun i => coat a (v i))) := by
  classical
  let m w k := Net.Amount.read (0:Bead) (a.coeff w k) + if k=w then 1 else 0
  have g := pallet s t R v m q
  have e : (fun i w x y => ∑ d:W,m w d*v i d x y) = fun i => coat a (v i) := by
    funext i w x z
    simp [m,coat,Hop.point,Hop.run,add_mul, Finset.sum_add_distrib,ite_mul,add_comm]
  simpa only [e] using g

variable (W)
-- estimates independent of d
variable {W}
omit [Fintype W] in
theorem clear (d : Station r s) (h : ∀ i,(t i).count≤l i) :
    Alive r (fun i => (s i).count) l (swatch s t R v) :=
  Fatigue.entire R _ d.1 fun w => cloth_size s t d (fun i => v i w) h

end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Priority
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Dims Adic Code
variable {J L W : Type} [DecidableEq J] [Fintype J] [Fintype W]
variable {p : ℕ} {discount : ℝ}
noncomputable section

variable (p) (P G B : Tape)

variable {p}
namespace Stair
variable {D k : ℕ}

theorem small (h : 2≤D) (v : Stair D p k) : v.ticket.count ≤ (2*p+24)*(v.supplyLimit+1) := by
  obtain ⟨a,b,c⟩ := v.entries
  have ha := entry_size v.north (fun i e => (a i e).2)
  have hb := entry_size v.isle (fun i e => (b i e).2)
  have hc := entry_size v.south (fun i e => (c i e).2)
  have l := v.lock
  have e := Nat.mul_le_mul_left (2*p+2) (show v.north.length+v.isle.length+v.south.length≤v.supplyLimit by omega)
  have g := beacon_size D k h
  change (beacon D k).count+size (_,_,_)+1 ≤ _
  rw [size_prod,size_prod]
  simp only [Nat.mul_add] at e ⊢
  simp only [Nat.add_mul] at *
  omega
end Stair

structure Boll (D p : ℕ) (W : Type) (k : ℕ) where
  site : Stair D p k
  cargo : ℕ
  option : SpanKey site.north site.isle site.south (Block p (D^k))→Frame W cargo k→Bead

noncomputable abbrev Where (D p : ℕ) (W : Type) := Sigma (Boll D p W)

namespace Where
open Adic
variable {D : ℕ}
noncomputable abbrev site (w : Where D p W) := w.2.site
noncomputable abbrev plates (w : Where D p W) :=
  stock p w.site.north w.site.isle w.site.south (D^w.1)
noncomputable abbrev cap (R : Series W) (w : Where D p W) (t) := strip (skein W R w.2.cargo w.1) (w.2.option t)
noncomputable def government (D p : ℕ) (W : Type) (h : 2≤D) :
    Regime (Where D p W) where
  scale w := w.site.supplyLimit
  header w := w.site.ticket
  gauge := ⟨1,2*p+24, fun w => by simpa using w.2.site.small h⟩

noncomputable def current (R : Series W) : Job (Where D p W) where
  issue w := .fork w.site.ticket (stripe w.plates (cap R w))
  reply w := stripe w.plates ((cap R w) ∘ swapper _ _ _)

-- polymorphic indices having Regime.Has Stair.ticket
variable {I : Type} {r : Regime I}
omit [Fintype W] in
theorem station_t (w : I → Where D p W) (hp : 2≤p)
    (h : Regime.Small r fun i => (w i).site.ticket) :
    Station r (fun i => plates (w i)) := by
  let : NeZero p := ⟨by omega⟩
  obtain ⟨a,b,c⟩ := ticket_told (Sigma.fst ∘ w) (fun i => (w i).site) h
  have f := terminal hp (fun i => D^(w i).1) (signals (Sigma.fst ∘ w) (fun i => (w i).site) h).2.1
  exact a.station.product (f.product (b.station.product (f.product c.station)))
end Where
end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Rotor
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Dims Code Adic Net Port
variable {I J L W : Type} [DecidableEq J] [Fintype J] [Fintype W]
variable {p : ℕ} {discount : ℝ}

-- undye permits flat keys. Use existence so we don't compute any casts.
noncomputable section
omit [DecidableEq J] in
theorem condensed (p k : ℕ) (f : J≃Fin (dim J)) :
    Nonempty (Adopt (threads (line p (dim J^k)) f)
      (line p (dim J^(k+1)))) := by
  rw [pow_succ']
  unfold line
  rw [← rack_eq]
  exact ⟨undye _ f (Adopt.same _)⟩
noncomputable def condensate (p k : ℕ) (f : J≃Fin (dim J)) :=
  Classical.choice (condensed p k f)

variable (p k : ℕ) (f : J ≃ Fin (dim J)) (P G B : Tape)
noncomputable def depthAdopt :
    Adopt (arrays f (line p (dim J^k)) P G B)
      (stock p P G B (dim J^(k+1))) :=
  let v := condensate p k f
  (Adopt.same _).split (v.split ((Adopt.same _).split (v.split (Adopt.same _))))
omit [DecidableEq J] in
theorem preserved (a : Keys P G B J (Block p (dim J^k))) :
    (depthAdopt p k f P G B).cast (swapper _ _ _ a) =
      swapper _ _ _ ((depthAdopt p k f P G B).cast a) := rfl

variable {p k P G B}
variable {f}
-- only cross s.1=false q.1=true
noncomputable def infant (v : Stair (dim J) p (k+1)) (hq : 2≤p)
    (f : J ≃ Fin (dim J)) (i j : J) : Stair (dim J) p k where
  supplyLimit := v.supplyLimit
  north := preamble f v.north v.isle (field p (dim J^k)) (false,i)
  south := appendix f v.isle v.south (field p (dim J^k)) (true,j)
  isle := silence f v.isle (field p (dim J^k)) (false,i) (true,j)
  tame := by
    simp only [preamble_false,appendix_true,silence_false_true]
    intro a e
    simp only [List.mem_append] at e
    have A (h : a∈v.north ∨ a∈v.isle ∨ a∈v.south) := v.tame a (by simp; tauto)
    have E : ∀ n, a∈Rack (field p (dim J^k)) n → 2≤a ∧ a≤p := fun n => allRack _ n _ (ivory hq)
    rcases e with ((((e|e))|(e|e|e))|e|e)
    · exact A (.inl e)
    · exact E _ e
    · exact E _ e
    · exact A (.inr (.inl e))
    · exact E _ e
    · exact E _ e
    · exact A (.inr (.inr e))
  lock := by
    have e := length_cross f v.north v.isle v.south (field p (dim J^k)) (false,i) (true,j) (.inl ⟨rfl,rfl⟩)
    rw [field_length] at e
    have h := v.lock
    rw [pow_succ, ← Nat.mul_assoc] at h
    exact e.le.trans h

noncomputable abbrev nextStop (p k : ℕ) (f : J ≃ Fin (dim J)) (i j : J) {P G B : Tape} :=
  twoStops (p:=p) (j:=dim J^k) (P:=P) (G:=G) (B:=B) f (false,i) (true,j) (.inl ⟨rfl,rfl⟩)
noncomputable def infancy (v : Stair (dim J) p (k+1)) (hq : 2≤p) (f : J ≃ Fin (dim J)) (i j : J) :
    Adopt (arrays f (line p (dim J^k)) v.north v.isle v.south)
      (stock p (infant v hq f i j).north (infant v hq f i j).isle (infant v hq f i j).south (dim J^k)) :=
  (nextStop p k f i j).view

theorem infancyAlter (v : Stair (dim J) p (k+1)) (hq : 2≤p)
    [NeZero p] (f : J≃Fin (dim J)) (i j : J)
    (t : SpanKey (infant v hq f i j).north (infant v hq f i j).isle (infant v hq f i j).south (Block p (dim J^k))) :
    (infancy v hq f i j).cast.symm (swapper _ _ _ t) =
      (reflect f (Lag.pivot i j) (p:=p) trivial v.north v.isle v.south (dim J^k)).symm
        ((infancy v hq f i j).cast.symm t) := by
  let e := nextStop (P:=v.north) (G:=v.isle) (B:=v.south) p k f i j
  change e.view.cast.symm (swapper _ _ _ t) = (e.tune (Equiv.prodComm _ _)).symm (e.view.cast.symm t)
  apply e.view.cast.injective
  change _ = e.view.cast (e.bridge _ _)
  rw [Axis.changed]
  simp [Axis.pair,swapper,Equiv.prodComm]
  have h := Equiv.apply_symm_apply e.view.cast t
  refine (Equiv.apply_symm_apply e.view.cast _).trans ?_
  exact congrArg (fun a : @SpanKey (infant v hq f i j).north
    (infant v hq f i j).isle (infant v hq f i j).south (Block p (dim J^k)) =>
      (a.1, a.2.2.2.1, a.2.2.1, a.2.1, a.2.2.2.2)) h.symm

end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Graduate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Code Dims Net Adic Port Strip.Optic
variable {I J W : Type} [DecidableEq J] [Fintype J] [Fintype W] {p : ℕ}
variable {k : I→ℕ} {r : Regime I} (P : (i:I)→Stair (dim J) p (k i+1))
variable (f : J≃Fin (dim J)) (R : Series W)
noncomputable section
noncomputable abbrev ringArea (i:I) :=
  arrays f (line p (dim J^k i)) (P i).north (P i).isle (P i).south
-- spect consecutive chunk. basic setup
omit [DecidableEq J] in
theorem priority [NeZero p] (hp : 2 ≤ p) (h : r.Small (fun i => (P i).ticket)) :
    Station r (ringArea P f) := by
  let w (i:I) : Where (dim J) p Unit := ⟨k i+1, P i,0,fun _ _ => 0⟩
  have c := Where.station_t w hp h
  let e i := depthAdopt p (k i) f (P i).north (P i).isle (P i).south
  have d (i:I) : (ringArea P f i).count=(w i).plates.count := (e i).cost
  unfold Station
  simp_rw [d]
  exact c
variable (hc : I → ℕ)
-- allowance for local cargo width (choose arbitrary upper)
variable (l : I→ℕ) (m : ∀ i,(shaped (k:=k) R hc i).count≤l i)

noncomputable def familyZone (P : (i:I) → Stair (dim J) p (k i+1)) (f : J ≃ Fin (dim J))
    (hc : I→ℕ) (i : I) (x : Where (dim J) p W) :=
  x.1=k i ∧ x.site.supplyLimit=(P i).supplyLimit ∧ x.2.cargo=hc i ∧
    x.plates.count=(ringArea P f i).count
noncomputable abbrev report (P : (i:I) → Stair (dim J) p (k i+1)) (f : J ≃ Fin (dim J))
    (R : Series W) (r : Regime I) (hc : I→ℕ) (l : I→ℕ) (g : ℤ) :=
  Hopto (Where.current R) r (fun i => (ringArea P f i).count) l (familyZone P f hc) g

noncomputable abbrev liveData (v : (i:I)→fieldView P i→fuel (W:=W) (k:=k) hc i→Bead) :=
  cloth (ringArea P f) (shaped R hc) v
variable [NeZero p]
noncomputable def drive (q : Lag J p) (h : q.legal (ranking f)) (i:I) :=
  reflect f q h (P i).north (P i).isle (P i).south (dim J^k i)
theorem freeRide (hp : 2≤p) (H : r.Small fun i => (P i).ticket)
    (q : Lag J p) (z : q.legal (ranking f)) (d : q.prices=0)
    (T : (i:I)→Type) (t : (i:I)→Series (T i)) (l : I→ℕ) (m : ∀ i,(t i).count≤l i)
    (v : (i:I)→fieldView P i→T i→Bead) :
    Drive r (fun i=>(ringArea P f i).count) l (cloth (ringArea P f) t v)
      (cloth (ringArea P f) t (fun i => travel (drive P f q z i) (v i))) := by
  let D := fun i => dim J^k i
  let O := fun i => field p (D i)
  obtain ⟨_,u⟩ := levels P H
  have hn := Told.carrier hp D u
  obtain ⟨a,b,c⟩ := Where.ticket_told (fun i => k i+1) P H
  have h := visible t v m
  cases q with
  | width x alpha =>
    exact sizeUp hp D (fun i => oneStop f x (P:=(P i).north) (G:=(P i).isle) (B:=(P i).south)) alpha u
      (hn.stair f a b x) (hn.lounge f b c x) _ h
  | gather x y alpha =>
    exact shiftUp hp D (fun i => twoStops f y x z (P:=(P i).north) (G:=(P i).isle) (B:=(P i).south)) alpha u
      (hn.stair f a b y) (hn.corridor f b y x) (hn.lounge f b c x) _ h
  | pivot _ _ => contradiction

-- one child call
variable (v : (i:I) → fieldView P i → Frame W (hc i) (k i) → Bead)
include m
omit [Fintype W] in
theorem single (hp : 2≤p) (H : r.Small fun i => (P i).ticket)
    (a b : J) :
    report P f R r hc l 1
      (together r.header (liveData P f R hc v))
      (liveData P f R hc (fun i => travel (drive P f (.pivot a b) trivial i) (v i))) := by
  let q i := infant (P i) hp f a b
  let h i := infancy (P i) hp f a b
  let C (i:I) : Where (dim J) p W :=
    ⟨k i,q i,hc i,v i ∘ (h i).cast.symm⟩
  let N i := (ringArea P f i).count
  refine {
    safe := ⟨fun i => [C i],by
      intro i x e
      rcases List.mem_singleton.mp e with rfl
      exact ⟨rfl,rfl,rfl,(h i).cost.symm⟩,
      by simp,?_⟩ }
  have s := priority P f hp H
  have hx := cloth_size _ _ s v m
  -- synthesize q.ticket
  obtain ⟨Y,y⟩ := levels P H
  let O i := field p (dim J ^ k i)
  have g := Told.carrier hp _ y
  obtain ⟨u,t,z⟩ := Where.ticket_told (fun i => k i+1) P H
  have small : r.Small (fun i => (q i).ticket) :=
    Y.pair (Regime.Has.pair ((g.stair f u t (false,a)).shape)
      (Regime.Has.pair ((g.corridor f t (false,a) (true,b)).shape) ((g.lounge f t z (true,b)).shape)))
  have produce : Rip r N l (together r.header (liveData P f R hc v)) (together (fun i => (q i).ticket)
      (liveData P f R hc v)) := (Rip.header s.1 small).left hx
  have before : together (fun i => (q i).ticket) (liveData P f R hc v) =
      (Where.current R).issue ∘ C := by
    funext i
    apply congrArg (Tree.fork (q i).ticket)
    change stripe (ringArea P f i) _ = stripe _ (fun y => strip _ (v i ((h i).cast.symm y)))
    rw [(h i).packet]
    simp [Function.comp_def]
    rfl
  have after0 : liveData P f R hc (fun i => travel (drive P f (.pivot a b) trivial i) (v i)) =
      (Where.current R).reply ∘ C := by
    funext i
    change stripe (ringArea P f i) (fun x => strip _ (v i ((drive P f (.pivot a b) trivial i).symm x))) =
      stripe _ (fun y => strip _ (v i ((h i).cast.symm (swapper _ _ _ y))))
    rw [(h i).packet]
    apply congrArg (stripe _)
    ext x
    dsimp only [Function.comp_def]
    rw [infancyAlter,Equiv.symm_apply_apply]
    rfl
  rw [before] at produce
  rw [after0]
  exact (Quest.board C s.1).hand produce

omit [Fintype W] in
theorem crossingDo (hp : 2≤p) (H : r.Small fun i => (P i).ticket)
    (q : Lag J p) (z : q.legal (ranking f)) :
    report P f R r hc l q.prices
      (together r.header (liveData P f R hc v))
      (liveData P f R hc (fun i => travel (drive P f q z i) (v i))) := by
  cases q with
  | pivot a b => exact single P f R hc l m v hp H a b
  | width a c => exact Hopto.tarry (freeRide P f hp H (.width a c) z rfl _ (shaped R hc) l m v)
  | gather a b c => exact Hopto.tarry (freeRide P f hp H (.gather a b c) z rfl _ (shaped R hc) l m v)
end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Concert
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Net Strip Strip.Optic Adic Code Port
variable {I J W L : Type} [DecidableEq J] [Fintype J] [Fintype W]
variable {p : ℕ} [NeZero p] {discount : ℝ}
variable {k : I→ℕ} {r : Regime I} (P : (i:I)→Stair (dim J) p (k i+1))
variable (d : Design J W L p discount) (R : Series W) (hc l : I→ℕ)
variable (m : ∀ i,(shaped (k:=k) R hc i).count≤l i)
variable (H : r.Small fun i => (P i).ticket)
variable (v : (i:I)→fieldView P i→fuel (W:=W) (k:=k) hc i→Bead)
noncomputable section
include m H
omit m in
theorem fuse {a b c : I→Tree} {u w}
    (z : report P d.order R r hc l u (together r.header a) b)
    (y : report P d.order R r hc l w (together r.header b) c)
    (s : Alive r (fun i => (ringArea P d.order i).count) l a)
    (t : Alive r (fun i => (ringArea P d.order i).count) l b) :
    report P d.order R r hc l (u+w) (together r.header a) c := by
  let N := fun i => (ringArea P d.order i).count
  have D : ∀ i,1≤N i := (priority P d.order d.large H).1
  have hx := Rip.header (l:=l) (r:=r) D Regime.self
  have ah := hx.idle
  have q := Rip.alivePair ah s
  have ty := Rip.split q |>.1
  exact (((z.pack r.header).preceded (q.twice ty)).afterTask
    ((Rip.split (Rip.alivePair t ah)).2.twice (Rip.split (Rip.alivePair t ah)).1)).chain y

omit m in
theorem work (m : ∀ i,(shaped (k:=k) R hc i).count≤l i) (M : List (Lag J p)) (h : ∀ a∈M,a.legal (ranking d.order)) :
    report P d.order R r hc l (M.map Lag.prices).sum
      (together r.header (liveData P d.order R hc v))
      (liveData P d.order R hc (fun i => travel (recreation d.order
        (P i).north (P i).isle (P i).south (dim J^k i) M h) (v i))) := by
  have u := priority P d.order d.large H
  have f (v : (i:I)→fieldView P i→fuel (W:=W) (k:=k) hc i→Bead) := cloth_size _ _ u v m
  induction M generalizing v with
  | nil => exact Hopto.tarry (Drive.self u.1 (f v))
  | cons a M ih =>
    have e := crossingDo P d.order R hc l m v d.large H a (h _ List.mem_cons_self)
    specialize ih (fun i => travel (drive P d.order a (h _ List.mem_cons_self) i) (v i)) (fun x h' => h x (List.mem_cons_of_mem _ h'))
    -- placeholder proof goal
    have g := fuse P d R hc l H e ih (f _) (f _)
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    exact g -- recreation.defeq

theorem contracted (A C : L) (h : d.way A C) :
    report P d.order R r hc l (d.quota A C)
      (together r.header (liveData P d.order R hc v))
      (liveData P d.order R hc (fun i => travel
        (tide (d.face (dim J^k i) C-d.face (dim J^k i) A) (P i).north (P i).isle (P i).south) (v i))) := by
  let o := d.path A C h
  have e := work P d R hc l H v m o.moves o.ok
  have h0 i := outward (d.face (dim J^k i) C-d.face (dim J^k i) A)
      (P:=(P i).north) (G:=(P i).isle) (B:=(P i).south) d.order o.moves o.ok (o.goal (dim J^k i))
  apply (show report P d.order R r hc l _ _ _ from ?_).monotone o.paid
  simpa only [h0] using e

variable (V : View P hc W)

noncomputable abbrev here := swatch (ringArea P d.order) (shaped R hc) R V
open Circuit
noncomputable def prepare (A : W→L) (a : Hop W L) (V : View P hc W) : View P hc W :=
  fun i w x o => edges A a.label
    (breath (d.face (dim J^k i)) _ _ _ (ZMod 2)) (fun w x => V i w x o) w x
theorem timbers (A : W→L) (a : Hop W L)
    (t : ∀ w,d.way (A w) (a.label w)) :
    report P d.order R r hc l (∑ w,d.quota (A w) (a.label w))
      (together r.header (here P d R hc V))
      (here P d R hc (fun i => coat a (prepare P d hc A a V i))) := by
  have u := priority P d.order d.large H
  have n0 := u.1
  let N i := (ringArea P d.order i).count
  have hx := Rip.header (r:=r) (l:=l) n0 Regime.self
  have f (v : View P hc W) (w : W) := cloth_size _ _ u (fun i => v i w) m
  have g (v : View P hc W) : Alive r N l (here P d R hc v) := clear _ _ R v u m

  have z : report P d.order R r hc l (∑ w,d.quota (A w) (a.label w))
      (together r.header (here P d R hc V))
      (here P d R hc (prepare P d hc A a V)) := by
    apply Hopto.finite (v:=fun i w => liveData P d.order R hc (fun i => prepare P d hc A a V i w) i)
      R
    · intro w
      have := (d.path _ _ (t w)).paid
      exact le_trans (Int.natCast_nonneg _) this
    · intro w
      have x := (Fatigue.drill (r:=r) (n:=N) (l:=l) R (fun i w => liveData P d.order R hc (fun i => V i w) i)
        (g V) w).right hx
      refine (show report P d.order R r hc l _ _ _ from ?_).preceded x
      have e := contracted P d R hc l m H (fun i => V i w) _ _ (t w)
      have idn : (fun i => prepare P d hc A a V i w) = fun i => travel
          (tide (d.face (dim J^k i) (a.label w)-d.face (dim J^k i) (A w))
            (P i).north (P i).isle (P i).south) (V i w) := by
        funext i b o
        exact congrFun (Design.extGate d A a (fun w b => V i w b o) w) b
      simpa only [← idn] using e -- stackRun eta def
    · exact Rip.alivePair hx (g _)
    · exact f _
    exact n0
  exact z.afterTask (bright _ _ R (prepare P d hc A a V) a (g _))

omit m in
theorem action (m : ∀ i,(shaped (k:=k) R hc i).count≤l i) (i0 : W→L) (as : List (Hop W L))
    (t : (Circuit.mk i0 as).smooth d.way) :
    report P d.order R r hc l (∑ w:W,Circuit.costOf (fun _ => d.quota) i0 as w)
      (together r.header (here P d R hc V))
      (here P d R hc (fun i w x o => Circuit.thread
        (breath (d.face (dim J^k i)) _ _ _ (ZMod 2)) 0 i0 as (fun w x => V i w x o) w x)) := by
  have u := priority P d.order d.large H
  have g (v : View P hc W) := clear _ _ R v u m
  induction as generalizing i0 V with
  | nil =>
    simp only [Circuit.costOf,Pi.zero_apply, Finset.sum_const_zero, thread]
    exact Hopto.tarry (Drive.self u.1 (g V))
  | cons a as ih =>
    simp only [Circuit.smooth,Circuit.trail,List.map_cons,List.isChain_cons_cons] at t
    have z := timbers P d R hc l m H V i0 a (fun w => (t w).1)
    have h' (w) := (t w).2
    -- proof
    specialize ih (fun i => coat a (prepare P d hc i0 a V i)) a.label h'
    have c := fuse P d R hc l H z ih (g _) (g _)
    simp only [Circuit.costOf,Finset.sum_add_distrib]
    exact c

theorem star :
    report P d.order R r hc l (∑ w:W,d.train.cost (fun _ => d.quota) w)
      (together r.header (here P d R hc V))
      (here P d R hc (fun i w => travel (tide (1:Matrix J J (Tower p (dim J^k i)))
        (P i).north (P i).isle (P i).south) (V i (d.route.symm w)))) := by
  have h := action P d R hc l H V m _ _ d.assigned
  have q : (fun (i:I) (w:W) (x:fieldView P i) (o:Frame W (hc i) (k i)) =>
        thread (breath (d.face (dim J^k i)) _ _ _ (ZMod 2)) 0 d.train.init d.train.ops (fun w x => V i w x o) w x)
      = (fun i w => travel (tide (1:Matrix J J (Tower p (dim J^k i)))
        (P i).north (P i).isle (P i).south) (V i (d.route.symm w))) := by
    funext i w x o
    obtain ⟨j,rfl⟩ := d.route.surjective w
    rw [Equiv.symm_apply_apply]
    exact congrFun (Design.shape d (fun w x => V i w x o) j) x
  simpa only [q,Circuit.cost] using h
end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Cube
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Net Strip Adic Port Strip.Optic Dims Code
variable {I J W L Z : Type} [Fintype J] [DecidableEq J] [Fintype W] {p : ℕ} [NeZero p]
variable {k : I→ℕ} {j : ℕ}
variable {P G B : Tape}
noncomputable section
-- rotation preparatory and finishing
-- D ↤ D-H. finish D ↤ -D+H.
noncomputable def upper (close : Bool) (i : J) : List (Lag J p) :=
  (bif close then [Lag.width (true,i) Span.one.opposite,Lag.gather (true,i) (false,i) Pinpoint.unit]
   else [Lag.gather (true,i) (false,i) Pinpoint.unit.opposite])
omit [DecidableEq J] in
theorem upper_clean (c : Bool) (i : J) {p} (f : J ≃ Fin (dim J)) :
    ∀ l∈upper (p:=p) c i,l.legal (ranking f) ∧ l.prices=0 := by
  cases c <;> intro l hl <;> simp [upper] at hl
  · subst l; simp [Lag.legal,Lag.early,Lag.prices]
  rcases hl with rfl | rfl <;> simp [Lag.legal,Lag.prices,Lag.early]
omit [Fintype J] [NeZero p] in
theorem upper_ran (c : Bool) (i : J) (v : Duplex J (Tower p j)) :
    (upper c i).foldl (Lag.fire j) v=(v.1,Function.update v.2 i (effect c v i)) := by
  cases c
  · simp [upper,Lag.fire,place,hear,effect,sub_eq_add_neg]
  simp [upper,Lag.fire,hear,place,effect,sub_eq_add_neg,add_comm]

noncomputable def initial (c : Bool) (u : List J) : List (Lag J p) := u.flatMap (upper c)
omit [DecidableEq J] in
theorem initial_clean (c : Bool) (l : List J) {p} (f : J ≃ Fin (dim J)) :
    ∀ a ∈ initial (p:=p) c l, a.legal (ranking f) ∧ a.prices=0 := by
  intro a b
  obtain ⟨i,_,e⟩ := List.mem_flatMap.mp b
  exact upper_clean c i f _ e
omit [Fintype J] [NeZero p] in
theorem initial_fuel (c) (l : List J) (s : l.Nodup) (v : Duplex J (Tower p j)) :
    (initial c l).foldl (Lag.fire j) v =
      (v.1,fun i => if i ∈ l then effect c v i else v.2 i) := by
  induction l generalizing v with
  | nil => simp [initial]
  | cons i l ih =>
    simp only [List.nodup_cons] at s
    change (upper c i ++ initial c l).foldl _ _ = _
    rw [List.foldl_append,upper_ran,ih s.2]
    congr 1
    ext o
    by_cases e : o=i
    · subst o; simp [s.1]
    simp [List.mem_cons,e,effect]

variable (f : J ≃ Fin (dim J))
noncomputable def stages (P G B : Tape) (c : Bool) (p j : ℕ) [NeZero p] :
    Equiv.Perm (Keys P G B J (Block p j)) :=
  let l := (Series.arbitrary J).explore
  recreation f _ _ _ _ (initial c l) (fun a h => (initial_clean c l f a h).1)

theorem endOf (c : Bool) (x : Keys P G B J (Block p j)) :
    square (stages f P G B c p j x) = (((chase x).1,effect c (chase x)),watcher x) := by
  rw [stages,fore,initial_fuel c _ (Series.nodup _) (chase x)]
  simp_rw [Series.complete (Series.arbitrary J),ite_true]

noncomputable def flip (P G B : Tape) (J A : Type) : Equiv.Perm (SpanKey P G B (J→A)) :=
  ⟨swapper P G B,swapper P G B,by intro; rfl,by intro; rfl⟩
theorem third :
    ((stages f P G B false p j).trans (tide (1:Matrix J J (Tower p j)) P G B)).trans
      (stages f P G B true p j) = flip P G B J (Block p j) := by
  ext x : 1
  apply square.injective
  have q (c) (x : Keys P G B J (Block p j)) : chase (stages f P G B c p j x) = ((chase x).1,effect c (chase x)) ∧
      watcher (stages f P G B c p j x)=watcher x := Prod.ext_iff.mp (endOf f c x)
  have t (x : Keys P G B J (Block p j)) : chase (tide (1:Matrix J J (Tower p j)) _ _ _ x) =
      ((chase x).1+(chase x).2,(chase x).2) ∧ watcher (tide (1:Matrix J J (Tower p j)) P G B x)=watcher x := by
    have h := Prod.ext_iff.mp (forward (1:Matrix J J (Tower p j)) x)
    simpa only [square,Lens,Equiv.coe_fn_mk,Shuttle.Rank.shear,Matrix.one_mulVec] using h
  change (chase _,watcher _)=(( (chase x).2,(chase x).1),watcher x)
  simp only [Equiv.trans_apply,(q ..).1,(q ..).2,(t ..).1,(t ..).2]
  congr 2 <;> ext i <;> simp [effect,sub_eq_add_neg, add_comm]

variable {r : Regime I} (P : (i:I)→Stair (dim J) p (k i+1)) (l : I→ℕ)
variable (hp : 2≤p) (H : r.Small fun i => (P i).ticket)
variable {A : I→Type} (s : (i:I)→Series (A i))
variable (m : ∀ i,(s i).count≤l i) (v : (i:I)→fieldView P i → A i→Bead)
include m hp H
theorem curtain (c : Bool) :
    Drive r (fun i => (ringArea P f i).count) l (cloth (ringArea P f) s v)
      (cloth (ringArea P f) s (fun i => travel
        (stages f (P i).north (P i).isle (P i).south c p (dim J^k i)) (v i))) := by
  suffices hs : ∀ l' : List (Lag J p),
      (h : ∀ i∈l',i.legal (ranking f)) → (g : ∀ i∈l',i.prices=0) →
      Drive r (fun i=>(ringArea P f i).count) l (cloth (ringArea P f) s v)
        (cloth (ringArea P f) s (fun i => travel (recreation f
          (P i).north (P i).isle (P i).south (dim J^k i) l' h) (v i))) by
    exact hs _ _ (fun a h => (initial_clean c _ f a h).2)
  intro e h g
  have u := priority P f hp H
  induction e generalizing v with
  | nil => exact Drive.self u.1 (cloth_size _ _ u v m)
  | cons a e ih =>
    have v0 := freeRide P f hp H a (h _ List.mem_cons_self) (g _ List.mem_cons_self) _ s l m v
    exact Drive.pipe v0 (ih _ (fun i hi => h _ (List.mem_cons_of_mem _ hi))
        (fun i hi => g _ (List.mem_cons_of_mem _ hi)))
omit hp H m in
theorem corner_value {i : I} (u : Keys (P i).north (P i).isle (P i).south J (Block p (dim J^k i))→Z) :
    travel (stages f (P i).north (P i).isle (P i).south true p _)
      (travel (tide (1:Matrix J J (Tower p _)) (P i).north (P i).isle (P i).south)
        (travel (stages f (P i).north (P i).isle (P i).south false p _) u)) =
      u ∘ (swapper _ _ _) := by rw [succession _ _ u,succession,third f]; rfl
end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Canal
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Net Strip Dims Adic Code Port Optic
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W]
variable {p : ℕ} [NeZero p] {discount : ℝ} {k : I→ℕ}
variable {r : Regime I} (P : (i:I)→Stair (dim J) p (k i+1))
variable (d : Design J W L p discount) (R : Series W) (c : I→ℕ)

noncomputable abbrev level (i:I) := ringArea P d.order i

noncomputable section
set_option backward.isDefEq.respectTransparency false in
-- reduce defeq issues -- maybe option unknown
omit [NeZero p] in
theorem tray {n l : I→ℕ} (w : (i:I) → fieldView P i → wideView (W:=W) (k:=k) c i→Bead)
    (x : I→Tree) (hL : Rip r n l x (cloth (level P d) (fun i => skein W R (c i) (k i+1)) w)) :
    Rip r n l x (here P d R c (fun i h a y => w i a (show wideView _ i from (y,h)))) := by
  let v (i:I) (a) (x : fuel c (W:=W) (k:=k) i × W) := w i a (show wideView _ i from x)
  exact extract _ (level P d) (fun i => shaped R c i) v hL

theorem panel (H : r.Small fun i => (P i).ticket)
    (w : (i:I) → fieldView P i → wideView (W:=W) (k:=k) c i → Bead) :
    let m := totalLoom (k:=k) (W:=W) c
    let T i := skein W R (c i) (k i+1)
    let s := level P d
    let A := cloth s T
    report P d.order R r c m
      (∑ w:W,d.train.cost (fun _ => d.quota) w)
      (together r.header (A w)) (A (fun i => w i ∘ swapper _ _ _)) := by
  dsimp only
  let s := level P d
  let m := totalLoom (k:=k) (W:=W) c
  let T (i:I) := skein W R (c i) (k i+1)
  let A (x : (i:I)→fieldView P i→wideView (W:=W) (k:=k) c i → Bead) := cloth s T x
  let pre (i:I) (f : fieldView P i → wideView (k:=k) (W:=W) c i→Bead) :=
    travel (stages d.order (P i).north (P i).isle (P i).south false p (dim J^k i)) f
  let T0 i := tide (1:Matrix J J (Tower p (dim J^k i))) (P i).north (P i).isle (P i).south
  have u := priority P d.order d.large H
  have g (i:I) : (T i).count ≤ m i := by rw [strands]
  have ge (i:I) : (shaped R c (k:=k) i).count ≤ m i := by
    simp only [shaped,strands,totalLoom,m,pow_succ]
    rw [← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ d.roles
  let v := fun i (h:W) a (y : Frame W (c i) (k i)) => pre i (w i) a (show Frame W (c i) (k i+1) from (y,h))
  have hx := star P d R c m ge H v
  let n i := (s i).count
  have entrance : Drive r n m (A w) (A (fun i => pre i (w i))) :=
    curtain d.order P m d.large H T g w false
  have u0 := Rip.twice (Rip.split entrance.again).1 (tray P d R c _ _ entrance)
  let X (i:I) := here P d R c (fun i w => travel (T0 i) (v i (d.route.symm w))) i
  have Xok : Alive r n m X := clear s (shaped R c) R _ u ge
  let surface : View P c W := fun i w x o => travel (T0 i) (v i w) x o
  have cells (w : W) : Rip r n m X (liveData P d.order R c (fun i => surface i w)) := by
    have e := Fatigue.drill R (fun i w => liveData P d.order R c (fun i => travel (T0 i) (v i (d.route.symm w))) i)
      Xok (d.route w)
    simpa only [Equiv.symm_apply_apply] using e
  have hd : Nonempty W := Fintype.card_pos_iff.mp d.roles
  let t := Classical.choice hd
  let y := fun i => travel (T0 i) (pre i (w i))
  have combine : Rip r n m X (A y) :=
    restore s (shaped R c) R
      (fun i a (b : fuel (k:=k) (W:=W) c i × W) => y i a (show Frame W (c i) (k i+1) from b)) 0 t cells
  have exitTask := combine.twice Xok -- not need
  let U := together r.header (A w)
  have stepped : report P d.order R r c m _ U X := hx.preceded u0
  -- pipe blanket here to output using curtain
  have liftq := curtain d.order P m d.large H T g y true
  have eq : (fun i => travel (stages d.order (P i).north (P i).isle (P i).south true p (dim J^k i)) (y i)) =
      fun i => w i ∘ swapper _ _ _ := funext fun i => corner_value d.order P (w i)
  rw [eq] at liftq
  -- need r.header keep through use
  let ah := Rip.header (r:=r) (l:=m) u.1 Regime.self
  have q := Rip.alivePair ah (cloth_size s T u w g)
  exact ((((stepped.pack r.header).preceded (q.twice (Rip.split q).1))).afterTask
    ((combine.left ah).chain ((Rip.split (Rip.alivePair combine.idle ah)).2.twice
      ((Rip.split (Rip.alivePair combine.idle ah)).1) |>.chain liftq)))

-- outer
structure SubZone {D p : ℕ} {W : Type} (w x : Where D p W) : Prop where
  down : x.1+1=w.1
  equalScale : x.site.supplyLimit=w.site.supplyLimit
  equalRoom : x.plates.count=w.plates.count
  passenger : x.2.cargo=w.2.cargo

noncomputable def timeNow {D p : ℕ} {W} [Fintype W] (x : Where D p W) :=
  x.2.cargo * dim W ^ x.1

-- arbitrary ghost f: Boll of k+1
variable (v : (i:I) → Boll (dim J) p W (k i+1))
theorem transport
    (H : r.header = fun i => (v i).site.ticket) :
    let w (i:I) : Where (dim J) p W := ⟨k i+1,v i⟩
    Hopto (Where.current R) r (fun i => (w i).plates.count) (fun i => timeNow (w i))
      (fun i x => SubZone (w i) x) (∑ w : W,d.train.cost (fun _ => d.quota) w)
      ((Where.current R).issue ∘ w) ((Where.current R).reply ∘ w) := by
  let w (i:I) : Where (dim J) p W := ⟨k i+1,v i⟩
  let P := fun i => (w i).site
  let m (i:I) := (v i).cargo
  have h : r.Small fun i => (P i).ticket := by rw [show (fun i => (P i).ticket) = r.header from H.symm]; exact Regime.self
  let u (i:I) := depthAdopt p (k i) d.order (P i).north (P i).isle (P i).south
  let y (i:I) (a : fieldView P i) := (w i).2.option ((u i).cast a)
  have g := panel P d R m h y
  let B := totalLoom (k:=k) (W:=W) m
  let A := level P d
  have o (i:I) : (w i).plates.count=(level P d i).count := (u i).cost.symm
  have ih : (Where.current R).issue ∘ w = together r.header
      (cloth A (fun i => skein W R (m i) (k i+1)) y) := by
    rw [H]
    funext i
    apply congrArg (Tree.fork (v i).site.ticket)
    exact (u i).packet _
  have jh : (Where.current R).reply ∘ w =
      (cloth A (fun i => skein W R (m i) (k i+1)) (fun i => y i ∘ swapper _ _ _)) := by
    funext i
    change stripe (stock ..) (fun a => (w i).cap R (swapper _ _ _ a))
      = stripe (level P d i) (fun a => (w i).cap R ((u i).cast (swapper _ _ _ a)))
    rw [(u i).packet]
    apply congrArg (stripe _)
    ext a
    rw [preserved]
    rfl
  obtain ⟨e,g,q,c⟩ := g.safe
  change Hopto _ r (fun i => (w i).plates.count) B (fun i x => SubZone (w i) x) _ ((Where.current R).issue ∘ w) ((Where.current R).reply ∘ w)
  simp_rw [o,ih,jh]
  exact ⟨e,fun i x m => ⟨congrArg Nat.succ (g i x m).1,(g i x m).2.1,
    (g i x m).2.2.2.trans (o i).symm,(g i x m).2.2.1⟩,q,c⟩
end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Narrow
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Code.Task
variable {I K : Type} {w : I→ℝ} {input : I→Tree} {A : I→Type}

/-- Dynamic preceding field after a fixed narrow one. With ranks transposed directly. -/
theorem bubble (s : Series K) (t : (i:I)→Series (A i)) (v : (i:I)→A i × K→Tree)
    (h : Carries w input (stackRun (fun i => (t i).cart s) v))
    (n : Carries w input (fun i => send (tally (t i).count))) :
    Carries w input (stackRun (fun i => s.cart (t i))
      fun i p => v i (p.2,p.1)) := by
  have g := n.out
  unfold Volume at g
  obtain ⟨D,d⟩ := g
  have c (i) : (t i).count ≤ (D:ℝ)*w i := by
    specialize d i
    change ((size (tally _) : ℕ) : ℝ) ≤ _ at d
    rw [size_tally,tally_length] at d
    push_cast at d
    linarith [show (0:ℝ)≤(t i).count from Nat.cast_nonneg _]
  have hf := carve (v:=v) (fun i => t i) (fun _ : I => s) h
    (n.twice (fixture n.small n.budget (send (tally s.count))))
    ⟨(D+1)*(s.count+1),fun i => by
      calc
       _ ≤ ((D:ℝ)*w i+w i)*(s.count+1) := by
        apply mul_le_mul_of_nonneg_right (add_le_add (c i) (n.budget i)) (by positivity)
       _ = _ := by push_cast <;> ring⟩
  exact flatten (fun _ => s) t (fun i p => v i (p.2,p.1)) (unlay s t _ hf)

theorem sink (s : Series K) (t : (i:I)→Series (A i)) (v : (i:I)→K × A i→Tree)
    (h : Carries w input (stackRun (fun i => s.cart (t i)) v))
    (n : Carries w input (fun i => send (tally (t i).count))) :
    Carries w input (stackRun (fun i => (t i).cart s)
      fun i p => v i (p.2,p.1)) := by
  obtain ⟨D,d⟩ := n.out
  have c (i) : (t i).count ≤ (D:ℝ)*w i := by
    specialize d i
    change ((size (tally _) : ℕ) : ℝ) ≤ _ at d
    rw [size_tally,tally_length] at d
    push_cast at d
    linarith [show (0:ℝ)≤(t i).count from Nat.cast_nonneg _]
  have hf := carve (v:=v) (fun _ : I => s) (fun i => t i) h
    ((fixture n.small n.budget (send (tally s.count))).twice n)
    ⟨(D+1)*(s.count+1),fun i => by
      calc
       _ ≤ ((s.count:ℝ)+1)*((D:ℝ)*w i+w i) := by
        apply mul_le_mul_of_nonneg_left (add_le_add (c i) (n.budget i)) (by positivity)
       _ = _ := by push_cast <;> ring⟩
  exact flatten t (fun _ => s) (fun i p => v i (p.2,p.1)) (lay s t _ hf (seeds t n))

end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Base
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Fleet
variable {I K : Type} {A S : I→Type} (s : Series K) {t : (i:I)→Series (A i)}
variable {u : (i:I)→Series (S i)} {l : I→ℕ} {r : Regime I}
variable (k : Station r (fun _ : I => s)) (m : Station r t)
include k m
-- unmasked movement primitive in a fat stream
theorem settle (B : Station r u)
    (x : (i:I) → K × A i × S i → Tree) (d : Manifest _ l x) :
    Fleet r l (cartS (fun _ => s) (cartS t u)) (cartS t (cartS (fun _ => s) u))
      x (fun i a => x i (a.2.1,a.1,a.2.2)) := by
  let z i := s.cart (t i)
  let g i := (t i).cart s
  let src i := (z i).cart (u i)
  let dst i := (g i).cart (u i)
  apply Fleet.access (s:=src) (d:=dst) _ _ (fun i=>Adopt.rotate s (t i) (u i))
    (fun i=>Adopt.rotate (t i) s (u i))
  let N i := (src i).count
  let v (i : I) (a : (K × A i) × S i) := x i (a.1.1,a.1.2,a.2)
  let w (i : I) (a : A i × K) := stripe (u i) (fun b => v i ((a.2,a.1),b))
  let i0 := stackRun src v
  have g0 := k.product m
  have hk := g0.product B
  let v0 := (d.shift (fun i (a : (K×A i)×S i) => (a.1.1,a.1.2,a.2))).lives hk
  change Alive r N l i0 at v0
  have h' := Drive.fetch hk.1 v0
  have h := Drive.self hk.1 v0
  have gz i : (z i).count≤N i := by rw [show N i=(z i).count*(u i).count from Series.count_cart ..]; exact Nat.le_mul_of_pos_right _ (B.1 i)
  have gt i : (t i).count≤N i := (show _ ≤ (z i).count from (Series.count_cart ..).symm ▸
    Nat.le_mul_of_pos_left _ (k.1 i)).trans (gz i)
  have gu i : (u i).count≤N i := by rw [show N i=(z i).count*(u i).count from Series.count_cart ..]; exact Nat.le_mul_of_pos_left _ (g0.1 i)
  have f := Rip.carve z u v (h'.chain ((Station.supply g0 gz).twice (Station.supply B gu))) h g0.1 B.1 (fun i => by rw [← Series.count_cart])
  apply Rip.flatten g u (fun i a => v i ((a.1.2,a.1.1),a.2))
  have c := h'.chain (Station.supply m gt)
  obtain ⟨a,ok⟩ := f
  obtain ⟨b,ox⟩ := c
  exact ⟨a+b,IntegerMultiplication.Strip.sink s t _ (ok.larger (mass_le (by omega : a≤a+b))) (ox.larger (mass_le (by omega : b≤a+b)))⟩

theorem reascend (B : Station r u)
    (x : (i:I)→A i × K × S i → Tree) (d : Manifest _ l x) :
    Fleet r l (cartS t (cartS (fun _ => s) u)) (cartS (fun _ => s) (cartS t u))
      x (fun i a => x i (a.2.1,a.1,a.2.2)) := by
  let z i := (t i).cart s
  let g i := s.cart (t i)
  let src i := (z i).cart (u i)
  let dst i := (g i).cart (u i)
  apply Fleet.access (s:=src) (d:=dst) _ _ (fun i => Adopt.rotate (t i) s (u i))
    (fun i => Adopt.rotate s (t i) (u i))
  let N i := (src i).count
  let v (i : I) (a : (A i × K) × S i) := x i (a.1.1,a.1.2,a.2)
  let i0 := stackRun src v
  have g0 := m.product k
  have hk := g0.product B
  let v0 := (d.shift (fun i (a : (A i×K)×S i) => (a.1.1,a.1.2,a.2))).lives hk
  change Alive r N l i0 at v0
  have h' := Drive.fetch hk.1 v0
  have h := Drive.self hk.1 v0
  have gz i : (z i).count≤N i := by rw [show N i=(z i).count*(u i).count from Series.count_cart ..]; exact Nat.le_mul_of_pos_right _ (B.1 i)
  have gt i : (t i).count≤N i := (show _ ≤ (z i).count from (Series.count_cart ..).symm ▸
    Nat.le_mul_of_pos_right _ (k.1 i)).trans (gz i)
  have gu i : (u i).count≤N i := by rw [show N i=(z i).count*(u i).count from Series.count_cart ..]; exact Nat.le_mul_of_pos_left _ (g0.1 i)
  have f := Rip.carve z u v (h'.chain ((Station.supply g0 gz).twice (Station.supply B gu))) h g0.1 B.1 (fun i => by rw [← Series.count_cart])
  apply Rip.flatten g u (fun i a => v i ((a.1.2,a.1.1),a.2))
  have c := h'.chain (Station.supply m gt)
  obtain ⟨a,ok⟩ := f
  obtain ⟨b,ox⟩ := c
  exact ⟨a+b,bubble s t _ (ok.larger (mass_le (by omega : a≤a+b))) (ox.larger (mass_le (by omega : b≤a+b)))⟩

theorem beacon_change (B : Station r u)
    (x : (i:I)→K × A i × K × S i→Tree) (h : Manifest _ l x) :
    Fleet r l (cartS (fun _=>s) (cartS t (cartS (fun _=>s) u)))
      (cartS (fun _=>s) (cartS t (cartS (fun _=>s) u))) x
      (fun i a => x i (a.2.2.1,a.2.1,a.1,a.2.2.2)) := by
  have f := settle s k m (k.product B) x h
  let y := fun (i:I) (a : A i × K × K × S i) => x i (a.2.1,a.1,a.2.2)
  have h0 := h.shift (fun i (a : A i × K × K × S i) => (a.2.1,a.1,a.2.2))
  let T := Sigma A
  have b := settle s (k.pull (Sigma.fst:T→I)) (k.pull (Sigma.fst:T→I)) (B.pull (Sigma.fst:T→I))
    (fun (i:T) t => y i.1 (i.2,t)) (Manifest.localize (s:=fun i r z => y i (r,z)) h0)
  have b0 : Fleet r l (cartS t (cartS (fun _=>s) (cartS (fun _=>s) u)))
      (cartS t (cartS (fun _=>s) (cartS (fun _=>s) u))) y
      (fun i a => x i (a.2.2.1,a.1,a.2.1,a.2.2.2)) :=
    Fleet.wind m (k.product (k.product B)) h0 b
  have z := reascend s k m (k.product B) _
      (h.shift (fun i (a : A i × K × K × S i) => (a.2.2.1,a.1,a.2.1,a.2.2.2)))
  exact f.chain (b0.chain z (fun _ => rfl)) (by simp [Fleet.cartS]; intro i; ring)

end Strip
namespace Loom
open Strip Dims Code Adic
noncomputable section
variable {I W : Type} [Fintype W] (D p : ℕ) [NeZero p] (R : Series W)
variable (v : I → Boll D p W 0) {r : Regime I}
omit [NeZero p] in
theorem primeval (a : 2≤p) (h : r.header = fun i => (v i).site.ticket) :
    let t (i:I) : Where D p W := ⟨0,v i⟩
    Rip r (fun i => (t i).plates.count) (fun i => timeNow (t i))
      (together r.header (stackRun (fun i => (t i).plates) (fun i z => (t i).cap R z)))
      ((Where.current R).reply ∘ t) := by
  dsimp only
  let t (i:I) : Where D p W := ⟨0,v i⟩
  have y : r.Small (fun i => (t i).site.ticket) := h ▸ Regime.self
  obtain ⟨q,c,d⟩ := Where.ticket_told (D:=D) (fun _ => 0) (fun i => (v i).site) y
  let P i := Pin (t i).site.north
  let T := Sigma P
  let K := line p (D^0)
  have z : Station r (fun _=>K) := terminal a _ (Regime.fixed _)
  have m := visible (l:=fun i => timeNow (t i))
    (fun i => skein W R (t i).2.cargo (t i).1) (fun i => (t i).2.option)
      (fun i => by rw [strands]; exact le_rfl)
  have x := beacon_change K (z.pull (Sigma.fst:T→I)) (c.station.pull (Sigma.fst:T→I))
    (d.station.pull (Sigma.fst:T→I)) (fun (i:T) x => (t i.1).cap R (i.2,x))
    (Manifest.localize (s:=fun i w u => (t i).cap R (w,u)) m)
  exact Fleet.wind (q.station) (z.product (c.station.product (z.product d.station))) m x
end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Final
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Code Strip Adic Net
variable {J W L I : Type} [Fintype J] [DecidableEq J] [Fintype W]
variable {p : ℕ} [NeZero p] {discount : ℝ}

noncomputable section

variable (D : ℕ) (p) (W)
noncomputable abbrev SmallBase (D p : ℕ) (W : Type) := Boll D p W 0
noncomputable abbrev Canopy (D p : ℕ) (W : Type) := Sigma fun k => Boll D p W (k+1)
variable {D p W}
noncomputable def low (i : SmallBase D p W) : Where D p W := ⟨0,i⟩
noncomputable def high (i : Canopy D p W) : Where D p W := ⟨i.1+1,i.2⟩
omit [Fintype W] [NeZero p] in
theorem case_green (x : Where D p W) :
    (green x.1=false → ∃ i : SmallBase D p W,x=low i) ∧
    (green x.1=true → ∃ i : Canopy D p W,x=high i) := by
  rcases x with ⟨_|k,w⟩ <;> simp only [green]
  · exact ⟨fun _ => ⟨w,rfl⟩,fun q => Bool.noConfusion q⟩
  exact ⟨fun q => Bool.noConfusion q,fun _ => ⟨⟨_,w⟩,rfl⟩⟩

omit [Fintype W] [NeZero p] in
theorem Tunnel.select {A B : Where D p W → Tree} {w : Where D p W→ℝ}
    {o : Oracle (Where D p W)} {a : Where D p W → List (Where D p W)}
    (x : Tunnel o (w ∘ low) (a ∘ low) (A ∘ low) (B ∘ low))
    (y : Tunnel o (w ∘ high) (a ∘ high) (A ∘ high) (B ∘ high)) :
    Tunnel o w a (together (send ∘ green ∘ Sigma.fst) A) B := by
  refine Code.Tunnel.fork (green ∘ Sigma.fst) ?_ ?_
  · let I := {i : Where D p W // green i.1=false}
    choose f E using fun i : I => (case_green i.1).1 i.2
    simpa only [Function.comp_def, ← E] using x.slide f
  let I := {i : Where D p W // green i.1=true}
  choose f E using fun i : I => (case_green i.1).2 i.2
  simpa only [Function.comp_def, ← E] using y.slide f

noncomputable def invitation (h : (i : Canopy D p W) → List (Where D p W)) :
    Where D p W → List (Where D p W)
| ⟨0,_⟩ => []
| ⟨_+1,v⟩ => h ⟨_,v⟩

variable (R : Series W)
omit [NeZero p] in
theorem forecast (v : 2≤D) (hp : 2≤p) (S : ℤ)
    (d : let X := Canopy D p W
      let gov := Where.government D p W v
      Hopto (Where.current R) (gov.pull high) (fun i:X => (high i).plates.count)
        (fun i=>timeNow (high i)) (fun i x => SubZone (high i) x) S
        ((Where.current R).issue ∘ high) ((Where.current R).reply ∘ high)) :
    let j := (Where.current R (D:=D) (p:=p))
    let N := fun x : Where D p W => x.plates.count
    let L := timeNow (D:=D) (p:=p) (W:=W)
    let G := Where.government D p W v
    ∃ k uses, (∀ x y,y∈uses x → SubZone x y) ∧ (∀ x,x.1>0 → (uses x).length≤S) ∧
      (∀ x,x.1=0 → uses x=[]) ∧ (∀ w, Tunnel ⟨w,j.issue,j.reply⟩ (mass G N L k) uses j.issue j.reply) := by
  let G := Where.government D p W v
  let j : Job (Where D p W) := Where.current R
  let N (i : Where D p W) := i.plates.count
  obtain ⟨U,A,B,C⟩ := d.safe
  have m := primeval D p R (id : SmallBase D p W → _) hp (r:=G.pull low) rfl
  obtain ⟨a,b⟩ := (Quest.entry (j:=j) m).eligible
  obtain ⟨h,c⟩ := C.eligible

  -- activate choose arm by tag from ticket
  have hx : G.Small G.header := Regime.self
  have sy := Where.station_t (id : Where D p W→_) hp hx
  have pe (x : Where D p W) : (skein W R x.2.cargo x.1).count ≤ timeNow x := by rw [strands]; exact le_rfl
  have f := cloth_size (l:=timeNow (D:=D)) _ _ sy (fun i => i.2.option) pe
  have q := Rip.header (l:=timeNow (D:=D)) (r:=G) sy.1 Regime.self
  have iq : Alive G N timeNow j.issue := Rip.alivePair q f
  have prepared := ((Rip.split iq).1.chain (Rip.header (r:=G) sy.1
    (Where.signals (fun i => i.1) (fun i => i.site) hx).1)).twice iq
  obtain ⟨r,e⟩ := (Quest.entry (j:=j) prepared).eligible
  let k := a+h+r
  refine ⟨k,invitation U,?_,?_,?_,?_⟩
  · rintro ⟨_|k,x⟩ y
    · simp [invitation]
    exact A ⟨k,x⟩ _
  · rintro ⟨_|k,x⟩ i
    · contradiction
    exact B ⟨k,x⟩
  · rintro ⟨k,x⟩ z; change k=0 at z; subst k -- z : k=0 defeq
    rfl
  intro fee
  have z : Tunnel ⟨fee,j.issue,j.reply⟩ (mass G N timeNow k) (invitation U)
      (together (send ∘ green ∘ Sigma.fst) j.issue) j.reply :=
    Tunnel.select (Tunnel.monoT (b fee)
      (mass_le (by omega : a ≤ k))) (Tunnel.monoT (c fee) (mass_le (by omega : h ≤ k)))
  exact (Tunnel.monoT (e fee) (mass_le (by omega : r≤k))).join z

-- fare and accounting
noncomputable def loft (k : ℕ) (x : Where D p W) : ℝ :=
  x.plates.count * ((timeNow x:ℕ) + ((x.site.supplyLimit:ℝ)+1)^k*(dim W:ℝ)^x.1)
noncomputable def fare (z : ℝ) (k : ℕ) (x : Where D p W) : ℝ :=
  loft k x * ((D:ℝ)^z)^x.1

omit [NeZero p] in
theorem mild (H : 1≤dim W) (k : ℕ) (x : Where D p W) :
    ((x.plates.count:ℕ):ℝ)*((timeNow x:ℝ)+((x.site.supplyLimit:ℝ)+1)^k) ≤ loft k x := by
  unfold loft
  gcongr
  have h := one_le_pow₀ (n:=x.1) (show (1:ℝ) ≤ dim W by exact_mod_cast H)
  exact le_mul_of_one_le_right (by positivity) h

omit [NeZero p] in
theorem shrink {x y : Where D p W} (k) (h : SubZone x y) :
    loft k y * dim W = loft k x := by
  unfold loft timeNow
  simp only [← h.equalRoom,← h.equalScale,← h.passenger,← h.down,pow_succ]
  push_cast
  ring

omit [NeZero p] in
theorem settleCost (k : ℕ) (z : ℝ) (R_ : Series W)
    (v : 2≤D) (hp : 2≤p) (m : 1≤dim W) (g : 0≤z) (S : ℤ)
    (u : (S:ℝ)/dim W < (D:ℝ)^z) (U : Where D p W → List (Where D p W))
    (Y : ∀ x y,y∈U x → SubZone x y)
    (L : ∀ x,x.1>0 → (U x).length ≤ S)
    (B : ∀ x,x.1=0 → U x=[]) :
    let j := (Where.current R_ (D:=D) (p:=p))
    let N := fun x : Where D p W => x.plates.count
    let G := Where.government D p W v
    let T := fare z k (D:=D) (p:=p) (W:=W)
    let M := mass G N timeNow k
    (∀ x,1 ≤ T x ∧ M x ≤ T x) ∧
      ∃ a:ℝ,0<a ∧ ∀ x, Oracle.reserve (Oracle.mk T j.issue j.reply) (U x)+a*T x≤T x := by
  let G := Where.government D p W v
  let N (x : Where D p W) := x.plates.count
  let j := (Where.current R_ (D:=D) (p:=p))
  let T := fare z k (D:=D) (p:=p) (W:=W)
  let M := mass G N timeNow k
  change (_ ∧ ∃ a:ℝ,0<a ∧ ∀ x, Oracle.reserve ⟨T,j.issue,j.reply⟩ (U x)+a*T x ≤ T x)
  have N0 : ∀ x, 1≤N x := (Where.station_t (id : Where D p W → _) hp (Regime.self (r:=G))).1
  let K : ℝ := (D:ℝ) ^ z
  have K0 : 1 ≤ K := by
    apply Real.one_le_rpow <;> first | exact g | exact_mod_cast v.trans' (by decide : 1≤2)
  have h (x) := (mild m k (D:=D) (p:=p) x)
  have pass (x : Where D p W) : 1 ≤ T x ∧ M x ≤ T x := by
    have e : M x ≤ loft k x := mild m k x
    have u : 1≤ M x := unit_mass N0 k x
    have d : loft k x ≤ T x := le_mul_of_one_le_right (by linarith) (one_le_pow₀ K0)
    exact ⟨u.trans (e.trans d),e.trans d⟩
  have wc : (0:ℝ)<dim W := by exact_mod_cast m
  have kc : 0<K := lt_of_lt_of_le (by norm_num) K0
  refine ⟨pass,(1-max 0 ((S:ℝ)/(dim W*K))), by
    have e : (S:ℝ)/(dim W*K) < 1 := (div_lt_one (mul_pos wc kc)).2 (by have := (div_lt_iff₀ wc).1 u; unfold K at *; linarith)
    linarith [show max 0 ((S:ℝ)/(dim W*K)) < 1 from max_lt (by norm_num) e], fun x => ?_⟩
  have positive : 0 < T x := lt_of_lt_of_le (by norm_num) (pass x).1
  suffices q : Oracle.reserve ⟨T,j.issue,j.reply⟩ (U x) ≤
      max 0 ((S:ℝ)/(dim W*K))*T x by linarith
  have se (l : List (Where D p W)) (h : ∀ y∈l,SubZone x y) :
      Oracle.reserve ⟨T,j.issue,j.reply⟩ l *
        ((dim W:ℝ)*K) = l.length * T x := by
    induction l with
    | nil => simp [Oracle.reserve]
    | cons c b ih =>
      have t := h c List.mem_cons_self
      have ok : T c * ((dim W:ℝ)*K) = T x := by
        change loft k c * K^_ * _=loft k x * K^_
        rw [← t.down,pow_succ,← shrink k t]; ring
      specialize ih (fun y hh => h y (by simp [hh]))
      rw [show Oracle.reserve ⟨T,j.issue,j.reply⟩ (c::b) =
        T c + Oracle.reserve ⟨T,j.issue,j.reply⟩ b by simp [Oracle.reserve]]
      rw [List.length_cons,add_mul, ok, ih]; push_cast <;> ring
  have us := se (U x) (Y x)
  cases ne_or_eq x.1 0 with
  | inl n =>
    have v := L x (by omega)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) positive.le)
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos wc kc), us]
    have hh : (((U x).length:ℕ):ℝ) ≤ (S:ℝ) := by exact_mod_cast v
    exact mul_le_mul_of_nonneg_right hh positive.le
  | inr n =>
    simp only [B x n,Oracle.reserve,List.map_nil,List.sum_nil]
    exact mul_nonneg (le_max_left ..) positive.le

variable (d : Design J W L p discount)
include d
theorem accelerate (h : 0≤discount) :
    ∃ k, Sized (fare discount k (D:=dim J))
      (Where.current R (p:=p)).issue (Where.current R).reply := by
  let S := ∑ w,d.train.cost (fun _ => d.quota) w
  obtain ⟨k,u,x,y,m,g⟩ := forecast R d.occupancy d.large S
    (transport d R (k:= Sigma.fst) (fun i : Canopy (dim J) p W => i.2) rfl)
  obtain ⟨z,a,c,b⟩ := settleCost k discount R d.occupancy d.large d.roles h S d.saved u x y m
  refine ⟨k,Code.Tunnel.solve (Oracle.mk _ (Where.current R).issue _) (g _)
    (fun i => (z i).1) (fun i => (z i).2) a c b Sigma.fst ?_⟩
  intro a b w
  exact (x a b w).down ▸ Nat.lt_succ_self _
end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Breeze
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code
variable {I : Type} {r : Regime I} {n l : I→ℕ} {f g : I→ℝ} {p q v u : I→Tree}

namespace Breeze
theorem prepend (h : Breeze f r n l p q) (v : I→Tree) (x : Alive r n l v) :
    Breeze f r n l (together p v) (together q v) := by
  obtain ⟨z,a,u⟩ := h; obtain ⟨_,b,t⟩ := Breeze.launch x z
  exact ⟨z,a+b,(u.larger (fun i => rate_higher i (z _) (by omega : a≤a+b))).first
    (t.larger (fun i => rate_higher i (z _) (by omega : b≤a+b))).out⟩
end Breeze
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Spindle_Power
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Code Strip Adic Loom Net
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W] {p : ℕ} [NeZero p]
variable {discount : ℝ} {r : Regime I} (k : I→ℕ) (s : (i:I)→Stair (dim J) p (k i))
variable (R : Series W) (d : Design J W L p discount)
variable {A : I→Type} (t : (i:I)→Series (A i))
noncomputable section

noncomputable abbrev Key i := SpanKey (s i).north (s i).isle (s i).south (Block p (dim J ^ k i))
variable {l : I→ℕ}
noncomputable abbrev src i := stock p (s i).north (s i).isle (s i).south (dim J^k i)
noncomputable abbrev headcount i := (src k s i).count
variable (c : I→ℕ)
noncomputable abbrev packed (v : (i:I)→Key k s i→unitCell (W:=W) k c i→Bead) :=
  stackRun (src k s) fun i x => strip (skein W R (c i) (k i)) (v i x)

include d
theorem Loft
    (w : (i:I)→Key k s i→unitCell (W:=W) k c i→Bead)
    (minSize : ∀ i,c i*dim W^k i ≤ l i + dim W^k i)
    (controls : r.Small fun i => (s i).ticket)
    (localSize : Dom r.scale (fun i => dim W^k i))
    (filterSize : Dom r.scale (fun i => (s i).supplyLimit))
    (h : 0≤discount)
    {u : I→Tree}
    (input : Rip r (headcount k s) l u (together (fun i => (s i).ticket) (packed k s R c w))) :
    Breeze (gust k (dim J) discount) r (headcount k s) l u
      (packed k s R c (fun i => w i ∘ swapper _ _ _)) := by
  obtain ⟨m,a⟩ := accelerate R d h
  let G (i:I) : Where (dim J) p W := ⟨k i,s i,c i,w i⟩
  have e : Sized (fare discount m ∘ G)
      (together (fun i => (s i).ticket) (packed k s R c w))
      (packed k s R c (fun i => w i ∘ swapper _ _ _)) := a.along G
  obtain ⟨j,t⟩ := input
  have h0 := mild k (dim J) (le_trans (by omega) d.occupancy) h
  have tn : ∀ i,1 ≤ headcount k s i := (Where.station_t G d.large controls).1
  obtain ⟨b,y,T⟩ := localSize.add
    (((filterSize.add (Dom.const _ 1)).pow m).mul localSize)
  -- adapt fare. runrate multiply factor.
  have adapt : Sized (runrate (gust k (dim J) discount) r (headcount k s) l b)
      (together (fun i => (s i).ticket) (packed k s R c w)) (packed k s R c (fun i => w i ∘ swapper _ _ _)) := by
    refine e.adapts (fun i => one_le_mul_of_one_le_of_one_le (unit_mass tn b i) (h0 i)) (y+1) ?_
    intro i
    change (↑(headcount k s i) * ((timeNow (G i) : ℝ) + ((s i).supplyLimit+1:ℝ)^m*(dim W:ℝ)^k i)) * gust k (dim J) discount i ≤ ↑(y+1:ℕ)*(mass r (headcount k s) l b i * gust k (dim J) discount i)
    specialize T i; have hg := h0 i
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    let T0 := headcount k s i
    unfold mass
    rw [← mul_assoc]
    rw [mul_comm ((y+1:ℕ):ℝ) (↑(headcount k s i)),mul_assoc] -- cast order
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    specialize minSize i
    simp only [timeNow,G] at *
    have u : ((c i * dim W^k i:ℕ):ℝ) ≤ (l i:ℝ)+(dim W:ℝ)^k i := by exact_mod_cast minSize
    have v : (((dim W)^k i:ℕ):ℝ) +
        ((↑(s i).supplyLimit+1:ℝ)^m)*((dim W:ℝ)^k i) ≤ (y:ℝ)*(r.scale i+1:ℝ)^b := by exact_mod_cast T
    push_cast at *
    nlinarith [Nat.cast_nonneg (α:=ℝ) (l i),pow_nonneg (by positivity : (0:ℝ) ≤ r.scale i+1) b]
  have L := t.larger (d:= runrate (gust k (dim J) discount) r (headcount k s) l (b+j))
    (fun i => (mass_le (l:=l) (r:=r) (n:=headcount k s) (by omega : j≤b+j) i).trans
      (le_mul_of_one_le_right (le_trans (by norm_num) (unit_mass tn _ i)) (h0 i)))
  exact ⟨h0,b+j,L.sequence (adapt.mono fun i => rate_higher i (h0 _) (by omega))⟩
end
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Spindle_Silver
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Code Strip Adic Dims Loom
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W] {p : ℕ} [NeZero p]
variable {τ : ℝ} {r : Regime I} (k : I→ℕ) (s : (i:I)→Stair (dim J) p (k i))
variable (R : Series W) (d : Design J W L p τ) {A : I→Type} (t : (i:I)→Series (A i))
variable {l : I→ℕ}
variable (v : (i:I)→Key k s i→A i→Bead)

noncomputable section

variable (e : r.Small fun i => (s i).ticket)
-- this is POWER width algorithm, assumes ticket available. Controller W^k generated additionally.
noncomputable abbrev copies (v : (i:I)→Key k s i→A i→Bead) := cloth (src k s) t v
include d e R
theorem silver (u : 0≤τ) (g : r.Has (tally ∘ k))
    (hw : Dom r.scale (fun i => (s i).supplyLimit))
    (h : ∀ i,(t i).count ≤ l i) :
    Breeze (gust k (dim J) τ) r (headcount k s) l
      (together r.header (copies k s t v)) (copies k s t (fun i => v i ∘ swapper _ _ _)) := by
  have hd : Dom r.scale (fun i => dim J^k i) :=
    hw.mono (fun i => by have := (s i).lock; omega)
  let w i := dim W ^ k i
  have h0 i : 1 ≤ w i := one_le_pow₀ d.roles
  have t0 := growth (dim W) r.scale k (dim J) hd d.occupancy
  have ht : r.Has (tally ∘ w) := by
    by_cases z : 2≤dim W
    · exact (juge _ r _ z g t0).1
    have m : w=fun _ => 1 := by
      have := d.roles
      ext i; simp [w, show dim W=1 by omega]
    rw [m]; exact Regime.fixed _
  let L i := (t i).count
  let c i := layers (w i) (L i)
  have len (i) : (skein W R (c i) (k i)).count=L i+excess (w i) (L i) := by
    rw [strands]; exact (envelope (w i) _ (h0 i)).1 -- invalid syntax
  have hc i (a : Key k s i) :
      (cover (tally (w i),(t i).tab (v i a))).length = (skein W R (c i) (k i)).count := by
    simp only [cover_eq _ (h0 _),List.length_append,List.length_replicate,Series.card,len,L]
  let V i (a : Key k s i) := (skein W R (c i) (k i)).untab (cover
    (tally (w i),(t i).tab (v i a))) (hc i a)
  have de i a : strip (skein W R (c i) (k i)) (V i a) = send (cover
    (tally (w i),(t i).tab (v i a))) := by unfold strip; rw [stripe_eq',Series.recover]
  let x i : Where (dim J) p W := ⟨k i,s i,c i,V i⟩
  have ft := Where.station_t x d.large e
  change Station r (src k s) at ft
  let A := src k s
  let N := headcount k s
  let X := copies k s t v
  have ve : Alive r N l X := cloth_size _ _ ft v h
  let Q := together r.header X
  have iq : Drive r N l X X := Drive.self ft.1 ve
  have ih := Drive.fetch ft.1 ve
  have pe : Rip r N l Q (stackRun A (fun i _ => send (tally (w i)))) := ih.chain (clones ft (fun _ => le_rfl) _ ht)
  have z := Rip.coalesce (s:=A) _ _ pe iq
  have input : Rip r N l Q (packed k s R c V) := by
    change Rip r N l Q (stackRun A (fun i x => strip _ (V i x)))
    have zz : Rip r N l Q (send ∘ fun i => (A i).tab (fun a => (tally (w i), (t i).tab (v i a)))) := by
      change Rip r N l Q (stackRun A fun i => together _ (fun x => strip (t i) (v i x))) at z
      unfold stackRun at z
      simp only [strip,stripe_eq'] at z
      change Rip r N l Q (fun i => stripe (A i) (fun x => send (tally (w i),(t i).tab (v i x)))) at z
      simpa only [stripe_eq',Function.comp_def] using z
    have := Loom.Fatigue.act zz (List.map cover) easy_cover.mapping
    unfold stackRun
    simp_rw [de]
    simpa only [stripe_eq',Series.map_tab,Function.comp_def] using this
  have swell := Loft k s R d c V (l:=l)
    (fun i => by
      change c i*w i ≤ _
      have y := (envelope (w i) (L i) (h0 i))
      exact y.1.le.trans (Nat.add_le_add (h i) y.2.le))
    e t0 hw u ((ih.chain (Rip.header ft.1 e)).twice input)
  -- preserve original, trim post by matching currents lengths
  let Y i x := v i (swapper _ _ _ x)
  let H := packed k s R c (fun i => V i ∘ swapper _ _ _)
  have ht0 := swell.prepend X ve -- Q and X both available
  let X0 i x := (t i).tab (v i x)
  let H0 i x := cover (tally (w i),(t i).tab (Y i x))
  have pH : H = stackRun A fun i x => send (H0 i x) := by
    funext i; apply congrArg (stripe (A i)); funext a
    exact de _ _
  have pX : X = stackRun A fun i x => send (X0 i x) := by
    funext i; apply congrArg (stripe (A i)); funext a
    exact stripe_eq' ..
  obtain ⟨k0,m,z⟩ := ht0
  have expand := z.chain (zipper A _ _ (Carries.idles z.budget z.out) :
    Carries _ (together H X) (stackRun A fun i x =>
      together (fun x => strip (skein W R (c i) (k i)) (V i (swapper _ _ _ x))) (fun x => strip (t i) (v i x)) x))
  let Y0 i x := (t i).tab (Y i x)
  let strips (i:List Bead × List Bead) := (cutLists (ruler i.2,i.1)).1
  have es : Easy strips := (easy_cut ((Easy.ruler Easy.snd).pair Easy.fst)).fstCompose
  have hu : ∀ i a,strips (H0 i a,X0 i a) = Y0 i a := by
    intro i a; simp [strips,cutLists,H0,X0,Y0,cover_eq _ (h0 _)]
    -- List.take left, Y length
  let y (i:I) := (A i).tab (fun x => (H0 i x,X0 i x))
  have er : Carries (runrate (gust k (dim J) τ) r N l m) (together Q X) (send ∘ y) := by
    unfold stackRun at expand
    simp_rw [de] at expand -- no match under lambda?
    simp only [strip,stripe_eq'] at expand
    change Carries _ _ (fun i => stripe (A i) (fun x => send (H0 i x,X0 i x))) at expand
    simpa only [y,stripe_eq',Function.comp_def] using expand
  have massy := er.chain (Carries.func er.budget (h:=er.out) (List.map strips) es.mapping)
  have hx : Breeze _ r N l (together Q X) (copies k s t Y) :=
    ⟨k0,m,by
      unfold y at massy
      unfold copies cloth stackRun
      -- map
      simpa only [stripe_eq',Series.map_tab,Function.comp_def,hu,Y0] using massy⟩
  have feed := (Rip.alivePair (Drive.started (l:=l) (r:=r) ft.1) ve).twice iq
  exact (Breeze.launch feed (mild k (dim J) (by have := d.occupancy; omega) u)).next hx
end
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Spindle_Frame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Loom Strip Dims Adic Code
variable (p m j : ℕ) (P G B : Tape)
noncomputable section
noncomputable abbrev Flats := SpanKey P G B (Bundle p m j)

noncomputable def closed : Adopt (Lays p m j P G B) (stock p P G B (m+j)) :=
  let a := fPlus p m j
  (Adopt.same _).split (a.split ((Adopt.same _).split (a.split (Adopt.same _))))
theorem closed_keep (z : Flats p m j P G B) :
    (closed p m j P G B).cast (swapper P G B z)=swapper P G B ((closed p m j P G B).cast z) := rfl

noncomputable def outside : Adopt (Lays p m j P G B) (stock p P (field p j++G) (field p j++B) m) :=
  let g := layout G
  let b := layout B
  let M := line p m; let J := line p j
  -- ((M×J) × B) to M × (J++ B)
  let tail := (Adopt.rotate M J b).thenDo ((Adopt.same M).split (unite _ _))
  -- ((M × J) × (g × ((M×J)×b))) to M× ((J++g) × tail)
  let d := g.cart (M.cart (layout (field p j++B)))
  ⟨(((Adopt.same (layout P)).split (((Adopt.same (M.cart J)).split ((Adopt.same g).split tail)).thenDo
    ((Adopt.rotate M J d).thenDo ((Adopt.same M).split
      ((Adopt.rotate J g _).back.thenDo ((unite _ _).split (Adopt.same _)))))))).cast,
    (((Adopt.same (layout P)).split (((Adopt.same (M.cart J)).split ((Adopt.same g).split tail)).thenDo
    ((Adopt.rotate M J d).thenDo ((Adopt.same M).split
      ((Adopt.rotate J g _).back.thenDo ((unite _ _).split (Adopt.same _)))))))).route⟩
noncomputable def opA (z : Flats p m j P G B) : Flats p m j P G B :=
  (z.1,(z.2.2.2.1.1,z.2.1.2),z.2.2.1,(z.2.1.1,z.2.2.2.1.2),z.2.2.2.2)
theorem out_keep (z : Flats p m j P G B) :
    (outside p m j P G B).cast (opA _ _ _ _ _ _ z) =
      swapper _ _ _ ((outside p m j P G B).cast z) := rfl

noncomputable def inside : Adopt (Lays p m j P G B) (stock p (P++field p m) (G++field p m) B j) :=
  let _g := layout G
  let b := layout B
  let l := layout P
  let M := line p m; let J := line p j
  let a (Q:Tape) {I : Type} (s : Series I) :
      Adopt ((layout Q).cart ((M.cart J).cart s)) ((layout (Q++field p m)).cart (J.cart s)) :=
    ((Adopt.same _).split (Adopt.rotate M J s)).thenDo
      ((Adopt.rotate (layout Q) M _).back.thenDo ((unite _ _).split (Adopt.same _)))
  ((Adopt.same l).split ((Adopt.same (M.cart J)).split (a G b))).thenDo (a P _)
noncomputable def opB (z : Flats p m j P G B) : Flats p m j P G B :=
  (z.1,(z.2.1.1,z.2.2.2.1.2),z.2.2.1,(z.2.2.2.1.1,z.2.1.2),z.2.2.2.2)
theorem in_keep (z : Flats p m j P G B) :
    (inside p m j P G B).cast (opB _ _ _ _ _ _ z) =
      swapper _ _ _ ((inside p m j P G B).cast z) := rfl

end
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Spindle_Parcel
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Code Strip Strip.Dims Loom Adic
-- Dims not open before?
variable {I J : Type} [Fintype J] {p D : ℕ}

namespace Bounds
noncomputable abbrev sector {l} (g : Bounds D p l) := SpanKey g.P g.G g.B (Block p (volume D l))
noncomputable abbrev sectorS {l} (g : Bounds D p l) := stock p g.P g.G g.B (volume D l)

theorem sized {l} (g : Bounds D p l) (h : 2≤D) :
    size g.mint ≤ (4*p+13)*(g.scale+1) := by
  unfold mint
  rw [size_prod,size_prod,size_prod]
  have e := asize l h
  have a := Stair.entry_size (p:=p) g.P (fun a ha => (g.solid a (by simp [ha])).2)
  have b := Stair.entry_size (p:=p) g.G (fun a ha => (g.solid a (by simp [ha])).2)
  have c := Stair.entry_size (p:=p) g.B (fun a ha => (g.solid a (by simp [ha])).2)
  have u := g.tallyOK
  have hz := Nat.mul_le_mul_left (2*p+2) (show g.P.length+g.G.length+g.B.length≤g.scale by omega)
  simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.mul_assoc] at *
  omega

variable {a : Tally} {l : List Tally}
noncomputable def narrow (h0 : 2≤p) (g : Bounds D p (a::l)) : Stair D p a.length where
  supplyLimit := g.scale
  north := g.P
  isle := field p (volume D l)++g.G
  south := field p (volume D l)++g.B
  tame m h := by
    have e : m∈field p (volume D l) ∨ m∈g.P++g.G++g.B := by
      simp at h ⊢; tauto
    exact e.elim (ivory h0 m) (g.solid m)
  lock := by
    simp only [List.length_append,field_length]
    have h := g.tallyOK
    rw [plus] at h
    omega

noncomputable def retreat (h0 : 2≤p) (g : Bounds D p (a::l)) : Bounds D p l where
  scale := g.scale
  P := g.P++field p (D^a.length)
  G := g.G++field p (D^a.length)
  B := g.B
  solid m h := by
    have e : m∈field p (D^a.length) ∨ m∈g.P++g.G++g.B := by simp at h ⊢; tauto
    exact e.elim (ivory h0 m) (g.solid m)
  tallyOK := by
    simp only [List.length_append,field_length]
    have h := g.tallyOK
    rw [plus] at h
    omega

variable {t : I→List Tally} {r : Regime I} (s : (i:I)→Bounds D p (t i))

variable [NeZero p]
variable (pH : 2≤p) (d : 2≤D)
include pH d
omit [NeZero p] in
theorem opened (e : r.Has (fun i => (s i).mint)) (h : Dom r.scale (fun i => (s i).scale)) :
    Station r (fun i => (s i).sectorS) :=
  let w := kept s e
  have v : Dom r.scale (volume D ∘ t) := h.mono (fun i => by
    change volume D _≤_
    have := (s i).tallyOK; omega)
  let u := Adic.terminal pH (fun i => volume D (t i)) (Bounds.wall d w.1 v)
  w.2.1.station.product (u.product (w.2.2.1.station.product (u.product w.2.2.2.station)))

omit [NeZero p] in
theorem inside_s {a : I → Tally}
    (s : (i:I)→Bounds D p (a i::t i))
    (e : r.Has (fun i => (s i).mint)) (h : Dom r.scale (fun i => (s i).scale)) :
    r.Has a ∧ r.Small (fun i => ((s i).narrow pH).ticket) ∧
      r.Has (fun i => ((s i).retreat pH).mint) := by
  obtain ⟨m,u,v,w⟩ := kept s e
  have f := m.ez (Easy.listCase (f:= fun i : Tally × List Tally => i.1) [] Easy.fst)
  change r.Has a at f
  have g := m.ez (Easy.listCase (f:= fun i : Tally × List Tally => i.2) [] Easy.snd)
  change r.Has t at g
  have hz := h.mono (fun i => (show D^(a i).length + volume D (t i) ≤ (s i).scale by
    have hs := (s i).tallyOK
    rw [plus] at hs; omega))
  let c i := (a i).length
  have ac : r.Has (tally ∘ c) := by simpa only [Function.comp_def,c,recover_tally] using f
  obtain ⟨z,B⟩ := juge D r c d ac (hz.mono (fun _ => Nat.le_add_right _ _))
  have T := Told.carrier pH (fun i => D^c i) z
  have U := Told.carrier pH (fun i => volume D (t i))
    (wall d g (hz.mono (fun _ => Nat.le_add_left _ _)))
  exact ⟨f,B.pair (u.shape.pair ((U.append v).shape.pair (U.append w).shape)),
    g.pair ((u.append T).shape.pair ((v.append T).shape.pair w.shape))⟩
end Bounds
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Spindle_Cycle
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Strip Dims Code Loom Adic
variable {I J W L : Type} [DecidableEq J] [Fintype J] [Fintype W] {p D : ℕ} [NeZero p] {τ : ℝ}
noncomputable section

variable (D p) -- introduced implicit?
-- worklists. avoid Type-param payload in speculation, choose payload List Bead uniform width via Fin length.
structure Craft (D p : ℕ) (l : List Tally) where
  span : Bounds D p l
  count : ℕ
  port : span.sector→Fin count→Bead
variable {D p}
noncomputable abbrev Hull (D p : ℕ) := Sigma (Craft D p)
noncomputable abbrev Hull.plan (x : Hull D p) := x.1
noncomputable abbrev Hull.scope (x : Hull D p) := x.2.span
noncomputable abbrev Hull.width (x : Hull D p) := x.2.count
noncomputable abbrev Hull.load (x : Hull D p) := x.2.port
noncomputable abbrev Hull.head (x : Hull D p) := send x.scope.mint
noncomputable abbrev Hull.rate (x : Hull D p) := (x.scope.sectorS).count
noncomputable def regime (d : 2≤D) : Regime (Hull D p) :=
  ⟨fun i => i.scope.scale,Hull.head,⟨1,4*p+13,fun i => by rw [pow_one]; exact i.scope.sized d⟩⟩
noncomputable def codeChart (D p) : Job (Hull D p) where
  issue i := .fork i.head (stripe i.scope.sectorS fun a => strip (Series.natural i.width) (i.load a))
  reply i := stripe i.scope.sectorS (fun a => strip (Series.natural i.width)
    (i.load (swapper _ _ _ a)))

variable (hp : 2≤p)
-- dependent geometry notation
noncomputable abbrev Shell (D p) := Σ a : Tally, Σ l : List Tally, Craft D p (a::l)
noncomputable abbrev Shell.clip (s : Shell D p) : Hull D p := ⟨s.1::s.2.1,s.2.2⟩
noncomputable abbrev Shell.g (s : Shell D p) := s.clip.scope
noncomputable abbrev Shell.l (s : Shell D p) := s.2.1
noncomputable abbrev Shell.h (s : Shell D p) := s.1.length
noncomputable abbrev Shell.chunk (s : Shell D p) := D^s.h
noncomputable abbrev Shell.rest (s : Shell D p) := volume D s.l
noncomputable abbrev Shell.closed_ (s : Shell D p) :=
  closed p s.chunk s.rest s.g.P s.g.G s.g.B
noncomputable abbrev Shell.outer (s : Shell D p) :=
  outside p s.chunk s.rest s.g.P s.g.G s.g.B
noncomputable abbrev Shell.inner (s : Shell D p) :=
  inside p s.chunk s.rest s.g.P s.g.G s.g.B
noncomputable abbrev Shell.first (s : Shell D p) :=
  opA p s.chunk s.rest s.g.P s.g.G s.g.B

noncomputable def Shell.advance (s : Shell D p) (hp : 2≤p) : Hull D p :=
  ⟨s.l,s.g.retreat hp,s.clip.width,
    s.clip.load ∘ s.closed_.cast ∘ s.first ∘ s.inner.cast.symm⟩
include hp
omit [NeZero p] in
theorem returned (s : Shell D p) :
    (codeChart D p).reply (s.advance hp) = (codeChart D p).reply s.clip := by
  -- Adopt packet cyclic rotation
  change stripe (stock p _ _ _ _) (fun a => strip _ (_) ) = stripe (stock p _ _ _ _) _
  erw [s.inner.packet,s.closed_.packet]
  apply congrArg (stripe _)
  funext v
  change strip _ (s.clip.load (s.closed_.cast (s.first (s.inner.cast.symm (swapper _ _ _ (s.inner.cast v)))))) =
    strip _ (s.clip.load (swapper _ _ _ (s.closed_.cast v)))
  erw [← closed_keep,← in_keep,Equiv.symm_apply_apply]
  rfl
omit [NeZero p] in
theorem landing (s : Shell D p) :
    (s.advance hp).rate=s.clip.rate ∧ (s.advance hp).width=s.clip.width ∧
    (s.advance hp).scope.scale=s.clip.scope.scale :=
  ⟨s.inner.cost.symm.trans s.closed_.cost, rfl,rfl⟩

variable (R : Series W) (d : Design J W L p τ)

noncomputable abbrev peak (s : Hull D p) : ℕ :=
  (s.plan.headD []).length
include R
theorem drive (t : 0≤τ) :
    let F := gust (peak (D:=dim J) (p:=p)) (dim J) τ
    let J0 := codeChart (dim J) p
    let G := regime (p:=p) d.occupancy
    let k := Shell.clip (D:=dim J) (p:=p)
    Breeze (F ∘ k) (G.pull k) (Hull.rate ∘ k) (Hull.width ∘ k)
      (J0.issue ∘ k) (J0.issue ∘ fun x => x.advance hp) := by
  let X := Shell (dim J) p
  let r := (regime (p:=p) d.occupancy).pull (Shell.clip:X→_)
  let sr := Shell.g (D:=dim J) (p:=p)
  let P := fun i:X => (sr i).narrow hp
  let a := Sigma.fst (α:=Tally) (β:=fun a => Σ l:List Tally, Craft (dim J) p (a::l))
  let l := fun i:X => i.clip.width
  let J0 := codeChart (dim J) p
  have m : r.Has fun i:X => (sr i).mint := Regime.self
  have e : Dom r.scale fun i:X => (sr i).scale := Dom.base _
  obtain ⟨y,g,b⟩ := Bounds.inside_s hp d.occupancy sr m e
  have fL : r.Has (tally ∘ (Shell.h:X→ℕ)) := by simpa only [Function.comp_def,recover_tally] using y
  let v := fun i:X => i.clip.load ∘ i.closed_.cast ∘ i.outer.cast.symm
  let T := fun i:X => Series.natural (l i)
  have pass := silver (R:=R) (d:=d) (Shell.h:X→ℕ) P T (l:=l) v g t fL e (by simp [T])
  let Z := fun i:X => src (Shell.h:X→ℕ) P i
  have u : (∀ i:X,i.clip.rate = (Z i).count) := fun i =>
    i.closed_.cost.symm.trans i.outer.cost
  have right : copies Shell.h P T (fun i:X => v i ∘ swapper _ _ _) = fun i:X =>
      stripe (i.advance hp).scope.sectorS fun w => strip (T i) ((i.advance hp).load w) := by
    funext i
    change stripe (stock p _ _ _ _) _ = stripe (stock p _ _ _ _) _
    erw [i.outer.packet, i.inner.packet]
    apply congrArg (stripe _)
    funext j
    change strip (T i) (i.clip.load (i.closed_.cast (i.outer.cast.symm (swapper _ _ _ (i.outer.cast j))))) =
      strip (T i) (i.clip.load (i.closed_.cast (i.first (i.inner.cast.symm (i.inner.cast j)))))
    rw [← out_keep,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have left : together r.header (copies Shell.h P T v) = J0.issue ∘ Shell.clip := by
    funext i
    apply congrArg (Tree.fork i.clip.head)
    change stripe (stock p _ _ _ _) _ = stripe (stock p _ _ _ _) _
    erw [i.outer.packet, i.closed_.packet]
    apply congrArg (stripe _)
    funext j
    change strip (T i) (i.clip.load (i.closed_.cast (i.outer.cast.symm (i.outer.cast j)))) =
      strip _ (i.clip.load (i.closed_.cast j))
    rw [Equiv.symm_apply_apply]
  erw [right,left] at pass
  have ft := Bounds.opened sr hp d.occupancy m e -- order?
  let N := Hull.rate ∘ (Shell.clip : X → _)
  have hv := cloth_size (l:=l) (fun i:X => i.clip.scope.sectorS) T ft (fun i => i.clip.load) (by simp [T])
  have e1 := Rip.header (r:=r) (l:=l) (n:=N) ft.1 Regime.self
  let h := Rip.split (Rip.alivePair e1 hv) |>.1
  rw [show N=(fun i => (Z i).count) from funext u] at h -- hb n uses
  change Breeze (gust (Shell.h:X→_) (dim J) τ) r N l _ _
  rw [show N=(fun i => (Z i).count) from funext u]
  exact (Breeze.launch (h.chain (Rip.header (fun i => u i ▸ ft.1 i) b)) pass.1).pair pass
end
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Spindle_All
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Strip Dims Adic Code Loom
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W]
variable {D p : ℕ} [NeZero p] {τ : ℝ}
noncomputable section

noncomputable def proceed (hp : 2≤p) : Hull D p → Task.Event (Hull D p)
| ⟨[],_⟩ => .done
| ⟨a::l,g⟩ => .jump (Shell.advance (⟨a,l,g⟩:Shell D p) hp)

omit [NeZero p] in
theorem healthy (hp : 2≤p) :
    ∀ x,Task.Event.sound (codeChart D p).issue (codeChart D p).reply x (proceed hp x) := by
  rintro ⟨_|⟨a,l⟩,y⟩
  · trivial
  exact returned hp (⟨_,_,y⟩:Shell D p)

-- base (width zero)
noncomputable abbrev Blank D p := Craft D p []
noncomputable abbrev seed (x : Blank D p) : Hull D p := ⟨[],x⟩
omit [NeZero p] in
theorem quick (hp : 2≤p) (d : 2≤D) :
    let G := regime (p:=p) d
    let H := seed (D:=D) (p:=p)
    let J0 := codeChart D p
    Rip (G.pull H) (Hull.rate ∘ H) (Hull.width ∘ H)
      (J0.issue ∘ H) (fun i => Task.Event.signal J0.issue J0.reply (H i) (proceed hp (H i))) := by
  let G := regime (p:=p) d
  let H := seed (D:=D) (p:=p)
  let r := G.pull H
  let n := Hull.rate ∘ H
  let l := Hull.width ∘ H
  let u i := (H i).scope
  have s : r.Has (fun i => (u i).mint) := Regime.self
  have ft := Bounds.opened u hp d s (Dom.base _)
  let T := fun i => Series.natural (l i)
  have f (i) : (T i).count ≤ l i := by simp [T]
  have h := Drive.self ft.1 (cloth_size _ _ ft (fun i => (H i).load) f)
  let i0 := (codeChart D p).issue ∘ H
  let j0 := (codeChart D p).reply ∘ H
  change Rip r n l i0 j0 at h -- swapper defeq? yes
  obtain ⟨k,e⟩ := h
  exact ⟨k,(fixture e.small e.budget _).twice e⟩

-- drive => event signal
variable (R : Series W) (d : Design J W L p τ)
include R d
theorem quickHigh (g : 0<τ) :
    let G := regime (p:=p) d.occupancy
    let H := Shell.clip (D:=dim J) (p:=p)
    let J0 := codeChart (dim J) p
    Breeze (gust peak (dim J) τ ∘ H) (G.pull H) (Hull.rate ∘ H) (Hull.width ∘ H)
      (J0.issue ∘ H) (fun i => Task.Event.signal J0.issue J0.reply (H i) (proceed d.large (H i))) := by
  obtain ⟨x,k,z⟩ := drive d.large R d g.le
  exact ⟨x,k,(fixture z.small z.budget _).twice ((fixture z.small z.budget _).twice z)⟩

noncomputable def lamp (x : Hull D p) := !x.1.isEmpty
omit [NeZero p] R d in
theorem case_lit (x : Hull D p) :
    (lamp x=false → ∃ i : Blank D p,x=seed i) ∧ (lamp x=true → ∃ i:Shell D p,x=i.clip) := by
  rcases x with ⟨_|⟨a,l⟩,v⟩
  · exact ⟨fun _ => ⟨_,rfl⟩,fun h => Bool.noConfusion (show false=true from h)⟩
  exact ⟨fun h => Bool.noConfusion (show true=false from h), fun _ => ⟨⟨_,_,_⟩,rfl⟩⟩

-- Sized.select cost simpler via Task.control and same D.
omit R d in
theorem timerSplit {I α β : Type} {p q : I→Tree} {w : I→ℝ}
    (tag : I→Bool) (hi : β → I) (low : α→I)
    (covers : (i : I) → (tag i=false → ∃ x,i=low x) ∧ (tag i=true → ∃ y,i=hi y))
    (s : Sized (w ∘ low) (p ∘ low) (q ∘ low))
    (t : Sized (w ∘ hi) (p ∘ hi) (q ∘ hi)) :
    Sized w (together (send ∘ tag) p) q := by
  have z : ∀ i,1≤w i := by
    intro i
    cases d : tag i
    · obtain ⟨v,rfl⟩ := (covers i).1 d; exact s.1 _
    obtain ⟨v,rfl⟩ := (covers i).2 d; exact t.1 _
  let A i := ⌈w i⌉₊
  have j : Task A (together (send ∘ tag) p) q := by
    apply Task.control tag
    · let X := {i // tag i=false}
      choose u h using fun i : X => (covers i.1).1 i.2
      simpa only [Function.comp_def,← h] using Task.on s.release u
    let X := {i // tag i=true}
    choose u h using fun i : X => (covers i.1).2 i.2
    simpa only [Function.comp_def,← h] using Task.on t.release u
  refine ⟨z,A,j,3,fun i => ?_⟩
  specialize z i; simp only [A,Nat.cast_ofNat]
  have t := Nat.ceil_lt_add_one (show 0≤w i by linarith)
  linarith

set_option maxHeartbeats 600000 in
theorem everywhere (g : 0<τ) :
    let G := regime (p:=p) d.occupancy
    let M := codeChart (dim J) p
    Breeze (gust peak (dim J) τ) G Hull.rate Hull.width
      M.issue (fun i => Task.Event.signal M.issue M.reply i (proceed d.large i)) := by
  let G := regime (p:=p) d.occupancy
  let M := codeChart (dim J) p
  let H := Hull (dim J) p
  have s := Bounds.opened (s:= Hull.scope (D:=dim J)) d.large d.occupancy
    (Regime.self (r:=G) : G.Has fun i => i.scope.mint) (Dom.base _)
  let T i := Series.natural (Hull.width (D:=dim J) (p:=p) i)
  have hv (i) : (T i).count ≤ Hull.width i := by simp [T]
  have v := cloth_size _ T s Hull.load hv
  have e : Alive G Hull.rate Hull.width M.issue :=
    Rip.alivePair (Rip.header s.1 Regime.self) v
  have a : G.Has lamp := by
    have y := (Bounds.kept (fun i:H => i.scope) (Regime.self (r:=G))).1
    show G.Has _; have f := y.ez (Easy.listCase (X:=Tally) (f:=fun _ => true) false (Easy.const _)) -- definitional (!isEmpty)?
    suffices u : (lamp (p:=p) (D:=dim J)) = (fun i => List.casesOn (motive:=fun _=>Bool) i.1 false (fun _ _ => true)) from u ▸ f
    funext i; rcases i with ⟨_|⟨a,l⟩,g⟩ <;> rfl
  have c := ((Rip.split e).1.chain (Rip.header s.1 a)).twice e
  have hi := mild (peak:H→ℕ) (dim J) (by have := d.occupancy; omega) g.le
  obtain ⟨_,u,t⟩ := Breeze.launch c hi
  let Z := runrate (gust (peak:H→ℕ) (dim J) τ) G Hull.rate Hull.width
  obtain ⟨_,b,y⟩ := Breeze.launch (quick d.large d.occupancy)
    (show ∀ x:Blank (dim J) p,1≤(gust peak _ τ ∘ seed) x from fun _ => hi _)
  obtain ⟨_,c,z⟩ := quickHigh R d g
  have wor j : Z j=runrate (gust peak (dim J) τ) G Hull.rate Hull.width j := rfl
  let k := u+b+c
  have tb := t.larger (fun i => rate_higher i (hi i) (by omega : u≤k))
  refine ⟨hi,k,tb.chain ?_⟩
  have td : Sized (Z k) _ _ :=
    timerSplit (w:=Z k) (p:=M.issue) (q:=fun i => Task.Event.signal M.issue M.reply i (proceed d.large i)) lamp Shell.clip seed case_lit (y.runs.mono (d:=Z k ∘ seed)
      (fun i => (rate_higher (r:=G) (n:=Hull.rate) (l:=Hull.width) (seed i) (hi _) (by omega : b≤k)))) (z.runs.mono (d:=Z k ∘ Shell.clip)
      (fun i => (rate_higher (r:=G) (n:=Hull.rate) (l:=Hull.width) (Shell.clip i) (hi _) (by omega : c≤k))))
  exact ⟨td,tb.out⟩

noncomputable def agenda (D) (τ : ℝ) (d : 2≤D) (k) :=
  fun x:Hull D p => mass (regime d) Hull.rate Hull.width k x*(acres τ D x.plan+1)
theorem campaign (g : 0<τ) :
    ∃ k, Sized (agenda (dim J) (p:=p) τ d.occupancy k)
      (codeChart (dim J) p).issue (codeChart (dim J) p).reply := by
  obtain ⟨a,k,t⟩ := everywhere R d g
  let F := gust (peak:Hull (dim J) p→ℕ) (dim J) τ
  let G := regime (p:=p) d.occupancy
  let T := runrate F G Hull.rate Hull.width
  refine ⟨k,Sized.suspend (proceed d.large) t.runs (healthy d.large) (fun i => ?_) (fun i => ?_)⟩
  · have s := Bounds.opened (s:= Hull.scope (D:=dim J)) d.large d.occupancy
      (Regime.self (r:=G) : G.Has fun i => i.scope.mint) (Dom.base _)
    have hz : 0 ≤ acres τ (dim J) i.plan := by
      unfold acres; apply List.sum_nonneg
      intro b h
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
      unfold dim; positivity
    exact one_le_mul_of_one_le_of_one_le (unit_mass s.1 k i) (by linarith)
  rcases i with ⟨l,v⟩
  cases l with
  | nil => simp [peak,proceed,agenda,runrate,gust,Hull.plan, acres]
  | cons a l =>
    let s : Shell (dim J) p := ⟨a,l,v⟩
    change (mass G Hull.rate Hull.width k s.clip)*((dim J:ℝ)^τ)^a.length + agenda (dim J) τ d.occupancy k (s.advance d.large) ≤
      agenda (dim J) τ d.occupancy k s.clip
    have eq : mass G Hull.rate Hull.width k (s.advance d.large)=mass G Hull.rate Hull.width k s.clip := by
      have ⟨t,z,e⟩ := landing d.large s
      unfold mass G regime
      simp only [t,z,e]
    simp only [agenda] -- eq matches?
    change _* _ + (mass G Hull.rate Hull.width k (s.advance d.large) : ℝ) * (acres τ (dim J) l+1) ≤
      mass G Hull.rate Hull.width k s.clip*(acres τ (dim J) (a::l)+1)
    rw [eq,plus_acres]; linarith
end
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Spindle_Orbit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Strip Dims Loom Code Adic
variable {I J W L X : Type} [DecidableEq J] [Fintype J] [Fintype W]
variable {p : ℕ} [NeZero p] {τ : ℝ} {r : Regime I}
variable (s G B : I→Tape) (t : I→ℕ)
noncomputable section

variable (R : Series W) (d : Design J W L p τ)
include R d
theorem bulletin (u : I→List Tally)
    (b : (i:I)→Bounds (dim J) p (u i))
    (l : I→ℕ) (a : I→ℕ) (ha : ∀ i,a i≤l i)
    (v : (i:I)→(b i).sector→Fin (a i)→Bead)
    (H : r.Has (fun i => (b i).mint)) (f : Dom r.scale (fun i => (b i).scale))
    (e : ∀ i j,(u i).count j≤dim J) (h : 0<τ) :
    Breeze (modes (volume (dim J) ∘ u) (τ:=τ))
      r (fun i => (b i).sectorS.count) l (together r.header (cloth (fun i => (b i).sectorS)
        (fun i => Series.natural (a i)) v))
      (cloth (fun i => (b i).sectorS) (fun i => Series.natural (a i)) (fun i => v i ∘ swapper _ _ _)) := by
  let q := modes (volume (dim J) ∘ u) (τ:=τ)
  have v0 := belly (volume (dim J) ∘ u) h.le
  obtain ⟨M,y⟩ := brave h d.occupancy
  let g i : Hull (dim J) p := ⟨_,b i,a i,v i⟩
  obtain ⟨k,A⟩ := campaign R d h
  have z := A.along g
  let T i := (b i).sectorS
  have open0 := Bounds.opened b d.large d.occupancy H f
  let n0 := open0.1
  let n := Hull.rate ∘ g
  let G := regime (p:=p) d.occupancy
  obtain ⟨j,C,vL⟩ := (f.add (Dom.const _ 1)).pow k
  have adapt : Sized (runrate q r n l j)
      ((codeChart ..).issue ∘ g) ((codeChart ..).reply ∘ g) := by
    refine z.adapts (fun i => one_le_mul_of_one_le_of_one_le (unit_mass n0 _ i) (v0 i))
      ((C+1)*M) (fun i => ?_)
    change mass G Hull.rate Hull.width k (g i)*(acres τ (dim J) (u i)+1) ≤ _
    have t' : mass G Hull.rate Hull.width k (g i) ≤ ((C:ℝ)+1)*mass r n l j i := by
      unfold mass G regime Hull.rate Hull.width
      change (n i:ℝ)*((a i:ℝ)+((b i).scale+1:ℝ)^k) ≤ _
      rw [← mul_assoc ((C:ℝ)+1), mul_comm ((C:ℝ)+1) (↑(n i)),mul_assoc]
      gcongr
      -- gcongr skips a if equals l? see
      have hx : ((b i).scale+1:ℝ)^k ≤ (C:ℝ)*(r.scale i+1:ℝ)^j := by exact_mod_cast vL i
      have gA : (a i:ℝ) ≤ l i := by exact_mod_cast ha i
      nlinarith [pow_nonneg (by positivity : (0:ℝ) ≤ r.scale i+1) j, Nat.cast_nonneg (α:=ℝ) C,
          Nat.cast_nonneg (α:=ℝ) (l i)]
    calc
     _ ≤ (((C:ℝ)+1)*mass r n l j i)*((M:ℝ)*q i) := by
      apply mul_le_mul t' (y _ (e i))
      · have hx : 0 ≤ acres τ (dim J) (u i) := by
          unfold acres
          apply List.sum_nonneg; intro t h
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
          unfold dim; positivity
        linarith
      have hz := unit_mass (r:=r) (l:=l) n0 j i
      exact mul_nonneg (by positivity) (le_trans (by norm_num) hz)
     _ = _ := by unfold runrate; push_cast <;> ring
  let hv := cloth_size T (fun i => Series.natural (a i)) open0 v (fun i => by simpa using ha i)
  have prep := ((Drive.fetch n0 hv).chain (Rip.header n0 H)).twice (Drive.self n0 hv)
  obtain ⟨y,x⟩ := prep
  have c := x.larger (fun i => (mass_le (r:=r) (l:=l) (by omega : y≤y+j) i).trans
    (le_mul_of_one_le_right (by unfold mass; positivity) (v0 i)))
  exact ⟨v0,y+j,c.sequence (adapt.mono (fun i => rate_higher i (v0 i) (by omega)))⟩
-- controller generic
theorem orbitalFin (h : 0<τ)
    (guard : ∀ i n,n∈s i ++ G i ++ B i → 2≤n ∧ n≤p)
    (S : r.Has (shape ∘ s)) (Y : r.Has (shape ∘ G)) (Z : r.Has (shape ∘ B))
    (h0 : r.Has (tally ∘ t)) (l : I→ℕ) (a : I→ℕ) (ha : ∀ i,a i≤l i)
    (v : (i:I) → SpanKey (s i) (G i) (B i) (Block p (t i)) → Fin (a i)→Bead) :
    Breeze (modes t (τ:=τ)) r (fun i => (stock p (s i) (G i) (B i) (t i)).count) l
      (together r.header (cloth (fun i => stock p (s i) (G i) (B i) (t i)) (fun i => Series.natural (a i)) v))
      (cloth (fun i => stock p (s i) (G i) (B i) (t i)) (fun i => Series.natural (a i)) (fun i => v i ∘ swapper _ _ _)) := by
  let u i := Code.hashPlan (dim J) d.occupancy (Code.tally (t i))
  let P i := volume (dim J) (u i)
  have e (i:I) : P i=t i := by simpa only [P,u,tally_length] using
    (Code.safePlan (dim J) d.occupancy (Code.tally (t i))).1
  let b (i:I) : Bounds (dim J) p (u i) :=
    ⟨(s i).length+(G i).length+(B i).length+2*P i,s i,G i,B i,guard i, le_rfl⟩
  have j : r.Has (fun i => (b i).mint) :=
    (h0.thenDo (Code.poly_plan _ _)).pair (S.pair (Y.pair Z))
  have vt : Dom r.scale t := (Regime.Small.extent (r:=r) (k:=fun i => send (tally (t i))) h0).mono
    (fun i => by change _ ≤ size (tally (t i)); rw [size_tally,tally_length]; omega)
  have y {s : I→Tape} (h : r.Has (shape ∘ s)) :
      Dom r.scale (fun i => (s i).length) := by
    apply (Regime.Small.extent h).mono
    intro i; change _ ≤ size (shape _)
    generalize s i=b
    induction b with
    | nil => simp
    | cons i b ih => simp only [List.length_cons,shape_cons,size_cons]; omega
  have ge : Dom r.scale (fun i => (b i).scale) := by
    change Dom r.scale (fun i => _+_+_+2*P i)
    simpa only [e] using (((y S).add (y Y)).add (y Z)).add ((Dom.const _ 2).mul
      (show Dom r.scale P by simpa only [Dom,e] using vt)) -- maybe
  suffices H : ∀ v : (i:I) → SpanKey (s i) (G i) (B i) (Block p (P i)) → Fin (a i) → Bead,
      Breeze (modes P (τ:=τ)) r (fun i => (stock p (s i) (G i) (B i) (P i)).count) l
      (together r.header (cloth (fun i => stock p (s i) (G i) (B i) (P i)) (fun i => Series.natural (a i)) v))
      (cloth (fun i => stock p (s i) (G i) (B i) (P i)) (fun i => Series.natural (a i))
        (fun i => v i ∘ swapper _ _ _)) by
    rw [funext e] at H
    exact H _
  intro v
  exact bulletin R d u b l a ha v j ge (fun i m =>
    ((Code.safePlan (dim J) d.occupancy _).2 m).le) h
end
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Halo
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Loom
variable {I : Type} {S T K : I→Type} (s : (i:I)→Series (S i)) (t : (i:I)→Series (T i))
variable (C : ℕ) (e : ∀ i,Gap (s i) (t i) C)
variable {r : Regime I} {n l : I→ℕ}
noncomputable section

theorem beam (v : (i:I)→S i→Tree) {p : I→Tree}
    (h : Rip r n l p (stackRun s v)) (w : Rip r n l p (fun i => send (tally (t i).count))) :
    Rip r n l p (stackRun t (fun i => v i ∘ expand (s i) (t i) C (e i))) := by
  have hx := w.twice h
  unfold stackRun at hx ⊢
  simp_rw [stripe_eq] at *
  have y := Fatigue.act (x:=fun i => (tally (t i).count, (s i).tab (v i))) hx
    _ (easy_cloud (A:=Tree) C)
  simpa only [tally_length,material] using y
theorem skim (v : (i:I)→T i→Tree) {p : I→Tree}
    (h : Rip r n l p (stackRun t v)) (w : Rip r n l p (fun i => send (tally (s i).count))) :
    Rip r n l p (stackRun s (fun i => v i ∘ intro_ (s i) (t i) C (e i))) := by
  have hx := w.twice h
  unfold stackRun at hx ⊢
  simp_rw [stripe_eq] at *
  have y := Fatigue.act (x:=fun i => (tally (s i).count, (t i).tab (v i))) hx
    _ ((easy_cut (easy_id (X:=Tally×List Tree))).fstCompose)
  simpa only [cede,cutLists,tally_length] using y

open Fleet

theorem band (u : (i:I)→Series (K i))
    (a : Station r s) (b : Station r t) (x : Station r u)
    (v : (i:I)→S i × K i→Tree) (h : Manifest _ l v) :
    Fleet r l (cartS s u) (cartS t u) v (fun i a => v i (expand (s i) (t i) C (e i) a.1,a.2)) := by
  apply teal s t u v _ a x h
  dsimp only; intro hz
  let N i := (s i).count * (u i).count
  have N0 i : 1≤N i := Nat.mul_pos (a.1 i) (x.1 i)
  have hf := Drive.fetch N0 hz
  apply beam s t C e _ (Drive.self N0 hz)
  refine hf.chain (Rip.factor (m:=N) (Station.supply (l:=l) b (fun _=>le_rfl)) N0 C ?_)
  intro i
  have q : (s i).count*C≤C*N i := by
    rw [mul_comm]
    apply Nat.mul_le_mul_left _
    exact Nat.le_mul_of_pos_right _ (x.1 i)
  exact (e i).maxfold.trans q

theorem subband (u : (i:I)→Series (K i))
    (a : Station r s) (b : Station r t) (x : Station r u)
    (v : (i:I)→T i × K i→Tree) (h : Manifest _ l v) :
    Fleet r l (cartS t u) (cartS s u) v (fun i a => v i (intro_ (s i) (t i) C (e i) a.1,a.2)) := by
  apply teal t s u v _ b x h
  dsimp only; intro hz
  let N i := (t i).count * (u i).count
  have N0 i : 1≤N i := Nat.mul_pos (b.1 i) (x.1 i)
  have hf := Drive.fetch N0 hz
  apply skim s t C e _ (Drive.self N0 hz)
  exact hf.chain (Station.supply a (fun i => (e i).fit.trans (Nat.le_mul_of_pos_right _ (x.1 i))))

variable {Y : I→Type} (j : (i:I)→Series (Y i)) (u : (i:I)→Series (K i))
-- Putting in also a left axis. arbitrary layout. note shrinking with count changes handled later
theorem band_plus (a : Station r s) (b : Station r t) (y : Station r j) (x : Station r u)
    (v : (i:I)→Y i × S i × K i→Tree) (h : Manifest _ l v) :
    Fleet r l (cartS j (cartS s u)) (cartS j (cartS t u)) v
      (fun i a => v i (a.1,expand (s i) (t i) C (e i) a.2.1,a.2.2)) :=
  Fleet.wind y (a.product x) h (band (fun i:Sigma Y => s i.1) (fun i=>t i.1) C (fun i => e i.1)
    (fun i=>u i.1) (a.pull Sigma.fst) (b.pull Sigma.fst) (x.pull Sigma.fst)
      (fun i:Sigma Y => fun k => v i.1 (i.2,k)) (Manifest.localize (s:=fun i t k => v i (t,k)) h))

theorem subband_plus (a : Station r s) (b : Station r t) (y : Station r j) (x : Station r u)
    (v : (i:I)→Y i × T i × K i→Tree) (h : Manifest _ l v) :
    Fleet r l (cartS j (cartS t u)) (cartS j (cartS s u)) v
      (fun i a => v i (a.1,intro_ (s i) (t i) C (e i) a.2.1,a.2.2)) :=
  Fleet.wind y (b.product x) h (subband (fun i:Sigma Y => s i.1) (fun i=>t i.1) C (fun i => e i.1)
    (fun i=>u i.1) (a.pull Sigma.fst) (b.pull Sigma.fst) (x.pull Sigma.fst)
      (fun i:Sigma Y => fun k => v i.1 (i.2,k)) (Manifest.localize (s:=fun i t k => v i (t,k)) h))
end
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Rank
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.under _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Packed.onPos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Strip Dims Code Loom Port
variable (P G R S : Tape) {A : Type} (K : Type)
variable {K}

variable {P G R S}
theorem go (q : Triple K ≃ Triple K) (x : Dome P G R S K) :
    invoke q _ _ _ _ x= wipe x (q (peek x)) := rfl
open Pos

-- alternative spec from function update when target after controls: toFun appears same in controls.
variable {H L i : ℕ} (t : Turn)
-- always used when target at moon.
theorem target_end (q : Equiv.Perm Pos) (x : Dome P G R S (Queue H L i)) (e : q (target t)=moon) :
    let y := (invoke (agent q (walk t)) _ _ _ _).symm x
    y=wipe x ((peek x).1,(peek x).2.1,(slide
      (start t (indexOf (q sun) x) (indexOf (q (remote t)) x))).symm (indexOf moon x)) := by
  dsimp only
  rw [gone]
  apply congrArg (wipe x)
  have a : q.symm sun ≠ target t := by intro u; rw [← u] at e; simp at e
  have b : q.symm noon ≠ target t := by intro u; rw [← u] at e; simp at e
  have c : q.symm moon=target t := q.symm_apply_eq.mpr e.symm -- lemma
  let y := peek x
  let v := fun r => note y (q r)
  unfold agent
  simp only [Equiv.symm_trans_apply,Equiv.symm_symm]
  change mark (note ((walk t).symm (mark v)) ∘ ↑q.symm) =
    (note y sun,note y noon, (slide (start t (v sun) (v (remote t)))).symm (note y moon))
  have s : ∀ r,r≠moon → note ((walk t).symm (mark v)) (q.symm r)=note y r := by
    intro r h
    unfold walk
    cases g:t.wing <;>
      have : q.symm r ≠target t := fun z => h (by rw [← q.apply_symm_apply r,z,e])
    all_goals
      cases kh:q.symm r <;> first
       | solve | exfalso; apply this; simp [kh,target,g]
       | have hx : q (q.symm r)=r := by simp
         rw [kh] at hx
         simp [note,mark,v,hx]
  rw [show note y moon=v (target t) by unfold v; rw [e]]
  simp only [mark,Function.comp_apply] at *
  rw [s sun (by decide),s noon (by decide),c]
  cases g:t.wing <;>
    simp [walk,g,note,target,remote]

end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Binary
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Dims Fleet Loom
variable {I : Type} {S T : I→Type}
variable (s : (i:I)→Series (S i)) (t : (i:I)→Series (T i))
variable (C : ℕ) (e : ∀ i,Gap (s i) (t i) C)
variable (P G B : I→Tape)
variable {l : I→ℕ} {r : Regime I}
variable (hs : Station r s) (ht : Station r t)
variable (x : Station r (fun i => layout (P i))) (y : Station r (fun i => layout (G i))) (z : Station r (fun i => layout (B i)))
noncomputable section

noncomputable def fill_ i (a : SpanKey (P i) (G i) (B i) (T i)) : SpanKey (P i) (G i) (B i) (S i) :=
  (a.1,expand (s i) (t i) C (e i) a.2.1,a.2.2.1,expand (s i) (t i) C (e i) a.2.2.2.1,a.2.2.2.2)
noncomputable def thicken i (a : SpanKey (P i) (G i) (B i) (S i)) : SpanKey (P i) (G i) (B i) (T i) :=
  (a.1,intro_ (s i) (t i) C (e i) a.2.1,a.2.2.1,intro_ (s i) (t i) C (e i) a.2.2.2.1,a.2.2.2.2)
theorem paid_ i v :
    fill_ s t C e P G B i (swapper _ _ _ (thicken s t C e P G B i v)) =
      swapper _ _ _ v := by simp [fill_,thicken,swapper]

include e

include x y z hs ht
theorem addHalo (v : (i:I) → SpanKey (P i) (G i) (B i) (S i) → Tree) (h : Manifest _ l v) :
    Fleet r l (star_ s P G B) (star_ t P G B) v (fun i => v i ∘ fill_ s t C e P G B i) := by
  -- remove P. first inflate first, then second.
  let GG i := layout (G i)
  let BB i := layout (B i)
  let W := fun i => (Pin (P i))
  let SS := cartS s (cartS GG (cartS s BB))
  let f (i:Sigma W) a := v i.1 (i.2,a)
  let g (i:Sigma W) (a : T i.1 × Pin (G i.1) × S i.1 × Pin (B i.1)) :=
    f i (expand (s i.1) (t i.1) C (e i.1) a.1,a.2)
  let H := r.pull (Sigma.fst:Sigma W→I)
  let hs0 := hs.pull (Sigma.fst:Sigma W→I)
  let ht0 := ht.pull (Sigma.fst:Sigma W→I)
  let y0 := y.pull (Sigma.fst:Sigma W→I)
  let z0 := z.pull (Sigma.fst:Sigma W→I)
  have h0 := Manifest.localize (s:=fun i q b => v i (q,b)) h
  let K := fun i:Sigma W => T i.1
  have j := band _ _ C (fun i=>e i.1) _ hs0 ht0
    (y0.product (hs0.product z0)) f h0
  have hg : Manifest _ (fun i:Sigma W => l i.1) g := h0.shift (fun (i:Sigma W) (a : T i.1 × Pin (G i.1) × S i.1 × Pin (B i.1)) => (expand (s i.1) (t i.1) C (e i.1) a.1,a.2))
  have u := Fleet.wind (c:=fun i => (layout (G i.1)).cart ((t i.1).cart (layout (B i.1)))) (u:=fun (i:Sigma W) (a : T i.1 × Pin (G i.1) × T i.1 × Pin (B i.1)) => g i (a.1,a.2.1,expand (s i.1) (t i.1) C (e i.1) a.2.2.1,a.2.2.2)) ht0 (y0.product (hs0.product z0)) hg
    (band_plus _ _ C (fun i:Sigma K => e i.1.1) _ _
      (hs0.pull Sigma.fst) (ht0.pull Sigma.fst) (y0.pull Sigma.fst) (z0.pull Sigma.fst)
      (fun i:Sigma K => fun a => g i.1 (i.2,a)) (Manifest.localize (s:=fun i w a => g i (w,a)) hg))
  exact Fleet.wind x (hs.product (y.product (hs.product z))) h
    (Fleet.go j u C (fun i:Sigma W => by
      simp only [cartS, Series.count_cart,← Nat.mul_assoc]; gcongr; exact (budgets s t C e i.1).2)
      (hs0.product (y0.product (hs0.product z0))).1)

theorem subHalo (v : (i:I) → SpanKey (P i) (G i) (B i) (T i) → Tree) (h : Manifest _ l v) :
    Fleet r l (star_ t P G B) (star_ s P G B) v (fun i => v i ∘ thicken s t C e P G B i) := by
  let GG i := layout (G i)
  let BB i := layout (B i)
  let W := fun i => Pin (P i)
  let f (i:Sigma W) a := v i.1 (i.2,a)
  let g (i:Sigma W) (a : S i.1 × Pin (G i.1) × T i.1 × Pin (B i.1)) :=
    f i (intro_ (s i.1) (t i.1) C (e i.1) a.1,a.2)
  let H := r.pull (Sigma.fst:Sigma W→I)
  let hs0 := hs.pull (Sigma.fst:Sigma W→I)
  let ht0 := ht.pull (Sigma.fst:Sigma W→I)
  let y0 := y.pull (Sigma.fst:Sigma W→I)
  let z0 := z.pull (Sigma.fst:Sigma W→I)
  have h0 := Manifest.localize (s:=fun i q b => v i (q,b)) h
  let K := fun i:Sigma W => S i.1
  have j := subband _ _ C (fun i=>e i.1) _ hs0 ht0
    (y0.product (ht0.product z0)) f h0
  have hg : Manifest _ (fun i:Sigma W => l i.1) g := h0.shift (fun (i:Sigma W) (a : S i.1 × Pin (G i.1) × T i.1 × Pin (B i.1)) => (intro_ (s i.1) (t i.1) C (e i.1) a.1,a.2))
  have u := Fleet.wind (c:=fun i => (layout (G i.1)).cart ((s i.1).cart (layout (B i.1)))) (u:=fun (i:Sigma W) (a : S i.1 × Pin (G i.1) × S i.1 × Pin (B i.1)) => g i (a.1,a.2.1,intro_ (s i.1) (t i.1) C (e i.1) a.2.2.1,a.2.2.2)) hs0 (y0.product (ht0.product z0)) hg
    (subband_plus _ _ C (fun i:Sigma K => e i.1.1) _ _
      (hs0.pull Sigma.fst) (ht0.pull Sigma.fst) (y0.pull Sigma.fst) (z0.pull Sigma.fst)
      (fun i:Sigma K => fun a => g i.1 (i.2,a)) (Manifest.localize (s:=fun i w a => g i (w,a)) hg))
  exact Fleet.wind x (ht.product (y.product (ht.product z))) h
    (Fleet.go j u 1 (fun i:Sigma W => by
      simp only [cartS,Series.count_cart,Nat.one_mul]; gcongr; exact (budgets s t C e i.1).1)
      (ht0.product (y0.product (ht0.product z0))).1)
end
end Strip

namespace Spindle
open Strip Loom Code Dims Adic
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W] {p : ℕ}
variable [NeZero p] {τ : ℝ} (R : Series W) (d : Design J W L p τ)
variable {n M : I→ℕ}
noncomputable section

variable {r : Regime I} {j : I → ℕ} (P G B : I→Tape)
include d R
/-- Rectangular raw bit version (Bead codec exactly one atom, orientation notify). -/
theorem starFlow (h : 0<τ) (hf : τ≤1)
    (guard : ∀ i n,n∈P i ++ G i ++ B i → 2≤n ∧ n≤p)
    (S : r.Has (shape ∘ P)) (Y : r.Has (shape ∘ G)) (Z : r.Has (shape ∘ B))
    (J0 : r.Has (tally ∘ j)) (l : I→ℕ) (a : I→ℕ) (ha : ∀ i,a i≤l i)
    (v : (i:I) → SpanKey (P i) (G i) (B i) (Block 2 (j i)) → Fin (a i)→Bead) :
    Breeze (modes j (τ:=τ)) r (fun i => (stock 2 (P i) (G i) (B i) (j i)).count) l
      (together r.header (cloth (fun i => stock 2 (P i) (G i) (B i) (j i)) (fun i => Series.natural (a i)) v))
      (cloth (fun i => stock 2 (P i) (G i) (B i) (j i)) (fun i => Series.natural (a i)) (fun i => v i ∘ swapper _ _ _)) :=
 by
  let s i := line 2 (j i)
  let k i := (altitude p d.large (tally (j i))).length
  let t i := line p (k i)
  have g i := grows p d.large (Code.tally (j i))
  simp only [tally_length] at g
  let e (i:I) : Gap (s i) (t i) p :=
    ⟨by simpa only [s,t,lineSize] using (g i).1, by
       rw [show (t i).count=p^k i from lineSize ..,lineSize] -- use comm
       exact (g i).2.1.trans (Nat.mul_comm ..).le, by have := d.large; omega⟩
  have q : r.Has (tally ∘ k) := by
    simpa only [Function.comp_def,k,recover_tally] using (J0.thenDo (altitude_poly p d.large))
  have u := terminal (p:=2) (by decide) j J0
  have va := terminal d.large k q
  let T : (i:I)→Series (Fin (a i)) := fun i => Series.natural (a i)
  let L (i:I) := star_ s P G B i
  let D (i:I) := star_ t P G B i
  have m := visible (l:=l) T v (by simpa [T] using ha)
  have z {Q : I→Tape} (u : ∀ i,Dims.solid (Q i)) (v : r.Has (shape ∘ Q)) : Station r (fun i => layout (Q i)) :=
    Station.tape u v
  have z1 := z (fun i n d => (guard i n (by simp [d])).1) S
  have z2 := z (fun i n d => (guard i n (by simp [d])).1) Y
  have z3 := z (fun i n d => (guard i n (by simp [d])).1) Z
  have ht := z1.product (u.product (z2.product (u.product z3)))
  let A := fun i:I => SpanKey (P i) (G i) (B i) (Block p (k i))
  let Q i := fill_ s t p e P G B i
  let V (i:I) (x : A i) := v i (Q i x)
  let W0 (i:I) (x : A i) := V i (swapper _ _ _ x)
  let N i := (L i).count
  let N' i := (D i).count
  let f0 := modes (τ:=τ) j
  have c := belly j h.le
  have i1 : Drive r N l (cloth L T v) (cloth D T V) :=
    addHalo s t p e P G B u va z1 z2 z3 _ m
  have zW : Manifest _ l (fun (i:I) x => strip (T i) (W0 i x)) :=
    m.shift (fun i x => Q i (swapper _ _ _ x))
  have i3 : Drive r N' l (cloth D T W0) (cloth L T (fun i => v i ∘ swapper _ _ _)) := by
    have e' := subHalo s t p e P G B u va z1 z2 z3 _ zW
    change Drive r N' l _ (stackRun _ (fun i x => strip _ (v i (Q i (swapper _ _ _ (thicken s t p e _ _ _ i x)))))) at e'
    simp only [Q,paid_] at e'; exact e'
  have nc : ∀ i,N' i ≤ p^2*N i := all_counts s t p e P G B -- check syntax
  have N0 : ∀ i,1≤N i := ht.1
  have internal := Strip.Breeze.factor
    (orbitalFin P G B k R d h guard S Y Z q l a ha V) N0 (p^2) nc
  obtain ⟨hc,K,int0⟩ := internal
  have ir : Breeze f0 r N l (together r.header (cloth D T V)) (cloth D T W0) :=
    ⟨c,K,int0.times (fun i => one_le_mul_of_one_le_of_one_le (unit_mass N0 _ _) (c i)) 2 (fun i => by
      unfold runrate
      rw [mul_left_comm] -- ?
      push_cast
      gcongr
      · unfold mass; positivity
      exact magnify h hf (n:=k) (fun i => (g i).2.2) i)⟩
  have f := Rip.split i1.again
  have Dlive : Drive r N l (cloth D T V) r.header := Drive.fetch N0 i1.idle
  exact Breeze.pipe (Strip.Breeze.launch i1 c) (Breeze.pipe ir (Strip.Breeze.launch (Rip.factor i3 N0 (p^2) nc) c) Dlive) f.1
end
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Short
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Strip Loom Net.Shuttle Code Adic Dims

variable {I : Type} {r : Regime I} (P G B : I→Tape) (n : I→ℕ)
theorem rectBead
    (has : r.Has (tally ∘ n)) (hp : Told r P) (hg : Told r G) (hb : Told r B)
    (bound : ∀ i n0,n0∈P i ++ G i ++ B i → n0≤base)
    (L : I→ℕ) {T:I→Type} (t : (i:I)→Series (T i)) (h : ∀ i,(t i).count≤L i)
    (v : (i:I)→SpanKey (P i) (G i) (B i) (Block 2 (n i)) → T i → Bead) :
    let s i := stock 2 (P i) (G i) (B i) (n i)
    Breeze (modes n (τ:=Net.Motif.sigma)) r (fun i=>(s i).count) L
      (together r.header (cloth s t v))
      (cloth s t fun i x => v i (swapper _ _ _ x)) := by
  have solid i : Dims.solid (P i++G i++B i) := by simp [(hp.solid _),(hg.solid _),(hb.solid _)]
  let A i := stock 2 (P i) (G i) (B i) (n i)
  have v0 :=
    letI : NeZero base := ⟨by have := base_large; omega⟩
    starFlow (Series.arbitrary FPbit) Design.laced P G B Net.Motif.sigma_range.1
      Net.Motif.sigma_range.2.le (fun i n h => ⟨solid i n h,bound i n h⟩) hp.shape hg.shape hb.shape has L (fun i => (t i).count) h
        (fun i a => v i a ∘ (t i).index.symm)
  have u (v : (i:I)→SpanKey (P i) (G i) (B i) (Block 2 (n i))→T i→Bead) :
      cloth A (fun i => Series.natural (t i).count) (fun i a => v i a ∘ (t i).index.symm) =
        cloth A t v := by
    funext i; apply congrArg (stripe (A i)); funext a
    dsimp only
    rw [(t i).native.packet]
    apply congrArg (stripe (t i)); funext x
    simp [Series.native] -- congr issue
  have w := u v
  change Breeze _ _ _ _ (together _ (cloth A _ _)) (cloth A _ (fun i a => v i (swapper _ _ _ a) ∘ (t i).index.symm)) at v0
  rw [u (fun i x => v i (swapper _ _ _ x)),w] at v0
  exact v0

end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Badger
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.under _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.IntegerMultiplication.Packed.onPos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Code Strip Dims Loom Port Adic
-- Beam shell gate on Q holders with implementing header
variable (P G R S : Tape) {H L i : ℕ}

open Pos

variable {X : Type} (P G R S : X→Tape) (H L i : X→ℕ) {r : Regime X}
variable (hP : Told r P) (hG : Told r G) (hR : Told r R) (hS : Told r S)
variable (guard : ∀ x a,a∈P x ++ G x ++ R x ++ S x → a≤Net.Shuttle.base)
variable (h : r.Has fun x => tally (cap (i x) (H x) (L x)))
variable {l : X→ℕ}

include hP hG hR hS h

variable {U:X→Type} (d : (x:X)→Series (U x)) (z : ∀ x,(d x).count≤l x)
variable (f : (x:X)→Addr P G R S H L i x→U x→Bead)
include z guard
noncomputable section
open Strip.Optic
theorem exchange (s : Pos) (t : s≠moon) :
    Sail P G R S H L i (r:=r) (l:=l) (cloth (Series0 P G R S H L i) d f)
      (cloth (Series0 P G R S H L i) d (fun x => travel
        (invoke (arrange (Equiv.swap s moon)) _ _ _ _) (f x))) := by
  let a := Series0 P G R S H L i
  let N (x:X) := cap (i x) (H x) (L x)
  let P' := fun x=> broad (P x) (G x) (H x) (L x) (i x) s
  let G' := fun x=> cross (G x) (R x) (H x) (L x) (i x) s
  let B' x := ([]:Tape) ++ S x
  let v (x:X) := (barrier (P x) (G x) (R x) (S x) (H x) (L x) (i x) s t)
  have hv := Told.carrier (q:=2) (by decide) N h
  have w := Spindle.rectBead (v := fun (x:X) b => f x ((v x).view.cast.symm b)) P' G' B' N
    h (show Told r P' from ?_) (show Told r G' from ?_) ((Told.nil).append hS) (fun x n e => ?_) l d z
  · have eq (x) : rate P G R S H L i x =
        (stock 2 (P' x) (G' x) (B' x) (N x)).count := (v x).view.cost
    unfold Sail
    rw [funext eq]
    have p : cloth (fun x => stock 2 (P' x) (G' x) (B' x) (N x)) d
        (fun x b => f x ((v x).view.cast.symm b)) = cloth a d f := by
      unfold cloth stackRun; funext x
      erw [(v x).view.packet]
      apply congrArg (stripe (a x)); funext b
      change strip (d x) (f x ((v x).view.cast.symm ((v x).view.cast b)))=_
      rw [Equiv.symm_apply_apply]
    dsimp only at w
    rw [p] at w
    unfold cloth stackRun at *
    have q : (fun x => stripe (stock 2 (P' x) (G' x) (B' x) (N x))
        fun b => strip (d x) (f x ((v x).view.cast.symm (swapper _ _ _ b))))
        =
        (fun x => stripe (a x) (fun b =>
          strip (d x) (travel (invoke (arrange (Equiv.swap s moon)) _ _ _ _) (f x) b))) := by
      funext x
      erw [(v x).view.packet]
      apply congrArg (stripe _); funext b
      change strip (d x) (f x _) = strip (d x) (f x _)
      rw [gone,arrange_symm,show ((Equiv.swap s moon).symm) = Equiv.swap s moon from rfl]
      rw [← barrier_main (P x) (G x) (R x) (S x) b s t]
      rfl
    exact (q ▸ (show Breeze _ _ _ _ (fun x => _) (fun x => stripe (stock 2 (P' x) (G' x) (B' x) (N x))
        fun b => strip (d x) (f x ((v x).view.cast.symm (swapper _ _ _ b)))) from w))
  · cases s with
    | sun => exact hP.append Told.nil
    | _ => exact hP.append (hv.append (hG.append Told.nil))
  · cases s with
    | noon => exact (Told.nil).append (hR.append Told.nil)
    | _ => exact (Told.nil).append (hG.append (hv.append (hR.append Told.nil)))
  have ve := ivory (p:=2) (by decide) (j:=N x)
  by_contra g
  have hl (d : n∈P x ∨ n∈G x ∨ n∈R x ∨ n∈S x) := g (guard x n (by simp; tauto))
  have hd (q : n∈field 2 (N x)) := (g ((ve n q).2.trans Net.Shuttle.base_large.le))
  cases s <;> simp [P',G',B',broad,cross] at e
  all_goals tauto
end
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Tower
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Packed.under _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Packed.onPos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Strip Code Loom Adic Port Dims
noncomputable section
theorem lineShift {H L i} (o : Packed.Span ℤ i) (z : Block 2 (cap i H L)) :
    (slide (H:=H) (L:=L) o).symm ((package H L i).cast.symm z) =
      (package H L i).cast.symm ((glide (offsets (H:=H) (L:=L) o)).symm z) := by
  apply plane.injective
  have hp z : plane ((package H L i).cast.symm z) = Adic.index 2 (cap i H L) z := by
    change Adic.index _ _ ((package H L i).cast _)=_
    exact congrArg (index 2 _) ((package H L i).cast.apply_symm_apply _)
  rw [hp, slide,Equiv.symm_trans_apply,Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.apply_symm_apply,hp]
  let v := offsets (H:=H) (L:=L) o
  let r' := (glide v).symm z
  have h : Adic.index 2 (cap i H L) z=Adic.index 2 (cap i H L) r' + v := by
    simpa only [r',Equiv.apply_symm_apply] using move_nat v r'
  change Adic.index 2 (cap i H L) z + -v=Adic.index 2 _ r'
  rw [h,add_assoc,add_neg_cancel,add_zero]
variable {X : Type} (P G R S : X→Tape) (H L i : X→ℕ) {r : Regime X}
variable (hP : Told r P) (hG : Told r G) (hR : Told r R) (hS : Told r S)
variable (h : r.Has fun x => tally (cap (i x) (H x) (L x)))
variable (D : r.Has fun x => signs (H x) (L x) (i x))
-- control based translation
noncomputable abbrev eyeAt {P0 G0 R0 : Tape} {K : Type} (q : Pos) (v : fore P0 G0 R0 K) :=
  if q=Pos.sun then (eye v).1 else (eye v).2
theorem note0 {P0 G0 R0 S0 : Tape} {K : Type}
    (q : Pos) (v : Dome P0 G0 R0 S0 K) (t:q≠.moon) :
    indexOf q v = eyeAt q (fors v) := by cases q <;> first | rfl | contradiction
noncomputable abbrev prefixO {P' G' R' : Tape} {H' L' i' : ℕ}
    (t : Turn) (q : Equiv.Perm Pos) (u:fore P' G' R' (Queue H' L' i')) :=
  start t (eyeAt (q .sun) u) (eyeAt (q (remote t)) u)
theorem focusO {P1 G1 R1 S1 : Tape} {k j i:ℕ}
    (x:fore P1 G1 R1 (Queue k j i)) (b:Block 2 (cap i k j) × Pin S1) (t : Turn)
    (q : Pos≃Pos) (e : q (target t)=.moon) :
    (invoke (agent q (walk t)) _ _ _ _).symm (blend _ _ _ _ x b)=
      blend _ _ _ _ x ((glide (offsets (H:=k) (L:=j) (prefixO t q x))).symm b.1,b.2) := by
  rw [target_end t q _ e]
  have hz : q .sun ≠ Pos.moon := by rw [← e]; apply q.injective.ne; cases v:t.wing <;> simp [target,v]
  have hy : q (remote t) ≠ Pos.moon := by rw [← e]; apply q.injective.ne; cases v:t.wing <;> simp [target,remote,v]
  rw [note0 _ _ hz,note0 _ _ hy]
  change (_,_,_,_,_, (slide (prefixO t q x)).symm ((package k j i).cast.symm b.1),b.2) = _
  rw [lineShift]
variable {l : X→ℕ}
variable (f : (x:X) → Addr P G R S H L i x→Tree)
variable (hv : Manifest _ l f)
include D hP hG hR hS h hv
set_option maxHeartbeats 500000 in
theorem straight (q : Pos≃Pos) (t : Turn) (a : t.shift=1 ∨ t.shift=-1) (e : q (target t)=.moon) :
    let s := Series0 P G R S H L i
    Fleet r l s s f (fun x => Strip.Optic.travel
      (invoke (agent q (walk t)) (P x) (G x) (R x) (S x)) (f x)) := by
  let A x := Queue (H x) (L x) (i x)
  let I x := fore (P x) (G x) (R x) (A x)
  let Q x := Qt H L i x
  let b x := layout (S x)
  let N x := extent H L i x
  let v x := line 2 (N x)
  let T x := ((foreOrder (P x) (G x) (R x) (Q x)).cart ((v x).cart (b x)))
  let k x := (package (H x) (L x) (i x))
  let g x := (joinD (Q x) (P x) (G x) (R x) (S x)).thenDo
    ((Adopt.same (foreOrder (P x) (G x) (R x) (Q x))).split ((k x).split (Adopt.same (b x))))
  apply Fleet.align _ _ (t:=T) (u:=T) g g
  have z := scout P G R H L i hP.station hG.station hR.station h
  have hs := terminal (p:=2) (by decide) N h
  let hat (x:X) (v:I x) := send (badge (eye v).1,badge (eye v).2)
  have B : Manifest (fun x => I x × Block 2 (N x) × Pin (S x)) l (fun x=> f x ∘ (g x).cast.symm) :=
    hv.shift _
  apply Fleet.guide z.valid (hs.product hS.station) B hat z.meter (z.offer.monoSize (fun _ => le_rfl) (fun _ => Nat.zero_le _))
  let Z := Sigma I
  let rt := onboard r hat z.meter
  let n := N ∘ (Sigma.fst:Z→X)
  have p {F : Type} [Codec F] (v:X→F) (u : r.Has v) :
      rt.Has (fun x => v x.1) := onboard_small hat z.meter (send ∘ v) u
  have x : rt.Has (fun x:Z=> (badge (eye x.2).1,badge (eye x.2).2)) := onboard_hat hat z.meter
  let y (q : Pos) (x:Z) := eyeAt q x.2
  have use (q0:Pos) : rt.Has (fun u => badge (y q0 u)) := by
    by_cases e:q0=.sun <;>
      simp only [y,eyeAt,e,ite_true, if_true,ite_false, if_false]
    exact x.ez Easy.fst
    exact x.ez Easy.snd
  -- offset signal
  let o (u:Z) := start t (y (q .sun) u) (y (q (remote t)) u)
  let w (u:Z) : Omega (H u.1) (L u.1) (i u.1) := offsets (o u)
  obtain ⟨W,pf,pg⟩ := revealed
    (H ∘ (Sigma.fst:Z→X)) (L ∘ (Sigma.fst:Z→X)) (i ∘ (Sigma.fst:Z→X))
    (p _ D) (y (q .sun)) (y (q (remote t))) (use _) (use _) t a
  have issued (u:Z) : Holds (n u) (W u) (w u) := pg u
  have ht := (hS.station.adapt hat z.meter b)
  let f0 (u:Z) (b:Block 2 (n u) × Pin (S u.1)) := f u.1 ((g u.1).cast.symm (u.2,b))
  have move := offset (r:=rt) (p:=2) (by decide) n (p _ h) ht W w issued pf f0
    (Manifest.localize (s:=fun (x:X) a b=>f x ((g x).cast.symm (a,b))) B) Pinpoint.unit
  change Fleet rt (fun u:Z=>l u.1) (fun u=> (v u.1).cart (b u.1)) _
    f0 (fun u b => Strip.Optic.travel (invoke (agent q (walk t)) _ _ _ _) (f u.1)
      ((g u.1).cast.symm (u.2,b)))
  suffices e : (fun (u:Z) (b:Block 2 (n u) × Pin (S u.1)) => Strip.Optic.travel
      (invoke (agent q (walk t)) _ _ _ _) (f u.1) ((g u.1).cast.symm (u.2,b))) =
      fun u b => f0 u ((glide (w u)).symm b.1,b.2) by
    simp only [Pinpoint.one,one_mul] at move
    erw [← e] at move
    exact move
  funext u b0
  exact congrArg (f u.1) (focusO u.2 b0 t q e)

end
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Route
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.under _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.IntegerMultiplication.Packed.onPos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Strip Code Loom Adic Port Dims Strip.Optic
noncomputable section
variable {X : Type} (P G R S : X→Tape) (H L i : X→ℕ) {r : Regime X}
variable (hP : Told r P) (hG : Told r G) (hR : Told r R) (hS : Told r S)
variable (h : r.Has fun x=>signs (H x) (L x) (i x)) (c : r.Has (tally ∘ extent H L i))
variable (guard : ∀ x a,a∈P x++G x++R x++S x→a≤Net.Shuttle.base)
variable {l : X→ℕ}
variable {U : X → Type} (u : (x:X)→Series (U x)) (z : ∀ x,(u x).count≤l x)
include hP hG hR hS c z

include h
theorem second (t : Turn) (ht : t∈order)
    (q : Pos ≃ Pos) (doneR : q (target t)=.moon) :
    Action P G R S H L i (r:=r) (l:=l) u (fun _ => agent q (walk t)) := by
  have tR : t.shift=1 ∨ t.shift=-1 := by
    simp only [order,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with kk|kk|kk|kk|kk|kk|kk|kk <;> subst t <;> decide
  intro v
  have hx := straight P G R S H L i hP hG hR hS c h _ (visible u v z)
    q t tR doneR
  exact Breeze.launch hx (Spindle.belly (extent H L i) Net.Motif.sigma_range.1.le)

include guard
theorem weather (t : Turn) (ht : t∈order) (q : Pos≃Pos) :
    Action P G R S H L i (r:=r) (l:=l) u (fun _ => agent q (walk t)) := by
  by_cases e : q (target t)=.moon
  · exact second P G R S H L i hP hG hR hS h c u z t ht q e
  let E := Equiv.swap (q (target t)) Pos.moon
  have e0 : (q.trans E) (target t)=.moon := by simp [E]
  have hx := second P G R S H L i hP hG hR hS h c u z t ht (q.trans E) e0
  have w : Action P G R S H L i (r:=r) (l:=l) u (fun x => arrange E) := fun v =>
    exchange P G R S H L i hP hG hR hS guard c u z v (q (target t)) e
  have k := job_pipe P G R S H L i hP hG hR hS c u z (job_pipe P G R S H L i hP hG hR hS c u z w hx) w
  have d (x:X) :
      ((arrange E).trans (agent (q.trans E) (walk (H:=H x) (L:=L x) (i:=i x) t))).trans (arrange E)=agent q (walk t) :=
    conjugate q E _
  simpa only [d] using k

theorem touring (q : Pos≃Pos) :
    Action P G R S H L i (r:=r) (l:=l) u (fun _x=> agent q (cruise order)) := by
  suffices hz : ∀ t : List Turn,(∀ v∈t,v∈order) → Action P G R S H L i (r:=r) (l:=l) u (fun x=> agent q (cruise t)) from hz _ (fun _=>id)
  intro t e
  induction t with
  | nil => exact follow P G R S H L i hP hG hR hS c u z q
  | cons a t ih =>
    have g := job_pipe P G R S H L i hP hG hR hS c u z
      (weather P G R S H L i hP hG hR hS h c guard u z a (e _ List.mem_cons_self) q)
      (ih (fun x m=>e _ (List.mem_cons_of_mem _ m)))
    simpa only [agent_con,cruise] using g
end
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Column
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Strip Code Loom Adic Port Dims Strip.Optic
noncomputable section

variable {X : Type} (P G R S : X→Tape) (H L i : X→ℕ) {r : Regime X}
variable (hP : Told r P) (hG : Told r G) (hR : Told r R) (hS : Told r S)
variable (h : r.Has fun x=>signs (H x) (L x) (i x)) (c : r.Has (tally ∘ extent H L i))
variable (guard : ∀ x a,a∈P x++G x++R x++S x→a≤Net.Shuttle.base)
variable {l : X→ℕ}
variable (spar : ∀ x, (3*extent H L i x+1)*(32*i x)≤ 2^width (H x) (L x))
variable {U:X→Type} (u : (x:X)→Series (U x)) (z : ∀ x,(u x).count≤l x)

include hP hG hR hS h c z guard spar
attribute [local irreducible] order
set_option maxRecDepth 2000 in
theorem sealed (p : Equiv.Perm Pos) :
    Action P G R S H L i (r:=r) (l:=l) u (fun _x=> agent p move) := by
  have U :
      Action P G R S H L i (r:=r) (l:=l) u (fun x=> agent p repair) :=
    fun v => Breeze.launch (shower P G R S H L i hP hG hR hS h c spar u z v p)
      (Spindle.belly (extent H L i) Net.Motif.sigma_range.1.le)
  have cp (m n : (x:X) → Equiv.Perm (Plate (H x) (L x) (i x))) (M : Action P G R S H L i (r:=r) (l:=l) u (fun x=>agent p (m x)))
      (N : Action P G R S H L i (r:=r) (l:=l) u (fun x=>agent p (n x))) :
      Action P G R S H L i (r:=r) (l:=l) u (fun x=>agent p ((m x).trans (n x))) := by
    have h0 := port P G R S H L i hP hG hR hS c
    intro f
    let v x := travel (invoke (agent p (m x)) (P x) (G x) (R x) (S x)) (f x)
    have e := Spindle.Breeze.pipe (M f) (N v) (Drive.fetch h0.1 (cloth_size _ _ h0 f z))
    let T x := (agent p (m x)).trans (agent p (n x))
    suffices eq : (fun x => agent p ((m x).trans (n x)))=T by rw [eq]; exact e
    funext x
    exact (agent_con ..).symm
  have eq (H L i : ℕ) : (cruise order).trans (repair (H:=H) (L:=L) (i:=i))=ideal := by
    ext x : 1; simp only [repair,Equiv.trans_apply,Equiv.symm_apply_apply]
  let f (x:X) := cruise (H:=H x) (L:=L x) (i:=i x) order
  let g (x:X) := repair (H:=H x) (L:=L x) (i:=i x)
  let m (x:X) := ideal (H:=H x) (L:=L x) (i:=i x)
  have V : Action P G R S H L i (r:=r) (l:=l) u (fun x => agent p (m x)) := by
    have e : m=(fun x=> (f x).trans (g x)) := funext (fun _=> (eq ..).symm)
    rw [e]
    exact cp f g (touring P G R S H L i hP hG hR hS h c guard u z p) U
  exact cp m _ V (theory P G R S H L i hP hG hR hS h c u z p)

end

-- transfer packet from actual layout
variable {h j n : ℕ}
noncomputable section

variable {X : Type} (P G R S : X→Tape) (H L i : X→ℕ) {r : Regime X}
variable (hP : Told r P) (hG : Told r G) (hR : Told r R) (hS : Told r S)
variable (h0 : r.Has fun x=>signs (H x) (L x) (i x)) (c : r.Has (tally ∘ extent H L i))
variable (guard : ∀ x a,a∈P x++G x++R x++S x→a≤Net.Shuttle.base)
variable {l : X→ℕ}
variable (spar : ∀ x, (3*extent H L i x+1)*(32*i x)≤ 2^width (H x) (L x))
variable {U:X→Type} (u : (x:X)→Series (U x)) (z : ∀ x,(u x).count≤l x)

include hP hG hR hS h0 c z guard spar
theorem theme (q : Equiv.Perm Pos)
    (f : (x:X)→Dome (P x) (G x) (R x) (S x) (slot (H x) (L x) (i x))→U x→Bead) :
    let s := enable P G R S H L i
    Breeze (modes H L i) r (fun i=>(s i).count) l (together r.header (cloth s u f))
      (cloth s u fun x=> Strip.Optic.travel (invoke (agent q plusRow) ..) (f x)) := by
  let b x := build0 (P x) (G x) (R x) (S x) (H x) (L x) (i x)
  let v (x:X) := f x ∘ (b x).cast.symm
  have g := sealed P G R S H L i hP hG hR hS h0 c guard spar u z q v
  have e (x:X) : rate P G R S H L i x = (enable P G R S H L i x).count := (b x).cost.symm
  dsimp only
  simp_rw [← e]
  suffices a : cloth (Series0 P G R S H L i) u v=cloth (enable P G R S H L i) u f ∧
      cloth (Series0 P G R S H L i) u (fun x=> travel (invoke (agent q move) ..) (v x))
      = cloth (enable P G R S H L i) u (fun x=> travel (invoke (agent q plusRow) ..) (f x)) by
    unfold Sail at g
    change Breeze _ _ _ _ _ (cloth _ u (fun x => travel (invoke (agent q move) ..) (v x))) at g
    rw [a.1] at g
    erw [a.2] at g
    exact g
  constructor <;> funext x <;>
    change stripe _ _=stripe (enable P G R S H L i x) _ <;>
    erw [(b x).packet] <;>
    apply congrArg (stripe _) <;> funext a
  · change strip (u x) (f x ((b x).cast.symm ((b x).cast a)))=_
    rw [Equiv.symm_apply_apply]
  change strip (u x) (f x ((b x).cast.symm ((invoke (agent q move) ..).symm ((b x).cast a))))=_
  erw [appear a q]
  rfl
end
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Kernel
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Dusk.halve _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Phase.timely
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Net Finset Matrix -- Tensor nested
namespace Optic
open Net.Shuttle Net.Walsh Net.Tensor
variable {O J N K R : Type} [Fintype J] [Fintype N] [DecidableEq J] [DecidableEq N] [CommRing R]
variable (l : Layout O N J K)

variable {G : Type} (q : G → Addr J → Clock) (c : Quarter R)

-- actual directional factors
theorem used (s : Stamp J) :
    oscillate c (bill s) = kernel c s.night s.v := by
  cases e : s.night
  · unfold bill; rw [e]
    exact (kernel_osc c 1 (Or.inl rfl) s.v)
  have r := kernel_osc c (-1:Clock) (Or.inr rfl) s.v
  unfold bill; rw [e]
  simpa (config := {decide:=true}) using r

noncomputable def gateplay (x : O→R) (s : Stamp J) : O→R := pipe l (kernel c s.night s.v) x

theorem play (u : List (Stamp J)) (x : O→R) :
    u.foldl (gateplay l c) x =
      pipe l (oscillate c ((u.map bill).sum)) x := by
  induction u generalizing x with
  | nil =>
    simp only [List.map_nil,List.sum_nil,List.foldl_nil,osc_zero,pipe_one,id_eq]
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, List.foldl_cons, ih,gateplay,← used, pipe_mul,
      osc_add, add_comm]

end Optic

end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Align
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Dusk.halve _root_.OAI.Computability.IntegerMultiplication.Dusk.joined _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Grid phases. Expose a block of one bit per column as a single child,
without reordering spectator fields. Lemmas for telescoping lenses and rows.-/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Tensor Net.Walsh Strip Strip.Optic Matrix Finset
variable {O A C I J K L R : Type} [CommRing R] [DecidableEq J] [Fintype J]
  [DecidableEq I] [Fintype I]
variable [DecidableEq K] [Fintype K]

variable {N : Type} [Fintype N] [DecidableEq N]

omit [Fintype J] in
theorem split_lad (x : Addr J) (j) :
    pier j (x+lad j) = ((pier j x).1+1,(pier j x).2) := by
  apply Prod.ext
  · change x j+lad j j=x j+1; rw [lad,ite_eq_left rfl]
  funext i
  change x i.val + lad j i.val = x i.val
  simp [lad,i.property]

theorem harbour (c : Quarter R) (b : Bool) (j : J) :
    kernel c b (lad j) = grid (pier j) (Walsh.A c b) := by
  ext x y
  simp only [kernel,shade,grid,Walsh.A,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,of_apply]
  have z : pier j x = pier j y ↔ x = y := (pier j).apply_eq_iff_eq
  have d : y=x+lad j ↔ (pier j y).1=(pier j x).1+1 ∧ (pier j y).2=(pier j x).2 := by
    rw [← (pier j).apply_eq_iff_eq,split_lad,Prod.ext_iff]
  simp only [d]
  have c0 : ∀ a b : B, a=b+1 ↔ b≠a := by decide
  simp only [c0]
  by_cases e : (pier j x).1=(pier j y).1 <;>
    by_cases f : (pier j x).2=(pier j y).2
  all_goals
    simp only [← z, Prod.ext_iff]
    simp [e,f,eq_comm]

omit [DecidableEq K] [Fintype K] in
theorem lone (o : Optic.Layout O N J K) (c : Quarter R) (b : Bool) (j : J) :
    pipe o (kernel c b (lad j)) = operate (dig o (gang (pier j))) (allC c (fun _ => b)) := by
  unfold pipe broadcast
  rw [harbour, grid_batch, beneath]
  rfl
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Room
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Tensor Net.Walsh Strip Strip.Optic Matrix Finset
variable {O I J N K R : Type} [CommRing R] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]

omit [Fintype J] [DecidableEq J] in
theorem sync_add (j : J) (b : J→B) (x y : Addr J) :
    sync j b (x+y) = sync j b x + sync j b y := by
  funext i; simp [sync,mul_add,add_left_comm,add_assoc]

omit [Fintype J] [DecidableEq J] in
theorem unite (j : J) (b u : J→B) (s : b j=0) (x : Addr J) :
    sync j u (sync j b x) = sync j (b+u) x := by
  funext i; simp [sync,s,add_mul,add_assoc]
omit [Fintype J] in
theorem achieve (v : Addr J) (j : J) :
    sync j (reduced v j) (lad j) = v := by
  funext i; simp [sync,reduced,lad]

-- Kernel natural under applying a binary change of basis on J
variable (c : Quarter R)
omit [DecidableEq J] in
theorem cardinal (j : J) (u : Addr J) (s : u j=0)
    (v x y : Addr J) (m : Bool) :
    let t := sync j u
    kernel c m (t v) (t x) (t y) = kernel c m v x y := by
  simp only [kernel,Matrix.smul_apply,Matrix.one_apply,Matrix.add_apply,smul_eq_mul,shade,of_apply]
  have z (x y : Addr J) : sync j u x = sync j u y ↔ x=y := (convey j u s).apply_eq_iff_eq
  simp only [← sync_add,z]

theorem quotient (o : Optic.Layout O N J K) (v : Addr J)
    (j : J) (e : v j=1) (b : Bool) (w : O→R) :
    let Z := Strip.Optic.field o (project (convey j (reduced v j) (forfeit v j e)))
    travel Z (pipe o (kernel c b (lad j)) (travel Z w)) =
    pipe o (kernel c b v) w := by
  let z := convey j (reduced v j) (forfeit v j e)
  let i := Strip.Optic.field o (project z)
  change travel i (operate _ _ (travel i w))=operate _ _ _
  have g (x y) := cardinal c j (reduced v j) (forfeit v j e) (lad j) x y b
  simp only [achieve] at g
  have s := steer o (kernel c b (lad j)) (kernel c b v) z g (travel i w)
  change operate _ _ (travel i (travel i _)) = _ at s
  have iden : i.symm = i := by apply Equiv.ext; exact fun _ => rfl
  have zz : travel i (travel i w)=w := by
    funext t; change w (i.symm (i.symm t))=_
    have g := i.apply_symm_apply t
    rw [iden] at *; rw [g]
  rw [zz] at s
  exact s.symm

-- factor convey as a finite list of row adds
theorem tape (j : J) (u : Addr J) (t : u j=0) :
    ∃ l : List J, (∀i∈l,i≠j) ∧
    (∀ x, l.foldl (fun y i => sync j (lad i) y) x = sync j u x) := by
  classical
  let s := Finset.univ.filter (fun i => u i=1)
  refine ⟨s.toList,fun i hi hn => ?_, fun x => ?_⟩
  · have : u j=1 := hn ▸ (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
    rw [t] at this; exact absurd this (by decide)
  have d : ∀ l : List J,(∀i∈l,i≠j)→∀x, l.foldl (fun y i => sync j (lad i) y) x =
      sync j ((l.map lad).sum) x := by
    intro l
    induction l with
    | nil =>
      intro _ x; funext i; change x i=x i+0*x j; simp
    | cons i l ih =>
      intro he x
      rw [List.foldl_cons, ih (fun k h => he k (List.mem_cons_of_mem _ h)),List.map_cons,List.sum_cons,
        unite j (lad i) _ (by simp [lad,Ne.symm (he i List.mem_cons_self)])]
  rw [d]
  · congr
    funext i
    rw [Finset.sum_map_toList,Finset.sum_apply]
    -- characterize
    change (∑ a∈s,lad a i)=_
    simp [lad,s,eq_comm]
    rcases Walsh.bit_value (u i) with h|h <;> simp [h]
  intro i hi r
  have : u j=1 := r ▸ (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
  rw [t] at this; exact absurd this (by decide)

end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Venue
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Strip Dims Loom Packed Pos
variable {I J : Type} {P T d : Tape} {h g l m : ℕ}
variable [Fintype J] [DecidableEq J] (f : J≃Fin m)
variable {x : Series I}
omit [Fintype J] in
theorem stair (a b c : J) (t : f a < f b) (u : f b < f c)
    (e : Seal x d) :
    ∃ r : Rig (order P T (threads x f))
      (P++leftF f d a) (midF f d a b) (midF f d b c) (rightF f d c++T) x,
      (∀ i : Base P T (J→I),Rig.why r i=(i.2.1 a,i.2.1 b,i.2.1 c)) ∧
      ∀ i : Base P T (J→I),∀ w,Rig.serve r i w=(i.1,Function.update (Function.update (Function.update i.2.1 a w.1) b w.2.1) c w.2.2,i.2.2) := by
  obtain ⟨z,s,v⟩ := depth d e (f a) (f b) (f c) t u
  have useUpd (w : J→I) (i : J) (s : I) :
      (pullback x f).cast (Function.update w i s)=
      Function.update ((pullback x f).cast w) (f i) s := by
    ext j : 1
    obtain ⟨j,rfl⟩ := f.surjective j
    change Function.update w i s (f.symm _) = _
    have h (w : J→I) : (pullback x f).cast w = (fromOrder f I).symm w := rfl
    by_cases e : j=i
    · simp [h,e]
    have y : f j≠f i := fun h => e (f.injective h)
    simp [h,y,e]
  let zi := (pullback x f).thenDo z
  refine ⟨(Rig.store_r (Rig.store_s zi (Adopt.same _)) (Adopt.same _)),fun i => ?_, fun i w => ?_⟩ -- dot for abbrev maybe
  · rcases i with ⟨_P,i,_T⟩
    change z.why ((pullback x f).cast i) = _
    rw [s]
    change ((fromOrder f I).symm i _,_,_)= _
    simp only [show (pullback x f).cast= (fromOrder f I).symm from rfl,Loom.use_f,Equiv.symm_apply_apply]
  rcases i with ⟨_P,i,_T⟩
  rw [Rig.do_f]
  have hb := Rig.do_b zi (Adopt.same (layout T)) i _T w
  have hs := Rig.shipped z (pullback x f) i w
  calc
    _ = (_P, Rig.serve zi i w, _T) := congrArg (fun v => (_P,v)) hb
    _ = (_P, (pullback x f).cast.symm (z.serve ((pullback x f).cast i) w), _T) :=
      congrArg (fun v => (_P,v,_T)) hs
    _ = _ := by
      rw [v,← useUpd,← useUpd,← useUpd,Equiv.symm_apply_apply]

omit [Fintype J] [DecidableEq J] in
theorem sorting (q : Pos → J) (i : Function.Injective q) :
    ∃ d : Equiv.Perm Pos,f (q (d _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.sun))<f (q (d noon)) ∧ f (q (d noon))<f (q (d _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.moon)) := by
  let A j := f (q j)
  change ∃ d : Equiv.Perm Pos,A (d _) < A (d _) ∧ A (d _) < A (d _)
  have p (a b) (e : a≠b) : A a≠A b := fun h => e (i (f.injective h))
  -- within three distinct.
  rcases lt_or_gt_of_ne (p _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.sun noon (by decide)) with k|k
  · rcases lt_or_gt_of_ne (p noon _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.moon (by decide)) with z|z
    · exact ⟨Equiv.refl _,k,z⟩
    rcases lt_or_gt_of_ne (p _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.sun _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.moon (by decide)) with w|w
    · exact ⟨Equiv.swap _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.moon noon,w,z⟩ -- d defeq computable
    exact ⟨(Equiv.swap noon _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.moon).trans (Equiv.swap _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.sun _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.moon),w,k⟩
  rcases lt_or_gt_of_ne (p _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.sun _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.moon (by decide)) with z|z
  · exact ⟨Equiv.swap noon _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.sun,k,z⟩
  rcases lt_or_gt_of_ne (p noon _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.moon (by decide)) with w|w
  · exact ⟨(Equiv.swap noon _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.moon).trans (Equiv.swap _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.sun noon),w,z⟩
  exact ⟨Equiv.swap _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.sun _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.moon,w,k⟩

theorem agent_changes (z : Equiv.Perm Pos) (w : Triple (slot h g l)) (i : Pos) :
    note ((agent z plusRow) w) i =
      if i=z noon then replace_ (note w (z _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.sun)) (note w (z noon)) else note w i := by
  change note (mark (note (addRow (mark _)) ∘ ⇑z.symm)) i=_
  rw [noted]
  obtain ⟨a,rfl⟩ := z.surjective i
  change note (addRow _) _ = _
  rw [Equiv.symm_apply_apply]
  cases a <;> simp only [addRow,note,mark,Function.comp_apply,
    Equiv.apply_eq_iff_eq]
  all_goals simp

omit [Fintype J] in
theorem utility (q : Pos → J) (e : Function.Injective q)
    (v : J → slot h g l) (w : Triple (slot h g l)) (a : Pos) :
    Function.update (Function.update (Function.update v (q _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.sun) w.1)
        (q noon) w.2.1) (q _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.moon) w.2.2 (q a) = note w a := by
  cases a <;> simp [note,e.eq_iff]

omit [Fintype J] in
theorem remap (z : Equiv.Perm Pos) (q : Pos → J) (e : Function.Injective q)
    (j k : J) (u : q (z _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.sun)=j) (t : q (z noon)=k) (v : J→slot h g l) :
    let w := (agent z plusRow) (mark (v ∘ q))
    Function.update (Function.update (Function.update v (q _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.sun) w.1)
        (q noon) w.2.1) (q _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.moon) w.2.2 =
    Function.update v k (replace_ (v j) (v k)) := by
  intro w
  funext i
  by_cases m : ∃ a:Pos,q a=i
  · obtain ⟨a,rfl⟩ := m
    rw [utility q e _ _ a]
    dsimp only [w]
    rw [agent_changes,noted,← t,← u,Function.update_apply] -- dep dite
    by_cases h : a=z noon
    · subst a; simp
    simp [h, show q a≠q (z noon) from fun v0 => h (e v0)]
  simp only [not_exists] at m
  simp [← t,show ∀ a:Pos,i≠q a from fun a hh=>m a hh.symm]

variable (j k : J)
/-- Full stream venue with three slots sorted; spectator regions consist of a constant
number of slots, so unary controls for their Tape shape stay polynomial. -/
theorem playfield (e : 3 ≤ m) (u : j≠k) :
    ∃ a b c : ℕ, ∃ z : Equiv.Perm Pos, -- a b c = physical positions
      ∀ P T : Tape, ∀ h g l, let v := Packed.slot h g l
        let x := Track (chunks h g) (l+1)
        ∀ d : Tape, Seal x d →
        ∃ t : Rig (order P T (threads x f))
          (P++Rack d a) (Rack d (b-a-1))
          (Rack d (c-b-1)) (Rack d (m-c-1) ++ T) x,
          ∀ i : Base P T (J→v), Rig.serve t i ((agent z plusRow) (Rig.why t i))=
            (i.1,Function.update i.2.1 k (replace_ (i.2.1 j) (i.2.1 k)),i.2.2) := by
  obtain ⟨w,g,h⟩ := extra f e j k
  let p₀ := (j,k,w)
  let q := note p₀
  have z : Function.Injective q := by
    intro a b m
    cases a <;> cases b
    all_goals simp [q,note,p₀,u,g,h,g.symm,h.symm,u.symm] at *
  obtain ⟨z',a,b⟩ := sorting f q z
  let s := q ∘ z'
  refine ⟨(f (s _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.sun)).val,(f (s noon)).val,(f (s _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.moon)).val,z'.symm,fun P T p H l D en => ?_⟩
  obtain ⟨n,i,k'⟩ := stair (P:=P) (T:=T) f _ _ _ a b en
  refine ⟨n,fun x => ?_⟩
  erw [k',i]
  change (x.1,_,x.2.2)=(x.1,_,x.2.2)
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  have hp (a) : s (z'.symm a)=q a := by simp [s]
  exact remap z'.symm s (z.comp z'.injective) j k (hp _root_.OAI.Computability.IntegerMultiplication.Packed.Pos.sun) (hp noon) _
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Wing
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Walsh Strip Strip.Optic Strip.Dims Packed Loom
variable {J X : Type} [Fintype J] [DecidableEq J]
variable (j k : J)
variable {P T G C S Y : Tape} {h g m n b : ℕ}
local notation "a_" => joint P T h g J n
noncomputable def urge (e : k≠j) : Equiv.Perm (Panels P T h g J n) :=
  field a_ (project (convey j (lad k) (by simp [lad,e.symm])))

theorem urge_atom (x y : Chunk h g) :
    pulse.symm ((pulse y).1+(pulse x).1,(pulse y).2) = bind x y := by
  suffices w : ∀ a b : Fin 2, ((a : ZMod 2)+b)=other a b by
    change (((y.1.1,_),y.2):Chunk h g) = _
    exact congrArg (fun z : Fin 2 => ((y.1.1,z),y.2)) (w y.1.2 x.1.2)
  intro a b; fin_cases a <;> fin_cases b <;> decide

omit [Fintype J] in
theorem urge_r (e : k≠j) (x : Panels P T h g J n) :
    urge j k e x = (x.1,Function.update x.2.1 k (rebind (x.2.1 j) (x.2.1 k)),x.2.2) := by
  refine Prod.ext rfl (Prod.ext (funext fun z => funext fun i => ?_) rfl)
  change pulse.symm (((pulse (x.2.1 z i)).1 + lad k z*(pulse (x.2.1 j i)).1),_) = _
  change pulse.symm _ = Function.update x.2.1 k _ z i
  by_cases v : z=k
  · subst z
    simp only [lad,ite_true, if_true, one_mul,Function.update_self,rebind]
    exact urge_atom _ _
  simp [lad,v]
  rfl

omit [Fintype J] in
theorem reform (e : k≠j) (z : Equiv.Perm Pos) (f : J≃Fin m)
    (t : Rig (front P T h g (b+1) f) G C S Y (Track (chunks h g) (b+1)))
    (r : ∀ i,Rig.serve t i ((agent z plusRow) (Rig.why t i))=
            (i.1,Function.update i.2.1 k (replace_ (i.2.1 j) (i.2.1 k)),i.2.2)) i :
    t.cast (urge j k e i) = invoke (agent z plusRow) G C S Y (t.cast i) := by
  rw [urge_r,show rebind (i.2.1 j) (i.2.1 k)=replace_ (i.2.1 j) (i.2.1 k) from rfl]
  rw [← r,go,Rig.why,Rig.set_r]
omit [Fintype J] in
theorem reform_t (e : k≠j) (z : Equiv.Perm Pos) (f : J≃Fin m)
    (t : Rig (front P T h g (b+1) f) G C S Y (Track (chunks h g) (b+1)))
    (r : ∀ i,Rig.serve t i ((agent z plusRow) (Rig.why t i))=
            (i.1,Function.update i.2.1 k (replace_ (i.2.1 j) (i.2.1 k)),i.2.2))
    (F : Panels P T h g J (b+1) → X) :
    (travel (invoke (agent z plusRow) ..) (F ∘ t.cast.symm)) ∘ t.cast =
      travel (urge j k e) F := by
  funext i
  obtain ⟨i,rfl⟩ := (urge j k e).surjective i
  change F (t.cast.symm ((invoke (agent z plusRow) G C S Y).symm _))=_
  rw [reform j k e z f t r,Equiv.symm_apply_apply,Equiv.symm_apply_apply,completed]

noncomputable def united (j : J) (u : Addr J) (r : u j=0) :
    Equiv.Perm (Panels P T h g J n) :=
  field a_ (project (convey j u r))
noncomputable def playup : (l : List J) → turns j l → Equiv.Perm (Panels P T h g J n)
| [],_ => Equiv.refl _
| i::l,w => (urge j i (w i List.mem_cons_self)).trans (playup l (fun x h => w x (List.mem_cons_of_mem _ h)))
omit [Fintype J] in
theorem played (l : List J) (w : turns j l) (x) :
    (a_ (playup (P:=P) (T:=T) (h:=h) (g:=g) (n:=n) j l w x)) =
    ((fun i => l.foldl (fun f t => sync j (lad t) f) ((a_ x).1 i)),(a_ x).2) := by
  induction l generalizing x with
  | nil => rfl
  | cons t l ih =>
    rw [playup,Equiv.trans_apply,ih]
    have e : a_ (urge j t (w t List.mem_cons_self) x)=(fun i => sync j (lad t) ((a_ x).1 i), (a_ x).2) := by
      change a_ ((a_).symm _)=_
      rw [Equiv.apply_symm_apply]; rfl
    rw [e]; rfl
theorem team (v : Addr J) (t : v j=1) :
    ∃ l : List J, ∃ w : turns j l,∀ P T h g n,
      playup (P:=P) (T:=T) (h:=h) (g:=g) (n:=n) j l w =
      united j (reduced v j) (forfeit v j t) := by
  obtain ⟨l,w,u⟩ := tape j (reduced v j) (forfeit v j t)
  refine ⟨l,w,fun P T h g n=>Equiv.ext (fun x=>?_ )⟩
  apply (joint _ _ _ _ J _).injective
  rw [played]
  change (_,_)=(joint _ _ _ _ _ _) ((joint P T h g J n).symm _)
  rw [Equiv.apply_symm_apply]
  refine Prod.ext (funext fun i=>?_) rfl
  exact u _
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Rows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Dusk Net Net.Shuttle Net.Walsh Strip Strip.Optic Strip.Dims Packed Loom Code
variable {I J : Type} {m : ℕ} [DecidableEq J] [Fintype J]
variable (P T : I→Tape) (H G n : I→ℕ) (f : J≃Fin m) {r : Regime I} {l w : I→ℕ}
include f

variable (p : Told r P) (t : Told r T) (h : r.Has (tally ∘ extent H G n))
variable (y : r.Has fun i=> signs (H i) (G i) (n i))
variable (c : ∀ i a, a∈P i ++ T i → a≤base)
variable (z : ∀ i, (3*extent H G n i+1)*(32*n i) ≤ 2^width (H i) (G i))
variable {F : I→Type} (s : (i:I) → Series (F i))
variable (x : ∀ i, (s i).count*(2*(w i+1))≤l i)

variable (v : (i:I)→school (J:=J) P T H G n i→F i→Grain (w i))

noncomputable section
noncomputable abbrev motion (e : (i:I)→Equiv.Perm (school (J:=J) P T H G n i)) :=
  Breeze (modes H G n) r (ratio P T H G n f) l
    (together r.header (orchid (ocean P T H G n f) s w v))
    (orchid (ocean P T H G n f) s w (fun i=> travel (e i) (v i)))

include p t h y c z x

-- tag movement. invoke paid packed explicitly & restore.
theorem climb (hm : 3 ≤ m) (j k : J) (e : k≠j) : motion P T H G n f (r:=r) (l:=l) s v (fun _i=>urge j k e) := by
  let o := ocean P T H G n f
  let N := ratio P T H G n f
  let M := modes H G n
  have g := lit_r P T H G n f p t h
  have vS (V : (i:I)→school (J:=J) P T H G n i → F i→Grain (w i)) :
      Alive r N l (orchid o s w V) :=
    shelter o s w V g (fun i=>(Nat.mul_le_mul_left _ (by omega : w i+1 ≤2*(w i+1))).trans (x i))
  have J0 : ∀ i,(goods (s i) (w i)).count≤l i := by
    intro i
    rw [goods,Series.count_cart,Series.count_natural]
    exact x i
  have qS (V : (i:I)→school (J:=J) P T H G n i → F i→Grain (w i)) :
      Alive r N l (agency o s w V) :=
    cloth_size o _ g _ J0

  obtain ⟨α,β,δ,u,va⟩ := playfield f j k hm e.symm
  let d i := capsule H G n i
  let C i := P i++Rack (d i) α
  let U i := Rack (d i) (β-α-1)
  let D i := Rack (d i) (δ-β-1)
  let A i := Rack (d i) (m-δ-1)++T i
  have d0 : Told r d := Told.carrier (by decide) _ h
  have C0 : Told r C := p.append (d0.stacked _)
  have U0 : Told r U := d0.stacked _
  have D0 : Told r D := d0.stacked _
  have A0 : Told r A := (d0.stacked _).append t
  have bnd i a (t : a∈C i++U i++D i++A i) : a≤ base := by
    have hh (nr) : a∈ Rack (d i) nr → a ≤ base := by
      suffices w : a∈d i → a≤base by
        induction nr with
        | zero => intro h; cases h -- mem_nil
        | succ n ih =>
          rw [Loom.Rack,List.mem_append]
          exact fun d_x=>d_x.elim w ih --?
      let s := extent H G n i
      change a∈Adic.field 2 s → _
      induction s with
      | zero => simp [Adic.field]
      | succ s ih =>
        rw [Adic.field,List.mem_cons]
        rintro (rfl|t); exact base_large.le; exact ih t
    unfold C U D A at t
    simp only [List.mem_append] at t
    have g : a∈P i ∨ a∈T i → a≤base := by simpa using c i a
    rcases t with ((((_|_)|_)|_)|_|_)
    all_goals first | apply g; tauto | exact hh _ (by assumption)
  choose Z pZ using fun i:I => va (P i) (T i) (H i) (G i) (n i) (d i) (gph _ _ _ i)
  let a := enable C U D A H G n
  let V := fun (i:I) j=>spark (v i j)
  have q := theme C U D A H G n C0 U0 D0 A0 y h bnd z (fun i=>goods (s i) (w i)) J0 u (fun i=> V i ∘ (Z i).cast.symm)
  have f0 : (fun i=>(a i).count)=N := funext fun _=> (Z _).cost.symm
  dsimp only at q
  rw [f0] at q -- match lambda?
  let v' (i:I) := travel (urge j k e) (v i)
  have so : Breeze M r N l (together r.header (agency o s w v)) (agency o s w v') := by
    change Breeze M r N l
      (together r.header (cloth a _ (fun i => V i ∘ (Z i).cast.symm)))
      (cloth a _ (fun i => travel (invoke (agent u plusRow) ..) (V i ∘ (Z i).cast.symm))) at q
    unfold Dusk.agency cloth stackRun
    unfold cloth stackRun at q
    erw [(show (fun i : I => stripe (a i) _) =
      (fun i => stripe (o i) (fun x0 => strip (goods (s i) (w i)) (V i x0))) from ?_)] at q
    · have e0 : (fun i => stripe (a i) (fun x => strip (goods (s i) (w i))
            (travel (invoke (agent u plusRow) ..) (V i ∘ (Z i).cast.symm) x))) =
          (fun i => stripe (o i) (fun x => strip (goods (s i) (w i)) (spark (v' i x)))) := by
        funext i
        erw [(Z i).packet]
        apply congrArg (stripe _)
        funext x0
        let F := reform_t (P:=P i) (T:=T i) (h:=H i) (g:=G i) (b:=n i) j k e u f (Z i) (pZ i) (V i)
        change strip _ (((travel (invoke (agent u plusRow) ..) (V i ∘ (Z i).cast.symm)) ∘ (Z i).cast) x0)=_
        exact congrArg (strip _) (congrFun F x0)
      erw [e0] at q
      exact q
    funext i
    erw [(Z i).packet]
    apply congrArg (stripe _)
    funext x
    change strip _ (V i ((Z i).cast.symm ((Z i).cast x)))=_
    rw [Equiv.symm_apply_apply]

  have start := Drive.self g.1 (vS v)
  have uv := Breeze.launch start so.1
  let v₀ := agency o s w v'
  let Q := together (orchid o s w v) v₀
  have Q0 : Alive r N l Q := Rip.alivePair (vS _) (qS _)
  have ans := autumn o s w v v' Q ((Rip.split Q0).1) ((Rip.split Q0).2)
  exact (uv.pair ((Breeze.launch ((Drive.fetch g.1 (vS v)).twice (eruption o s w v start)) so.1).next so)).next (Breeze.launch ans so.1)
theorem free_r (hm : 3 ≤ m)
    (j : J) (q : Addr J) (t0 : q j=1) :
    motion P T H G n f (r:=r) (l:=l) s v (fun _i=>united j (reduced q j) (forfeit q j t0)) := by
  have g := lit_r P T H G n f p t h
  have vS (V : (i:I)→school (J:=J) P T H G n i → F i→Grain (w i)) :
      Drive r (ratio P T H G n f) l
        (orchid (ocean P T H G n f) s w V) (orchid (ocean P T H G n f) s w V) :=
    Drive.self g.1 (shelter _ s w V g (fun i=>(Nat.mul_le_mul_left _ (by omega : w i+1 ≤2*(w i+1))).trans (x i)))
  obtain ⟨L,a,b⟩ := team j q t0
  simp_rw [← b]
  clear b
  induction L generalizing v with
  | nil => exact Breeze.launch (vS v) (Spindle.belly (extent H G n) Motif.sigma_range.1.le)
  | cons zL vL ih =>
    let you := fun (i:I)=> urge (P:=P i) (T:=T i) (h:=H i) (g:=G i) (n:=n i+1) j zL (a zL List.mem_cons_self)
    let V := fun (i:I)=>travel (you i) (v i)
    specialize ih V (fun i h' => a i (List.mem_cons_of_mem _ h'))
    have g := Spindle.Breeze.pipe (climb P T H G n f p t h y c z s x v hm j zL _) ih
      (Drive.fetch g.1 (vS _).used)
    exact g

end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Son
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Tensor Net.Walsh Strip Strip.Dims Strip.Optic Packed Loom
open Finset Matrix
variable {O J R : Type} [Fintype J] [DecidableEq J] [CommRing R]
variable {P T A Bk : Tape} {h g m n : ℕ} (f : J≃Fin m) (j : J)
local notation "don" => joint P T h g J n

/-! transfer down to child Tape parameters given a Slot exhibiting station j. -/
variable (k : Slot (front P T h g n f) A (Track (chunks h g) n) Bk)
variable (e : ∀ (x : Panels P T h g J n),k.read x=x.2.1 j)
variable (u : ∀ x v,k.alter x v=(x.1,Function.update x.2.1 j v,x.2.2))
noncomputable def score {P T : Tape} {h g n : ℕ} (j : J) := Strip.Optic.dig (joint P T h g J n) (gang (pier j))

noncomputable def patch_r (x : Panels P T h g J n) (v : Addr (Fin n)) :=
  (x.1,Function.update x.2.1 j (fun i => pulse.symm (v i,(pulse (x.2.1 j i)).2)),x.2.2)
omit [Fintype J] in
theorem fixed_r (x : Panels P T h g J n) (v : Addr (Fin n)) :
    let a := score (P:=P) (T:=T) (h:=h) (g:=g) (n:=n) j
    a.symm (v,(a x).2) = patch_r j x v := by
  dsimp only
  have ev i z :
      (pier j).symm (v i,
        (fun u : {z:J // z≠j} => (pulse (x.2.1 u.val i)).1)) z =
      (if z=j then v i else (pulse (x.2.1 z i)).1) := by
    by_cases w : z=j <;> simp [pier,w]
  refine Prod.ext rfl (Prod.ext (funext fun a => funext fun i => ?_) rfl)
  change pulse.symm
    ((pier j).symm (v i,(fun u:{z:J // z≠j} => (pulse (x.2.1 u.val i)).1)) a,(pulse (x.2.1 a i)).2) = _
  rw [ev]
  change pulse.symm _ = Function.update x.2.1 j _ a i
  by_cases w : a=j
  · subst a; rw [ite_eq_left rfl,Function.update_self]
  rw [ite_eq_right w, Function.update_of_ne w]
  rfl

noncomputable def course :=
  k.view.cast.trans (target A Bk h g (Fin n))

include u e in
omit [Fintype J] in
theorem resolve_r (x : Panels P T h g J n) (v : Addr (Fin n)) :
    let a := course f k
    a.symm (v,(a x).2) = patch_r j x v := by
  dsimp only
  rw [patch_r,← u]
  let a := k.view.cast
  change a.symm ((target A Bk h g (Fin n)).symm (v, (target A Bk h g (Fin n) (a x)).2)) = _
  rw [Slot.alter]
  congr 1
  have hz : (a x).2.1 = x.2.1 j := e _
  change ((a x).1, _,(a x).2.2) = ((a x).1, _,(a x).2.2)
  rw [← hz]
  rfl

variable (c : Quarter R)
include e u in
/-- run the child's call on the slot burst, then return, implementing exactly
a forward child operator in the distinguished column direction. -/
theorem notable (x : Panels P T h g J n → R) (b) :
    pipe don (kernel c b (lad j)) x =
    operate (target _ _ _ _ _) (allC c (fun (_ : Fin n) => b))
      (x ∘ k.view.cast.symm) ∘ k.view.cast := by
  rw [lone]
  funext y
  let a := score (P:=P) (T:=T) (h:=h) (g:=g) (n:=n) j
  let d := course f k
  let t := k.view.cast
  let m := allC c (fun (_:Fin n) => b)
  change (m *ᵥ fun i => x (a.symm (i,(a y).2))) (a y).1 =
    (m *ᵥ fun i => x (d.symm (i,(d y).2))) (d y).1
  simp_rw [show ∀ i,a.symm (i,(a y).2)=d.symm (i,(d y).2) from fun i =>
    (fixed_r j y i).trans (resolve_r f j k e u y i).symm]
  congr 1
  funext i
  change (pulse (y.2.1 j i)).1=(pulse (((k.view.cast y).2.1) i)).1
  rw [← e]
  rfl
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Stamp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Walsh Net.Tensor Strip Strip.Dims Strip.Optic Adic Code Dusk Loom Packed Finset Matrix
variable {I J A X Y W : Type}
noncomputable section
variable [Codec X] [Codec Y] [Codec W] [FiniteState W]

variable {T S : I→Type} {r : Regime I} {l w : I→ℕ} (s : (i:I)→Series (T i))
    (t : (i:I)→Series (S i))

theorem tag_act [Nonempty W] (f : W→X→Y) (h : ∀ w,Easy (f w)) (u : (i:I)→T i→W) (e : Strip.Trace r s (fun i j => send (u i j)))
    (v : (i:I)→T i→S i→X)
    (g : Alive r (fun i=>(s i).count) l (cloth s t v)) :
    Drive r (fun i=>(s i).count) l (cloth s t v) (cloth s t (fun i j k=>f (u i j) (v i j k))) := by
  let N i := (s i).count
  have p := (Drive.fetch e.valid.1 g).chain (e.offer.monoSize (fun _=>le_rfl) (fun _=>Nat.zero_le _))
  have a := Drive.self e.valid.1 g
  unfold stackRun at p
  unfold cloth stackRun at *
  simp only [stripe_eq'] at *
  let q : W×List X → List Y := fun c => c.2.map (f c.1)
  have h₁ : Easy q := select_ (fun w=> List.map (f w)) (fun _ => (h _).mapping)
  let d := Fatigue.act
    (x:=fun i=> ((s i).tab (u i),(s i).tab (fun a => (t i).tab (v i a))))
    (p.twice a) (lock q (Classical.arbitrary W) []) (easy_lock q h₁ _ [])
  simpa only [paired,q,Function.comp_def,Series.map_tab] using d

theorem forth (v : (i:I)→T i→S i→Grain (w i)) (u : (i:I)→T i→Clock)
    (g : wish (r:=r) s u)
    (e : ∀ i,(t i).count*(w i+1)≤l i) :
    Drive r (fun i=>(s i).count) l (orchid s t w v) (orchid s t w
      (fun i j a => (gaunt (w i)).ph (u i j)*v i j a)) := by
  have z := tag_act s t lunarPhase phase_easy u g (fun i a d => Dusk.mark (v i a d)) (shelter s t w v g.valid e)
  simp only [phased] at z
  exact z

theorem w_arg (g : Station r s) (u : I→Clock) (e : r.Has u) :
    wish (r:=r) s (fun i _=>u i) := by
  let hat (i:I) (_:T i) := send false
  have V : Strip.Trace r s hat := Strip.Trace.always g _
  exact V.tune (onboard_small hat V.meter (send ∘ u) e)

theorem w_lens (u : (i:I)→T i→Clock) (e : wish (r:=r) s u) (q : Clock → Clock) :
    wish (r:=r) s (fun i j=> q (u i j)) :=
  hint s u e q (Easy.finite _)
theorem w_add (u v : (i:I)→T i→Clock) (e : wish (r:=r) s u) (h : wish (r:=r) s v) :
    wish (r:=r) s (fun i j=>u i j+v i j) :=
  hint s (fun i j=> (u i j,v i j)) (e.pair h) (fun x:Clock × Clock =>x.1+x.2) (Easy.finite _)
theorem w_sum [Fintype J] [DecidableEq J] (v : Station r s) (u : J→(i:I)→T i→Clock)
    (e : ∀ j,wish (r:=r) s (u j)) :
    wish (r:=r) s (fun i a => ∑ j,u j i a) := by
  generalize (Finset.univ:Finset J)=V
  induction V using Finset.induction_on with
  | empty => simpa using (Strip.Trace.always v (send (0:Clock)))
  | insert x V hx ih =>
    simpa only [Finset.sum_insert hx] using w_add s _ _ (e x) ih

-- extend the slot trace to clock per parent, aligned
variable {m : ℕ} [Fintype J] [DecidableEq J] (f : J≃Fin m)
variable (P V : I→Tape) (H G n : I→ℕ)
variable (p : Told r P) (d : Told r V) (h : r.Has (tally ∘ extent H G n))
variable (y : r.Has fun i=> signs (H i) (G i) (n i))

include p d h y
omit [Fintype J] p d h y in
theorem choice (i:I) (j:J) :
    ∃ u : Slot (ocean P V H G n f i) (beforeB f P H G n j i)
      (scope H G n i) (afterB f V H G n j i),
      ∀ x,u.read x=x.2.1 j ∧ ∀ v,u.alter x v=(x.1,Function.update x.2.1 j v,x.2.2) := by
  obtain ⟨q,t⟩ := monoRay (scope H G n i) f (gph _ _ _ i) j
  refine ⟨(q.exit (Adopt.same _)).enter (Adopt.same _),?_⟩
  rintro ⟨a,m,z⟩
  exact ⟨(Slot.enter_read ..).trans ((Slot.exit_read ..).trans (t m (m j)).1),
    fun v => by erw [Slot.enter_alter,Slot.exit_alter,(t m v).2]⟩
omit [Fintype J] in
theorem w_live (j:J) :
    wish (r:=r) (ocean P V H G n f) (fun _i a=> pin (a.2.1 j)) := by
  choose b t using fun i=> choice f P V H G n i j
  have e : Told r (capsule H G n) := Told.carrier (by decide) _ h
  let u := beforeB f P H G n j; let w := afterB f V H G n j
  have v := glow u w H G n (p.append (e.stacked _)) ((e.stacked _).append d) h y
  have g := Trace.via (b:=ocean P V H G n f) v (fun i=> (b i).view)
  have eq : (fun i=> (fun a => send (pin a.2.1)) ∘ (b i).view.cast) =
      fun i (a:school (J:=J) P V H G n i)=>send (pin (a.2.1 j)) :=
    funext fun i=>funext fun a=> congrArg (send ∘ pin) (t i a).1
  rw [eq] at g; exact g

end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Guild
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Walsh Net.Tensor Strip Strip.Dims Strip.Optic Packed Loom
open Finset Matrix
variable (J W U : Type) [Fintype J] [DecidableEq J] [Fintype W]

noncomputable section
open Net.Shuttle Net.Motif Net.Motif.Carnival

variable {J W U} {b : ℝ} (d : Guild J W U b)
variable {N O P : Type} [Fintype N] [DecidableEq N] (l : Layout O N J P)
variable {R : Type} [CommRing R] (c : Quarter R)
noncomputable abbrev assignment (x : W→O→R) :=
  d.engine.physical (codec l d.band c) c.half x
noncomputable def tint_ (v : Addr J) : Walsh.Field J R := Matrix.diagonal (swapSignVec (active v))

theorem far (x : W→O→R) (w : W) :
    assignment d l c x (d.due w)=
    c.ph (if d.scar w then 2 else 0) • pipe l (allC c (active (d.witness w))) (x w) := by
  unfold assignment
  rw [Circuit.endpoint d.engine d.civil _ _ _ _ (d.answer c) _ w]
  simp_rw [Optic.advance, d.result]
  simp only [Walsh.extract]
  rfl
theorem central (x : W→O→R) (w : W) :
    let inv := d.witness
    c.ph (if d.scar w then 2 else 0) • pipe l ((pack c (active (inv w))) • tint_ (inv w))
      (assignment d l c (fun u=>pipe l (tint_ (inv u)) (x u)) (d.due w)) =
      pipe l (allC c (fun _=>false)) (x w) := by
  have t (v : Bool) : c.ph (if v then 2 else 0)*c.ph (if v then 2 else 0)=1 := by
    cases v <;> simp [c.moon,c.null]
  dsimp only
  rw [far,input_scale, smul_smul,t,one_smul,pipe_mul,pipe_mul,Matrix.smul_mul,Matrix.smul_mul]
  exact congrArg (fun m: Walsh.Field J R=>pipe l m (x w)) (wrap c _)

theorem emitted (q : Addr J) (z : O) (x : O→R) :
    pipe l (tint_ q) x z = c.ph (rising (active q) (l z).1)*x z := by
  unfold pipe Optic.broadcast tint_
  rw [Tensor.diag, Strip.Optic.diag]
  unfold Tensor.vec swapSignVec rising
  rw [Finset.prod_comm]
  congr 1
  rw [c.of_sum]
  refine Finset.prod_congr rfl ?_
  intro j _
  split
  next e =>
    simp only [Walsh.weight, Finset.mul_sum,c.of_sum]
    congr 1
    ext i : 1
    exact (step_t c _).symm
  next _ => simp [c.null]

theorem removal (q : Addr J) (z : O) (x : O→R) :
    pipe l ((pack c (active q)) • tint_ q) x z = c.ph (ebb (active q) (l z).1)*x z := by
  unfold pipe Optic.broadcast
  rw [combine_scale]
  simp only [Finset.prod_const,Finset.card_univ,Strip.Optic.scale, Pi.smul_apply,smul_eq_mul]
  rw [pack_s c (active q), ph_pow]
  change c.ph (_*_) * pipe l (tint_ q) x z=_
  rw [emitted _ c,ebb,c.of_add]
  dsimp only [dim]
  ring
theorem solved (x : W→O→R) (w : W) (z : O) :
    let hit := fun w=> active (d.witness w)
    c.ph ((if d.scar w then 2 else 0) + ebb (hit w) ((l z).1))*
      assignment d l c (fun w i=> c.ph (rising (hit w) (l i).1)*x w i) (d.due w) z =
    pipe l (allC c (fun _=>false)) (x w) z := by
  dsimp only
  rw [← central d l c x w]
  simp only [Pi.smul_apply,smul_eq_mul,c.of_add,mul_assoc,
    show ∀ w:W,pipe l (tint_ (d.witness w)) (x w) =
      (fun i=> c.ph (rising (active (d.witness w)) (l i).1)*x w i) from
      fun w=>funext fun i=>emitted ..,removal _ c]

end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Frontier
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Strip Code Loom
variable {I J : Type} {m : I→ℝ} {r : Regime I} {n l : I→ℕ}
variable {j : Job J} {y : I→J→Prop} {a b : ℤ} {p u v q : I→Tree}

namespace Year

theorem call (h : ∀ i,1≤ m i) (u : I→J)
    (zone : ∀ i,y i (u i)) (z : ∀ i,1≤n i) :
    Year j m r n l y 1 (j.issue ∘ u) (j.reply ∘ u) := by
  have e i : 1≤ runrate m r n l 0 i :=
    one_le_mul_of_one_le_of_one_le (unit_mass z _ i) (h i)
  exact ⟨h,0,fun i=>[u i],by simpa using zone,by simp,fun _=>Code.Tunnel.summon u e⟩

end Year

end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Uturn
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.lift_congr _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Tensor Net.Walsh Strip Strip.Dims Strip.Optic Code Packed Loom Dusk
open Finset Matrix
variable {I J O T R : Type} [CommRing R] [Fintype J] [DecidableEq J]
variable (l : Lens O (Addr J) T) (c : Quarter R)

theorem switched (x : O→R) (u) :
    c.ph ((dim J:Clock)*(-1)+mag (l u).1) *
    operate l (allC c (fun _=>false))
      (fun i=> c.ph (mag (l i).1)*x i) u = operate l (allC c (fun _=>true)) x u := by
  have t (x : O→R) : (fun i=> c.ph (mag (l i).1)*x i) = operate l (Matrix.diagonal (swapSignVec (fun _ => true))) x :=
    funext fun i=> (raize l c x i).symm
  rw [c.of_add,← ph_pow, mul_assoc, t]
  rw [← raize]
  rw [← unwrap c,Strip.Optic.scale,Strip.Optic.dot,Strip.Optic.dot,
    c.back]
  simp only [Finset.prod_const,Finset.card_univ,Pi.smul_apply,smul_eq_mul,dim]

noncomputable section
variable {Q : Type} {r : Regime I} {z : Job Q} {Y : I→Q→Prop}
variable {f : I→ℝ} (p v : I→Tape) (h g n w : I→ℕ)
variable {S : I→ Type} (s : (i:I)→Series (S i)) (L : I→ℕ)
variable (hp : Told r p) (hv : Told r v) (q : r.Has (tally ∘ extent h g n))
    (d : r.Has fun i => signs (h i) (g i) (n i))

noncomputable abbrev bunch := orchid (throng p v h g n) s w

include hp hv q d
theorem walter
    (t : DriveC p v h g n w s L (fun i=>(throng p v h g n i).count) false (z:=z) (f:=f) (r:=r) (Y:=Y))
    (m : ∀ i,(s i).count*(w i+1)≤L i) :
    DriveC p v h g n w s L (fun i=>(throng p v h g n i).count) true (z:=z) (f:=f) (r:=r) (Y:=Y) := by
  let α := state p v h g n
  let A := throng p v h g n
  let T i := target (p i) (v i) (h i) (g i) (Fin (n i+1))
  have C : wish (r:=r) A (fun i a=> pin a.2.1) := glow p v h g n hp hv q d
  let u (i:I) (a : α i) := mag ((T i a).1)
  have U : wish (r:=r) A u := w_lens A _ C (2*·)
  let v₂ i := (dim (Fin (n i+1)) : Clock)*(-1)
  have e : r.Has v₂ := by
    have a := (d.ez (Easy.snd.compose Easy.snd)).ez easy_time
    have e := a.ez (Easy.finite (fun i:Clock=> (i+1)*(-1)))
    simpa [signs,v₂,dim] using e
  have V := w_arg A C.valid v₂ e
  intro x
  let x₁ (i:I) (a:α i) b := (gaunt (w i)).ph (u i a)*x i a b
  have X := t x₁
  let B := bunch p v h g n w s
  have h₁ := Year.fr (j:=z) (y:=Y) (forth A s x u U m) X.safer
  let x₂ := transfer p v h g n w false x₁
  let u₂ := fun i a => v₂ i+u i a
  let x₃ (i:I) (a:α i) b := (gaunt (w i)).ph (u₂ i a)*x₂ i a b
  have h₂ := Year.fr (j:=z) (y:=Y) (forth A s x₂ u₂ (w_add A (fun i _=> v₂ i) u V U) m) X.safer
  have k : Quarterback z f r (fun i=>(A i).count) L Y 1 (B x) (B x₃) := by
    have h₀ (x) := shelter A s w x C.valid m
    simpa only [zero_add,add_zero] using
      ((Quarterback.run h₁ X C.valid.1 (h₀ _) (h₀ _)) |> fun p=>
        Quarterback.run p h₂ C.valid.1 (h₀ _) (h₀ _))
  have g : x₃ = transfer p v h g n w true x := by
    funext i a b
    exact switched (T i) (gaunt (w i)) (fun a=>x i a b) a
  rw [g] at k
  exact k
end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Cam
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.lift_congr _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Tensor Net.Walsh Strip Strip.Dims Strip.Optic Code Packed Loom Dusk
open Finset Matrix
variable {J W U I Q : Type} {σ : ℝ}
variable [Fintype J] [DecidableEq J] [Fintype W]
variable {r : Regime I} {z : Job Q} {Y : I→Q→Prop}
variable (p v : I→Tape) (h g n w : I→ℕ)
variable {S : I→ Type} (s : (i:I)→Series (S i)) (L : I→ℕ)
variable (hp : Told r p) (hv : Told r v) (q : r.Has (tally ∘ extent h g n))
    (d : r.Has fun i => signs (h i) (g i) (n i))
variable (m : ∀ i,(s i).count*(2*(w i+1))≤L i)
variable (guide : Guild J W U σ)
variable (c : ∀ i a,a∈p i ++ v i → a≤Shuttle.base)
variable (x : ∀ i, (3*extent h g n i+1)*(32*n i) ≤ 2^width (h i) (g i))
noncomputable section

variable (t : Step p v h g n w s L guide (z:=z) (r:=r) (Y:=Y))

include guide m hp hv q -- station

include t d c x
omit c x in
theorem recruit (j : J) (b : Bool) (V) :
    Node p v h g n L guide (z:=z) (r:=r) (Y:=Y) 1
      (image p v h g n w s guide V) (image p v h g n w s guide (fun i=>
        runOn (pipe (joint ..) (kernel (gaunt (w i)) b (lad j))) (V i))) := by
  choose u y using fun i=> choice guide.order p v h g n i j
  let a := beforeB guide.order p h g n j
  let e := afterB guide.order v h g n j
  have W0 := t j
  have B : DriveC a e h g n w s L (fun i=>(throng a e h g n i).count) b
    (z:=z) (f:=modes h g n) (r:=r) (Y:=Y) := by
    cases b
    · exact W0
    have C : Told r (capsule h g n) := Told.carrier (by decide) _ q
    exact walter a e h g n w s L (hp.append (C.stacked _)) ((C.stacked _).append hv) q d W0
      (fun i=> (Nat.mul_le_mul_left _ (show w i+1 ≤2*(w i+1) by omega)).trans (m i))
  let π (i:I) := (u i).view
  have z0 : (fun i=>(throng a e h g n i).count) = ratio p v h g n guide.order :=
    funext fun i=> (π i).cost.symm
  let C (i:I) := V i ∘ (π i).cast.symm
  specialize B C
  rw [z0] at B
  unfold Quarterback orchid cloth stackRun image Node at *
  simp_rw [(show ∀ i f, stripe (throng a e h g n i) f =
    stripe (ocean p v h g n guide.order i) (f ∘ (π i).cast) from fun i f=>(π i).packet f)] at B
  suffices D : (fun (i:I)=> C i ∘ (π i).cast) = V ∧
      (fun i => transfer a e h g n w b C i ∘ (π i).cast) =
      fun i=> runOn (pipe (joint ..) (kernel (gaunt (w i)) b (lad j))) (V i) by
    obtain ⟨d₁,d₂⟩ := D
    -- simp w
    have d (i:I) (x): C i ((π i).cast x)=V i x := congrFun (congrFun d₁ i) x
    have f (i:I) (x): transfer a e h g n w b C i ((π i).cast x) = runOn _ (V i) x :=
      congrFun (congrFun d₂ i) x
    simp only [Function.comp_def,d,f] at B ⊢
    exact B
  constructor
  · simp [C,Function.comp_def]
  funext i t y0
  have e := notable guide.order j (u i) (fun x=>(y i x).1) (fun x=>(y i x).2) (gaunt (w i))
    (fun x=>V i x y0) b
  exact (congrFun e t).symm

theorem event (j : Stamp J) (o : j.v ⬝ᵥ j.v=1) (V) :
    Node p v h g n L guide (z:=z) (r:=r) (Y:=Y) 1
      (image p v h g n w s guide V) (image p v h g n w s guide (fun i=>
        runOn (pipe (joint ..) (kernel (gaunt (w i)) j.night j.v)) (V i))) := by
  obtain ⟨b,O⟩ := privileged j.v o
  let T0 := school (J:=J) p v h g n
  let f := guide.order
  let A := ocean p v h g n f
  let B i := joint (p i) (v i) (h i) (g i) J (n i+1)
  let R (i:I) : Equiv.Perm (T0 i) := Strip.Optic.field (B i)
    (project (convey b (reduced j.v b) (forfeit j.v b O)))
  let W0 (i:I) := travel (R i) (V i)
  have hi (V : (i:I)→T0 i→S i→Grain (w i)) :
      Node p v h g n L guide (z:=z) (r:=r) (Y:=Y) 0 (image p v h g n w s guide V)
        (image p v h g n w s guide (fun i=>travel (R i) (V i))) := Year.open_
      (free_r p v h g n f hp hv q d c x s m V guide.large b j.v O)
  let G (i:I) := pipe (B i) (kernel (gaunt (w i)) j.night (lad b))
  let L0 (i:I) := runOn (G i) (W0 i)
  have e := recruit p v h g n w s L hp hv q d m guide t b j.night W0
  have f0 := vivid p v h g n w s L hp hv q m guide (r:=r)
  have g0 := lit_r p v h g n f hp hv q
  have Z : Node p v h g n L guide (z:=z) (r:=r) (Y:=Y) 1
      (image p v h g n w s guide V) (image p v h g n w s guide fun i=>travel (R i) (L0 i)) := by
    simpa only [add_zero,zero_add] using Quarterback.run (hi V)
      (Quarterback.run e (hi L0) g0.1 (f0 _) (f0 _)) g0.1 (f0 _) (f0 _)
  have ve : (fun i=> travel (R i) (L0 i)) = (fun (i:I)=>
        runOn (pipe (B i) (kernel (gaunt (w i)) j.night j.v)) (V i)) := by
    funext i a s'
    exact congrFun (quotient (gaunt (w i)) (B i) j.v b O j.night (fun a=>V i a s')) a -- order layout param?
  rw [ve] at Z; exact Z

theorem scaleup (u a : U) (r0 : guide.edge u a) (V) :
    Node p v h g n L guide (z:=z) (r:=r) (Y:=Y) (guide.ticket u a)
      (image p v h g n w s guide V) (image p v h g n w s guide (fun i=>
        runOn ((codec (joint (p i) (v i) (h i) (g i) J (n i+1)) guide.band (gaunt (w i))).act a ∘
        ((codec (joint (p i) (v i) (h i) (g i) J (n i+1)) guide.band (gaunt (w i))).act u).symm) (V i))) := by
  let A i := joint (p i) (v i) (h i) (g i) J (n i+1)
  let Z := agenda guide r0
  let K := modes h g n
  let act (i:I) (l : List (Stamp J)) (x) :=
    List.foldl (gateplay (A i) (gaunt (w i))) x l
  let tick := image p v h g n w s guide
  have A₀ := vivid p v h g n w s L hp hv q m guide (r:=r)
  have B₀ := lit_r p v h g n guide.order hp hv q
  have y (l : List (Stamp J)) (hL : ∀ j∈l,j.v ⬝ᵥ j.v=1) (V) :
      Node p v h g n L guide (z:=z) (r:=r) (Y:=Y) l.length (tick V)
        (tick (fun i=>runOn (act i l) (V i))) := by
    induction l generalizing V with
    | nil => exact Year.fr (Drive.self B₀.1 (A₀ V)) (Spindle.belly (extent h g n) Motif.sigma_range.1.le)
    | cons st a ih =>
      specialize ih (fun z u=>hL z (List.mem_cons_of_mem _ u))
        (fun i=>runOn (pipe (A i) (kernel (gaunt (w i)) st.night st.v)) (V i))
      have e := Quarterback.run
        (event p v h g n w s L hp hv q d m guide c x t st (hL _ List.mem_cons_self) V)
        ih B₀.1 (A₀ _) (A₀ _)
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]
      exact e -- argument composition of acts point
  have f := (y Z.roster Z.norm V).relax Z.many
  have eq (i:I) : act i Z.roster = (codec (A i) guide.band (gaunt (w i))).act a ∘
        ⇑((codec (A i) guide.band (gaunt (w i))).act u).symm := by
    funext v
    rw [Function.comp_apply,Optic.advance]
    exact (play ..).trans (by rw [Z.entries])
  simp_rw [eq] at f
  exact f
end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Moment
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.lift_congr _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Tensor Net.Walsh Strip Strip.Dims Strip.Optic Code Packed Loom Dusk
open Finset Matrix
variable {J W U I Q : Type} {σ : ℝ}
variable [Fintype J] [DecidableEq J] [Fintype W]
variable {r : Regime I} {z : Job Q} {Y : I→Q→Prop}
variable (p v : I→Tape) (h g n w : I→ℕ)
variable {S : I→ Type} (s : (i:I)→Series (S i)) (L : I→ℕ)
variable (hp : Told r p) (hv : Told r v) (q : r.Has (tally ∘ extent h g n))
    (d : r.Has fun i => signs (h i) (g i) (n i))
variable (m : ∀ i,(s i).count*(2*(w i+1))≤L i)
variable (guide : Guild J W U σ)
variable (c : ∀ i a,a∈p i ++ v i → a≤Shuttle.base)
variable (x : ∀ i, (3*extent h g n i+1)*(32*n i) ≤ 2^width (h i) (g i))
variable (t : Step p v h g n w s L guide (z:=z) (r:=r) (Y:=Y))
noncomputable section

variable (V : full p v h g n w (W:=W) (J:=J) (S:=S)) (R : Series W)

include guide hp hv q m
noncomputable def heart (a : I→Tree) :=
  Rip r (ratio p v h g n guide.order) L (air p v h g n w s guide V R) a

-- coefficient arithmetic
omit guide hp hv q m

-- gate, raw coefficientwise
include guide hp hv q m
noncomputable def wake (a : Hop W U) : full p v h g n w (W:=W) (J:=J) (S:=S) :=
  fun i u j b=> a.run (gaunt (w i)).half (fun u => V i u j b) u
include V R
omit [DecidableEq J] in
theorem wave_r (a : Hop W U) (j : W) :
    heart p v h g n w s L guide V R (r:=r)
      (image p v h g n w s guide (fun i => wake p v h g n w V a i j)) := by
  let A := ocean p v h g n guide.order
  let X := heart p v h g n w s L guide V R (r:=r)
  let B := image p v h g n w s guide
  let k (i:I) (u:W) := Amount.read (gaunt (w i)).half (a.coeff j u)
  have f (j:W) : X (B fun i=> V i j) :=
    Fatigue.drill R _ (lived p v h g n w s L hp hv q m guide V R) j
  classical
  have d (E : Finset W) :
      X (B fun i d b=> V i j d b+∑ u ∈ E, k i u* V i u d b) := by
    induction E using Finset.induction_on with
    | empty => simpa using f j
    | insert b E hb ih =>
      let old := fun (i:I) d e=> V i j d e+∑ u ∈ E, k i u* V i u d e
      let C (x : Dusk.Pair × Dusk.Pair) := gather (actj (a.coeff j b) x.1,x.2)
      have c_x : Easy C :=
        ((Easy.fst.compose (easy_act _)).pair Easy.snd).compose gather_easy
      have T := duo_open A s (fun i a f => Dusk.mark (V i b a f)) (fun i a f=> Dusk.mark (old i a f)) C
        (f b) ih c_x ([],[]) ([],[])
      change Rip _ _ _ _ _ at T
      simp only [Finset.sum_insert hb]
      unfold X B image orchid -- heart?
      simp only [C,aglow,Dusk.meet,old,k,add_left_comm] at T ⊢
      exact T
  exact d Finset.univ

omit [DecidableEq J] in
theorem routine (a : Hop W U) :
    Rip r (ratio p v h g n guide.order) L (air p v h g n w s guide V R)
      (air p v h g n w s guide (wake p v h g n w V a) R) :=
  Fatigue.dry R _ (lived p v h g n w s L hp hv q m guide V R) (wave_r p v h g n w s L hp hv q m guide V R a)

noncomputable def operateAll (e : W→U) (l : List (Hop W U)) : full p v h g n w (W:=W) (J:=J) (S:=S) :=
  fun i j b c => Circuit.thread (suspense p v h g n w guide i) (gaunt (w i)).half e l (fun j b=> V i j b c) j b
include d c x t
theorem chain_r (e y : W→U) (u : ∀ i,guide.edge (e i) (y i)) :
    Node p v h g n L guide (z:=z) (r:=r) (Y:=Y)
      (∑ w:W,guide.ticket (e w) (y w)) (air p v h g n w s guide V R)
      (air p v h g n w s guide (arm p v h g n w guide V e y) R) := by
  let A := lived p v h g n w s L hp hv q m guide V R
  have N := (lit_r p v h g n guide.order hp hv q).1
  let H := Drive.started (r:=r) (l:=L) N
  let B := image p v h g n w s guide
  apply Year.static R _ (fun i j=> B (fun i=> arm p v h g n w guide V e y i j) i)
  · intro j
    have F := scaleup p v h g n w s L hp hv q d m guide c x t _ _ (u j) (fun i=> V i j)
    exact F.openFirst ((Fatigue.drill R _ A j).right H) -- x.right?
  · exact Spindle.belly (extent h g n) Motif.sigma_range.1.le
  · exact Rip.alivePair H A
  · intro j; exact vivid p v h g n w s L hp hv q m guide _
  exact N
theorem chainAll (e : W→U) (l : List (Hop W U)) (f : (Circuit.mk e l).smooth guide.edge) :
    Node p v h g n L guide (z:=z) (r:=r) (Y:=Y)
      (∑ w:W,Circuit.costOf (fun _=>guide.ticket) e l w) (air p v h g n w s guide V R)
      (air p v h g n w s guide (operateAll p v h g n w guide V e l) R) := by
  let N := (lit_r p v h g n guide.order hp hv q).1
  let H := lived p v h g n w s L hp hv q m guide (R:=R) (r:=r)
  induction l generalizing V e with
  | nil =>
    simp only [Circuit.costOf,Pi.zero_apply,Finset.sum_const_zero]
    exact Year.fr (Drive.self N (H V)) (Spindle.belly (extent h g n) Motif.sigma_range.1.le)
  | cons a l ih =>
    simp only [Circuit.smooth,Circuit.trail,List.map_cons,List.isChain_cons_cons] at f
    let V' := arm p v h g n w guide V e a.label
    let V₁ := wake p v h g n w V' a
    have e := (chain_r p v h g n w s L hp hv q d m guide c x t V R e _ (fun i=> (f i).1)).openLast
      (routine p v h g n w s L hp hv q m guide V' R a)
    have m := Quarterback.run e (ih V₁ a.label (fun i => (f i).2)) N (H V) (H V₁)
    rw [← Finset.sum_add_distrib] at m
    exact m

end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Hammer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Tensor Net.Walsh Strip Strip.Dims Strip.Optic Code Packed Loom Dusk
open Finset Matrix
variable {J W U I Q : Type} {σ : ℝ}
variable [Fintype J] [DecidableEq J] [Fintype W]
variable {r : Regime I} {z : Job Q} {Y : I→Q→Prop}
variable (p v : I→Tape) (h g n w : I→ℕ)
variable {S : I→ Type} (s : (i:I)→Series (S i)) (L : I→ℕ)
variable (hp : Told r p) (hv : Told r v) (q : r.Has (tally ∘ extent h g n))
    (d : r.Has fun i => signs (h i) (g i) (n i))
variable (m : ∀ i,(s i).count*(2*(w i+1))≤L i)
variable (guide : Guild J W U σ)
variable (c : ∀ i a,a∈p i ++ v i → a≤Shuttle.base)
variable (x : ∀ i, (3*extent h g n i+1)*(32*n i) ≤ 2^width (h i) (g i))
variable (t : Step p v h g n w s L guide (z:=z) (r:=r) (Y:=Y))
noncomputable section
variable (V : full p v h g n w (W:=W) (J:=J) (S:=S)) (R : Series W)
noncomputable def maskCurve (u : J→Bool) := fun (i:I) a => rising u ((square_ (J:=J) p v h g n i a).1)
noncomputable def maskFinal (a : W) := fun (i:I) b => (if guide.scar a then 2 else 0)+
  ebb (active (guide.witness a)) ((square_ (J:=J) p v h g n i b).1)
include hp hv q d guide
theorem light_r (u : J→Bool) :
    wish (r:=r) (ocean p v h g n guide.order) (maskCurve p v h g n u) := by
  let A := ocean p v h g n guide.order
  let put j (s : Clock) : Clock := if u j then 2*s else 0
  have a : wish (r:=r) A (fun i a=> ∑ j, put j (pin (a.2.1 j))) :=
    w_sum _ (lit_r _ _ _ _ _ _ hp hv q) _ (fun j=> w_lens A _ (w_live guide.order p v h g n hp hv q d j) (put j))
  exact a
theorem away (a : W) :
    wish (r:=r) (ocean p v h g n guide.order) (maskFinal p v h g n guide a) := by
  let k i := dim (Fin (n i+1))
  let c := active (guide.witness a)
  let A := ocean p v h g n guide.order
  have e : r.Has (fun i=>(k i:Clock)*offset c) := by
    have v := (((d.ez Easy.snd).ez Easy.snd).ez easy_time).ez
      (Easy.finite (fun i:Clock=> (i+1)*offset c))
    simpa only [k,dim,Fintype.card_fin,Nat.cast_add,Nat.cast_one,signs,timely,tally_length] using v
  let B := light_r p v h g n hp hv q d guide c
  exact w_lens A _ (w_add A _ _ B (w_arg A B.valid _ e))
    ((if guide.scar a then (2:Clock) else 0)+·)

include V R m c x t
theorem flow :
    Node p v h g n L guide (z:=z) (r:=r) (Y:=Y)
      (charges guide) (air p v h g n w s guide V R)
      (air p v h g n w s guide (Forward p v h g n w V) R) := by
  let A := ocean p v h g n guide.order
  let N := ratio p v h g n guide.order
  let U_ := image p v h g n w s guide
  let st (a) := active (guide.witness a)
  let V₀ : full p v h g n w := fun i a b y=>(gaunt (w i)).ph (maskCurve p v h g n (st a) i b)*V i a b y
  let hL i := (Nat.mul_le_mul_left (s i).count (show w i+1 ≤2*(w i+1) by omega)).trans (m i)
  have N₀ := lit_r p v h g n guide.order hp hv q
  have A₀ := lived p v h g n w s L hp hv q m guide V R
  have F₀ (x) := vivid p v h g n w s L hp hv q m guide (r:=r) x
  let Uc := air p v h g n w s guide V R
  have K := Drive.started (r:=r) (l:=L) N₀.1
  have Yc : Alive r N L (together r.header Uc) := Rip.alivePair K A₀
  have Z (V : full p v h g n w (W:=W) (J:=J) (S:=S))
      (Q : Alive r N L (air p v h g n w s guide V R)) j :
      Rip r N L (air p v h g n w s guide V R)
        (U_ (fun i => V i j)) := Fatigue.drill R _ Q j
  have q' : Drive r N L Uc (air p v h g n w s guide V₀ R) :=
    Fatigue.dry R _ Yc (fun j=>
      ((Z V A₀ j).right K |>.chain (forth A s (fun i => V i j) _
        (light_r p v h g n hp hv q d guide (st j)) hL)))
  let finalV := operateAll p v h g n w guide V₀ guide.engine.init guide.engine.ops
  have H : Node p v h g n L guide (z:=z) (r:=r) (Y:=Y)
      (charges guide) _ (air p v h g n w s guide finalV R) :=
    chainAll p v h g n w s L hp hv q d m guide c x t _ _ _ _ guide.direction
  let V₂ : full p v h g n w := fun i a b y => (gaunt (w i)).ph (maskFinal p v h g n guide a i b)*
    finalV i (guide.due a) b y
  have F := lived p v h g n w s L hp hv q m guide finalV R
  have X : Drive r N L (air p v h g n w s guide finalV R) (air p v h g n w s guide V₂ R) :=
    Fatigue.dry R _ (Rip.alivePair K F)
      (fun j=> ((Z finalV F (guide.due j)).right K |>.chain
        (forth A s (fun i => finalV i (guide.due j)) _ (away p v h g n hp hv q d guide j) hL)))
  have eq : V₂=Forward p v h g n w V := by
    funext i a b o
    exact solved guide (square_ p v h g n i) (gaunt (w i)) (fun a b=> V i a b o) a b
  rw [eq] at X
  have HH := H.openFirst ((Drive.fetch N₀.1 A₀).twice q')
  simpa only [add_zero] using Quarterback.run HH (Year.fr X H.safer) N₀.1 A₀ F

omit V in
theorem clang
    (x₁ : (i:I) → school (J:=J) p v h g n i → S i × W → Grain (w i))
    (i0 : Alive r (ratio p v h g n guide.order) L
      (orchid (ocean p v h g n guide.order) (double_ s R) w x₁)) :
    Node p v h g n L guide (z:=z) (r:=r) (Y:=Y) (charges guide)
      (orchid (ocean p v h g n guide.order) (double_ s R) w x₁)
      (orchid (ocean p v h g n guide.order) (double_ s R) w
        (fun i=> runOn (pipe (square_ p v h g n i) (allC (gaunt (w i)) (fun _=>false))) (x₁ i))) := by
  let U i (j:W) a (x:S i) := x₁ i a (x,j)
  let A := ocean p v h g n guide.order
  let N := ratio p v h g n guide.order
  let In0 := orchid A (double_ s R) w x₁
  let U0 := air p v h g n w s guide U R
  have prep : Rip r N L In0 U0 :=
    Loom.extract R A s (fun i a b=> Dusk.mark (x₁ i a b)) i0
  let T0 := Forward p v h g n w U
  let F0 := air p v h g n w s guide T0 R
  have Q := flow p v h g n w s L hp hv q d m guide c x t U R
  have hx (j : W) : Rip r N L F0 (image p v h g n w s guide (fun i=> T0 i j)) :=
    Fatigue.drill R _ (lived p v h g n w s L hp hv q m guide T0 R) j
  have w0 : W := Classical.choice (Fintype.card_pos_iff.mp guide.rank)
  have dest := restore A s R (fun i a (b:S i × W)=> Dusk.mark (T0 i b.2 a b.1)) ([],[])
    w0 hx
  exact Q.openFirst (prep.right (Drive.started (lit_r _ _ _ _ _ _ hp hv q).1)) |>.openLast dest

end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Dawn
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.lift_congr _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Shuttle Net.Tensor Net.Walsh Strip Strip.Dims Strip.Optic Code Packed Loom Dusk
open Finset
variable {J W U I Q : Type} {σ : ℝ}
variable [Fintype J] [DecidableEq J] [Fintype W]
variable {r : Regime I} {z : Job Q} {Y : I→Q→Prop}
variable (p v : I→Tape) (h g e w : I→ℕ)
variable {S : I→ Type} (s : (i:I)→Series (S i)) (L : I→ℕ)
variable (hp : Told r p) (hv : Told r v)

noncomputable section
variable (m₀ : ∀ i,1≤e i) (ρ : r.Has (tally ∘ dect h g e))
variable (j0 : r.Has fun i=> signs (h i) (g i) (e i-1))
variable (m : ∀ i,(s i).count*(2*(w i+1))≤L i)
variable (guide : Guild J W U σ)
variable (c : ∀ i a,a∈p i ++ v i → a≤base)
variable (u : ∀ i,safe (e i) (width (h i) (g i)))

include m₀
omit m₀

include m₀ hp hv ρ j0 m guide c u
theorem final_r (t : subroutine p v h g e w s L guide (z:=z) (Y:=Y) (r:=r))
    (R : Series W) (x : (i:I)→Panels (p i) (v i) (h i) (g i) J (e i)→ S i× W→Grain (w i))
    (u0 : Alive r (fun i=>(front (p i) (v i) (h i) (g i) (e i) guide.order).count) L
      (orchid (fun i=>front (p i) (v i) (h i) (g i) (e i) guide.order) (double_ s R) w x)) :
    let N := fun i=>front (p i) (v i) (h i) (g i) (e i) guide.order
    Quarterback z (white h g e) r (fun i=>(N i).count) L Y
      (charges guide) (orchid N (double_ s R) w x)
        (orchid N (double_ s R) w (fun i=> runOn (pipe (joint ..)
          (allC (gaunt (w i)) (fun (_:J)=>false))) (x i))) := by
  obtain ⟨n,E⟩ := succ_f _ m₀
  subst e
  exact clang p v h g n w s L hp hv ρ (by simpa using j0) m guide c (by simpa [safe] using u) (fun j V=>t j V)
    R x u0

/-- procedure for a positive group of slot width e (whole engine) -/
theorem start_r (t : subroutine p v h g e w s L guide (z:=z) (Y:=Y) (r:=r))
    (R : Series W)
    (x : (i:I) → Base (p i) (v i) (Screen (h i) (g i) (Fin (zI (J:=J) e i))) →
      S i×W→Grain (w i))
    (u0 : Alive r (fun i=>(taller p v h g e guide.order i).count) L
      (orchid (taller p v h g e guide.order) (double_ s R) w x)) :
    Quarterback z (white h g e) r (fun i=>(taller p v h g e guide.order i).count) L Y
      (charges guide) (orchid (taller p v h g e guide.order) (double_ s R) w x)
        (orchid (taller p v h g e guide.order) (double_ s R) w
          (fun i=>runOn (pointed false) (x i))) := by
  let s0 := taller p v h g e guide.order
  let N := fun i=> front (p i) (v i) (h i) (g i) (e i) guide.order
  let T (i:I) : Adopt (N i) (s0 i) := bright (h i) (g i) (e i) (p i) (v i) guide.order
  have u1 (i:I) : (N i).count=(s0 i).count := (T i).cost
  change Quarterback z _ _ (fun i=>(s0 i).count) L Y _ _ _
  have e0 (x) : orchid s0 (double_ s R) w x=orchid N (double_ s R) w (fun i=>x i ∘ (T i).cast) :=
    funext fun i=> (T i).packet _
  let y := fun (i:I)=> x i ∘ (T i).cast
  have uN : Alive r (fun i=> (N i).count) L (orchid N (double_ s R) w y) := by
    change Alive r _ _ (orchid _ _ _ (fun i=> x i ∘ _))
    erw [← e0 x]
    simp_rw [u1]; exact u0
  have V₀ := final_r p v h g e w s L hp hv m₀ ρ j0 m guide c u t R _ uN
  have eq : (fun i=> runOn (pipe (joint (p i) (v i) (h i) (g i) J (e i))
          (allC (gaunt (w i)) (fun (_:J)=>false))) (y i)) =
      fun (i:I)=> runOn (pointed false) (x i) ∘ (T i).cast := by
    funext i a b
    exact congrFun (combination (h i) (g i) (e i) (p i) (v i) guide.order
      (gaunt (w i)) (fun a=> x i a b)).symm a
  change Quarterback z _ _ _ _ _ _ _ (orchid N (double_ s R) w _) at V₀
  rw [eq] at V₀
  erw [← e0 (fun i=>runOn (pointed false) (x i))] at V₀
  change Quarterback z _ _ (fun i=> (N i).count) _ _ _ _ _ at V₀
  simp_rw [u1] at V₀
  change Quarterback z _ _ (fun i=>(s0 i).count) L _ _ (orchid s0 _ _ _) (orchid s0 _ _ _)
  rw [e0 x]
  exact V₀
end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Coast
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Shuttle Net.Tensor Net.Walsh Strip Strip.Dims Strip.Optic Code Packed Loom Dusk
open Finset

theorem rack2 (f n : ℕ) :
    ∀ a∈ Loom.Rack (Adic.field 2 f) n,2≤a ∧ a≤base := by
  suffices t : ∀ a∈Adic.field 2 f, 2≤a ∧ a≤base by
    induction n <;> simp_all [Loom.Rack]
    intro a h; rcases h with h|h
    all_goals apply (by assumption : ∀a∈_,2≤a ∧ a≤base) _ h
  induction f with
  | zero => simp [Adic.field]
  | succ f ih =>
    rw [Adic.field,List.forall_mem_cons]
    exact ⟨⟨le_rfl,base_large.le⟩,ih⟩

variable {J W I : Type} {k : ℕ} [Fintype J]
noncomputable section
variable (x : Estate (dim J) ((dim J)^(k+1))) (φ : J≃Fin (dim J)) (j : J)
noncomputable abbrev dirt := Adic.field 2 (dim J^k*width x.tops x.foot)
noncomputable abbrev first := x.sunrise++leftF φ (dirt x) j
noncomputable abbrev last_ := rightF φ (dirt x) j ++ x.sunset
theorem field_ :
    (dirt x).length = dim J^k*width x.tops x.foot := Loom.field_length _ _
noncomputable def beach : Estate (dim J) ((dim J)^k) :=
  { metres := x.metres
    shade := x.shade
    tops := x.tops
    foot := x.foot
    sunrise := first x φ j
    sunset := last_ x φ j
    radix := fun a ha=> by
      obtain ⟨A,B⟩ := x.rays
      simp only [first,last_,List.mem_append] at ha
      rcases ha with (p|k)|(z|p)
      · exact A _ p
      · exact rack2 _ _ a k
      · exact rack2 _ _ a z
      exact B _ p
    range := by
      have e := x.range
      simp only [first,last_,leftF,rightF,Loom.ranking,List.length_append,Loom.pieces,field_]
      apply le_trans _ e
      have q := congrArg (fun i=> (dim J^k*width x.tops x.foot)*i) (bsize φ j)
      simp only [Nat.mul_add,Nat.mul_one] at q
      have t : dim J^(k+1)*width x.tops x.foot =
          dim J^k*width x.tops x.foot*dim J := by ring
      rw [t]; unfold width at *; simp only [Nat.mul_add,Nat.mul_one] at *; omega
    okay := by
      have q := (φ j).isLt
      refine safe_r ?_ x.okay
      rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega) }

variable (Y : I→QuestP (W:=W) (dim J)) [Fintype W]
variable {r : Regime I} (h : r.Small (roof Y))
noncomputable abbrev grain_ i := (Y i).2.plot.shade
end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Plateau
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Shuttle Net.Tensor Net.Walsh Strip Strip.Dims Strip.Optic Code Packed Loom Dusk
open Finset

noncomputable section
variable {I J W U : Type} [Fintype J] [DecidableEq J] [Fintype W] {σ : ℝ} (d : Guild J W U σ)
variable (k : I→ℕ) (X : (i:I)→ Prairie (dim J) W (k i+1)) {r : Regime I}
variable (H : r.Small (roof (α k X)))
noncomputable abbrev sun_ i := (X i).plot.sunrise

noncomputable def rising_ (j : J) i := beach (k:=k i) (X i).plot d.order j

include d H
omit [DecidableEq J] [Fintype W] d in
theorem lands :
    r.Has (tally ∘ gArea (J:=J) k) ∧ r.Small (beacon (dim J) ∘ k) := by
  obtain ⟨_,_,h⟩ := children (α k X) H
  refine ⟨Where.descendants k (r:=r) ?_,?_⟩ <;> exact h
omit [DecidableEq J] [Fintype W] d in
theorem credit :
    r.Has (tally ∘ dect (tops_ k X) (foot_ k X) (gArea (J:=J) k)) ∧
    r.Has fun i=> signs (tops_ k X i) (foot_ k X i) (gArea (J:=J) k i -1) := by
  obtain ⟨_,_,v,u⟩ := profiles (α k X) H
  exact controlFiber _ _ _ v u (lands k X H).1

include d
omit H in
theorem powers {b : ℕ} (w : Prairie (dim J) W (b+1)) (j:J) :
    (beach w.plot d.order j).terrain.count=w.plot.terrain.count := by
  let M := (dim J)^b
  let h := w.plot.tops
  let g := w.plot.foot
  let P := w.plot.sunrise
  let T := w.plot.sunset
  have t : 1 ≤ M := one_le_pow₀ (d.large.trans' (by decide : 1≤3))
  obtain ⟨n,o⟩ : ∃ n : ℕ,n+1=M := ⟨M-1,by omega⟩
  let C := beach w.plot d.order j
  let V := land (I:=Unit) (fun _=>h) (fun _=>g) () M
  let I0 := P ++ leftF d.order V j
  let U0 := rightF d.order V j ++ T
  change (plain I0 U0 h g ((dim J)^b)).count=(plain P T h g ((dim J)^(b+1))).count
  rw [pow_succ]
  have v : Seal (Track (chunks h g) M) V := wound 2 (width h g) _ (chord ..) M
  obtain ⟨q,e⟩ := monoRay _ d.order v j
  have b0 := bright h g M P T d.order
  exact (((q.exit (Adopt.same (layout T))).enter (Adopt.same (layout P))).view.cost.symm).trans b0.cost

variable (R : Series W)
theorem production : subroutine (sun_ k X) (moon_ k X)
    (tops_ k X) (foot_ k X) (gArea (J:=J) k) (fun i => (X i).plot.shade)
    (rate_ k X R) (lSize k X) d (z:=oracle (dim J) R) (Y:=fun i t=> Range (α k X i) t) (r:=r) := by
  obtain ⟨s,t,z,v⟩ := profiles (α k X) H
  obtain ⟨x,hm⟩ := credit k X H
  intro j y
  let B (i:I) : Prairie (dim J) W (k i) := ⟨rising_ d k X j i,(X i).radio, y i⟩
  let γ (i:I) : QuestP (W:=W) (dim J) := ⟨k i,B i⟩
  have P0 (i:I) : Range (α k X i) (γ i) :=
    ⟨rfl,rfl,rfl,powers d (X i) j,rfl,rfl⟩
  let A := night (north (sun_ k X) (tops_ k X) (foot_ k X) (gArea (J:=J) k) d j) (south (moon_ k X) (tops_ k X) (foot_ k X) (gArea (J:=J) k) d j)
    (tops_ k X) (foot_ k X) (gArea (J:=J) k)
  let N i := (A i).count
  have V0 : r.Small (roof γ) := by
    have e : Told r (fun i=> Adic.field 2 (dect (tops_ k X) (foot_ k X) (gArea (J:=J) k) i)) := Told.carrier (by decide) _ x
    exact (lands k X H).2.pair ((z.pair (v.pair
      ((s.append (e.stacked _)).shape.pair ((e.stacked _).append t).shape))))
  have G₀ : Station r A :=
    climate (J:=J) γ V0 (by have := d.large; omega)
  let V := (goodsP (dim J) R ∘ γ)
  let τ := ahead k X
  have q₁ : ∀ i,1≤ τ i := Spindle.belly _ Motif.sigma_range.1.le
  have ans := Year.call (j:=oracle (dim J) R) (y:=fun i x=>Range (α k X i) x) (r:=r) (l:=lSize k X) q₁ γ P0 G₀.1
  -- issue needs fresh roof t
  let N' := climate (J:=J) (α k X) H (by have := d.large; omega)
  have v₀ : Alive r N (lSize k X) V := by
    refine shelter A (rate_ k X R) (fun i=> (γ i).2.plot.shade) (fun i=> (γ i).2.silo) G₀ ?_
    intro i
    change (skein W R (X i).radio (k i)).count*_≤users (α k X i)*(2*(_+1))
    rw [strands]
    unfold users
    dsimp only [α,rising_,γ,B,beach]
    apply Nat.mul_le_mul
    · refine Nat.mul_le_mul_left _ ?_
      rw [pow_succ]; exact Nat.le_mul_of_pos_right _ d.rank
    omega
  have h' := Drive.started (l:=lSize k X) G₀.1 |>.chain (Rip.header G₀.1 V0)
  exact ans.openFirst (h'.left v₀)

theorem devote :
    let j := oracle (dim J) R
    let Y := α k X
    Quarterback j (ahead k X) r
      (fun i=>(ground k X i).count) (lSize k X)
      (fun i t=>Range (Y i) t)
      (charges d) (fun i=>goodsP (dim J) R (Y i)) (j.reply ∘ Y) := by
  let b := α k X
  have N₀ := climate (J:=J) b H (by have := d.large; omega)
  let W0 := (fun i=>(X i).plot.shade)
  let P := sun_ k X
  let V := moon_ k X
  let T := tops_ k X
  let L := foot_ k X
  let e := gArea (J:=J) k
  have ha : ∀i,1≤ e i := fun _=> one_le_pow₀ (by have := d.large; omega)
  obtain ⟨p,v,_,_⟩ := profiles b H
  obtain ⟨x,h⟩ := credit k X H
  have G (i) (a:ℕ) (f : a∈ P i++V i) : a≤base := ((X i).plot.radix _ f).2
  have u (i:I) : safe (e i) (width (T i) (L i)) := safe_r
    (show _ ≤ (dim J)^(k i+1) by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by have := d.large; omega)) (X i).plot.okay
  let E := taller P V T L e d.order
  -- defeq n * m = pow_succ? power instance via semiring Nat.instPow no rfl?
  have q (i:I) : e i*dim J = (dim J)^(k i+1) := (pow_succ ..).symm
  let e' i := (dim J)^(k i+1)
  let i0 := fun i:I=>(b i).2.silo
  let K := lSize k X
  let R0 := rate_ k X R
  have m₁ (i:I) : ((cargo (dim J) R (α k X i)).count)*(W0 i+1)≤K i := by
    rw [cargo,strands]
    dsimp only [α,K,W0,lSize,timeMark,users,Function.comp_apply]
    gcongr; omega
  have m₂ (i) : (R0 i).count*(2*(W0 i+1))≤K i := by
    rw [show (R0 i).count=_ from strands W R (X i).radio (k i)]
    change _ ≤ (X i).radio*dim W^(k i+1)*(2*(W0 i+1))
    refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
    rw [pow_succ]; exact Nat.le_mul_of_pos_right _ d.rank
  have S₀ : subroutine P V T L e W0 R0 K d (z:=oracle (dim J) R) (Y:=fun i t=> Range (b i) t) :=
    production d k X H R
  have i1 : Alive r (fun i => (E i).count) K (orchid E (double_ R0 R) W0 i0) :=
    shelter _ (fun i=>cargo (dim J) R (b i)) W0 _ N₀ m₁
  exact start_r P V T L e W0 R0 K p v ha x h m₂ d G u S₀ R i0 i1

end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Morning
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Shuttle Net.Tensor Net.Walsh Strip Strip.Dims Strip.Optic Code Packed Loom Dusk
open Finset
variable {J W U : Type} [Fintype J] [DecidableEq J] [Fintype W]
local notation "θ" => Motif.sigma
variable (d : Guild J W U θ) (R : Series W)
noncomputable section
noncomputable def stay {D} : Prairie D W 0→Data0 D W := fun v=>⟨0,v⟩
noncomputable def rise_t {D} : day1 D W→Data0 D W := fun ⟨n,v⟩=>⟨n+1,v⟩

omit [DecidableEq J] [Fintype W] in
theorem profile_t {T : Type} {O X : Za J W→Tree} {uses : Za J W→List T}
    {z : Oracle T} {w₀ : Za J W→ℝ}
    (p : Tunnel z (w₀ ∘ stay) (uses ∘ stay) (O ∘ stay) (X ∘ stay))
    (q : Tunnel z (w₀ ∘ rise_t) (uses ∘ rise_t) (O ∘ rise_t) (X ∘ rise_t)) :
    Tunnel z w₀ uses (together (send ∘ green ∘ Sigma.fst) O) X := by
  refine Code.Tunnel.fork (green ∘ Sigma.fst) ?_ ?_
  · let I := {i : Za J W // green i.1=false}
    have e (i : I) : ∃ v : Prairie (dim J) W 0,i.val=stay v := by
      rcases i with ⟨⟨_|n,v⟩,h⟩; exact ⟨v,rfl⟩
      exact False.elim (Bool.noConfusion (show true=false from h))
    choose f g using e
    simpa only [Function.comp_def,← g] using p.slide f
  · let I := {i : Za J W // green i.1=true}
    have e (i:I) : ∃ v : day1 (dim J) W,i.val=rise_t v := by
      rcases i with ⟨⟨_|n,v⟩,h⟩
      · exact False.elim (Bool.noConfusion (show false=true from h))
      exact ⟨⟨_,v⟩,rfl⟩
    choose f g using e
    simpa only [Function.comp_def,← g] using q.slide f

noncomputable def include_ {D : ℕ} {T : Type} (t : day1 D W→List T) : Data0 D W→List T
| ⟨0,_⟩ => []
| ⟨n+1,v⟩ => t ⟨n,v⟩

include d
noncomputable abbrev up (i:day1 (dim J) W) :=
  ((dim J^i.1*width i.2.plot.tops i.2.plot.foot:ℕ)+ (1:ℝ))^θ

omit [DecidableEq J] in
theorem within (x : day1 (dim J) W) :
    up (J:=J) x ≤ sizeK (rise_t x)*elbow (J:=J) (rise_t x) := by
  let V : ℝ := dim J
  have v : 1 ≤ V := by unfold V; exact_mod_cast d.large.trans' (by decide : 1≤3)
  have a : 1 ≤ V^x.1 := one_le_pow₀ v
  let K := sizeK (rise_t x)
  let P := width x.2.plot.tops x.2.plot.foot
  have g : K=(P:ℝ)+1 := rfl
  have E : ((dim J^x.1*P:ℕ)+ (1:ℝ)) ≤ V^x.1*K := by
    rw [g]
    unfold V
    push_cast; unfold V at a
    linarith
  apply (Real.rpow_le_rpow (by positivity) E Motif.sigma_range.1.le).trans _
  rw [Real.mul_rpow (by positivity) (by rw [g]; positivity),mul_comm]
  have e : K^θ ≤ K := (Real.rpow_le_rpow_of_exponent_le (square0 (rise_t x)) Motif.sigma_range.2.le).trans_eq (Real.rpow_one _)
  apply mul_le_mul e _ (Real.rpow_nonneg (by positivity) _) (by rw [g]; positivity)
  rw [← Real.rpow_natCast_mul (show 0≤V by linarith), mul_comm, Real.rpow_mul_natCast (show 0≤V by linarith)] -- name?
  change ((V:ℝ)^θ)^x.1 ≤ ((V:ℝ)^θ)^(x.1+1)
  gcongr
  · exact Real.one_le_rpow v Motif.sigma_range.1.le
  omega

omit [DecidableEq J] in
theorem tariffH (x : day1 (dim J) W) (a) :
    size0 d a (rise_t x)*up (J:=J) x≤tariff (J:=J) a (rise_t x) := by
  unfold tariff
  apply mul_le_mul (commercial d _ _) (within d _) _ (by unfold pullout; positivity)
  unfold up; positivity

open Circuit
-- unify command family, set exponent from construction BEFORE oracle
theorem forecast :
    let _G := regime d
    let O := oracle (dim J) R
    ∃ k uses, (∀ x y,y∈uses x → Range x y) ∧ (∀ x,x.1>0 → (uses x).length ≤ charges d) ∧
      (∀ x,x.1=0 → uses x=[]) ∧
      Tunnel ⟨tariff (J:=J) k,O.issue,O.reply⟩ (tariff (J:=J) k) uses O.issue O.reply := by
  dsimp only
  let O := oracle (dim J) R
  let A := Prairie (dim J) W 0
  let X := day1 (dim J) W
  let Z := regime d
  let s1 := rise_t (W:=W) (D:=dim J)
  let k := fun i:X=>i.1
  obtain ⟨a,n,t,M,N,L⟩ := devote d k (fun i:X=> i.2) (Regime.self (r:=Z.pull s1)) R
  obtain ⟨b,c⟩ := dawn R (id (α:=A)) (Regime.self (r:=Z.pull stay)) rfl
    (J:=J) (d.large.trans' (by decide))
  have F : ∀ i : Za J W, 1≤ tagN i := (climate (J:=J) id (Regime.self (r:=Z)) (by have := d.large; omega)).1
  have g := Rip.header (r:=Z) (l:=timeMark) F (children (D:=dim J) id (Regime.self (r:=Z))).1
  let V (i:Za J W) := goodsP (dim J) R i
  have u i : (cargo (dim J) R i).count*(grain_ (J:=J) (W:=W) id i+1)≤ timeMark i := by
    simp only [cargo,strands,timeMark,users,grain_,id_eq]
    apply Nat.mul_le_mul_left
    omega
  have ν : Alive Z tagN timeMark V :=
    shelter _ (fun i=> cargo (dim J) R i) (grain_ (J:=J) id) _ (climate id (Regime.self (r:=Z)) (by have := d.large; omega)) u
  have q := (g.left ν)
  -- q transforms id with v, want green × header ×V
  have σ : Rip Z tagN timeMark O.issue (send ∘ green ∘ Sigma.fst) :=
    (Rip.split (Rip.alivePair (Drive.started (r:=Z) F) ν)).1.chain g
  obtain ⟨w,T⟩ := σ.twice σ.again
  let k0 := n+b+w
  let y := tariff (J:=J) (W:=W) k0
  let j := Oracle.mk y O.issue O.reply
  let h := include_ t
  refine ⟨k0,h,?_,?_,?_,?_⟩
  · rintro ⟨_|k,x⟩ z
    · simp [h,include_]
    exact M ⟨_,x⟩ z
  · rintro ⟨_|k,x⟩ l
    · contradiction
    exact N ⟨_,x⟩
  · rintro ⟨k,x⟩ y; change k=0 at y; subst k; rfl
  have X0 : Tunnel j (y ∘ stay) (h ∘ stay) (O.issue ∘ stay) (O.reply ∘ stay) :=
    Code.Tunnel.walkway (c.runs.mono (fun i=>
      mass_le (r:=Z) (n:=tagN) (l:=timeMark) (by omega : b≤k0) (stay i) |>.trans (tariffM d _ _)))
  have X1 : Tunnel j (y ∘ rise_t) (h ∘ rise_t) (O.issue ∘ rise_t) (O.reply ∘ rise_t) := by
    -- use L y with budget different
    have e := L y
    apply Loom.Tunnel.monoT e
    intro i
    change size0 d n (s1 i)*_ ≤ y (s1 i)
    rw [show ahead k (fun i:X=> i.2) i=up (J:=J) i by unfold ahead white Spindle.modes up; push_cast; rfl]
    exact (mul_le_mul_of_nonneg_right (mass_le (by omega : n≤k0) _) (by unfold up; positivity)).trans (tariffH d _ k0)
  have u1 : Tunnel j y (fun _=>[]) O.issue (together (send ∘ green ∘ Sigma.fst) O.issue) :=
    Code.Tunnel.walkway (T.runs.mono (fun i=> mass_le (by omega : w≤k0) (r:=Z) i |>.trans (tariffM d _ _)))
  exact u1.join (profile_t X0 X1)
omit [DecidableEq J] d in
theorem step_r (k : ℕ) {x y : Za J W} (h : Range x y) :
    tariff (J:=J) k y*((dim W:ℝ)*(dim J:ℝ)^θ)= tariff (J:=J) k x := by
  unfold tariff pullout elbow sizeK timeMark users -- tagN not on goal?
  simp only [h.rows,h.common,h.K,← h.close,h.radio,h.sense, pow_succ (dim W),pow_succ (dim W:ℝ),pow_succ ((dim J:ℝ)^θ)]
  push_cast <;> ring

omit [DecidableEq J] in
theorem enough (k : ℕ) (uses : Za J W → List (Za J W))
    (z : ∀ x:Za J W, x.1>0 → (uses x).length ≤ charges d)
    (t : ∀ x:Za J W, x.1=0 → uses x=[])
    (m : ∀ x y,y∈uses x → Range x y) :
    let T := tariff (J:=J) (W:=W) k
    let O := Oracle.mk T (oracle (dim J) R).issue (oracle (dim J) R).reply
    (∀ x,1≤T x) ∧ ∃ a:ℝ,0<a ∧ ∀ x,O.reserve (uses x)+a*T x≤T x := by
  let T := tariff (J:=J) (W:=W) k
  let O := Oracle.mk T (oracle (dim J) R).issue (oracle (dim J) R).reply
  let F : ℝ := dim W
  let K : ℝ := (dim J:ℝ)^θ
  let D := F*K
  let E := max 0 ((charges d:ℝ)/D)
  have f : 0<F := by unfold F; exact_mod_cast d.rank
  have j : 0<K := by apply Real.rpow_pos_of_pos; exact_mod_cast d.large.trans' (by decide : 1≤3)
  have s : 0<D := mul_pos f j
  have e : E<1 := max_lt (by norm_num) ((div_lt_one s).mpr
    (by rw [show D=K*F from mul_comm ..]; exact (div_lt_iff₀ f).1 d.less))
  have u : ∀ x:Za J W,1≤ tagN x := (climate (J:=J) id (Regime.self (r:=regime d)) (by have := d.large; omega)).1
  have d₁ (x) : 1≤T x := (unit_mass (r:=regime d) (l:=timeMark) u _ _).trans (tariffM d x k)
  refine ⟨d₁,1-E,sub_pos.mpr e,fun x=>?_⟩
  change O.reserve (uses x)+(1-E)*T x≤T x
  have d₂ := (le_trans (show (0:ℝ) ≤ 1 by norm_num) (d₁ x))
  suffices a : O.reserve (uses x)≤ E*T x by linarith
  have S (l : List (Za J W)) (h : ∀ y∈l,Range x y) :
      O.reserve l * D = l.length * T x := by
    induction l with
    | nil => simp [Oracle.reserve]
    | cons a l ih =>
      have q := step_r k (h a List.mem_cons_self)
      change T a*D=T x at q
      rw [show O.reserve (a::l) = T a+O.reserve l by simp [O,Oracle.reserve], List.length_cons,add_mul,q,ih (fun _ k => h _ (by simp [k]))]
      push_cast <;> ring
  cases Nat.eq_zero_or_pos x.1 with
  | inl h =>
    rw [t x h,show O.reserve []=0 from rfl]; exact mul_nonneg (le_max_left ..) d₂
  | inr h =>
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) d₂)
    rw [div_mul_eq_mul_div,le_div_iff₀ s, S _ (m x)]
    apply mul_le_mul_of_nonneg_right _ d₂
    exact_mod_cast z x h

/-- exact multitape solver on gaussian Mersenne grid and powers of fixed network
dimension, costing mass * O(axis width)*(dimension^σ)^height.
No FFT layout assumptions used. -/
theorem obtainC :
    ∃ k, Sized (tariff (J:=J) k) (oracle (dim J) R).issue (oracle (dim J) R).reply := by
  obtain ⟨k,uses,v,w,s,t⟩ := forecast d R
  obtain ⟨e,a,z,p⟩ := enough d R k uses w s v
  exact ⟨k,Code.Tunnel.solve _ t e (fun _=>le_rfl) a z p Sigma.fst
    (fun x y m=> (v x y m).close ▸ Nat.lt_succ_self _)⟩

end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Haze_Column
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Haze
open Net Net.Shuttle Net.Tensor Net.Walsh Strip Strip.Dims Strip.Optic Code Packed Loom Dusk IntegerMultiplication.Phase
open Finset

variable {J I W U : Type} [Fintype J] [DecidableEq J] [Fintype W]
local notation "θ" => Net.Motif.sigma
variable (d : Guild J W U θ) (R : Series W) {r : Regime I}
variable (k : I→ℕ) (e : (i:I)→Estate (dim J) (dim J ^ k i))
variable (a : r.Small fun i=> (e i).cert (k i))
variable (u : Dom r.scale fun i=> (e i).metres)

noncomputable section

include d

variable (b : I→ℕ)
variable (x : (i:I)→pkey k e i→Frame W (b i) (k i)→ o k e i)
variable {L : I→ℕ}
include d a u
/-- power group, input already on common frame. prep issue done separately. -/
theorem astern
    (m : ∀ i,(group R k b i).count*((e i).shade+1) ≤ L i + dim W^k i*((e i).shade+1))
    {p : I→Tree} (v : Rip r (rate k e) L p (together (fun i=> (e i).cert (k i)) (steam R k e b x))) :
    yoke k e (r:=r) (L:=L) p (fir R k e b x) := by
  let Z (i:I) : QuestP (dim J) (W:=W) := ⟨k i,e i,b i,x i⟩
  have z := obtainC d R
  obtain ⟨σ,t⟩ := z
  have wA := cw0 k e u
  have wB := aw0 k e u
  have wH : Dom r.scale fun i=> dim W^k i := Spindle.growth (dim W) _ k _ wA (d.large.trans' (by decide))
  obtain ⟨t₀,C,E⟩ :=
    ((wH.mul wB |>.mul (Dom.const _ 2)).add
      (((u.add (Dom.const _ 1)).pow σ).mul wH))
  have N := climate (J:=J) Z a (by have := d.large; omega)
  let F := hue k e
  have f := hue0 d k e
  have qT := t.along Z
  have h : Sized (runrate F r (rate k e) L t₀) (together (fun i=> (e i).cert (k i)) (steam R k e b x))
      (fir R k e b x) := by
    refine qT.adapts (fun i=>one_le_mul_of_one_le_of_one_le (unit_mass N.1 t₀ i) (f i)) (C+2) (fun i => ?_)
    change pullout σ (Z i)*F i ≤ _*((rate k e i *(L i+(r.scale i+1:ℝ)^t₀)) * F i)
    rw [← mul_assoc ((C+2:ℕ):ℝ)]
    apply mul_le_mul_of_nonneg_right _ (le_trans (by norm_num) (f i))
    rw [mul_left_comm ((C+2:ℕ):ℝ)]
    apply mul_le_mul_of_nonneg_left _
      (show (0:ℝ) ≤ rate k e i by positivity)
    suffices h : (2*(b i*(dim W)^k i)*((e i).shade+1)+((e i).metres+1)^σ*(dim W)^k i:ℕ) ≤
        (C+2)*(L i + (r.scale i+1)^t₀) by
      dsimp only [timeMark,users,Z]
      have c : ((b i*dim W^k i*(2*((e i).shade+1)) + ((e i).metres+1)^σ * (dim W)^k i:ℕ)) ≤ _ :=
        (by nlinarith [h] : b i*dim W^k i*(2*((e i).shade+1)) + ((e i).metres+1)^σ * (dim W)^k i ≤ (C+2)*(L i + (r.scale i+1)^t₀))
      exact_mod_cast c
    have s := m i
    rw [group,strands] at s
    have u0 := E i
    change dim W^k i*((e i).shade+1)*2 + ((e i).metres+1)^σ*dim W^k i ≤ _ at u0
    unfold dim at *; nlinarith [Nat.zero_le (C*L i), Nat.zero_le ((r.scale i+1)^t₀)]
  obtain ⟨n,g⟩ := v
  let S := runrate F r (rate k e) L (n+t₀)
  exact ⟨f,n+t₀,(g.larger (d:=S) (fun i => (mass_le (r:=r) (by omega : n≤n+t₀) i).trans
    (le_mul_of_one_le_right (by unfold mass; positivity) (f i)))).sequence
      (h.mono fun i=> rate_higher i (f i) (by omega))⟩
end
end Haze

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Haze_Padding
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.lift_congr _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Haze
open Net Net.Shuttle Net.Tensor Net.Walsh Strip Strip.Dims Strip.Optic Code Packed Loom Dusk IntegerMultiplication.Phase
open Finset Spindle

variable {J I W U : Type} [Fintype J] [DecidableEq J] [Fintype W]
local notation "θ" => Net.Motif.sigma
variable (d : Guild J W U θ) (R : Series W) {r : Regime I}
variable (k : I→ℕ) (e : (i:I)→Estate (dim J) (dim J ^ k i))
variable (a : r.Small fun i=> (e i).cert (k i))
variable (u : Dom r.scale fun i=> (e i).metres)
variable (v : r.Has (tally ∘ k)) (q : r.Has fun i=>tally (e i).shade)

-- mask
noncomputable section
theorem noData (k : ℕ) :
    blackout (tally k)=Dusk.mark (0:Grain k) := by
  suffices e : fill false (()::tally k) = trip (0:day k) by
    exact Prod.ext e e
  apply Bits.word_inject <;> simp [fill_eq]

theorem fed {j n : ℕ} (s : List (Grain j)) (q : 1≤n) :
    feeder (heat (tally j,tally n), s.map Dusk.mark) =
      (s++List.replicate (excess n s.length) 0).map Dusk.mark := by
  have h := (envelope n s.length q).2.le
  simp [feeder,heat,cutLists,dial,tally,ruler,List.map_replicate,List.take_replicate] -- tally unfolding objection
  have z : List.map ((fun _ : Dusk.Pair => ()) ∘ Dusk.mark) s = tally s.length := by simp [tally,Function.comp_def]
  rw [z]; erw [Nat.min_eq_left h]
  exact ⟨rfl,Or.inr (noData j)⟩
  -- inspect

variable {T : I→Type} (s : (i:I)→Series (T i))
include d R a u v q
noncomputable abbrev color (x : (i:I)→pkey k e i→T i→ o k e i) :=
  orchid (condition k e) s (fun i=> (e i).shade) x
theorem blizzard
    (x : (i:I)→pkey k e i→T i→ o k e i)
    {L : I→ℕ}
    (h : ∀ i,(s i).count*((e i).shade+1)≤L i) :
    yoke k e (r:=r) (L:=L)
      (together r.header (color k e s x))
      (color k e s (fun i=>runOn (pointed false) (x i))) := by
  let sk i := dim W ^ k i
  have w0 i : 1 ≤ sk i := one_le_pow₀ d.rank
  let N := condition k e
  let M := rate k e
  let t i := (s i).count
  let δ i := excess (sk i) (t i)
  let b i := Spindle.layers (sk i) (t i)
  have gr (i) : (group R k b i).count = t i+δ i := by
    rw [group,strands]
    exact (envelope _ _ (w0 i)).1
  have hd (i) : δ i < sk i := (envelope _ _ (w0 i)).2
  let extend i l := (s i).tab (x i l) ++ List.replicate (δ i) (0:Grain _)
  let V i a := (group R k b i).untab (extend i a)
    (show (extend i a).length=_ from by rw [gr]; simp [extend,t])
  have η i z : strip (group R k b i) (Dusk.mark ∘ V i z) =
      send ((extend i z).map Dusk.mark) := by unfold strip; rw [stripe_eq', ← Series.map_tab,Series.recover]
  let γ (i:I) : QuestP (dim J) (W:=W) := ⟨k i,e i,b i,V i⟩
  have n0 : Station r N := climate (J:=J) γ a (d.large.trans' (by decide))
  let E := color k e s x
  have σ : Alive r M L E := shelter N s (fun i=>(e i).shade) x n0 h
  let MID := steam R k e b V
  have B := Spindle.growth (dim W) _ k _ (cw0 k e u) (by have := d.large; omega)
  have ζ : r.Has (tally ∘ sk) := by
    by_cases w : 2 ≤ dim W
    · exact (juge _ r k w v B).1
    rw [show sk=(fun _=>1) by funext i; simp [sk, show dim W=1 by have := d.rank; omega]]
    exact Regime.fixed _
  let ctrl i := send (heat (tally (e i).shade, tally (sk i)))
  have δ₁ := (q.pair ζ).thenDo air0
  let Q := together r.header E
  have ξ := Drive.fetch n0.1 σ
  have σx := Drive.self n0.1 σ
  have z : Rip r M L Q (stackRun N (fun i _ => ctrl i)) :=
    ξ.chain (clones n0 (fun _=> le_rfl) ctrl δ₁)
  have e0 := Rip.coalesce (s:=N) (fun i _=> ctrl i) (fun i a=> strip (s i) (Dusk.mark ∘ x i a)) z σx
  let pp i := heat (tally (e i).shade,tally (sk i))
  have prep : Rip r M L Q MID := by
    let X i := (N i).tab fun a=> (pp i,(s i).tab (Dusk.mark ∘ x i a))
    have ne : Rip r M L Q (send ∘ X) := by
      unfold stackRun at e0
      simp only [strip,stripe_eq'] at e0
      change Rip r M L Q (fun i=> stripe (N i) (fun a=> send (pp i,(s i).tab (Dusk.mark ∘ x i a)))) at e0
      simp_rw [stripe_eq'] at e0; exact e0 -- using e0
    have f := Fatigue.act (x:=X) ne _ fastForward.mapping
    unfold X at f
    unfold MID steam orchid cloth stackRun
    simp_rw [show ∀ i a,stripe (group R k b i) (fun l=> send ((Dusk.mark ∘ V i a) l))=_ from η]
    have ht (i:I) (a:pkey k e i) :
        feeder (pp i,(s i).tab (fun j=> Dusk.mark (x i a j)))=(extend i a).map Dusk.mark := by
      have e := fed ((s i).tab (x i a)) (w0 i)
      simpa only [pp,extend,t,δ,Series.card,Series.map_tab,Function.comp_def] using e
    simpa only [N,stripe_eq',Series.map_tab,Function.comp_def,ht] using f
  have pass := astern d R k e a u b V
    (p:=Q) (L:=L) (fun i=> by
      rw [gr,Nat.add_mul]; exact Nat.add_le_add (h i) (Nat.mul_le_mul_right _ (hd _).le))
    ((ξ.chain (Rip.header n0.1 a)).twice prep)

  -- transform known head part
  let V' i := runOn (pointed false) (V i)
  let x' i := runOn (pointed false) (x i)
  have eqLen (i) : t i ≤ (group R k b i).count := gr i ▸ Nat.le_add_right ..
  let idx i (a : T i) := (group R k b i).follow
    ⟨dwells (s i) a,(lt_of_lt_of_le ((s i).index a).isLt (eqLen i))⟩
  have hi i z (u:T i) : V i z (idx i u)=x i z u := by
    unfold V Series.untab idx
    simp only [Series.index_follow,extend,dwells]
    have hs : ((s i).index u).val<((s i).tab (x i z)).length := by
      rw [Series.card]; exact ((s i).index u).isLt
    simp only [List.getElem_append_left hs]
    rw [Series.get (f:=x i z) (i:=(s i).index u),Equiv.symm_apply_apply]
  have hi' i z (u:T i) : V' i z (idx i u)=x' i z u := by
    change pointed _ _ _ = pointed _ _ _
    congr 1
    exact funext fun z=> hi i z u
  let W0 := fir R k e b V
  let B0 := together W0 E
  have pe := pass.prepend E σ
  obtain ⟨ν,k0,ω⟩ := pe
  have Po := hue0 d k e
  have cut : Breeze (hue k e) r M L (together Q E) (color k e s x') := by
    let fields i a := (group R k b i).tab (Dusk.mark ∘ V' i a)
    let tmpl i a := (s i).tab (Dusk.mark ∘ x i a)
    have hv : together W0 E =
        send ∘ (fun i=> ((N i).tab (fields i),(N i).tab (tmpl i))) := by
      funext i
      simp only [W0,E,fir,steam,color,orchid,cloth,stackRun,together, Function.comp_def]
      simp_rw [stripe_eq']; rfl
    change Carries _ (together Q E) (together W0 E) at ω
    rw [hv] at ω
    have zip := ω.chain (Carries.func ω.budget ω.out (lock cutback [] []) (easy_lock _ easy_back [] []))
    have ht (i:I) (a:pkey k e i) :
        cutback (fields i a,tmpl i a)=(s i).tab (Dusk.mark ∘ x' i a) :=
      helpCut _ (group R k b i) (Dusk.mark ∘ x' i a) (Dusk.mark ∘ x i a) _ (eqLen i)
        (fun u => congrArg Dusk.mark (hi' i a u))
    refine ⟨ν,k0,?_⟩
    simp only [paired] at zip
    simp_rw [ht] at zip
    unfold color orchid cloth stackRun
    simpa only [N,stripe_eq',Function.comp_def] using zip
  exact (Breeze.launch ((Rip.alivePair (Drive.started n0.1) σ).twice σx) Po).next cut
end
end Haze

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Haze_Algebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Haze
open Code Loom Strip Strip.Optic Strip.Dims Net Net.Walsh Net.Tensor Phase Packed Dusk IntegerMultiplication.Packed
open Finset Matrix
variable {P T : Tape} {A C F R : Type} [CommRing R]
variable {h g m n : ℕ}
noncomputable section
variable (s : Series A) [Fintype A] -- Finite, Pin lengths

theorem framed_l (x : hall P T h g m n → R) (M : Mat Walsh.B R) (i) :
    let a := enrol P T h g m n
    (spectrum h g m M P _ (x ∘ a.cast.symm)) (a.cast i) = liftA M x i := by
  dsimp only
  unfold spectrum
  rw [sameMat]
  let a := enrol P T h g m n
  change ((look h g m M) *ᵥ
    fun j=> x (a.cast.symm (a.cast (i.1,(j,i.2.1.2),i.2.2)))) i.2.1.1=_
  simp only [Equiv.symm_apply_apply,liftA]
theorem nil_r (x : Base P T (screen h g 0) → R) (M : Mat Walsh.B R) :
    spectrum h g 0 M P T x=x := by
  unfold spectrum; rw [sameMat]
  have e : (fun i:Fin 0=> cell (h:=h) (g:=g) M) = fun _=>1 := funext fun i=>i.elim0
  rw [e,Tensor.unit,Optic.one,id_eq]
end
end Haze

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Haze_Spruce
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Haze
open Code Loom Strip Strip.Dims Net Net.Tensor Net.Shuttle Net.Walsh Phase Packed Dusk Spindle
open Finset Matrix
variable (D : ℕ)
noncomputable section
variable {D} {l : Plan}

variable {I : Type} {r : Regime I}
variable (Y : I→PathV D) (d : 2 ≤ D)

theorem wind (x : Arise D) : landing (emboss x) (phaseNext x) := by
  rcases x with ⟨a,l,x⟩
  refine ⟨rfl,rfl,?_,rfl⟩
  let p := x.roof; let q := D^a.length; let t := census D l
  exact (send2 p.P p.V p.H p.G q t).cost.symm.trans (hatch p.P p.V p.H p.G q t).cost

end
end Haze

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Haze_Song
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Haze
open Code Loom Strip Strip.Dims Net Net.Tensor Net.Shuttle Net.Walsh Phase Packed Dusk Spindle
open Finset Matrix
variable {D : ℕ} {I : Type} (X : I→Arise D) (d : 2 ≤ D) {r : Regime I}

variable {J W U : Type} [Fintype J] [DecidableEq J] [Fintype W]
local notation "θ" => Net.Motif.sigma
variable (F : Guild J W U θ) (R : Series W) (Y : I→Arise (dim J))
noncomputable section
include F R
theorem journey (h : regime_ (emboss ∘ Y) (r:=r)) (e : Dom r.scale fun i=> (P0 Y i).region.metres) :
    yoke (altitude Y) (W0 Y) (r:=r) (L:=surplus ∘ emboss ∘ Y)
      (together r.header (fun i=> (S0 Y i).cap (S0 Y i).snow))
      (fun i=>(descend (S0 Y i)).cap (descend (S0 Y i)).snow) := by
  obtain ⟨a,v,q,x⟩ := chefs Y (F.large.trans' (by decide)) h e
  let T i := Series.natural (S0 Y i).lanes
  let n i := census (dim J) (Y i).2.1
  let m i := dim J ^ altitude Y i
  let α i := hatch (P0 Y i).P (P0 Y i).V (P0 Y i).H (P0 Y i).G (m i) (n i)
  let ψ i := enrol (P0 Y i).P (P0 Y i).V (P0 Y i).H (P0 Y i).G (m i) (n i)
  let δ i := send2 (P0 Y i).P (P0 Y i).V (P0 Y i).H (P0 Y i).G (m i) (n i)
  let O (i:I) := (S0 Y i).snow
  let X i := (O i ∘ (α i).cast) ∘ (ψ i).cast.symm
  let t i := (P0 Y i).region.shade
  let U0 i := liftA (P:=(P0 Y i).P) (T:=(P0 Y i).V) (h:=(P0 Y i).H) (g:=(P0 Y i).G) (m:=m i) (n:=n i) (Walsh.A (gaunt (t i)) false)
  let V i := (runOn (U0 i) (O i ∘ (α i).cast)) ∘ (δ i).cast.symm
  let z i := pkey (altitude Y) (W0 Y) i
  have g := blizzard F R (altitude Y) (W0 Y) a e v q T X (L:=surplus ∘ emboss ∘ Y) (fun i => by
    rw [show (T i).count=_ from Series.count_natural ..]; apply (show _≤_ from Nat.le_refl _)) --
  have t₀ : (fun i=> (S0 Y i).cap (S0 Y i).snow)=color (altitude Y) (W0 Y) T X := by
    funext i
    change stripe _ (fun a=> strip _ _) = stripe _ (fun a => strip _ _)
    erw [(α i).packet,(ψ i).packet]
    apply congrArg (stripe _)
    funext a
    change strip _ (Dusk.mark ∘ _) =
      strip _ (Dusk.mark ∘ O i ((α i).cast ((ψ i).cast.symm ((ψ i).cast a))))
    rw [Equiv.symm_apply_apply]
  have t₁ : (fun i=>(descend (S0 Y i)).cap (descend (S0 Y i)).snow) =
      color (altitude Y) (W0 Y) T (fun i=> runOn (pointed false) (X i)) := by
    funext i
    change stripe _ (fun a=> strip (T i) (Dusk.mark ∘ V i a)) =
      stripe _ (fun a => strip (T i) _)
    erw [(δ i).packet,(ψ i).packet]
    apply congrArg (stripe _)
    funext j
    change strip (T i) (Dusk.mark ∘ runOn _ _ ((δ i).cast.symm ((δ i).cast j))) =
      strip (T i) (Dusk.mark ∘ runOn _ _ ((ψ i).cast j))
    rw [Equiv.symm_apply_apply]
    apply congrArg (strip _)
    funext x'
    exact congrArg Dusk.mark (framed_l
      (fun j=> O i ((α i).cast j) x') (Walsh.A (gaunt (t i)) false) j).symm
  rw [t₀,t₁]; exact g

-- take receipts under local convo prep from primary descriptor
theorem song :
    let Q := Arise (dim J)
    let G := gov (F.large.trans' (by decide : 2≤3))
    let n (i:Q) := ((S0 id i).roof.region.terrain.count)
    let B := engine (dim J)
    Breeze (Haze.step (D:=dim J)) (G.pull emboss) n (surplus ∘ emboss)
      (B.issue ∘ emboss) (B.issue ∘ phaseNext) := by
  let Q := Arise (dim J)
  let r := (gov (F.large.trans' (by decide : 2≤3))).pull (emboss (D:=dim J))
  let M := rate (altitude (id (α:=Q))) (W0 id)
  have H : regime_ (emboss ∘ id (α:=Q)) (r:=r) := Regime.self
  have e : Dom r.scale fun i:Q=> (P0 id i).region.metres := Dom.base _
  let B0 (i:Q) := (S0 id i).cap (S0 id i).snow
  let N (i:Q) := (S0 id i).roof.region.terrain
  have eq (i:Q) : (N i).count=M i :=
    (hatch (P0 id i).P _ _ _ _ _).cost.symm.trans (enrol (P0 id i).P _ _ _ _ _).cost
  have T := journey F R (id (α:=Q)) H e
  obtain ⟨_,_,_,E⟩ := chefs (id (α:=Q)) (F.large.trans' (by decide)) H e
  let Z (i:Q) := (send ((P0 id i).hangar.reg))
  have f : Rip r M (surplus ∘ emboss) r.header Z := by
    apply Rip.header ?_ E
    intro i; rw [← eq]
    exact (season (emboss ∘ id (α:=Q)) (F.large.trans' (by decide : 2 ≤3)) H e).1 i
  have S : Alive r M (surplus ∘ emboss) B0 := by
    let c := season (emboss ∘ id (α:=Q)) (F.large.trans' (by decide : 2 ≤3)) H e
    have v : Alive r (fun i=> (N i).count) (surplus ∘ emboss) B0 :=
      shelter N (fun i=> Series.natural (S0 id i).lanes) (fun i=> (P0 id i).region.shade) _ c
        (fun i=> by rw [Series.count_natural]; exact Nat.le_refl _)
    simp_rw [eq] at v; exact v
  change Breeze step _ (fun i=> (N i).count) _ _ _
  simp_rw [eq]
  exact (Breeze.launch ((Drive.fetch (fun i => by -- eh
    rw [← eq]
    exact (season (emboss ∘ id (α:=Q)) (F.large.trans' (by decide : 2 ≤3)) H e).1 i) S).chain f)
    T.1).pair T

end
end Haze

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Haze_Sin
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Haze
open Code Loom Strip Strip.Dims Net Net.Tensor Net.Shuttle Net.Walsh Phase Packed Dusk Spindle
open Finset
variable {D : ℕ}
noncomputable section

theorem quick (d : 2 ≤ D) :
    let r := (gov d).pull ix
    Breeze (daytime ∘ ix) r (costK ∘ ix) (surplus ∘ ix)
      ((engine D).issue ∘ ix) ((engine D).reply ∘ ix) := by
  have H := (Rip.split (live_t d)).2
  have Q : ((engine D).reply ∘ ix) = (fun i:Snow D []=>i.cap i.snow) := by
    funext i
    change stripe _ (fun a=> strip _ (Dusk.mark ∘ runOn _ _ a))= _
    apply congrArg (stripe _)
    funext a
    apply congrArg (strip _)
    funext x
    exact congrArg Dusk.mark (congrFun (nil_r (fun a=>i.snow a x)
      (Walsh.A (gaunt i.roof.region.shade) false)) a)
  rw [Q]
  exact Breeze.launch (H.pull ix) (fun _=> le_rfl)

variable {J W L : Type} [Fintype J] [DecidableEq J] [Fintype W] (d : Guild J W L Motif.sigma)
    (R : Series W)
include d R
theorem dusty :
    let _Q := PathV (dim J)
    let r := gov (d.large.trans' (by decide : 2 ≤ 3)) -- argument below
    let O := engine (dim J)
    Breeze chargeV r costK surplus O.issue O.reply := by
  have t := d.large.trans' (by decide : 2 ≤3)
  let r := gov t
  let O := engine (dim J)
  apply spin (f:=daytime) icon (budge t) engine_next ix emboss lit_s (fun i=>rfl)
    phaseNext (fun i=>by obtain ⟨_,_,g⟩:=i; rfl) (quick _) (by
      have h : (daytime (D:=dim J) ∘ emboss)=Haze.step := by
        funext i; obtain ⟨_,_,x⟩ := i; rfl
      rw [h]; exact song d R)
  · rintro ⟨_|⟨a,l⟩,x⟩ i e
    · contradiction
    injection e with b
    subst i; exact rotate x
  · intro i; unfold chargeV acres
    have z (a : ℕ) : (0:ℝ)≤((dim J:ℝ)^Motif.sigma)^a := by positivity
    have q : 0 ≤ (List.map (fun i:Tally=> ((dim J:ℝ)^Motif.sigma)^i.length) i.1).sum := by
      apply List.sum_nonneg; intro w h; obtain ⟨i,_,rfl⟩:=List.mem_map.mp h; apply z
    positivity
  · rintro ⟨_|⟨a,l⟩,x⟩ e
    · change 1≤(_ :ℝ)*acres _ (dim J) [] + 1
      simp [acres]
    contradiction
  rintro ⟨_|⟨a,l⟩,v⟩ j h
  · contradiction
  injection h with e
  subst j
  let q : Arise (dim J) := ⟨a,l,v⟩
  have S := Haze.wind q
  change _ ∧ costK (phaseNext q) ≤ costK (emboss q) ∧
    surplus (phaseNext q) ≤ surplus (emboss q) ∧ _
  refine ⟨?_,S.record.le, S.sector.le, S.site.le⟩
  change ((v.roof.W:ℝ)+1)* acres Motif.sigma (dim J) (a::l)+1 ≥ _* _ +
    ((((Pal.W (phaseNext q).2.roof):ℝ)+1)*acres Motif.sigma (dim J) l+1)
  rw [S.node,plus_acres]
  change _ ≥ ((v.roof.W:ℝ)+1)*_+(((v.roof.W:ℝ)+1)*_+_)
  linarith

end
end Haze

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Haze_Paradigm
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Haze
open Code Loom Strip Strip.Dims Net Net.Tensor Net.Shuttle Net.Walsh Phase Packed Dusk Spindle
open Finset
variable {I J W L : Type} {r : Regime I}
variable [Fintype J] [Fintype W] [DecidableEq J] (d : Guild J W L Motif.sigma) (R : Series W)
noncomputable section
variable (X : I→PathV (dim J)) (e : r.Has fun i=> (X i).2.roof.reg)
    (uX : Dom r.scale fun i=> (X i).2.roof.region.metres)
    (C : I→ℕ) (l : ∀ i,surplus (X i)≤C i)
include d R e uX l

theorem promoter (t : ∀ i j,(X i).1.count j ≤ dim J) :
    let O := engine (dim J)
    let E i := (X i).2
    let N i := costK (X i)
    Breeze (expense (fun i=>(E i).roof.W)
        (census (dim J) ∘ Sigma.fst ∘ X)) r N C
        (together r.header (fun i=> (E i).cap (E i).snow)) (O.reply ∘ X) := by
  let K : I→ℕ := fun i=>(X i).2.roof.W
  let F : I→ℕ := census (dim J) ∘ Sigma.fst ∘ X
  have h₀ := Motif.sigma_range.1
  let E := expense K F
  have v (i:I) : 1 ≤ E i := by
    apply one_le_mul_of_one_le_of_one_le
    · simp
    exact Spindle.belly F h₀.le i
  have h := d.large.trans' (by decide : 2 ≤3)
  obtain ⟨A,k,M⟩ := dusty d R
  obtain ⟨j,c,x⟩ := (uX.add (Dom.const _ 1)).pow k
  obtain ⟨D,Z⟩ := brave h₀ h
  let n (i:I) := costK (X i)
  have st := season X h e uX
  have tn : ∀ i,1≤n i := st.1
  have f0 : Sized (runrate E r n C j) ((engine (dim J)).issue ∘ X) ((engine (dim J)).reply ∘ X) := by
    refine (M.runs.along X).adapts (fun i=>one_le_mul_of_one_le_of_one_le (unit_mass tn j i) (v _)) ((c+1)*D) (fun i=> ?_)
    let S := X i
    have ay : (((S.2.roof.region.metres:ℝ)+1)^k) ≤ (c:ℝ)*(r.scale i+1:ℝ)^j := by exact_mod_cast x i
    have e₁ : (surplus S:ℝ)+((S.2.roof.region.metres:ℝ)+1)^k ≤ ((c:ℝ)+1)* ((C i:ℝ)+((r.scale i:ℝ)+1)^j) := by
      have c₁ : (surplus S:ℝ)≤(C i:ℝ) := by exact_mod_cast l i
      nlinarith [Nat.cast_nonneg (α:=ℝ) (C i),Nat.cast_nonneg (α:=ℝ) c,pow_nonneg (by positivity : 0≤(r.scale i:ℝ)+1) j]
    have e₂ : chargeV S ≤ D*E i := by
      change ((K i:ℝ)+1)*acres Motif.sigma (dim J) (X i).1 + 1 ≤ _
      calc
       _ ≤ ((K i:ℝ)+1)*(acres Motif.sigma (dim J) (X i).1 + 1) := by linarith [Nat.cast_nonneg (α:=ℝ) (K i)]
       _ ≤ ((K i:ℝ)+1)* ((D:ℝ) * ((F i +1 : ℕ):ℝ)^Motif.sigma) := by gcongr; exact Z _ (t i)
       _ = _ := by unfold E expense; ring
    change (n i:ℝ)* ((surplus S:ℝ)+(((S.2.roof.region.metres:ℝ)+1)^k))*chargeV S ≤ _
    calc
     _ ≤ ((n i:ℝ)* (((c:ℝ)+1)* ((C i:ℝ)+((r.scale i:ℝ)+1)^j)))*((D:ℝ)*E i) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left e₁ (Nat.cast_nonneg _)) e₂ ((show (0:ℝ)≤1 by norm_num).trans (A _)) (by positivity)
     _ = _ := by unfold runrate mass; push_cast <;> ring
  have B : Alive r n C (fun i=> (X i).2.cap (X i).2.snow) :=
    shelter (bank X) (fun i=> Series.natural (X i).2.lanes) (fun i=> (X i).2.roof.region.shade) _ st
      (fun i=> by rw [Series.count_natural]; exact l i)
  let P := (Drive.fetch tn B).chain (Rip.header tn e) |>.twice (Drive.self tn B)
  obtain ⟨_,g,T⟩ := Breeze.launch P v
  exact ⟨v,g+j,(T.larger (fun i=> rate_higher i (v i) (by omega : g ≤g+j))).sequence
    (f0.mono (fun i=> rate_higher i (v i) (by omega : j ≤g+j)))⟩

omit e uX l -- C auto?
variable (p b : I→ Tape) (H G n w U : I→ℕ)
variable (u : r.Has (tally ∘ n)) (m : r.Has (tally ∘ H)) (ν : r.Has (tally ∘ G))
variable (s : r.Has (tally ∘ w))
variable (hp : Told r p) (hb : Told r b) (bound : ∀i a,a∈p i ++ b i→a≤base)
variable (c : ∀i,safe (n i) (width (H i) (G i)))
variable (t : ∀i,U i*(w i+1)≤C i)

include u m ν s hp hb bound c t
/-- C tensor on selected bits of an arbitrary group (control counters supplied). -/
theorem model (X : (i:I)→ objective p b H G n i→Fin (U i)→Grain (w i)) :
    Breeze (expense (fun i=> width (H i) (G i)) n) r
      (fun i=> (aim p b H G n i).count) C
      (together r.header (picture_ p b H G n w U X))
      (picture_ p b H G n w U (fun i=> runOn (pointed false) (X i))) := by
  have q := d.large.trans' (by decide : 2 ≤ 3)
  let L0 i := Code.hashPlan (dim J) q (tally (n i))
  let N i := Code.volume (dim J) (L0 i)
  have e i := safePlan (dim J) q (tally (n i))
  simp only [tally_length] at e
  have z (i:I) : N i=n i := (e i).1
  have j : r.Has L0 := u.thenDo (poly_plan (dim J) _)
  let K i := width (H i) (G i)
  let Z i := (p i).length+(b i).length+N i*K i+w i+K i+1
  let F (i:I) : Pal (dim J) (L0 i) :=
    { region := {
      metres := Z i
      shade := w i
      tops := H i
      foot := G i
      sunrise := p i
      sunset := b i
      radix := by
        intro a h
        exact ⟨(solid_cat ..).mpr ⟨hp.solid _,hb.solid _⟩ a h,bound i a h⟩
      range := by change _ + N i*K i+_+_+1≤ Z i; unfold Z; omega
      okay := by change safe (N i) (K i); rw [z]; exact c i }
      reaches := by change K i≤ Z i; unfold Z; omega }
  have DX : Dom r.scale Z := by
    have D {n : I→ℕ} (v : r.Has (tally ∘ n)) : Dom r.scale n :=
      (Regime.Small.extent (k:=fun i=>send (tally (n i))) v).mono (fun i=> by
        change _ ≤ size (tally _)
        rw [size_tally,tally_length]; omega)
    have T {n : I→Tape} (v : Told r n) : Dom r.scale (fun i=>(n i).length) := by
      apply (Regime.Small.extent (k:=fun i=> send (shape (n i))) v.shape).mono
      intro i
      suffices e : ∀ a:Tape,a.length≤ size (shape a) from e _
      intro a; induction a with
      | nil => simp
      | cons x l ih => rw [List.length_cons,shape_cons,size_cons]; omega
    have W : Dom r.scale K := ((D m).add (Dom.const _ 1)).add (D ν)
    have A : Dom r.scale N := funext z ▸ D u
    exact (((((T hp).add (T hb)).add (A.mul W)).add (D s)).add W).add (Dom.const _ _)
  suffices Q : ∀ X : (i:I)→ objective p b H G N i→Fin (U i)→Grain (w i),
    Breeze (expense K N) r
        (fun i=> (aim p b H G N i).count) C
        (together r.header (picture_ p b H G N w U X))
        (picture_ p b H G N w U (fun i=> runOn (pointed false) (X i))) by
    rw [funext z] at Q
    exact Q X
  intro X
  let Y (i:I) : PathV (dim J) := ⟨L0 i,F i,U i,X i⟩
  have E : r.Has (fun i=> (F i).reg) := j.pair (m.pair (ν.pair (s.pair (hp.shape.pair hb.shape))))
  exact promoter d R Y E DX C (fun i=>t i) (fun i j=>( (e i).2 j).le)

-- change payload order
variable {Y : I→Type} (tW : (i:I)→Series (Y i))
omit t
/-- rectangular payload with arbitrary spectrum order -/
theorem master (t : ∀i,(tW i).count*(w i+1)≤C i) (X : (i:I)→ objective p b H G n i→Y i→Grain (w i)) :
    Breeze (expense (fun i=> width (H i) (G i)) n) r
      (fun i=> (aim p b H G n i).count) C
      (together r.header (orchid (aim p b H G n) tW w X))
      (orchid (aim p b H G n) tW w (fun i=> runOn (pointed false) (X i))) := by
  let U i := (tW i).count
  let V (i:I) a := X i a ∘ (tW i).index.symm
  have Q := model d R C p b H G n w U u m ν s hp hb bound c t V
  have e (i:I) f : stripe (Series.natural (U i)) (fun a : Fin (U i)=> f ((tW i).index.symm a)) = stripe (tW i) f :=
    -- Series.native
    ((tW i).native.packet ..).trans (by simp [Function.comp_def,Series.native])
  unfold picture_ orchid cloth stackRun at *
  simp_rw [show ∀ i a,stripe (Series.natural (U i)) (fun c=> send (((Dusk.mark ∘ runOn (pointed false) (V i) a) c))) =
    stripe (tW i) (fun c=> send (Dusk.mark (runOn (pointed false) (X i) a c))) from fun i a =>
      e i (fun c => send (Dusk.mark (runOn (pointed false) (X i) a c))),
    show ∀ i a,stripe (Series.natural (U i)) (fun c=> send ((Dusk.mark ∘ V i a) c)) =
    stripe (tW i) (fun c=> send ((Dusk.mark ∘ X i a) c)) from fun i a=> e i (send ∘ (Dusk.mark ∘ X i a))] at Q -- comp under lambda output
  exact Q

end
end Haze

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Pastry
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Loom Adic
variable {I X U Y : Type} [Codec X] [Codec U] [Codec Y] {r : Regime I}
variable {A B : I→ Type} (a : (i:I)→Series (A i)) (b : (i:I)→Series (B i))
variable {n w : I→ℕ} (u : I→U) (f : (i:I)→A i→B i→X)
variable (h : r.Has u) (sa : Station r a) (q : ∃ c:ℕ,∀ i,size (u i) ≤ c*(w i))
    (e : ∀ i,(b i).count*w i≤n i)

include h sa q e
/-- deliver common parameter u to every row, use at every coefficient, then recombine
with supplied template. u may be as large as a coefficient. L(i)=0 allowed. -/
theorem equip {z : I→Tree}
    (H : Rip r (fun i=>(a i).count) n z (cloth a b f))
    (G : Rip r (fun i=>(a i).count) n z r.header)
    (p : U × X → Y) (ez : Easy p) (u0 : U) (x0 : X) :
    Rip r (fun i=>(a i).count) n z (cloth a b fun i j k=>p (u i,f i j k)) := by
  let A0 := fun i=> (a i).count
  let V i := (a i).tab (fun j=> (b i).tab (f i j))
  have t : Rip r A0 n z (send ∘ V) := by
    unfold cloth stackRun at H
    simpa only [V,stripe_eq',Function.comp_def] using H
  have ctrl := G.chain (Rip.header sa.1 h)
  let s (i:I) := (a i).cart (b i)
  let v (i:I) (x : A i × B i) := f i x.1 x.2
  have iH : Rip r A0 n z (send ∘ fun i=> (s i).tab (v i)) := by
    simp only [Function.comp_def,s,v,Series.grouped]
    exact Fatigue.act t _ Easy.flatten
  have get := (Fatigue.act iH _ (Easy.ruler easy_id)).twice ctrl
  obtain ⟨k,d⟩ := (get : Rip r A0 n z _)
  have mp (i:I) : ruler ((s i).tab (v i))=tally (s i).count := by simp [ruler,tally]
  simp only [Function.comp_def,mp] at d
  -- spread need ctl cost per coeff AND +1 independent. via header Dom for one
  obtain ⟨m,C,E⟩ := (Regime.Small.extent (k:=fun i=>send (u i)) h)
  obtain ⟨j,J⟩ := q
  let v₁ := mass r A0 n (k+m)
  have α := d.larger (d:=v₁) (mass_le (by omega : k≤k+m))
  have y : Carries v₁ z (stackRun s (fun i a=> send (u i))) := by
    apply spread s _ α
    refine ⟨j+C,fun i=>?_⟩
    change ((s i).count+1 : ℝ)*(size (u i):ℝ)≤_
    rw [add_mul,one_mul]
    have P : (size (u i):ℝ)≤ (C:ℝ)*(r.scale i+1:ℝ)^m := by exact_mod_cast E i
    have P0 : ∀ i,1≤ A0 i := by
      -- v name shadow function; parameter v Station renamed?
      exact sa.1
    have P1 : (size (u i):ℝ)≤ (C:ℝ)*v₁ i := by
      refine P.trans ?_
      have hv : (1:ℝ)≤A0 i := by exact_mod_cast P0 i
      suffices t : (r.scale i+1:ℝ)^m ≤ mass r A0 n m i by gcongr; exact t.trans (mass_le (by omega : m≤k+m) i)
      unfold mass
      have z := pow_nonneg (show 0≤(r.scale i:ℝ)+1 by positivity) m
      nlinarith [Nat.cast_nonneg (α:=ℝ) (n i)]
    rw [Nat.cast_add,add_mul]
    apply add_le_add _ P1
    have e0 : (s i).count*size (u i) ≤ j*(A0 i*n i) := by
      dsimp only [s]; rw [Series.count_cart]
      have hg := Nat.mul_le_mul_left ((a i).count*(b i).count) (J i)
      have hz := Nat.mul_le_mul_left (j*(a i).count) (e i)
      unfold A0; nlinarith
    refine (show ((s i).count:ℝ)* (size (u i):ℝ) ≤ (j:ℝ)*(A0 i * (n i:ℝ)) by exact_mod_cast e0).trans ?_
    unfold v₁ mass; gcongr; exact le_add_of_nonneg_right (by positivity)
  have c₁ : Rip r A0 n z (send ∘ fun i=> (s i).tab (fun _=>u i)) := by
    unfold stackRun at y
    simpa only [stripe_eq',Function.comp_def,Rip] using (show Rip r A0 n z (fun i=>stripe (s i) (fun _=>send (u i))) from ⟨k+m,y⟩)
  have a₁ := Fatigue.act
    (x:=fun i=> ((s i).tab (fun _=>u i),(s i).tab (v i))) (c₁.twice iH)
    (lock p u0 x0) (easy_lock _ ez ..)
  simp only [paired] at a₁
  -- cut into shape using original tally lists
  let t' := fun i=> (a i).tab (fun j=> (b i).tab (fun k=>p (u i,f i j k)))
  let sh := fun i=> List.map ruler (V i)
  have e₃ : Rip r A0 n z (send ∘ fun i=> (sh i,(t' i).flatten)) :=
    (Fatigue.act t (List.map ruler) (Easy.ruler easy_id).mapping).twice
      (show Rip r A0 n _ (send ∘ fun i=> (t' i).flatten) from by
        simpa only [t',s,v,Function.comp_def,Series.grouped] using a₁)
  let e4 := Fatigue.act e₃ (fun i : List Tally × List Y=> (Piecework.segment i.1 i.2).1) Piecework.easy.fstCompose
  have p4 i : sh i = (t' i).map (tally ∘ List.length) := by
    simp only [sh,t',V,Series.map_tab,Function.comp_def,Series.card]
    simp [ruler,tally] -- length taboo
  unfold cloth stackRun
  simp only [stripe_eq']
  convert e4 using 1
  all_goals try with_reducible_and_instances rfl
  funext i
  dsimp only [Function.comp_apply]
  rw [p4,Piecework.prescribed]
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earth_Fire
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.lift_congr _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Earth
open Code Loom Strip Strip.Dims Net Net.Tensor Net.Shuttle Net.Walsh Phase Haze Packed Dusk Spindle
open Finset Matrix
variable {I J W L A B R : Type} {r : Regime I}
variable (p b : I→Tape) (h g e w : I→ℕ)
variable (hp : Told r p) (hb : Told r b) (H : r.Has (tally ∘ h))
variable (G : r.Has (tally ∘ g)) (E : r.Has (tally ∘ e)) (V : r.Has (tally ∘ w))

include hp hb H G E
theorem steady :
    Station r (aim p b h g e) := by
  have y := (controlFiber _ _ _ H G E).1
  have v := Adic.terminal (p:=2) (by decide) _ y
  have T := hp.station.product (v.product hb.station)
  let d i := haul (h i) (g i) (e i)
  have t i := ((Adopt.same (layout (p i))).split ((d i).split (Adopt.same (layout (b i))))).cost
  unfold aim plain Phase.order Station Loom.Board
  simp_rw [t]; exact T

noncomputable section
omit hp hb H G E
theorem basic [CommRing R] [DecidableEq J] [Fintype J] (c : Quarter R)
    (l : Lens A (Walsh.Addr J) B) (x : A→R) (i : A) :
    c.streak false ^ (dim J) * (c.ph (Walsh.weight (l i).1) *
      Strip.Optic.operate l (allC c (fun _=>false)) (fun i=> c.ph (Walsh.weight (l i).1)*x i) i)
      = Strip.Optic.operate l (WalshI c) x i := by
  rw [← ordinary_layer c,Optic.scale,← Optic.dot,← Optic.dot]
  -- operate_diag
  have v (x : A→R) : Strip.Optic.operate l (Matrix.diagonal (bow c)) x=fun i=> c.ph (Walsh.weight (l i).1)*x i :=
    funext fun t=> Optic.diag ..
  simp [v,dim]

include hp hb H G E
variable {T:I→Type} (S : (i:I)→Series (T i)) {U : I→ℕ}
variable (z : ∀ i,(S i).count*(w i+1)≤U i)
variable [Fintype J] [Fintype W] [DecidableEq J] (d : Guild J W L Motif.sigma) (R₀ : Series W)
variable (x : (i:I) → objective p b h g e i → T i → Grain (w i))
variable (m : ∀ i,e i≤w i+1)
variable (u : ∀i a,a∈p i ++ b i→a≤base)

include V S z d R₀ m u
-- compute tensor H_normalized.
theorem disk (q : ∀ i,safe (e i) (width (h i) (g i)))
    (guard : ∀i,0<e i) :
    let A := expense (fun i=> width (h i) (g i)) e
    Breeze A r (yard p b h g e) U (together r.header (lake p b h g e w S x))
      (lake p b h g e w S (fun i=> runOn (Strip.Optic.operate (beam p b h g e i) (WalshI (gaunt (w i)))) (x i))) := by
  let B := aim p b h g e
  let N := yard p b h g e
  let L := lake p b h g e w S
  let Y := beam p b h g e
  let t := motto p b h g e
  have y := wisdom p b h g e hp hb H G E guard
  let go (x : (i:I)→ objective p b h g e i→ T i→Grain (w i)) :=
    fun i a b=>(gaunt (w i)).ph (t i a)*x i a b
  have v (x) : Drive r N U (L x) (L (go x)) :=
    forth B S x t y z
  let π := fun (i:I)=> runOn (pointed false) (go x i)
  have χ : Breeze (expense (fun i=> width (h i) (g i)) e) r N U
      (together r.header (L (go x))) (L π) :=
    master d R₀ U p b h g e w E H G V hp hb u q S z _
  have κ (x) : Alive r N U (L x) := shelter B S _ x y.valid z
  have F (x) := Drive.fetch y.valid.1 (κ x)
  let z₁ i a s := (gaunt (w i)).streak false ^ (dim (Fin (e i)))*(go π i a s)
  have j₀ := E.ez badge_easy
  have δ : Drive r N U (L π) (L z₁) := by
    obtain ⟨a,σ⟩ := dayS
    have T₀ : ∀ i,size (badge (tally (e i)))≤(2*a)*(w i+1) := by
      intro i; apply (σ _).trans
      rw [tally_length]; specialize m i; nlinarith
    have k := equip (w:=fun i=>w i+1) B S (fun i=>badge (tally (e i))) (fun i a t=>Dusk.mark (go π i a t))
      j₀ y.valid ⟨_,T₀⟩ z (v π) (F π)
        lift_run lift_easy (0,0,[]) ([],[])
    have ee (i:I) : (tally (e i)).length/2≤w i+1 := by rw [tally_length]; exact (Nat.div_le_self ..).trans (m i)
    simp_rw [reed _ (ee _),tally_length] at k
    simpa only [L,B,z₁,lake,orchid,dim,Fintype.card_fin,Function.comp_def] using k
  have X :=
    Spindle.Breeze.pipe ((Breeze.launch (v x) χ.1)) (Spindle.Breeze.pipe χ (Breeze.launch δ χ.1) (F _)) (F _)
  have eq : z₁ = fun i=> runOn (Strip.Optic.operate (Y i) (WalshI (gaunt (w i)))) (x i) := by
    funext i a v
    exact basic (gaunt (w i)) (Y i) (fun a=> x i a v) a
  rw [eq] at X; exact X

theorem hyper (q : ∀ i,safe (e i) (width (h i) (g i)))
    (guard : ∀i,0<e i) :
    let A := expense (fun i=> width (h i) (g i)) e
    Breeze A r (yard p b h g e) U (together r.header (lake p b h g e w S x))
      (lake p b h g e w S (fun i=> runOn (Strip.Optic.operate (beam p b h g e i) WalshM) (x i))) := by
  let B := aim p b h g e
  let N := yard p b h g e
  let L₀ := lake p b h g e w S
  let A i := beam p b h g e i
  let Z := fun (i:I)=> runOn (Strip.Optic.operate (A i) (WalshI (gaunt (w i)))) (x i)
  let t₁ i a v := ((2:Grain (w i))^e i)*Z i a v
  have v := disk p b h g e w hp hb H G E V S z d R₀ x m u q guard
  have y := steady p b h g e hp hb H G E
  have K (x) : Alive r N U (L₀ x) := shelter B S _ x y z
  let ctrl i := fill_up (tally (w i), tally (e i))
  have j : Drive r N U (L₀ Z) (L₀ t₁) := by
    have T := equip (w:=fun i=>w i+1) B S ctrl (fun i a t=>Dusk.mark (Z i a t))
      ((V.pair E).ez fill_easy) y ⟨3,fun i=> ?_⟩ z (Drive.self y.1 (K Z)) (Drive.fetch y.1 (K Z))
        Dusk.moon moon_easy [] ([],[])
    · unfold ctrl at T
      have tv (i:I) : (tally (e i)).length≤ w i+1 := by simpa using m i
      simp_rw [top _ _ (tv _),tally_length] at T
      exact T
    rw [size_tally,show (ctrl i).length=w i+1-e i by simp [ctrl,fill_up,cutLists]]
    omega
  have δ : t₁ =
      fun i=> runOn (Strip.Optic.operate (A i) WalshM) (x i) := by
    funext i a b
    dsimp only [t₁,Z]
    unfold runOn
    rw [← unnormalize (gaunt (w i)),Optic.scale,Fintype.card_fin]; rfl
  rw [δ] at j
  exact Spindle.Breeze.pipe v (Breeze.launch j v.1) (Drive.fetch y.1 (K x))
end
end Earth

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Pacing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip.Dial
open Code
variable {I : Type}
variable {r : Regime I} {L M : I → ℕ} (n : I→ℕ) (f : I→ℝ)
variable (h : r.Has (tally ∘ n))
variable {B : I→Type} (e : (i:I)→B i→Tree)
variable (g : (i:I)→Fin (n i)→B i→B i)

include h
-- `include h` affects def? def doesn't see proof param => add explicit h to def since uses inside proof
omit h

include h
-- accessors
theorem small (q : I→Tree) (s : r.Small q) :
    (rev n (B:=B) h).Small (q ∘ where_ n) := by
  apply Code.Task.BT.compose _ (Code.Task.BT.map s _)
  let R := rev n (B:=B) h
  refine (show Code.Task.BT R.scale R.header (r.header ∘ where_ n) from
    ⟨fun i=> R.header i |>.count,R.gauge,(Task.dropRight _ _).mono (fun _=> by
      change _≤ _ +_ +_; omega)⟩)

end Strip.Dial

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earth_Sea
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.lift_congr _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Earth
open Code Strip Strip.Dims Strip.Dial Loom Adic Dusk Net Net.Tensor Net.Walsh Phase Packed Haze Spindle
open Matrix Finset
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W] (d : Guild J W L Motif.sigma) (R : Series W)
variable {r : Regime I} (p v : I→Tape)
variable (K n w U : I→ℕ)
variable {T : I → Type} (s : (i:I)→Series (T i))
variable (hp : Told r p) (hv : Told r v) (bound : ∀i a,a∈p i++v i→a≤Net.Shuttle.base)
variable (H : r.Has (tally ∘ K)) (e : r.Has (tally ∘ n)) (y : r.Has (tally ∘ w))
variable (q : ∀i,(s i).count*(w i+1)≤U i) (f : ∀i,safe (n i) (K i))
variable (m : ∀i,1≤n i) (a : ∀i,n i≤w i+1)

noncomputable section
noncomputable abbrev vis (z : VHi p v K n w (T:=T)) := z.val.whereNow

variable (normal : Bool)
include hp hv bound H e y q f m d R a
theorem HONE :
    HiLib K (expense K n) (request p v K n w s) (instruction p v K n w (T:=T) normal) H
      (M:=loc p v K n) (L:=U) := by
  let Q := VHi p v K n w (T:=T)
  let i0 (i:Q) := vis p v K n w i
  let rr := stepR (B:=V (T:=T) p v K n w) K H
  let j (i:Q) := Dial.focus K i
  let h i := (j (i:Q)).val
  let g i := K (i0 i)-h i-1
  let z i := connector (p (i0 i)) (v (i0 i)) (n (i0 i)) (j i)
  have small_ {A} [Codec A] (v : I→A) (c : r.Has v) : rr.Has (v ∘ i0) :=
    Code.Task.BT.map (Dial.small K H (send ∘ v) c) (fun x:Q=>x.val)
  have sm {A} [Codec A] (v : I→A) (c : r.Has v) : rr.Has (v ∘ i0) := small_ v c
  let o (i:Q) := i.val.tick
  have τ : rr.Has (tally ∘ o) := Task.BT.map (Dial.tick_ K H) (fun x:Q=>x.val)
  have η : rr.Has (tally ∘ h) := by
    have χ := τ.ez (show Easy (fun i:Tally=> (cutLists ([()],i)).2) from
      (easy_cut ((Easy.const [()]).pair easy_id)).sndCompose)
    have t (i:Q) : (cutLists ([()],(tally ∘ o) i)).2=tally (h i) := by simp [cutLists,h,j,Dial.focus,tally,o]
    change rr.Has (fun i=> tally (h i))
    simp_rw [← t]; exact χ
  have ζ : rr.Has (tally ∘ g) := by
    let ε (i:Tally × Tally) := (cutLists (()::i.1,i.2)).2
    have len i J : ε (tally i,tally J)= tally (J-i-1) := by
      simp [ε,tally,cutLists,Nat.sub_sub]
    simpa only [Function.comp_def,g,len] using
      (η.pair (sm _ H)).ez (show Easy ε from
        (easy_cut ((show Easy (fun i:Tally×Tally=> ()::i.1) from by fun_prop).pair Easy.snd)).sndCompose)
  let P := p ∘ i0; let T' := fun i=> T (i0 i)
  let m₁ := v ∘ i0; let E := n ∘ i0; let W := w ∘ i0; let t := fun i=>s (i0 i)
  let X (i:Q) := i.val.value
  let x (i:Q) := X i ∘ (z i).cast
  have P0 : Told rr P := ⟨fun i=>hp.solid _,sm _ hp.shape⟩
  have A0 : Told rr m₁ := ⟨fun i=>hv.solid _,sm _ hv.shape⟩
  have eq (i:Q) : width (h i) (g i)=K (i0 i) := by have e : h i < K (i0 i) := (j i).isLt; unfold width g; omega
  have sf i : safe (E i) (width (h i) (g i)) := by rw [eq]; exact f _
  have ws i : E i≤ W i+1 := a _
  let L := aim P m₁ h g E
  let N := fun i=> (L i).count
  let f := expense (fun i=> width (h i) (g i)) E
  let A i := beam P m₁ h g E i
  let θ i := mat (fun (_:Fin (E i))=> specM normal (W i))
  have e0 : Breeze f rr N (U ∘ i0) (together rr.header (orchid L t W x))
      (orchid L t W (fun i=> runOn (Strip.Optic.operate (A i) (θ i)) (x i))) := by
    cases normal
    ·
       exact hyper P m₁ h g E W P0 A0 η ζ (sm _ e) (sm _ y) t (fun i=> q (i0 i)) d R x ws
        (fun i u=> bound (i0 i) u) sf (fun i=>m _)
    ·
       exact disk P m₁ h g E W P0 A0 η ζ (sm _ e) (sm _ y) t (fun i=> q (i0 i)) d R x ws
        (fun i u=> bound (i0 i) u) sf (fun i=>m _)
  have t₀ : f=expense K n ∘ i0 := by
    unfold f expense; simp only [eq]; rfl
  let S (i:Q) := F₀ p v K n (i0 i)
  have t₁ (i:Q) : Adopt (L i) (S i) := z i -- z uses g? defeq
  have e₁ (i:Q) (X) : stripe (S i) X = stripe (L i) (X ∘ (z i).cast) := (z i).packet _
  have t₂ : N = loc p v K n ∘ i0 := funext fun i=> (z i).cost
  rw [t₀,t₂] at e0
  change Breeze (expense K n ∘ i0) rr (loc p v K n ∘ i0) _
    (together rr.header (fun i=> stripe (S i) _)) (fun i=> stripe (S i) _)
  simp_rw [e₁]
  have eqLift (i:Q) b :
      (runOn (Strip.Optic.operate (A i) (θ i)) (x i) b)=
      instruction p v K n w normal (i0 i) (j i) (X i) ((z i).cast b) := by
    funext k
    unfold instruction playK runOn
    -- conjugation is definitionally equal with Equiv.symm_apply
    rw [spray]
    change _ =
      Strip.Optic.operate ((z i).cast.symm.trans (A i)) (θ i) _ ((z i).cast b)
    unfold Strip.Optic.operate Strip.Optic.everywhere Strip.Optic.beamAll Strip.Optic.attach
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  unfold orchid cloth stackRun at e0
  simp_rw [eqLift] at e0
  convert e0 using 1
  · funext i
    rfl
  · funext i
    dsimp only [Dial.advance]
    rw [e₁]
    rfl

omit hp hv bound H e y q f m d R a
variable {K n w}

variable (K n w)
include hp hv bound H e y q f m d R a

theorem phenomena (x : (i:I)→ V p v K n w (T:=T) i) :
    Breeze (feeK K n) r (loc p v K n) U
      (together r.header (fun i => request p v K n w s i (x i)))
      (fun i=> request p v K n w s i (runOn (Strip.Optic.operate (file _ _ (K i) (n i))
        (mat (fun (_ : Duo (n i) (K i))=>specM normal (w i)))) (x i))) := by
  let Q := V p v K n w (T:=T)
  let X := States Q
  let F i := F₀ p v K n i
  let LL := loc p v K n
  -- station from park (tapes):
  let A i := Track (line 2 (K i)) (n i)
  have v0 := Adic.terminal (p:=2) (by decide) _ H
  have t (i:I) : Seal (A i) (Adic.field 2 (n i*K i)) := wound 2 (K i) _ (Adopt.same _) _
  have w₁ : r.Has (fun i=> tally (n i*K i)) := by
    let y := (e.pair H).thenDo (chamber (X:=Tally))
    have p' (x y : Tally) : (x.map (fun _=> y)).flatten=tally (x.length*y.length) := by
      induction x with
      | nil => simp [tally]
      | cons _ x ih =>
        rw [List.map_cons,List.flatten_cons, ih,List.length_cons,Nat.add_mul]
        nth_rw 1 [← Code.recover_tally y]
        simp [Dims.mergeTally,Nat.add_comm]
    simpa only [p',tally_length,Function.comp_def] using y.ez Easy.flatten
  have BB := Adic.terminal (p:=2) (by decide) _ w₁
  have ff := hp.station.product (BB.product hv.station)
  let g i := Strip.Adopt.split (Adopt.same (layout (p i)))
    ((t i).split (Adopt.same (layout (v i))))
  have SS : Strip.Station r F := by
    unfold F F₀ rangeK Phase.order Loom.Board Station
    simp_rw [show ∀ i, ( ((layout (p i)).cart ((Track (line 2 (K i)) (n i)).cart (layout (v i))))).count =
      ((layout (p i)).cart ((layout (Adic.field 2 (n i*K i))).cart (layout (v i)))).count from fun i=>(g i).cost]
    exact ff
  have V₁ : Alive (r.pull (Sigma.fst : X → I)) (LL ∘ Sigma.fst) (U ∘ Sigma.fst)
      (fun i:X => request p v K n w s i.1 i.2) :=
    shelter (fun i:X=> F i.1) (fun i=> s i.1) _ _ (SS.pull _) (fun i=>q i.1)
  have tQ (i:I) : 1 ≤ expense K n i := by
    apply one_le_mul_of_one_le_of_one_le; simp
    exact Spindle.belly n Net.Motif.sigma_range.1.le i
  have e₀ (b : Bool) := HONE d R p v K n w U s hp hv bound H e y q f m a b
  obtain U0 := Strip.Dial.cyclone K (expense K n) H (request p v K n w s)
    (instruction p v K n w (T:=T) normal) SS.1 tQ V₁ (e₀ normal) -- order?
  let η (i:I) : X := ⟨i,x i⟩
  obtain ⟨V₂,t,χ⟩ := U0.along_cast η
  have qZ : ∀ i:I,
      Strip.Dial.iter K (instruction p v K n w (T:=T) normal) (start K (η i)) =
      runOn (Strip.Optic.operate (file ..) (mat (fun (_: Duo (n i) (K i))=>specM normal (w i)))) (x i) := by
    intro i
    have e := water p v normal (start K (η i))
    change _ = runOn (combos (K:=K i) _ (spent (K i))) (x i) at e
    rw [show spent (k:=K i) (K i)=Finset.univ by ext v; simp only [spent_r, Finset.mem_univ, iff_true]; exact v.isLt,combos_all] at e
    exact e
  refine ⟨V₂,t,?_⟩
  change Carries (Strip.runrate (feeK K n) r (loc p v K n) U t) (together r.header _) (fun i : I=> request p v K n w s i _) at χ
  simp_rw [qZ] at χ
  exact χ
end
end Earth

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Axon_Tuple
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.twiceR
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Axon
open Net Net.Tensor Net.Walsh Strip Code IntegerMultiplication.Fourier
open Matrix Finset
variable {k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
noncomputable section
variable {R:Type} [CommRing R] (i:Fin k) (M : Tensor.Mat B R)
theorem regard (x : Scr I k→R) :
    zoom i M *ᵥ x = Strip.Optic.operate (mains i) (mat (fun (_:I)=>M)) x := by
  unfold Strip.Optic.operate
  rw [← Phase.align] -- grid def
  congr 1
  ext a b
  exact zoomed ..  -- rfl grid?

theorem retinal (x : Scr I k→R) (a:Scr I k) :
    (zoom i M *ᵥ x) a =
      ∑ z : Addr I, mat (fun (_:I)=>M) (who i a) z * x (replaceAt i a z) := by
  rw [regard]
  change (∑ y,mat (fun (_:I)=>M) (who i a) y*x ((mains i).symm (y,(mains i a).2)))=_
  apply sum_congr rfl
  intro p _
  suffices h : (mains i).symm (p,(mains i a).2)=replaceAt i a p by rw [h]
  funext j b
  change (if h:b=i then p j else a j (⟨b,h⟩:Drop i).val)=Function.update (a j) i _ b
  split
  next t => subst b; simp
  next t => rw [Function.update_of_ne t]

end
end Axon

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Choice
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Curtain
open Code Code.Iter
variable {L:ℕ} (p: Equiv.Perm (Fin L))
theorem walked (i : Fin L) (k:ℕ) :
    sig (tally k,paint p,tally i.val)=tally (visit p i k).val := by
  simp only [sig,tally_length,visit]
  induction k generalizing i with
  | zero=> rfl
  | succ k ih=>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    rw [star,entry,ih]

theorem prize (x) :
    let v := scene (paint p,tally (x:Fin L).val)
    v=(tally (pole p x).val,tally (countK p x)) ∧
    visit p x (countK p x)=pole p x := by
  let t := tally x.val
  let a := lineup (ruler (paint p))
  let s := polyPush look ((paint p,t),a)
  let v := twig (s,(t,[]))
  have e : a = List.ofFn (fun i:Fin L=> tally i.val) := by
    simp [a,paint,ruler,lineup]
    funext i
    rfl
  have q : s = List.ofFn (fun i : Fin L => (tally (visit p x i.val).val,tally i.val)) := by
    unfold s polyPush
    rw [e,List.map_ofFn]
    simp [look,Function.comp_def,walked,t]
  have z : v=(t,[]) ∨ v∈s := (branches s (t,[])).1
  have m : ∀ i:Fin L,v.1.length ≤ (visit p x i).val := by
    intro i
    have e : (tally (visit p x i).val,tally i.val) ∈ (t,[])::s := by
      rw [q]; apply List.mem_cons_of_mem; simp only [List.mem_ofFn]; exact ⟨i,rfl⟩
    simpa only [tally_length] using (branches s (t,[])).2 _ e
  obtain ⟨k,ke,r⟩ := (land ..).1 (in_circle p x)
  have m₁ : v.1.length≤ (pole p x).val := by simpa only [r] using m ⟨k,ke⟩
  suffices e : ∃ b<L,v=(tally (visit p x b).val,tally b) by
    obtain ⟨b,b₁,bq⟩ := e
    have u : (pole p x).val ≤ (visit p x b).val := first_circle _ _ _ (refuge ..)
    have j : visit p x b=pole p x := by rw [bq] at m₁; simp only [tally_length] at m₁; exact Fin.ext (le_antisymm m₁ u)
    change v = _ ∧ visit p x v.2.length=_
    change v=(tally (pole p x).val,tally v.2.length) ∧ _
    simp [bq,j]
  rcases z with z|z
  · exact ⟨0,Nat.zero_lt_of_lt x.isLt,z⟩
  simp only [q,List.mem_ofFn] at z
  obtain ⟨i,t⟩ := z
  exact ⟨i,i.isLt,t.symm⟩

theorem prize' (x:Fin L) (s : Bool) :
    picture s (paint p,tally x.val)=tally (flood p s x).val := by
  dsimp [picture,sunlight]
  rw [(prize p x).1]
  cases s <;> simp only [frost,flood,Bool.cond_true,Bool.cond_false,walked] -- ite names
  · rfl
  rw [star,entry]; rfl

theorem paintedR (s) :
    painted s (paint p)=paint (flood p s) := by
  unfold painted polyPush
  have q : lineup (ruler (paint p))=List.ofFn (fun i:Fin L=> tally i.val) := by
    simp [lineup,paint,ruler]
    funext i
    rfl
  rw [q,List.map_ofFn]
  simp_rw [Function.comp_def,prize']
end Curtain

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earth_Climate
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.lift_congr _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Earth
open Code Loom Strip Strip.Dims Strip.Optic Adic Net Net.Tensor Net.Walsh Phase Packed Haze Dusk
open Matrix Finset
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W] (d : Guild J W L Motif.sigma) (R : Series W)
variable {r : Regime I} (p v : I→Tape) (K e m w U : I→ℕ) {T:I→ Type} (s : (i:I)→Series (T i))
variable (hp : Told r p) (hv : Told r v) (guard : ∀i a,a∈p i++v i→a≤Net.Shuttle.base)
variable (H : r.Has (tally ∘ K)) (n : r.Has (tally ∘ e)) (B : r.Has (tally ∘ m)) (y : r.Has (tally ∘ w))
variable (l : ∀i,1≤e i)
variable (t : ∀ i,(s i).count*(w i+1)≤U i) (f : ∀i,safe (e i) (K i)) (h : ∀i,e i≤w i+1)

noncomputable section
variable (normal : Bool)
include d R hp hv guard H n y l t f h

theorem grouped_r (x : (i:I)→ block_s p v (temp K e) i → T i→ Grain (w i)) :
    let N i := (spec p v (temp K e) i).count
    Breeze (feeK K e) r N U
      (together r.header (smooth p v _ w s x))
      (smooth p v _ w s (spring p v _ w normal x)) := by
  let Q i := bulk (p i) (v i) (K i) (e i)
  let z (i:I) := x i ∘ (Q i).cast
  have u := phenomena d R p v K e w U s hp hv guard H n y t f l h normal z
  let P := spec p v (temp K e)
  let S := F₀ p v K e
  let T i := handover (P:=p i) (T:=v i) (K:=K i) (R:=Grain (w i)) (n:=e i)
  have M : (fun i=>(S i).count)=(fun i=>(P i).count) := funext fun i=>(Q i).cost
  change Breeze _ _ (fun i=>(S i).count) _ _ _ at u
  rw [M] at u
  dsimp only
  unfold smooth orchid cloth stackRun
  have a' :
      (fun i:I=> stripe (P i) (fun a=> strip (s i) (Dusk.mark ∘ spring p v _ w normal x i a))) =
      (fun i:I=> request p v K e w s i (runOn (operate (file ..)
        (mat (fun (_ : Duo (e i) (K i))=>specM normal (w i)))) (z i))) := by
    funext i
    rw [(Q i).packet]
    apply congrArg (stripe _)
    funext b
    apply congrArg (strip (s i))
    funext v
    exact congrArg Dusk.mark (congrFun (T i (specM normal (w i)) (fun a=> x i a v)) b)
  change Breeze _ _ _ _ _ (fun i:I=> stripe (P i) (fun a=> strip _ (Dusk.mark ∘ spring p v _ w normal x i a)))
  rw [a']
  have χ :
      (fun i:I=> stripe (P i) (fun a=> strip (s i) (Dusk.mark ∘ x i a)))=
      (fun i:I=> request p v K e w s i (x i ∘ (Q i).cast)) := by funext i; exact (Q i).packet _
  change Breeze _ _ _ _ (together r.header (fun i:I=>stripe (P i) (fun a=> strip _ (Dusk.mark ∘ x i a)))) _
  rw [χ]
  exact u

omit h d R hp hv guard H n y l t f
theorem mulH :
    r.Has (tally ∘ K) → r.Has (tally ∘ e) → r.Has (tally ∘ temp K e) := by
  intro H E
  let y := (E.pair H).thenDo (chamber (X:=Tally))
  have p' (x y : Tally) : (x.map (fun _=> y)).flatten=tally (x.length*y.length) := by
    induction x with
    | nil => simp [tally]
    | cons _ x ih =>
      rw [List.map_cons,List.flatten_cons, ih,List.length_cons,Nat.add_mul]
      nth_rw 1 [← Code.recover_tally y]
      simp [Dims.mergeTally,Nat.add_comm]
  simpa only [p',tally_length,Function.comp_def] using y.ez Easy.flatten

include d R hp hv guard H n y B l t f h
/-- arbitrary rectangular all-bit tensor pair plus last short. valid m=0. -/
theorem circled (m0 : ∀ i,m i≤K i)
    (x : (i:I)→block_s p v (fun i=>e i*K i+m i) i→T i→Grain (w i)) :
    let P := spec p v (fun i=>e i*K i+m i)
    Breeze (feeK K e) r (fun i=>(P i).count) U
      (together r.header (orchid P s w x))
      (orchid P s w (spring p v (fun i=>e i*K i+m i) w normal x)) := by
  let E := temp K e
  let Q i := E i+m i
  let P := spec p v Q
  let t0 i := forms (p i) (v i) (E i) (m i)
  let Z i := heal (p i) (v i) (E i) (m i)
  let A i := fixA (p i) (v i) (E i) (m i)
  let D i := fixB (p i) (v i) (E i) (m i)
  let F0 := orchid t0 s w
  let σ (i:I) := x i ∘ (Z i).cast
  let p' (i:I) := p i++Adic.field 2 (E i)
  let v' (i:I) := Adic.field 2 (m i)++v i
  have guard' i n (e : n∈p' i ++ v' i) : n≤Net.Shuttle.base := by
    have q₀ : ∀ k,n∈Adic.field 2 k→n≤Net.Shuttle.base := by
      intro k
      induction k with
      | zero => simp [Adic.field]
      | succ k ih =>
        intro h
        rcases List.mem_cons.mp h with w|w
        · subst n; exact Net.Shuttle.base_large.le
        exact ih w
    unfold p' v' at e
    simp only [List.mem_append] at e
    rcases e with (w|w)|(w|w)
    · apply guard i; simp [w]
    · exact q₀ _ w
    · exact q₀ _ w
    apply guard i; simp [w]
  have yp : Told r p' := hp.append (Told.carrier (by decide) _ (mulH K e H n))
  have yv : Told r v' := (Told.carrier (q:=2) (by decide) _ B).append hv
  let u (i:I) := σ i ∘ (A i).cast.symm
  have Δ := grouped_r d R p v' K e w U s hp yv
    (fun i a h=> guard' i a (by unfold p'; simp at h ⊢; tauto)) H n y l t f h normal u
  let M i := specM normal (w i)
  let X' i := runOn (doseA (p:=p i) (t:=v i) (n:=E i) (m:=m i) (M i)) (σ i)
  let N i := (P i).count
  have eq (i) : (t0 i).count=N i := (Z i).cost
  have σ₁ : Breeze (feeK K e) r N U (together r.header (F0 σ)) (F0 X') := by
    change Breeze (feeK K e) r (fun i=>(spec p v' E i).count) U _ _ at Δ
    have q₁ (i) : (spec p v' E i).count=N i := (A i).cost.symm.trans (eq _)
    unfold smooth orchid cloth stackRun at Δ; simp_rw [q₁] at Δ
    change Breeze _ _ _ _ (together r.header (fun i=> stripe (spec p v' E i) _)) (fun i=> stripe (spec p v' E i) _) at Δ
    simp_rw [show ∀ i f,stripe (spec p v' E i) f=stripe (t0 i) (f ∘ (A i).cast) from fun i f=> (A i).packet _] at Δ
    unfold u at Δ
    simp only [Function.comp_def,Equiv.symm_apply_apply] at Δ
    exact Δ
  let X₂ (i:I) := X' i ∘ (D i).cast.symm
  let e₁ := fun (_:I)=> 1
  have σ₂ : Breeze (feeK m e₁) r N U (together r.header (F0 X'))
      (F0 (fun i=> runOn (doseB (M i)) (X' i))) := by
    have U :=
      fun (x : (i:I)→block_s p' v (temp m e₁) i→T i→Grain (w i)) =>
      grouped_r d R p' v m e₁ w U s yp hv
        (fun i a h=> guard' i a (by unfold v'; simp at h ⊢; tauto))
        B (Regime.fixed _) y (fun _=> le_rfl) t (fun i=>kick (m i)) (fun _=>by dsimp only [e₁]; omega)
        normal x
    rw [show temp m e₁=m by funext i; unfold temp e₁; omega] at U
    specialize U X₂
    unfold smooth orchid cloth stackRun at U
    have e₂ i : (spec p' v m i).count=N i := (D i).cost.symm.trans (eq _)
    simp_rw [e₂] at U
    simp_rw [show ∀ i f,stripe (spec p' v m i) f=stripe (t0 i) (f ∘ (D i).cast) from fun i f=> (D i).packet _] at U
    unfold X₂ at U; simp only [Function.comp_def,Equiv.symm_apply_apply] at U
    exact U
  have σ₃ i : feeK m e₁ i ≤ feeK K e i := by
    unfold feeK expense
    have o0 : (m i:ℝ)≤K i := by exact_mod_cast m0 i
    gcongr
    · exact Motif.sigma_range.1.le
    · exact l i
  have S0 :=
    Adic.terminal (p:=2) (r:=r) (by decide) E (mulH K e H n)
  have v₀ : Station r t0 := hp.station.product ((S0.product (Adic.terminal (by decide) m B)).product hv.station)
  have UQ := Drive.fetch (p:=F0 σ) (l:=U) v₀.1 (shelter _ _ _ _ v₀ t)
  change Drive r (fun i=>(t0 i).count) _ _ _ at UQ
  simp_rw [eq] at UQ
  have U0 := Spindle.Breeze.pipe σ₁ (σ₂.raise σ₃) UQ
  have cov (z) :
      orchid P s w z= F0 (fun i=>z i ∘ (Z i).cast) := by
    funext i; exact (Z i).packet _
  dsimp only
  change Breeze _ _ N _ _ _
  erw [cov,cov]
  have V : (fun i=> runOn (doseB (M i)) (X' i)) =
      (fun i=> spring p v Q w normal x i ∘ (Z i).cast) := by
    funext i v u
    exact (medication (M i) (fun a=> x i a u) v).symm
  erw [← V]; exact U0
end
end Earth

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Produce
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Curtain
variable {L:ℕ} (g: Fin L→ Fin L) (e : ∀ x,g (g x)=x)

open Net Net.Walsh
include e
theorem produces (x:Fin L) :
    Pin.pos (coal g e) x=g x := by
  obtain ⟨x,rfl⟩ := (coal g e).surjective x
  rcases x with x|⟨i,v⟩
  · exact (Pin.still ..).trans (here_f g x)
  rcases bit_value v with u|u <;> subst v <;> rw [Pin.spill]
  · rw [zero_add]; exact (rb ..).trans (congrArg g (rs g i).symm)
  rw [show (1:B)+1=0 by decide]
  change rolled g (.inr (i,0))=g (rolled g (.inr (i,1)))
  rw [rb,rs,e]

open Code Code.Iter
end Curtain

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Flux
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Dusk.halve _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Curtain.Pin
open Net.Walsh Net.Tensor Finset Matrix
variable {J F U R:Type} [Fintype J] [DecidableEq J] [Fintype F] [Fintype U]
variable [CommRing R] (c : Quarter R)
variable (p : Pin J F U)

theorem dull [DecidableEq F] [DecidableEq U] :
    gloss (F:=F) (U:=U) c * G c p = 1 := by
  rw [gloss,gauss_lace]
  rw [show c.streak false^Fintype.card F *
    c.half^Fintype.card U *
    ((1+c.i)^Fintype.card F * (2:R)^Fintype.card U)=
    (c.streak false^Fintype.card F * (1+c.i)^Fintype.card F) *
    ((2:R)^Fintype.card U * c.half^Fintype.card U) from by ring,← mul_pow,← mul_pow,c.twice'',slake]
  simp
end Curtain.Pin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Reflection
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Curtain
open Code Dusk Loom Earth Strip Strip.Dims Strip.Optic Pin
open Adic Net Net.Tensor Net.Walsh Phase Packed Haze
open Matrix Finset

noncomputable section
section math
variable {L w f u : ℕ} (q : Attach L f u) {p b:Tape}

noncomputable abbrev Φ (b₁ : Bool) (x : Base p b (Block 2 L)→Grain w) :=
  operate (locker p b L) (allMat (specM b₁ w) L) (face q x)

theorem simple (x : Base p b (Block 2 L)→Grain w) :
    face q x= operate (locker p b _) (diagonal (Pin.D (gaunt w) q)) x :=
  funext fun a=> (Optic.diag (locker p b L) (Pin.D (gaunt w) q) x a).symm

theorem shrine {J D U Y K R : Type} [DecidableEq J] [Fintype J]
    [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U]
    [CommRing R]
    (P₁ : IntegerMultiplication.Curtain.Pin J D U) (c : Quarter R) (o : Lens Y (Addr J) K)
    (x : Y→R) (a : Y) :
    Pin.gloss (F:=D) (U:=U) c *
      operate o (Pin.charm c P₁) (operate o (Pin.charm c P₁)
      (operate o (Pin.bar c P₁) x)) a = x (o.symm (Pin.ret P₁ (o a).1,(o a).2)) := by
  let t := Pin.charm c P₁
  let s := Pin.bar c P₁
  let v := Pin.ret P₁ (o a).1
  let h := Pin.gloss (F:=D) (U:=U) c
  change h*(operate o t (operate o t (operate o s x)) a) = _
  simp only [Optic.dot]
  rw [← mul_assoc]
  change h*(∑ i, (t*t*s) (o a).1 i * x (o.symm (i,(o a).2))) = _
  unfold t s; simp_rw [Pin.f3]
  have ap (i j : Addr J) (k y : R) :
      (if i=j then k else 0)*y = if i=j then k*y else 0 := by split <;> simp
  simp only [ap,Finset.sum_ite_eq,Finset.mem_univ,ite_true, if_true]
  change h*(Pin.G c P₁*x _)=x _
  rw [← mul_assoc,Pin.dull,one_mul]

theorem mainR (x : Base p b (Block 2 L)→Grain w) (a) :
    gloss (F:=Fin f) (U:=Fin u) (gaunt w) * (Φ q false (Φ q false (Φ q true x)) a) = x (rebound q a) := by
  let c := gaunt w
  let o := locker p b L
  have e (y) : operate o (charm c q) y=Φ q false y := by
    unfold charm Φ
    rw [simple]
    exact (Optic.dot o _ _ _).symm
  have g (y) : operate o (Pin.bar c q) y=Φ q true y := by
    unfold Pin.bar Φ
    rw [simple]
    exact (Optic.dot o _ _ _).symm
  rw [← e,← e,← g]
  exact shrine q c o x a
end math

variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W] (d : Guild J W L Motif.sigma) (R : Series W)
variable {r : Regime I} (p v : I→Tape) (K e m w U f z : I→ℕ) {T:I→ Type} (s : (i:I)→Series (T i))
variable (hp : Told r p) (hv : Told r v) (guard : ∀i a,a∈p i++v i→a≤Net.Shuttle.base)
variable (H : r.Has (tally ∘ K)) (n : r.Has (tally ∘ e)) (B : r.Has (tally ∘ m)) (y : r.Has (tally ∘ w))
variable (l : ∀i,1≤e i) (m0 : ∀i,m i≤K i)
variable (t : ∀ i,(s i).count*(w i+1)≤U i) (a₀ : ∀i,safe (e i) (K i)) (h : ∀i,e i≤w i+1)
variable (j : (i:I)→Attach (V K e m i) (f i) (z i))
variable (P0 : r.Has fun i=> report (j i)) (b₀ : ∀ i,f i≤w i+1)
variable (b₁ : ∀ i,z i≤w i+1)
variable (x : (i:I)→block_s p v (V K e m) i→T i→Grain (w i))

include d R hp hv guard H n B y l m0 t a₀ h P0 b₀ b₁
/-- simultaneous disjoint swaps, including bit rev of all fields -/
theorem invol :
    let N i := (spec p v (V K e m) i).count
    Breeze (feeK K e) r N U (together r.header (smooth p v _ w s x))
      (smooth p v _ w s (fun i=> x i ∘ rebound (j i))) := by
  let F i := spec p v (V K e m) i
  let N i := (F i).count
  let T0 := smooth p v (V K e m) w s
  let c := feeK K e
  have σ b (x) : Breeze c r N U (together r.header (T0 x))
      (T0 (spring p v (V K e m) w b x)) :=
    circled d R p v K e m w U s hp hv guard H n B y l t a₀ h b m0 x
  have a : ∀ i,1 ≤ c i := (σ true x).1
  have pipe := jig _ f z j (sendV n H B) P0 p v hp hv
  have E (x) := shelter F s w x pipe.valid t
  have e₁ (x) := Drive.fetch (p:=T0 x) (l:=U) pipe.valid.1 (E _)
  let A0 (x : (i:I)→ block_s p v (V K e m) i→T i→Grain (w i)) := fun i=> runOn (face (j i)) (x i)
  have ρ (x) : Breeze c r N U (together r.header (T0 x)) (T0 (A0 x)) :=
    Breeze.launch (forth F s x _ pipe t) a
  let I0 b x := spring p v _ w b (A0 x)
  have Z (b) (x) := Spindle.Breeze.pipe (ρ x) (σ b (A0 x)) (e₁ x)
  let k i := Pin.gloss (F:=Fin (f i)) (U:=Fin (z i)) (gaunt (w i))
  let A (x : (i:I)→ block_s p v (V K e m) i→ T i→Grain (w i)) := fun i a t=> k i * x i a t
  have μ (x) : Breeze c r N U (together r.header (T0 x)) (T0 (A x)) := by
    let ship := fun (x : Report)=> (ruler x.1,ruler x.2)
    have χ := P0.ez (f:=ship) (by unfold ship; fun_prop)
    have m₁ (i:I) : size (ship (report (j i))) ≤ 10*(w i+1) := by
      dsimp only [ship]
      rw [size_prod,size_tally,size_tally,ruler_length,ruler_length]
      simp only [report,List.length_ofFn]
      have d := b₀ i; have D:=b₁ i
      omega
    have q := equip (w:=fun i=>w i+1) F s (fun i=> ship (report (j i))) (fun i a t=>Dusk.mark (x i a t))
      χ pipe.valid ⟨10,m₁⟩ t (Drive.self pipe.valid.1 (E x)) (e₁ x)
      freed free_easy ([],[]) ([],[])
    have t₁ i : f i/2 ≤ w i+1 := (Nat.div_le_self ..).trans (b₀ i)
    unfold ship at q
    simp_rw [delivered _ _ (t₁ _) (b₁ _)] at q
    exact Breeze.launch q a
  have Ψ : Breeze c r N U (together r.header (T0 x)) (T0 (A (I0 false (I0 false (I0 true x))))) :=
    Spindle.Breeze.pipe (Z true x) (Spindle.Breeze.pipe (Z false _) (Spindle.Breeze.pipe (Z false _) (μ _) (e₁ _)) (e₁ _)) (e₁ _)
  have χ : A (I0 false (I0 false (I0 true x)))=fun i=> x i ∘ rebound (j i) := by
    funext i a t
    exact mainR (j i) (fun a=> x i a t) _
  rw [χ] at Ψ; exact Ψ

end
end Curtain

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Freedom
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Curtain
open Code Dusk Loom Earth Strip Strip.Dims Adic Net Net.Tensor Net.Walsh Phase Packed Haze
open Matrix
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W] (d : Guild J W L Motif.sigma) (R : Series W)
variable {r : Regime I} (p v : I→Tape) (K e m w U : I→ℕ) {T:I→ Type} (s : (i:I)→Series (T i))
variable (hp : Told r p) (hv : Told r v) (guard : ∀i a,a∈p i++v i→a≤Net.Shuttle.base)
variable (H : r.Has (tally ∘ K)) (n : r.Has (tally ∘ e)) (B : r.Has (tally ∘ m)) (y : r.Has (tally ∘ w))
variable (l : ∀i,1≤e i) (m0 : ∀i,m i≤K i)
variable (t : ∀ i,(s i).count*(w i+1)≤U i) (a₀ : ∀i,safe (e i) (K i)) (h : ∀i,e i≤w i+1)
noncomputable section

variable (π : (i:I) → Equiv.Perm (Fin (V K e m i)))
variable (hπ : r.Has (fun i=> paint (π i)))
variable (hw : ∀ i,V K e m i≤w i+1)
include d R hp hv guard H n B y l m0 t a₀ h hπ hw
theorem effect (x : (i:I)→block_s p v (V K e m) i→T i→Grain (w i)) :
    let N i := (spec p v (V K e m) i).count
    Breeze (feeK K e) r N U (together r.header (smooth p v _ w s x))
      (smooth p v _ w s (fun i=> x i ∘ induce (π i))) := by
  let q i b := flood (π i) b
  have f i x := (prize (π i) x).2
  have α (i b x) : q i b (q i b x)=x := by
    cases b
    · exact frozen (π i) _ (f i) _
    exact shaped (π i) _ (f i) _
  let Q i b := coal (q i b) (α i b)
  have θ b : r.Has (fun i=>report (Q i b)) := by
    have e := hπ.thenDo ((poly_mot b).compose poly_run)
    simp_rw [paintedR] at e
    convert e using 1
    all_goals try with_reducible_and_instances rfl
    funext i; exact (bill_s (q i b) (α i b)).symm
  have σ b x := invol d R p v K e m w U (fun i=>run (q i b) true) (fun i=>run (q i b) false)
    s hp hv guard H n B y l m0 t a₀ h (fun i=>Q i b) (θ b)
    (fun i=>(noMore (q i b) _).trans (hw i)) (fun i=>(noMore (q i b) _).trans (hw i)) x
  let P i := rebound (Q i false) (P:=p i) (T:=v i)
  let x₁ (i:I) := x i ∘ P i
  have u : r.Has (tally ∘ V K e m) := by
    let z := fun (x:Roll)=>ruler x
    have χ := hπ.ez (f:=z) (by unfold z; fun_prop)
    have e i : z (paint (π i))=tally (V K e m i) := by simp [z,paint,ruler,tally]
    simpa only [Function.comp_def,e] using χ
  have χ := jig (V K e m) _ _ (fun i=>Q i false) u (θ _) p v hp hv
  have E := Drive.fetch χ.valid.1 (shelter _ s w x χ.valid t)
  have δ := Spindle.Breeze.pipe (σ false x) (σ true x₁) E
  let F i := rebound (Q i true) (P:=p i) (T:=v i)
  change Breeze _ _ _ _ _ (smooth p v _ _ _ (fun i=> x₁ i ∘ F i)) at δ
  suffices e : (fun i=> x₁ i ∘ F i) = fun i=> x i ∘ induce (π i) by rw [e] at δ; exact δ
  funext i g
  change x i (P i (F i g))= x i (induce (π i) g)
  apply congrArg
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change (layBit _).symm (Pin.ret (Q i false) (layBit _ ((layBit _).symm (Pin.ret (Q i true) (layBit _ g.2.1)))))=_
  rw [Equiv.apply_symm_apply]
  apply congrArg ((layBit _).symm)
  funext k
  change ((layBit _ g.2.1) (Pin.pos (Q i true) (Pin.pos (Q i false) k)))=_
  rw [produces,produces]
  change layBit _ g.2.1 (iron _ _ (ice _ _ k))=_
  rw [crossed (π i) _ (f i)]
  rfl
end
end Curtain

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Gather
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Code Strip Dims Adic Packed Net Net.Walsh Earth IntegerMultiplication.Fourier Staff Loom Axon
open Matrix Finset
variable (f g k m : ℕ)
noncomputable section

noncomputable abbrev rowS : Adopt (rowT f g k m) (line 2 (Len f g k m)) :=
  atoms f _
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Swap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Code Strip Dims Adic Packed Net Net.Walsh Earth IntegerMultiplication.Fourier Staff Loom Axon Curtain Phase Dusk
open Matrix Finset

noncomputable section
-- package parameters for effect
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W] (d : Guild J W L Motif.sigma) (R₁ : Series W)
variable {r : Regime I} (p t : I→Tape) (N K e m w : I→ℕ)
variable (h : ArrayCards r p t w) (s : Slice r N K e m w)
variable {A : I→Type} (z : (i:I)→ Series (A i))
variable (U : I→ℕ) (u : ∀ i,(z i).count*(w i+1)≤U i)
include d R₁ h s u
theorem ripple
    (π : (i:I)→Equiv.Perm (Fin (N i))) (H : r.Has fun i=>Curtain.paint (π i))
    (x : (i:I)→block_s p t N i→A i→Grain (w i)) :
    Breeze (feeK K e) r (fun i=>(spec p t N i).count) U
      (together r.header (smooth p t _ w z x))
      (smooth p t _ w z fun i=> x i ∘ induce (π i)) := by
  obtain ⟨P,T,B,y⟩ := h
  obtain ⟨q,c,b,rfl,v,C,H',L',h⟩ := s
  exact Curtain.effect d R₁ p t K e m w U z P T B q c b y v C u H' L' π H h x
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Inlet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Code Strip Dims Strip.Optic Adic Packed Net Net.Tensor Net.Walsh Phase Haze Staff Loom Axon Earth
open Dusk
open Matrix Finset
noncomputable section
variable {A Z R:Type} {p t:Tape} {s:Series A} {L f k : ℕ}
variable [CommRing R]
noncomputable abbrev member (i:Fin k) := spray (P:=p) (V:=t) i f
theorem spray_reads (i:Fin k) (x : Base p t (Deck f k)) (u:Fin f) :
    (member (p:=p) (t:=t) (f:=f) i x).1 u=layBit _ (x.2.1 u) i := by
  let H := connector p t f i
  obtain ⟨x,rfl⟩ := H.cast.surjective x
  change (target p t _ _ (Fin f) (H.cast.symm (H.cast x))).1 u=_
  rw [Equiv.symm_apply_apply,show H.cast x = _ from contract i x]
  exact (step_q i (x.2.1 u)).symm

end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Drive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Strip Dims Loom Adic Code Net Net.Walsh Haze Earth Phase Packed Axon Staff Dusk
variable {I J W A : Type} [Fintype J] [DecidableEq J] [Fintype W] (d : Guild J W A Motif.sigma) (R₁ : Series W)
variable (p t : I→Tape) (f g j y w U : I→ℕ) {T:I→Type} (z:(i:I)→Series (T i)) {r:Regime I}
variable (h : ArrayCards r p t w)
variable (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
variable (u:∀ i,(z i).count*(w i+1)≤U i)
variable (s:∀ i,Phase.safe (f i) (j i)) (q:∀ i,Phase.safe (f i) (y i)) (m:∀ i,f i≤w i+1)
variable (hn:∀ i,1≤f i)
variable (x : (i:I)→ residue p t f g j y i→T i→Grain (w i))
noncomputable section
noncomputable abbrev rain := orchid (zone p t f g j y) z w fun i=> x i ∘ browser
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Plain
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Strip Dims Loom Adic Code Net Net.Walsh Haze Earth Phase Packed Axon Staff Dusk
variable {I J W A : Type} [Fintype J] [DecidableEq J] [Fintype W] (dl : Guild J W A Motif.sigma) (R₁ : Series W)
variable (p t : I→Tape) (f g j y w U : I→ℕ) {T:I→Type} (z:(i:I)→Series (T i)) {r:Regime I}
variable (h : ArrayCards r p t w)
variable (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
variable (u:∀ i,(z i).count*(w i+1)≤U i)
variable (s:∀ i,Phase.safe (f i) (j i)) (q:∀ i,Phase.safe (f i) (y i)) (m:∀ i,f i≤w i+1)
variable (hn:∀ i,1≤f i)
variable (x : (i:I)→ residue p t f g j y i→T i→Grain (w i))
noncomputable section
include h F G J₁ Y
theorem placeR : Station r (zone p t f g j y) := by
  let e := realizes_n F G J₁ Y
  have A := h.prefix_.station.product ((Adic.terminal (p:=2) (by decide) _ e).product h.trail.station)
  unfold Station zone at *
  simp_rw [show ∀i:I,(Phase.order (p i) (t i) (colT (f i) (g i) (j i) (y i))).count= (spec p t (norm f g j y) i).count from fun i=> (vS p t f g j y i).cost]
  exact A

omit h F G J₁ Y
variable {k v n:ℕ}

variable (a:(i:I)→Fin (Ht (g i) (j i) (y i))) (b:Realizes r (fun i=> (a i).val))
noncomputable abbrev stairs i := expense (fun i=> j i+y i) f i

end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Pulse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Strip Dims Loom Adic Code Net Net.Walsh Haze Earth Phase Packed Axon Staff Dusk Bits
variable {I J W A X: Type} [Codec X] (d₀:X) [Fintype J] [DecidableEq J] [Fintype W] (dl : Guild J W A Motif.sigma) (R₁ : Series W)
variable (p t : I→Tape) (f g j y w U : I→ℕ) {T:I→Type} (z:(i:I)→Series (T i)) {r:Regime I}
variable (h : ArrayCards r p t w)
variable (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
variable (u:∀ i,((z i).count+1)*(w i+1)≤U i)
variable (s:∀ i,Phase.safe (f i) (j i)) (q:∀ i,Phase.safe (f i) (y i)) (m:∀ i,f i≤w i+1)
variable (hn:∀ i,1≤f i)
variable (x : (i:I)→ residue p t f g j y i→T i→Grain (w i))
variable (a:(i:I)→Fin (Ht (g i) (j i) (y i))) (b:Realizes r (fun i=> (a i).val))
variable (o : (i:I)→Fin (f i)→Word) (O:r.Has (fun i=>List.ofFn (o i)))
variable (g₁ : I→ℝ) (X₀ : I→ Ask.Tab (X:=X)) (A₀:I→Dusk.Pair× X→Dusk.Pair) (Y₀ : I→ℕ→X) (L:(i:I)→ Grain (w i) × X→ Grain (w i))
-- requirements
variable (lv : ∀ i,1≤g₁ i)

-- note consumes allows program depending on i runtime but NO header w, A₀ algorithm must rely on mark & kernel alignment or include precision/scale as part of factor via X, e.g. Y₀ i b carries table width t₁ and common tags. output.
variable (d : Register g j y w U X₀ A₀ Y₀ L g₁)
-- tasks estimates. Input r.h × (bank × rain).
noncomputable section
noncomputable abbrev forecast i := stairs f j y i + g₁ i
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Epos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Strip Dims Loom Adic Code Net Net.Walsh Haze Earth Phase Packed Axon Staff Dusk Bits
variable {I J W A X: Type} [Codec X] (d₀:X) [Fintype J] [DecidableEq J] [Fintype W] (dl : Guild J W A Motif.sigma) (R₁ : Series W)
variable (p t : I→Tape) (f g j y w U : I→ℕ) {T:I→Type} (z:(i:I)→Series (T i)) {r:Regime I}
variable (h : ArrayCards r p t w)
variable (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
variable (u:∀ i,((z i).count+1)*(w i+1)≤U i)
variable (s:∀ i,Phase.safe (f i) (j i)) (q:∀ i,Phase.safe (f i) (y i)) (m:∀ i,f i≤w i+1)
variable (hn:∀ i,1≤f i)
variable (o : (i:I)→Fin (f i)→Word) (O:r.Has (fun i=>List.ofFn (o i)))
variable (g₁ : I→ℝ) (X₀ : I→ Ask.Tab (X:=X)) (A₀:I→Dusk.Pair× X→Dusk.Pair) (Y₀ : I→ℕ→X) (L:(i:I)→ Grain (w i) × X→ Grain (w i))
variable (lv : ∀ i,1≤g₁ i)
variable (d : Register g j y w U X₀ A₀ Y₀ L g₁)

noncomputable section
noncomputable def drift (i:I) (k:Fin (altitude g j y i)) (x : Datum p t f g j y w i (T:=T)) : Datum p t f g j y w i (T:=T) :=
    runOn (fun (x:residue p t f g j y i→ Grain (w i)) a=> L i (Hook.logic (b:=k) Walsh.F x a,Y₀ i (θ k (Bits.value ∘ (o i)) a.2 % 2^(altitude g j y i)))) x -- define by direct
noncomputable def gesture (i:I) (x : Datum p t f g j y w i (T:=T)) :=
  (layers (altitude g j y i)).foldl (fun a k=> drift p t f g j y w o Y₀ L i k a) x

include d h F G J₁ Y u
theorem Kit :
    Alive (r.pull (Sigma.fst (β:=Datum p t f g j y w (T:=T)))) (listB p t f g j y ∘ Sigma.fst) (U ∘ Sigma.fst)
      (fun i=> present p t f g j y w z X₀ i.1 i.2) := by
  obtain ⟨B,b⟩ := d.volume
  let H := T
  let Z := Dial.States (Datum p t f g j y w (T:=H))
  let atZ := Sigma.fst (β:=Datum p t f g j y w (T:=H))
  let u0 := listB p t f g j y
  have q : ∀ i,1 ≤ u0 i := (placeR p t f g j y w h F G J₁ Y).1
  have s : Station (r.pull atZ) (fun i=>zone p t f g j y i.1) := by
    obtain ⟨k,u'⟩ := placeR p t f g j y w h F G J₁ Y
    exact ⟨fun i=> k i.1,u'.pull atZ⟩
  let k₁ (i:Z) := (send (X₀ i.1))
  have o₁ : Alive (r.pull atZ) (u0 ∘ atZ) (U ∘ atZ) k₁ :=
    (table_alive U X₀ (r:=r) ⟨B,b⟩ u0 q).pull atZ
  exact Rip.alivePair o₁ (shelter (fun i=>zone p t f g j y i.1) (fun i:Z=> z i.1) _ (fun i=> i.2 ∘ browser) s (fun i=> le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) (u i.1))) -- n mul

include d₀ dl R₁ O lv s q m hn
-- reverse schedule parameter
noncomputable def down' (i:I) (k : Fin (altitude g j y i)) := drift p t f g j y w o Y₀ L (T:=T) i (Fin.rev k)
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Frequency
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Strip Dims Loom Adic Code Net Net.Walsh Haze Earth Phase Packed Axon Staff Dusk Bits
noncomputable section
variable {f k:ℕ}
variable {I J W A X: Type} [Codec X] (d₀:X) [Fintype J] [DecidableEq J] [Fintype W] (dl : Guild J W A Motif.sigma) (R₁ : Series W)
variable (p t : I→Tape) (f g j y w U : I→ℕ) {T:I→Type} (z:(i:I)→Series (T i)) {r:Regime I}
variable (h : ArrayCards r p t w)
variable (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
variable (u:∀ i,((z i).count+1)*(w i+1)≤U i)
variable (K e m : I→ℕ) (data_ : Slice r (norm f g j y) K e m w)

include F G J₁ Y
include h dl R₁ u data_
noncomputable abbrev crate (x : (i:I)→ residue p t f g j y i→T i→Grain (w i)) :=
  orchid (feild p t f g j y) z w fun i=> x i ∘ rowL p t f g j y i

end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Test
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Strip Dims Loom Adic Code Net Net.Walsh Haze Earth Phase Packed Axon Staff Dusk Bits
noncomputable section
variable {I J W A X: Type} [Codec X] (d₀:X) [Fintype J] [DecidableEq J] [Fintype W] (dl : Guild J W A Motif.sigma) (R₁ : Series W)
variable (p t : I→Tape) (f g j y w U : I→ℕ) {T:I→Type} (z:(i:I)→Series (T i)) {r:Regime I}
variable (h : ArrayCards r p t w)
variable (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
variable (u:∀ i,((z i).count+1)*(w i+1)≤U i)
variable (s:∀ i,Phase.safe (f i) (j i)) (q:∀ i,Phase.safe (f i) (y i)) (m:∀ i,f i≤w i+1)
variable (hn:∀ i,1≤f i)
variable (o : (i:I)→Fin (f i)→Word) (O:r.Has (fun i=>List.ofFn (o i)))
variable (g₁ : I→ℝ) (X₀ : I→ Ask.Tab (X:=X)) (A₀:I→Dusk.Pair× X→Dusk.Pair) (Y₀ : I→ℕ→X) (L:(i:I)→ Grain (w i) × X→ Grain (w i))
variable (lv : ∀ i,1≤g₁ i)
variable (d : Register g j y w U X₀ A₀ Y₀ L g₁)
variable (K e m₁ : I→ℕ) (data_ : Slice r (norm f g j y) K e m₁ w)
-- stable row -> col stages -> stable row at natural frequencies
noncomputable abbrev cost_ i :=
  feeK K e i + forecast f j y g₁ i*((altitude g j y i:ℝ)+1)
noncomputable def complete_ (i:I) :=
  reverseR p t f g j y w i ∘ gesture p t f g j y w o Y₀ L (T:=T) i
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Stage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Strip Dims Loom Adic Code Net Net.Walsh Haze Earth Phase Packed Axon Staff Dusk Bits Hook
noncomputable section
variable {I J W A : Type} [Fintype J] [DecidableEq J] [Fintype W] (dl : Guild J W A Motif.sigma) (R₁ : Series W)
variable (p t : I→Tape) (f g j y w U frac : I→ℕ) {T:I→Type} (z:(i:I)→Series (T i)) {r:Regime I}
variable (h : ArrayCards r p t w)
variable (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
variable (u:∀ i,((z i).count+1)*(w i+1)≤U i)
variable (s:∀ i,Phase.safe (f i) (j i)) (q:∀ i,Phase.safe (f i) (y i)) (m:∀ i,f i≤w i+1)
variable (hn:∀ i,1≤f i)
variable (o : (i:I)→Fin (f i)→Word) (O:r.Has (fun i=>List.ofFn (o i)))
variable (K e m₁ : I→ℕ) (data_ : Hook.Slice r (Hook.norm f g j y) K e m₁ w)
variable (b : (i:I)→ ℕ→Grain (w i))
noncomputable abbrev call (i:I) := telex (frac i) (altitude g j y i) (b i)
variable (ha : ∀i,frac i≤w i+1)
    (hr : ∀i,altitude g j y i≤w i+1)
    (ho : ∀i,(2^altitude g j y i) * (w i+1) ≤ U i)
include ha hr ho
-- canonical multiplication driver gift + analytic
noncomputable abbrev mercy i := Hook.cost_ f g j y (fun i=> (Grid.tax (w i):ℝ)) K e i
end
end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Shape
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.numeralP _root_.OAI.Computability.IntegerMultiplication.Halo.numeralR
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param
open Filter

theorem load_dom (c : ℕ) :
    Large fun n=> wall n^c ≤ load n := by
  filter_upwards [dim_grows.eventually (eventually_ge_atTop (2*(c+2))),span_large] with n hn v
  unfold wall load; rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  let d:=lanes n
  have h : 2≤ d := by dsimp [d]; omega
  have hm : 2 ≤ d^30 := (le_trans h (by exact Nat.le_self_pow (by decide) _))
  have t := split_lo n
  change d*_ < _+d at t
  have i := Nat.mul_le_mul_right (span_ n) hn
  change _ ≤ d*_ at i
  change d^30≤_ at v
  nlinarith [Nat.mul_le_mul_left d (by omega: 2 ≤ span_ n)]

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Saves
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Two runtime scales budget, wall. Any polynomial in wall negligible vs n, and
any polynomial in budget negligible vs room. Even factorials of lanes slushed. -/
namespace Param
open Filter

theorem room_grows : Tendsto room atTop atTop := by
  refine tendsto_atTop.2 fun b=>?_
  filter_upwards [budget_grows.eventually (eventually_ge_atTop b),room_hold 1] with n h z
  simpa only [pow_one] using h.trans (by simpa only [pow_one] using z : budget n≤ room n)
theorem wall_grows : Tendsto wall atTop atTop :=
  limitAbove room_le room_grows

theorem loads (c k : ℕ) :
    Large fun n=> c*(wall n+1)^k ≤ load n := by
  filter_upwards [wall_grows.eventually (eventually_ge_atTop (max 1 (c*2^k))),load_dom (k+1)]
    with n h z
  have w : 1≤wall n := by omega
  have hh : c*2^k ≤ wall n := by omega
  refine le_trans ?_ z
  rw [pow_succ]
  have v := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (show wall n+1≤2*wall n by omega) k)
  rw [mul_pow] at v
  nlinarith [Nat.mul_le_mul_left (wall n^k) hh]

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Cut
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param
open Filter

theorem batch :
    Large fun n=> chunk n ≤ span_ n ∧ batches n*chunk n +border n = span_ n := by
  filter_upwards [span_large] with n h
  have t : chunk n ≤ span_ n := (chunk_l n).trans
    ((by exact Nat.le_self_pow (by decide) _ : lanes n ≤ lanes n^30).trans h)
  refine ⟨t,?_⟩
  let K := chunk n
  let x := span_ n
  have e : 1*K ≤ x := by simpa [K,x]
  have a : 1≤ x/K := (Nat.le_div_iff_mul_le (chunk_pos n)).2 e
  have b : x/K-1+1=x/K := by omega
  change (x/K-1)*K+(K+x%K)=x
  have v := Nat.div_add_mod x K
  rw [mul_comm K] at v
  calc
    _ = (x/K-1+1)*K+x%K := by ring
    _ = _ := b ▸ v

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Costs
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param
open Net Real
/- Normalize analytic costs against d^32sigma' with lots of slack. -/
noncomputable section
theorem ranger n (c : ℕ) (v : (c:ℝ)≤32*alpha) :
    (lanes n:ℝ)^c ≤ fund n := by
  rw [← Real.rpow_natCast]; exact under _ _ v

-- one column advance stages
theorem heightFare (n):
    ((chunk n+border n:ℝ)+1)*((scouts n+1:ℕ):ℝ)^Motif.sigma *
      ((span_ n:ℝ)+1) ≤ 16*fund n := by
  let d:ℝ:=lanes n
  have h : 1≤d := man n
  have w : (chunk n:ℝ)+border n+1 ≤ 4*d^tiny := by
    have x : (border n:ℝ) ≤ 2*chunk n := by exact_mod_cast (border_v n).2
    have y : 1 ≤ (chunk n:ℝ) := by exact_mod_cast chunk_pos n
    linarith [show (chunk n:ℝ) ≤ d^tiny from chunkCost _]
  have s : ((scouts n+1:ℕ):ℝ)^Motif.sigma ≤ 2*d^Motif.sigma := by
    have x : scouts n ≤ lanes n := Nat.sub_le _ _
    have y : (scouts n:ℝ) ≤ d := by unfold d; exact_mod_cast x
    apply sigma_step h (by positivity); push_cast <;> linarith
  have v : (span_ n:ℝ)+1≤2*d^(31:ℕ) := by unfold d; exact_mod_cast spanThrifty n
  calc
    _ ≤ 4*d^tiny*(2*d^Motif.sigma)*(2*d^(31:ℕ)) := by gcongr
    _ = 16*d^(tiny+Motif.sigma+31) := by
      have t : (d^(31:ℝ))=d^(31:ℕ) := by simpa only [Nat.cast_ofNat] using (Real.rpow_natCast d 31)
      rw [Real.rpow_add (by linarith : 0<d),Real.rpow_add (by linarith : 0<d),t]; ring
    _ ≤ _ := by gcongr; exact under _ _ allow.2.1

end
end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Wage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param
open Net Real

theorem taxFund (c:ℕ) :
    ∃ k : ℕ,∀ n a, a≤ c*(budget n+1) →
      (Grid.tax a:ℝ) * ((span_ n:ℝ)+1) ≤ k * fund n := by
  obtain ⟨k,e⟩:= relativeTax c
  refine ⟨k*2,fun n a h=>?_⟩
  let d:= (lanes n:ℝ)
  have w : (span_ n:ℝ)+1≤2*d^(31:ℕ) := by unfold d; exact_mod_cast spanThrifty n
  have i := e n a h
  calc
    _ ≤ k*d^((9:ℝ)/10)*(2*d^(31:ℕ)) := by gcongr
    _ = (k*2:ℕ)*d^(31+(9:ℝ)/10) := by
      have H : (d^(31:ℝ))=d^(31:ℕ) := by simpa only [Nat.cast_ofNat] using Real.rpow_natCast d 31
      rw [Real.rpow_add (show 0<d by unfold d; linarith [man n]),H]
      push_cast <;> ring
    _ ≤ _ := by
      gcongr
      exact under _ _ allow.2.2.2

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Payout
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param
open Hook Haze Earth Net Filter
/- Grid Stage sheer eventually dominated. One specialization. -/
theorem paid (w: ℕ →ℕ) (c:ℕ)
    (q : Large fun n=> w n ≤ c*(budget n+1)) :
    ∃ k:ℕ,Large fun n=> Grid.mercy scouts batches chunk border w chunk faces n ≤ k*fund n := by
  obtain ⟨k,h⟩ := taxFund c
  refine ⟨k+24,?_⟩
  filter_upwards [batch,q] with n t v
  unfold Grid.mercy cost_ feeK forecast Haze.expense stairs Hook.altitude Ht Haze.expense
  rw [t.2]
  dsimp only
  push_cast
  have Z := h n _ v
  have P := permutationFare ((face_margin n).1.trans (face_margin n).2) (le_refl (chunk n))
  have Q := heightFare n
  push_cast at *
  linarith

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cap_Mix
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid _root_.OAI.Computability.IntegerMultiplication.Echo.dValid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Cap
open Finset
variable {d:ℕ}
noncomputable def rank (s:Bounds d): Vector_ s ≃ Fin (space s):=
  Equiv.ofBijective (index s)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ e=> amount_inj _ _ _ (Fin.ext_iff.mp e),
      by rw [card,Fintype.card_fin]⟩)

end Cap

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Brief_News
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.numeralP _root_.OAI.Computability.IntegerMultiplication.Halo.numeralR _root_.OAI.Computability.IntegerMultiplication.Halo.numeralS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- packet standards and pricing -/
namespace Brief
open Code Carry Bits Staff Param Strip Loom Filter

/- Header size measured in budget. Always the binary input length; all
other data in directory generated on the tapes. -/
variable {I:Type} (n:I→ℕ)

-- Resize to memory scale for table assembly
variable {n}

section Regime
variable (n)
theorem scaleL : Dom (wall ∘ n) (journals n).scale := by
  obtain ⟨C,e⟩ := constant budget wall (Param.room_hold 1 |>.mono
    (fun i (h:budget i^1 ≤room i)=> le_trans (by simpa using h) (room_le i)))
    (fun i=> Nat.pow_pos (by decide))
  refine ⟨1,C,fun i=> le_trans (e (n i)) ?_⟩
  simp [Function.comp_apply]; gcongr; omega
noncomputable def city : Regime I :=
  extend (journals n) (wall ∘ n) (scaleL n)

theorem guide_city : Guide (city n) n :=
  ⟨born ∘ n,Regime.self,fun _i=>birthValue _⟩

theorem wealthy :
    Regime.ripe (r:=city n) (fun i=>(load (n i):ℝ)) := by
  refine ⟨(fun i=> by change (1:ℝ)≤(load (n i):ℝ); exact_mod_cast (Nat.pow_pos (by decide : 0<(2:ℕ)) : 1≤ load (n i))),fun k=>?_⟩
  obtain ⟨C,v⟩:= constant (fun i=>(wall i+1)^k) load ((loads 1 k).mono (by simp)) (fun _=>Nat.pow_pos (by decide))
  exact ⟨C,fun i=> by change (((wall (n i)+1)^k:ℕ):ℝ)≤ (C:ℝ)* (load (n i):ℝ); exact_mod_cast v (n i)⟩

-- Often require RIP station where budget overhead measured per fat-record, multiply powers by width to absorb.
end Regime

end Brief

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Rafter
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Halo Echo Param Scale Strip Cap Loom
variable {d s:ℕ}
-- orientation harmony
variable {n:ℕ}(h:Season n)
include h
theorem standard : Halo.walk h=top (criterion n) := by
  refine sameness (Halo.walk h) (l:=Rise) ?_ (best _)
  apply transfer _ _ (prodRuns _ _ _ (Digit _) (prodRuns _ _ (Rise (r:=Uni _ _)) (Digit _) tracksRuns (clock _)) (clock _))
  rintro ⟨⟨x,y⟩,z⟩ ⟨⟨x',y'⟩,z'⟩ q
  change Rise (gluer h (x,y,z)) (gluer h (x',y',z'))
  change ((Rise (r:=Uni _ _) x x' ∨ x=x' ∧ Digit _ y y') ∨ (x,y)=(x',y') ∧ Digit _ z z') at q
  let a:Jade n:=(x,y,z)
  let b:Jade n:=(x',y',z')
  change ∃ i:Direction n, numeral h a i<numeral h b i ∧ ∀ j:Direction n, j < i → gluer h a j=gluer h b j
  have eP (t : Scouts n) (j:x t=x' t) : gluer h a (rook t)=gluer h b (rook t):= by
    apply Fin.ext
    change numeral h a _=numeral h b _
    rw [numeralP,numeralP]; exact congrArg Fin.val j
  rcases q with (⟨i,u,m⟩|⟨e,c⟩)|⟨e,v⟩
  · have g:numeral h a (rook i)<numeral h b (rook i):= by rw [numeralP,numeralP]; exact u
    refine ⟨rook i,g,?_⟩
    intro j h
    let t:Scouts n:=⟨j.val,Nat.lt_trans h i.isLt⟩
    change gluer _ a (rook t)=gluer _ b (rook t)
    exact eP t (m t h)
  · have g : numeral h a (near h)<numeral h b (near h):=by rw [numeralS,numeralS]; exact c
    refine ⟨near h,g,fun j p=>?_⟩
    let t:Scouts n:=⟨j.val,p⟩
    change gluer _ a (rook t)=gluer _ b (rook t)
    exact eP t (congrFun e _)
  have i := Prod.mk.inj e
  have g : numeral h a (rear h)<numeral h b (rear h):=by rw [numeralR,numeralR]; exact v
  refine ⟨rear h,g,fun j p=>?_⟩
  by_cases u:j.val<Focn n
  · let t:Scouts n:=⟨j.val,u⟩
    change gluer _ a (rook t)=gluer _ b (rook t)
    exact eP t (congrFun i.1 _)
  change j.val<Focn n+1 at p
  have t:j=near h:=Fin.ext (show j.val=Focn n by omega)
  subst j
  apply Fin.ext; change numeral h a _=numeral h b _
  rw [numeralS,numeralS]; exact congrArg Fin.val i.2

end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Braid
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Cap Echo Strip Loom Earth Halo Adic Packed Net Net.Walsh
variable (f k r:ℕ)
noncomputable section

variable {f k r}
theorem roller (x:UX f k)(i:Fin f)(j:Fin k):
    layBit _ ((Roll ..).cast x) (finProdFinEquiv (i,j))=rowBit (x i) j:=by
  change layBit _ ((atoms ..).cast ((equate ..).cast x)) _=_
  rw [Earth.after,installs];rfl
theorem reeler (x:UX f k)(i:Fin f)(j:Fin k):
    layBit _ ((Reel ..).cast x) (finProdFinEquiv (i.rev,j))=rowBit (x i) j:=by
  change layBit _ ((Roll f k).cast ((retro f (2^k)).symm x)) _=_
  rw [roller]
  simp [retro]
theorem straight (x:Mid f k r)(p:Fiber f k r):
    layBit _ ((Aseal ..).cast x) (Aspot f k r p)=tip x p:=by
  let l := (noir r).back.cast x.1
  let m := (Reel f k).cast x.2
  let u := lightning_b l m
  rcases p with p|⟨i,j⟩
  · change layBit _ ((splint ..).cast (l,m)) (rod _ _ (.inl p))=_
    exact congrFun u (.inl p)
  change layBit _ ((splint ..).cast (l,m)) (rod _ _ (.inr (finProdFinEquiv (i.rev,j))))=_
  exact (congrFun u (.inr (finProdFinEquiv (i.rev,j)))).trans (reeler _ _ _)
theorem curved (x:Mid f k r)(p:Fiber f k r):
    layBit _ ((Bseal ..).cast x) (Bspot f k r p)=tip x p := by
  let h:=Nat.add_comm (f*k) r
  let l := (noir r).back.cast x.1
  let m := (Roll f k).cast x.2
  have u := lightning_b m l
  rcases p with p|⟨i,j⟩
  · change layBit _ ((castN 2 _ _ h).cast ((splint ..).cast (m,l))) ((finCongr h) (rod _ _ (.inr p)))=_
    rw [cast_]
    exact congrFun u (.inr p)
  change layBit _ ((castN 2 _ _ h).cast ((splint ..).cast (m,l))) ((finCongr h) (rod _ _ (.inl (finProdFinEquiv (i,j)))))=_
  rw [cast_]
  exact (congrFun u (.inl (finProdFinEquiv (i,j)))).trans (roller _ _ _)
-- evidence curtain sends A(old) to B(output)
theorem moved (x:Mid f k r):
    (layBit _).symm (layBit _ ((Bseal ..).cast x) ∘ orderMW f k r)=(Aseal ..).cast x:=by
  apply (layBit _).injective
  rw [Equiv.apply_symm_apply]
  funext i
  obtain ⟨i,rfl⟩:=(Aspot f k r).surjective i
  simp only [Function.comp_apply,orderMW,Equiv.trans_apply,Equiv.symm_apply_apply,curved,straight]
theorem moved' (x:Mid f k r):
    (layBit _).symm (layBit _ ((Aseal ..).cast x) ∘ (orderMW f k r).symm)=(Bseal ..).cast x:=by
  apply (layBit _).injective
  rw [Equiv.apply_symm_apply]
  funext i
  obtain ⟨i,rfl⟩:=(Bspot f k r).surjective i
  simp only [Function.comp_apply,orderMW,Equiv.symm_trans_apply,Equiv.symm_apply_apply,Equiv.symm_symm,curved,straight]
end
end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Dye
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Strip Staff
variable (f k r:ℕ)
variable {I:Type}{p:Strip.Regime I}{x y z:I→ℕ}(a:Realizes p x)(b:Realizes p y)(c:Realizes p z)
include a b c
theorem dyed :
    let q i:=orderMW (x i) (y i) (z i)
    p.Has (fun i=>Curtain.paint (q i)) ∧ p.Has (fun i=>Curtain.paint (q i).symm):= by
  let n i := Mbit (x i) (y i) (z i)
  have A:Realizes p n:=c.plus (a.times b)
  let r:= signal n A
  let X:= landing n A x a
  let Y:=landing n A y b
  let Z:=landing n A z c
  let M:=floor_ n A
  constructor
  · apply harvest n A
    simp_rw [← followGo]
    let D:=M.minused Z
    exact Realizes.select ((X.times Y).plus M) ((((X.minused (.fix 1)).minused (D.dividing Y)).times Y).plus (D.rem Y))
      (M.below Z)
  apply harvest n A
  simp_rw [← followUndo]
  exact Realizes.select (Z.plus ((((X.minused (.fix 1)).minused (M.dividing Y)).times Y).plus (M.rem Y)))
    (M.minused (X.times Y)) (M.below (X.times Y))

end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Rank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Thin
open Strip Code
open Code.Task
variable {I X Y : Type} {w : I→ℝ} {z : I→Tree}
variable {S T U V : I→Type}

namespace Rim
variable (s : (i:I)→Series (S i)) (t:(i:I)→Series (T i))
theorem rigid (u : Series X) (h : Volume w z) (d : ∀i,1≤w i) (g : 1≤u.count) :
    Rim w z (fun _=>u) :=
  ⟨fixture h d (send (tally _)),fun _=>g⟩
theorem fixR (a : Rim w z s) (u : Series X) (h:1≤u.count) :
    Rim w z (fun i=> (u.cart (s i))) := by
  obtain ⟨D,d⟩ := Roll.rate s a.pay
  exact mulR _ _ (rigid u a.pay.small a.pay.budget h) a ⟨u.count*D,fun i=> by
    push_cast; rw [mul_assoc]; gcongr; exact d i⟩
theorem capR (a : Rim w z s) (u : Series X) (h:1≤u.count) :
    Rim w z (fun i=> ((s i).cart u)) := by
  obtain ⟨D,d⟩ := Roll.rate s a.pay
  exact mulR _ _ a (rigid u a.pay.small a.pay.budget h) ⟨u.count*D,fun i=> by
    push_cast; rw [mul_assoc]; rw [mul_comm ((s i).count:ℝ) ↑u.count]; gcongr; exact d i⟩
end Rim
variable (s : (i:I)→Series (S i)) (t:(i:I)→Series (T i))
variable (S₀:Series X)
variable (h : Rim w z s)
variable (d : Rim w z t)
variable (u : Rim w z (fun i=> (s i).cart (t i)))

include h d u
theorem trail
    (x : (i:I)→X× S i×T i→Tree)
    (a : Carries w z (stackRun (fun i=>S₀.cart ((s i).cart (t i))) x))
    (p : 1≤S₀.count) :
    Carries w z (stackRun (fun i=> (s i).cart (S₀.cart (t i))) fun i v=> x i (v.2.1,v.1,v.2.2)) := by
  let A i := Adopt.rotate S₀ (s i) (t i)
  let B i := Adopt.rotate (s i) S₀ (t i)
  have ag : Carries w z (stackRun (fun i=>(S₀.cart (s i)).cart (t i)) (fun i=> x i ∘ (A i).cast)) := by
    unfold stackRun at *; simpa only [(A _).packet] using a
  obtain ⟨D,d₁⟩ := Roll.rate _ u.pay
  have hg := area h.li d.li S₀.count (p:=fun i=>(s i).count) (g:=fun i=>(t i).count) (w:=w) ⟨D,fun i=>by
    simpa only [Series.count_cart,Nat.cast_mul] using d₁ i⟩
  have y := carve (fun i=>S₀.cart (s i)) t _ ag ((Rim.fixR s h S₀ p).pay.twice d.pay) (by simpa only [Series.count_cart,Nat.cast_mul] using hg)
  have v := Strip.sink S₀ s _ y h.pay
  have c := flatten (fun i=>(s i).cart S₀) t (fun i a=> x i (a.1.2,a.1.1,a.2)) v -- expects x curried, v defeq?
  unfold stackRun
  simp_rw [(B _).packet]
  exact c

theorem antTrail
    (x : (i:I)→S i× X ×T i→Tree)
    (a : Carries w z (stackRun (fun i=>(s i).cart (S₀.cart (t i))) x))
    (p : 1≤S₀.count) :
    Carries w z (stackRun (fun i=> S₀.cart ((s i).cart (t i))) fun i v=> x i (v.2.1,v.1,v.2.2)) := by
  let A i := Adopt.rotate (s i) S₀ (t i)
  let B i := Adopt.rotate S₀ (s i) (t i)
  have ag : Carries w z (stackRun (fun i=>((s i).cart S₀).cart (t i)) (fun i=> x i ∘ (A i).cast)) := by
    unfold stackRun at *; simpa only [(A _).packet] using a
  obtain ⟨D,d₁⟩ := Roll.rate _ u.pay
  have hg := area h.li d.li S₀.count (p:=fun i=>(s i).count) (g:=fun i=>(t i).count) (w:=w) ⟨D,fun i=>by
    simpa only [Series.count_cart,Nat.cast_mul] using d₁ i⟩
  have y := carve (fun i=>(s i).cart S₀) t _ ag ((Rim.capR s h S₀ p).pay.twice d.pay) (by
    simpa only [Series.count_cart,Nat.cast_mul,mul_comm (S₀.count:ℝ) ((s _).count:ℝ)] using hg)
  have v := Strip.bubble S₀ s _ y h.pay
  have c := flatten (fun i=>S₀.cart (s i)) t (fun i a=> x i (a.1.2,a.1.1,a.2)) v
  unfold stackRun
  simp_rw [(B _).packet]; exact c
end Thin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Exchange
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Thin
open Strip Code Code.Task
variable {I X Y : Type} {w : I→ℝ} {z : I→Tree}
variable {S T U V : I→Type}
variable (p : (i:I)→Series (S i)) (g:(i:I)→Series (T i))
    (b : (i:I)→Series (U i))

theorem adjust {A B C:I→Type} (p:(i:I)→Series (A i)) (b:(i:I)→Series (B i)) (g:(i:I)→Series (C i))
    (u:(i:I)→ A i× B i×C i→Tree) :
    stackRun (p @@ b @@ g) u = stackRun ((p @@ b) @@ g)
      (fun i x => u i (x.1.1,x.1.2,x.2)) := by
  funext; exact (Adopt.rotate ..).packet _

-- transpose X across two under any rest
variable (x:Series X) (qx : 1≤x.count)
omit qx
variable (s : Rim w z p) (t : Rim w z g) (u : Rim w z b)
    (fit : ∃ D:ℕ,∀ i,((p @@ g @@ b) i).count ≤ (D:ℝ)*w i)
-- adjust syntax pipe
include qx s t u fit

/-- raise static past two -/
theorem mount
    (a : (i:I)→S i × T i × X × U i→Tree)
    (h : Carries w z (stackRun (p @@ g @@ sr x @@ b) a)) :
    Carries w z (stackRun (sr x @@ p @@ g @@ b)
      (fun i v=> a i (v.2.1,v.2.2.1,v.1,v.2.2.2))) := by
  rw [adjust p g] at h
  have n := rimProd s t (boundS p g b u fit)
  have k : Rim w z (fusion (fusion p g) b) := by
    apply rimProd n u
    simpa only [fusion,Series.count_cart,Nat.cast_mul,mul_assoc] using fit
  have A := antTrail (fusion p g) b x n u k _ h qx
  have v (i) := ((Adopt.same x).split (Adopt.rotate (p i) (g i) (b i))).packet
  unfold stackRun
  simp_rw [v]
  exact A

theorem slide
    (a : (i:I)→ X × S i × T i × U i→Tree)
    (h : Carries w z (stackRun (sr x @@ p @@ g @@ b) a)) :
    Carries w z (stackRun (p @@ g @@ sr x @@ b)
      (fun i v => a i (v.2.2.1,v.1,v.2.1,v.2.2.2))) := by
  rw [adjust p g]
  have n := rimProd s t (boundS p g b u fit)
  have k : Rim w z (fusion (fusion p g) b) := by
    apply rimProd n u
    simpa only [fusion,Series.count_cart,Nat.cast_mul,mul_assoc] using fit
  let a₀ (i:I) (v:X × (S i× T i)× U i) := a i (v.1,v.2.1.1,v.2.1.2,v.2.2)
  have v (i) := ((Adopt.same x).split (Adopt.rotate (p i) (g i) (b i))).packet (a i)
  exact trail (fusion p g) b x n u k a₀ (by unfold stackRun fusion; unfold stackRun fusion sr at h; simp_rw [v] at h; exact h) qx

-- p x g x b -> P x₂ g x₁ b
theorem skew
    (a : (i:I)→S i× X×T i×X×U i→Tree)
    (h : Carries w z (stackRun (p @@ sr x @@ g @@ sr x @@ b) a)) :
    Carries w z (stackRun (p @@ sr x @@ g @@ sr x @@ b)
      (fun i v=> a i (v.1,v.2.2.2.1,v.2.2.1,v.2.1,v.2.2.2.2))) := by
  -- mount right X across p+XG; mount left X past X2+P ; slide X1 past X2+PG ; trail X2 past P
  have raw : ∃ D:ℕ,∀ i,((g @@ b) i).count ≤ (D:ℝ)*w i := by
    obtain ⟨D,e⟩ := fit
    refine ⟨D,fun i=>le_trans ?_ (e i)⟩
    have := s.li i
    change ((g i).cart (b i)).count ≤ (((p i).cart ((g i).cart (b i))).count:ℝ)
    rw [Series.count_cart (p i)]; push_cast
    apply le_mul_of_one_le_left (by positivity)
    exact_mod_cast this
  obtain ⟨D,e⟩ := fit
  let E := x.count * D
  have raw₀ (i:I) : (p i).count*(g i).count*(x.count:ℝ)*(b i).count ≤ (E:ℝ)*w i := by
    specialize e i
    simp only [fusion,Series.count_cart,Nat.cast_mul] at e
    unfold E; push_cast
    have j := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) x.count)
    nlinarith
  let R := sr (I:=I) x
  have a₀ := Rim.fixR _ t x qx
  -- combine XG by associating p x g (x b) -> p (x g) (x b)
  let a₁ (i:I) (j : S i×(X×T i)×X×U i) := a i (j.1,j.2.1.1,j.2.1.2,j.2.2)
  have f₁ : Carries w z (stackRun (p @@ (R @@ g) @@ R @@ b) a₁) := by
    let d i := (Adopt.same (p i)).split (Adopt.rotate x (g i) (x.cart (b i)))
    have e (i:I) :
        stripe ((p @@ R @@ g @@ R @@ b) i) (a i)=
        stripe ((p @@ (R @@ g) @@ R @@ b) i) (a₁ i) := (d i).packet _
    change Carries w z (stackRun (p @@ R @@ g @@ R @@ b) a) at h
    unfold stackRun at h ⊢; simp_rw [← e]; exact h
  have d₁ : ∃ D:ℕ,∀ i,((p @@ (R @@ g) @@ b) i).count ≤ (D:ℝ)*w i := by
    refine ⟨E,fun i=>?_⟩
    specialize raw₀ i
    simp only [fusion,R,sr,Series.count_cart,Nat.cast_mul] <;> nlinarith
  have y := mount p (R @@ g) b x qx s a₀ u d₁ a₁ f₁
  let a₂ (i:I) (j:X×S i×X×T i×U i) := a i (j.2.1,j.2.2.1,j.2.2.2.1,j.1,j.2.2.2.2)
  have y₂ : Carries w z (stackRun (R @@ p @@ R @@ g @@ b) a₂) := by
    unfold stackRun
    have e (i:I) :
        stripe ((R @@ p @@ R @@ g @@ b) i) (a₂ i)=
        stripe ((R @@ p @@ (R @@ g) @@ b) i)
          (fun j=> a₁ i (j.2.1,j.2.2.1,j.1,j.2.2.2)) :=
      ((Adopt.same _).split ((Adopt.same _).split (Adopt.rotate ..))).packet _
    simp_rw [e]; exact y
  have M : Rim w z R := Rim.rigid x h.small h.budget qx
  have a₃ := rimProd t u raw
  have d₂ : ∃ D:ℕ,∀ i, ((R @@ p @@ (g @@ b)) i).count ≤ (D:ℝ)*w i := by
    refine ⟨E,fun i=>?_⟩
    specialize raw₀ i
    simp only [fusion,R,sr,Series.count_cart,Nat.cast_mul] <;> nlinarith
  have y₃ := mount R p (g @@ b) x qx M s a₃ d₂ a₂ y₂
  -- [Xl Xr P G B], combine PG
  let a₄ (i:I) (j:X×X×(S i×T i)×U i) := a i (j.2.2.1.1,j.1,j.2.2.1.2,j.2.1,j.2.2.2)
  have y₄ : Carries w z (stackRun (R @@ R @@ (p @@ g) @@ b) a₄) := by
    unfold stackRun at *
    have e (i:I) :
        stripe ((R @@ R @@ p @@ g @@ b) i)
          (fun (j:X×X×S i×T i×U i)=> a i (j.2.2.1,j.1,j.2.2.2.1,j.2.1,j.2.2.2.2))=
        stripe ((R @@ R @@ (p @@ g) @@ b) i) (a₄ i) :=
      ((Adopt.same _).split ((Adopt.same _).split (Adopt.rotate ..))).packet _
    simp_rw [← e]; exact y₃
  have M' := rimProd s t (boundS p g b u ⟨_,e⟩)
  have e₄ : ∃ D:ℕ,∀ i, ((R @@ (p @@ g) @@ b) i).count ≤ (D:ℝ)*w i := by
    refine ⟨E,fun i=> ?_⟩
    specialize raw₀ i
    simp only [fusion,R,sr,Series.count_cart,Nat.cast_mul] <;> nlinarith
  have y₅ := slide R (p @@ g) b x qx M M' u e₄ a₄ y₄
  -- now Xr (PG) Xl b. expand PG
  let a₆ (i:I) (j:X×S i×T i×X×U i) := a i (j.2.1,j.2.2.2.1,j.2.2.1,j.1,j.2.2.2.2)
  have y₆ : Carries w z (stackRun (R @@ p @@ g @@ R @@ b) a₆) := by
    unfold stackRun
    have e (i:I) :
        stripe ((R @@ p @@ g @@ R @@ b) i) (a₆ i) =
        stripe ((R @@ (p @@ g) @@ R @@ b) i)
          (fun j=> a₄ i (j.2.2.1,j.1,j.2.1,j.2.2.2)) :=
      ((Adopt.same _).split (Adopt.rotate ..)).packet _
    simp_rw [e]; exact y₅
  have e₆ : ∃ D:ℕ,∀ i, ((g @@ R @@ b) i).count ≤ (D:ℝ)*w i := by
    refine ⟨E,fun i=> ?_⟩
    have hv : (1:ℝ)≤(p i).count := by exact_mod_cast s.li i
    calc
     _ ≤ (((p @@ g @@ R @@ b) i).count:ℝ) := by
      simp only [fusion,R,sr,Series.count_cart,Nat.cast_mul]
      exact le_mul_of_one_le_left (by positivity) hv
     _ ≤ _ := by
      specialize raw₀ i
      simpa only [fusion,R,sr,Series.count_cart,Nat.cast_mul,mul_assoc] using raw₀
  have k₀ := rimProd t (Rim.fixR _ u x qx) e₆
  have e₇ : Rim w z (p @@ g @@ R @@ b) := by
    apply rimProd s k₀; refine ⟨E,fun i=>?_⟩
    specialize raw₀ i
    simpa only [fusion,R,sr,Series.count_cart,Nat.cast_mul,mul_assoc] using raw₀
  exact trail p _ x s k₀ e₇ a₆ y₆ qx
end Thin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Wisp
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Thin
open Strip Dims Loom Code
variable {I X : Type} (r : Regime I) (N:I→ℕ)
-- variable implicit r
variable {r N} {z:I→Tree}

variable {P G B : I→Type} {p:(i:I)→Series (P i)} {g:(i:I)→Series (G i)} {b:(i:I)→Series (B i)}
variable (a:Series X)
variable (h : Baggage r N z p) (d : Baggage r N z g) (e : Baggage r N z b)
variable (t : ∀ i,((p @@ g @@ b) i).count ≤ N i) (v : 1≤a.count)
variable (p0 : ∀ i,1≤(p i).count) (b0 : ∀ i, 1≤(b i).count) (g0 : ∀ i,1≤(g i).count)
include h d e t v p0 b0 g0
theorem twist (x : (i:I)→ P i × X × G i × X × B i→Tree)
    (u : Deck r N z (stackRun (p @@ sr a @@ g @@ sr a @@ b) x)) :
    Deck r N z (stackRun (p @@ sr a @@ g @@ sr a @@ b)
      (fun i j=> x i (j.1,j.2.2.2.1,j.2.2.1,j.2.1,j.2.2.2.2))) := by
  obtain ⟨k₁,h⟩ := h
  obtain ⟨k₂,d⟩ := d
  obtain ⟨k₃,e⟩ := e
  obtain ⟨k₄,u⟩ := u
  let k := k₁+k₂+k₃+k₄
  have law {s t} {l} (h:Carries (seat r N l) s t) (v:l≤k) := h.larger (mass_le v)
  refine ⟨k, skew p g b a v ⟨law h (by omega : k₁≤k),p0⟩ ⟨law d (by omega : k₂≤k),g0⟩
    ⟨law e (by omega : k₃≤k),b0⟩ ?_ _ (law u (by omega : k₄≤k))⟩
  refine ⟨1,fun i=>?_⟩
  have v := t i
  have e := little r N k i
  simp only [Nat.cast_one,one_mul]
  exact (show (((p @@ g @@ b) i).count:ℝ) ≤ (N i:ℝ)+1 by
    exact_mod_cast (le_trans v (Nat.le_succ _))).trans e
end Thin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Edge
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Thin.lever_same _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Thin
open Code Strip Dims Adic Packed Net Net.Walsh Earth Loom
noncomputable section
variable {k : ℕ}
variable (i j m:Fin k)
theorem innerS_r (h:i<j) (x : shell i j) :
    most ((innerS i j h).cast x)= most x.1 ++ x.2.1::(most x.2.2.1 ++ x.2.2.2.1::most x.2.2.2.2) := by
  change most ((castN 2 _ _ _).cast ((tile 2 _ _).cast (_, (tile 2 _ _).cast (_, (tile 2 _ _).cast (_, (tile 2 _ _).cast (_, _))))))=_
  rw [castN_most,tile_most,tile_most,tile_most,tile_most,chip_word,chip_word]; rfl
theorem lowB (h:i<j) (x : shell i j) :
    layBit _ ((innerS i j h).cast x) i = x.2.1 := by
  change (most _)[i.val]'_=_
  simp only [innerS_r i j h x]
  rw [List.getElem_append_right (by simp)]
  simp
theorem upB (h:i<j) (x : shell i j) :
    layBit _ ((innerS i j h).cast x) j = x.2.2.2.1 := by
  change (most _)[j.val]'_=_
  simp only [innerS_r i j h x]
  rw [List.getElem_append_right (by simp; exact h.le)]
  have e : i.val<j.val:=h
  have E : j.val-i.val=stride i j+1 := by unfold stride; omega
  simp only [Adic.length,E,List.getElem_cons_succ]
  rw [List.getElem_append_right (by simp)]
  simp
theorem border (h:i<j) (x : shell i j) :
    layBit _ ((innerS i j h).cast (close_ i j x)) m =
      layBit _ ((innerS i j h).cast x) (Equiv.swap i j m) := by
  by_cases hi : i=m
  · subst m; rw [Equiv.swap_apply_left, lowB, upB]; rfl
  by_cases hj : j=m
  · subst m; rw [Equiv.swap_apply_right, upB, lowB]; rfl
  rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)]
  change (most ((innerS i j h).cast (close_ i j x)))[m.val]'_=(most ((innerS i j h).cast x))[m.val]'_
  simp only [innerS_r]
  have q : i.val≠m.val := by intro e; apply hi; exact Fin.ext e
  by_cases h0 : m.val< i.val
  · rw [List.getElem_append_left (by simp only [Adic.length]; exact h0),List.getElem_append_left (by simp only [Adic.length]; exact h0)]; rfl
  rw [List.getElem_append_right (by simp only [Adic.length]; omega),
    List.getElem_append_right (by simp only [Adic.length]; omega)]
  have e : i.val<j.val := h
  have E : m.val-i.val=stride i m+1 := by unfold stride; omega
  simp only [Adic.length,E,List.getElem_cons_succ]
  have w0 : j.val≠m.val := by intro e; apply hj; exact Fin.ext e
  by_cases h1 : m.val< j.val
  · have q0 : stride i m< stride i j := by unfold stride; omega
    rw [List.getElem_append_left (by simp [q0]),List.getElem_append_left (by simp [q0])]; rfl
  have q0 : stride i j+1≤ stride i m := by unfold stride; omega
  rw [List.getElem_append_right (by simp only [Adic.length]; omega),List.getElem_append_right (by simp only [Adic.length]; omega)]
  have j : stride i m-stride i j=(stride i m-stride i j-1)+1 := by omega
  simp only [Adic.length]
  conv_lhs => arg 2; rw [j] -- getelem binder? not under
  conv_rhs => arg 2; rw [j]
  rfl
theorem designed (h:i<j) (x : shell i j) :
    choke i j ((innerS i j h).cast x)=(innerS i j h).cast (close_ i j x) := by
  apply (layBit k).injective
  unfold choke
  rw [Equiv.apply_symm_apply]
  funext a; exact (border i j a h x).symm

variable {I : Type} {r : Regime I} {N: I→ℕ} {z : I→Tree}
variable (L:I→ℕ) (u v : (i:I)→Fin (L i)) (guard : ∀i,u i<v i)
variable (n : ∀ i,2^L i ≤ N i)
variable (h : Deck r N z r.header)
variable (h₀ : r.Has (fun i=> tally (u i).val)) (h₁ : r.Has (fun i=> tally (v i).val))
variable (h₂ : r.Has (tally ∘ L))

include guard n h h₀ h₁ h₂
-- single bit arbitrary
theorem motion (x : (i:I)→Byte (L i)→Tree)
    (e : Deck r N z (stackRun (fun i=>line 2 (L i)) x)) :
    Deck r N z (stackRun (fun i=>line 2 (L i)) fun i=> x i ∘ choke (u i) (v i)) := by
  have b (g:I→ℕ) (p : ∀ i,g i≤L i) (d : r.Has (tally ∘ g)) :=
    bags (s:=fun i=>Adic.field 2 (g i)) (Told.carrier (by decide) _ d) h
      (fun i=> (show room (Adic.field 2 (g i))= 2^(g i) by
        rw [← Dims.population, ← Adic.count (p:=2) (l:=g i)]) |>.le.trans
        ((Nat.pow_le_pow_right (by decide) (p i)).trans (n i)))
  have j (g y:I→ℕ) (q:r.Has (tally ∘ g)) (d:r.Has (tally ∘ y)) : r.Has (fun i=> tally (g i-y i)) := by
    simpa only [Function.comp_def,less] using (q.pair d).ez minus_easy
  let u₁ (i:I) := (u i).val; let u₂ (i:I) := stride (u i) (v i); let u₃ i := L i-(v i).val-1
  let p i := line 2 (u₁ i); let g i := line 2 (u₂ i); let t i := line 2 (u₃ i)
  have pp := b u₁ (fun i=> (u i).isLt.le) h₀
  have tt := b u₃ (fun i=> by unfold u₃; omega)
    (j _ _ (j L (fun i=>(v i).val) h₂ h₁) (Regime.fixed (tally 1)))
  have gg := b u₂ (fun i=> by unfold u₂ stride; have := (v i).isLt; omega)
    (j _ _ (j (fun i=>(v i).val) u₁ h₁ h₀) (Regime.fixed (tally 1)))
  have E (i:I) : ((p @@ sr two @@ g @@ sr two @@ t) i).count= 2^L i :=
    (innerS (u i) (v i) (guard i)).cost.trans (by rw [Series.total]; exact Adic.count)
  have d' (g:I→ℕ) (i) : 1 ≤ (line 2 (g i)).count := by
    simp only [Series.total, Adic.count]
    exact Nat.one_le_pow _ _ (by decide)
  have e₃ : ∀ i,((p @@ g @@ t) i).count ≤ N i := by
    intro i
    apply le_trans _ (n i)
    rw [← E]
    simp only [fusion,sr,Series.count_cart,two,Series.count_natural]
    nlinarith [Nat.zero_le ((p i).count*((g i).count*(t i).count))]
  let f (i:I) := innerS (u i) (v i) (guard i)
  unfold stackRun at e
  simp_rw [(f _).packet] at e -- f _ doesn't elaborate
  have h' := twist (p:=p) (g:=g) (b:=t) two pp gg tt e₃ (show 1≤two.count by simp [two])
    (d' u₁) (d' u₃) (d' u₂) (fun i => x i ∘ (f i).cast) e
  unfold stackRun
  simp_rw [(f _).packet]
  have K (i:I) (a : shell (u i) (v i)) := designed (u i) (v i) (guard i) a
  change Deck _ _ _ (fun i=>stripe _ (fun s: shell (u i) (v i)=> x i (choke _ _ ((f i).cast s))))
  unfold f
  simp_rw [K]
  exact h'
end
end Thin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Flight
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Thin
open Code Strip Dims Adic Packed Net Net.Walsh Earth Loom
noncomputable section
variable {I : Type} {r : Regime I}
variable (k w n : I→ℕ)

variable (p : (i:I)→Plane k n i)
variable (Hp : r.Has fun i=> screen (p i))
variable (Hk : r.Has (tally ∘ k)) (Hn : r.Has (tally ∘ n))
variable (gain : ∀ i x,(p i x).1 < (p i x).2)
-- record budget K bound length cert
variable (K:ℕ)

noncomputable abbrev Flights := Dial.Hi n (Wrapped k w K)
include p Hp Hn Hk gain

theorem H1 :
    Dial.HiLib n (fun _=>1) (ship k w K) (gangway k w n p K) Hn (M:=single) (L:=rolls k w) := by
  let Q := Flights k w n K -- maybe order k w K n
  let i0 (i:Q) := i.val.whereNow
  let rr := Dial.stepR (B:=Wrapped k w K) n Hn
  let j (i : Q) := Dial.focus n i
  have small_ {A} [Codec A] (v : I→A) (c : r.Has v) : rr.Has (v ∘ i0) :=
    Task.BT.map (Dial.small n Hn (send ∘ v) c) (fun x:Q=> x.val)
  let o (i:Q) := i.val.tick
  have t : rr.Has (tally ∘ o) := Task.BT.map (Dial.tick_ n Hn) (fun x:Q=>x.val)
  have d : rr.Has (fun i=> tally (j i).val) := by
    have χ := t.ez (show Easy (fun i:Tally=> (cutLists ([()],i)).2) from
      (easy_cut ((Easy.const [()]).pair easy_id)).sndCompose)
    have y (i:Q) : (cutLists ([()],(tally ∘ o) i)).2=tally (j i).val := by simp [cutLists,j,Dial.focus,tally,o]
    simp_rw [← y]; exact χ
  let α i := (p (i0 i) (j i)).1; let β i := (p (i0 i) (j i)).2
  let L i := k (i0 i); let V i := w (i0 i); let N i := rolls k w (i0 i)
  have Y : ∀i,2^L i≤N i := by
    intro i; apply Nat.le_mul_of_pos_right; omega -- N reducible?
  have T := ((small_ _ Hp).pair d).ez (Code.Iter.facile ([],[]))
  have σ : rr.Has fun i=> (tally (α i).val,tally (β i).val) := by
    simpa only [Function.comp_def,screen,Code.Iter.entry] using T
  let A (i:Q) := i.val.value
  let h (i:Q) := (A i).x
  have y : Live rr N (stackRun (fun i=>line 2 (L i)) h) :=
    surveyed (fun i=>line 2 (L i)) h K V
      (fun i=> by rw [Series.total,show Fintype.card _ = _ from Adic.count (p:=2) (l:=L i)])
      (fun i=> (A i).ok)
  have u := motion L α β (fun i=> gain _ _) Y (Drive.fetch (fun _=> Nat.le_refl 1) y)
    (σ.ez Easy.fst) (σ.ez Easy.snd) (small_ _ Hk) h (Drive.self (fun _=> Nat.le_refl 1) y)
  exact Breeze.launch u (fun _=> le_rfl)

theorem rotation :
    let i0 := (fun i:Dial.States (Wrapped k w K)=> i.1)
    Breeze ((fun i:I=> (n i:ℝ)+1) ∘ i0) (r.pull i0) (single ∘ i0) (rolls k w ∘ i0)
      (together (r.header ∘ i0) (fun i=> ship k w K i.1 i.2))
      (fun i=> ship k w K i.1 (Dial.iter n (gangway k w n p K) (Dial.start n i))) := by
  refine (Dial.cyclone n (fun (_:I)=>1) Hn (ship k w K) (gangway k w n p K) (fun (_:I)=>Nat.le_refl 1)
    (fun _=>le_rfl) ?_ (H1 k w n p Hp Hk Hn gain K)).raise (fun i=> ?_)
  · let h (i : Sigma (Wrapped k w K)) := i.2.x
    let L := fun (i:Sigma (Wrapped k w K))=> k i.1
    exact surveyed (fun i=>line 2 (L i)) h K (fun i=>w i.1)
      (fun i=> by rw [Series.total,show Fintype.card _=_ from Adic.count (p:=2) (l:=L i)]; exact le_rfl)
      (fun i=> i.2.ok)
  dsimp only [Function.comp_apply]; rw [one_mul]

omit p Hp Hk Hn gain
include p
theorem lantern (x : Dial.Scope n (Wrapped k w K)) :
    (Dial.iter n (gangway k w n p K) x).x = x.value.x ∘ lever (low (p x.whereNow) x.tick x.limit) := by
  rw [Dial.iter]
  dsimp only [Dial.advance]
  split_ifs with h
  ·
    let y : Dial.Hi n _ := ⟨x,h⟩
    change (Dial.iter n (gangway k w n p K) (Dial.advance n (gangway k w n p K) y)).x = _
    rw [lantern (Dial.advance n (gangway k w n p K) y)]
    let a := Dial.focus n y
    let i := x.whereNow
    let σ := p i
    let t := x.tick-1
    suffices e : low σ x.tick x.limit =
        (Equiv.swap (σ a).1 (σ a).2).trans (low σ t ((Nat.sub_le ..).trans x.limit)) by
      funext q
      change Byte (k i) at q
      change x.value.x (lever (Equiv.swap (σ a).1 (σ a).2)
        (lever (low σ t ((Nat.sub_le ..).trans x.limit)) q)) = _
      rw [lever_trans,← e]
      rfl
    have z : t+1=x.tick := by unfold t; omega
    cases x with
    | mk i m g x=> cases m with
      | zero=> exact (Nat.lt_irrefl _ h).elim
      | succ m=> rfl
  ·
    have v : x.tick=0 := by omega
    cases x with
    | mk i m g x=> cases m with
      | zero=> simp [low,Function.comp_def]
      | succ m=> contradiction
termination_by x.tick
decreasing_by change x.tick-1<x.tick; omega
end
end Thin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Mirror
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Thin
open Code Strip Dims Adic Packed Net Net.Walsh Earth Loom
noncomputable section
variable {I : Type} {r : Regime I}
variable (k w n : I→ℕ)
variable (p : (i:I)→Plane k n i)
variable (Hp : r.Has fun i=> screen (p i))
variable (Hk : r.Has (tally ∘ k)) (Hn : r.Has (tally ∘ n))
variable (gain : ∀ i x,(p i x).1 < (p i x).2)
variable (K:ℕ)
include Hp Hk Hn gain
theorem glide (x : (i:I)→Byte (k i)→Tree) (e : ∀ i a,(x i a).count≤ K*(w i+1)) :
    let F i := line 2 (k i)
    let T := stackRun F
    Breeze (fun i=> (n i:ℝ)+1) r single (rolls k w) (together r.header (T x))
      (T fun i=> x i ∘ lever (voyage k n p i)) := by
  let Z (i:I) : Dial.States (Wrapped k w K) := ⟨i,x i,e i⟩
  have f := (rotation k w n p Hp Hk Hn gain K).along_cast Z
  unfold ship at f
  simp_rw [lantern k w n p K] at f
  exact ⟨fun i=>by simp,f.2⟩
omit Hp Hk Hn gain

-- exchange nth fields via disjoint layout
section
variable {n k : ℕ} (u v:Fin n→Fin k) (g:Function.Injective u) (f:Function.Injective v) (q:∀ a b,u a≠ v b)
include g f q

open Iter
section
-- notation block swap high/low with gap. contact with Packed.tile
variable (c L d b : ℕ)
noncomputable abbrev afar (i:Fin L) : Fin (tn c L d b) :=
  ⟨hub c L d+i.val,by have := i.isLt; dsimp [tn,hub]; omega⟩

omit u v g f q
theorem unit1 : Function.Injective (afar c L d b) := by
  intro i j e
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
theorem sep (i j : Fin L) : nearby c L d b i < afar c L d b j := by
  change c+i.val< c+L+d+j.val
  have := i.isLt; omega
noncomputable abbrev tour := twin (nearby c L d b) (afar c L d b)
theorem formed (i:Fin L) :
    let a := nearby c L d b i
    let y := afar c L d b i
    let p := low (tour c L d b) L le_rfl
    p a=y ∧ p y=a :=
  coupled _ _ (unit0 ..) (unit1 ..) (fun _i _j=> (sep ..).ne) le_rfl i i.isLt
variable {c L d b}
theorem set1 (x:Land c L d b) (i:Fin L) :
    setD x (afar c L d b i)=layBit _ x.2.2.2.1 i := by
  change (most ((bolt_ _ _ _ _).cast x))[c+L+d+i.val]'_=(most _)[i.val]'_
  simp only [most0,Nat.add_assoc]
  rw [List.getElem_append_right (by simp)]
  simp only [Adic.length,Nat.add_sub_cancel_left]
  rw [List.getElem_append_right (by simp)]
  simp only [Adic.length,Nat.add_sub_cancel_left]
  rw [List.getElem_append_right (by simp)]
  simp only [Adic.length,Nat.add_sub_cancel_left,List.getElem_append_left (show i.val < (most x.2.2.2.1).length by simp)]

theorem sight (x:Land c L d b) :
    (lever (low (tour c L d b) L le_rfl)) ((bolt_ ..).cast x)=
      (bolt_ ..).cast (switch_ x) := by
  apply (layBit _).injective; unfold lever; rw [Equiv.apply_symm_apply]
  funext i
  let q := low (tour c L d b) L le_rfl
  let a := nearby c L d b
  let v := afar c L d b
  change setD x (q i)= setD (switch_ x) i
  by_cases e : ∃ j,a j=i
  · obtain ⟨j,rfl⟩ := e
    rw [(formed ..).1,set1 x]; exact (set0 (switch_ x) j).symm
  by_cases h : ∃ j,v j=i
  · obtain ⟨j,rfl⟩ := h
    rw [(formed ..).2,set0 x]; exact (set1 (switch_ x) j).symm
  rw [dump a v le_rfl i (fun t _=> ⟨fun h=>e ⟨t,h⟩,fun u=>h ⟨t,u⟩⟩)]
  apply set2
  have P (x:Fin L) : ¬(c+x.val=i.val) := fun h=>e ⟨x,Fin.ext h⟩
  by_cases l₁ : i.val< c+L
  · left; by_contra! u
    exact P ⟨i.val-c,by omega⟩ (by dsimp; omega)
  have M (x:Fin L) : ¬(c+L+d+x.val=i.val) := fun u=>h ⟨x,Fin.ext u⟩
  by_cases l₂ : i.val< c+L+d
  · omega
  right; right
  by_contra! u
  exact M ⟨i.val-(c+L+d),by omega⟩ (by dsimp; omega)
end
end
end
end Thin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Rift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Thin
open Code Strip Dims Adic Packed Earth Loom Iter
noncomputable section
variable {I : Type} {r:Regime I}
variable (c L d b w : I→ℕ) (v : ℕ)
variable (s : r.Has (tally ∘ c)) (h : r.Has (tally ∘ L))
    (g : r.Has (tally ∘ d)) (u : r.Has (tally ∘ b))
include s h g u
theorem rift (x : (i:I)→Land (c i) (L i) (d i) (b i)→Tree)
    (a : ∀ i z,(x i z).count ≤ v*(w i+1)) :
    let P i := lands (c i) (L i) (d i) (b i)
    Breeze (fun i=> (L i:ℝ)+1) r single (rolls (Mn c L d b) w)
      (together r.header (stackRun P x))
      (stackRun P fun i=> x i ∘ switch_) := by
  let N := Mn c L d b
  let A (i:I) := bolt_ (c i) (L i) (d i) (b i)
  let x0 (i:I) := x i ∘ (A i).cast.symm
  let q i := tour (c i) (L i) (d i) (b i)
  have Hw := aug (aug (aug (aug s h) g) h) u
  have Hs : r.Has fun i=> screen (q i) := by
    let f : (Tally×Tally)×Tally→Tally×Tally := fun j=> (j.1.1 ++ j.2,j.1.2 ++ j.2)
    have c := Poly.push ([],([]:Tally)) ([]:Tally) (show Poly f from (Easy.poly (by unfold f; fun_prop)))
    have d := h.thenDo poly_line
    have v := ((s.pair (aug (aug s h) g)).pair d).thenDo c
    simpa only [Function.comp_def,screen,q,tour,twin,nearby,afar,polyPush,lined,f,
      List.map_ofFn, Dims.mergeTally] using v
  have T := glide N w L q Hs Hw h (fun i j=> sep ..) v x0 (fun i z=> a i _)
  have Y (i:I) (f : Byte (N i)→Tree) := (A i).packet f
  change Breeze _ _ _ _ (together r.header (fun i=> stripe (line 2 _) (x0 i)))
    (fun i=> stripe (line 2 _) (x0 i ∘ lever (voyage N L q i))) at T
  simp_rw [Y] at T
  unfold x0 voyage N q A at T
  simp only [Function.comp_def,Equiv.symm_apply_apply,IntegerMultiplication.Thin.sight,Equiv.symm_apply_apply] at T
  exact T
end
end Thin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Cord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Cap Strip Halo Param Scale Loom Earth Adic Packed Thin
variable (f k r:ℕ)
variable {d:ℕ}

variable {n:ℕ}(h:Season n)
include h
omit h
noncomputable abbrev glean (h:Season n)(x:Vw (n:=n)) : Tri n :=
  gluer h (cutX (m:=ell n) (coverP h) (addTail (ell n) (x.2.1.2,x.2.2)),
    x.2.1.1,x.1)
variable {f k r}
open Dusk
theorem curtainV (x):
    Curtain.induce (orderMW f k r) ((CvB f k r).cast x)=((CvA f k r).cast x):=
  Prod.ext rfl (Prod.ext (moved x.2) rfl)
theorem curtainW (x):
    Curtain.induce (orderMW f k r).symm ((CvA f k r).cast x)=(CvB f k r).cast x:=
  Prod.ext rfl (Prod.ext (moved' x.2) rfl)

end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Bureau_Alcove
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Bureau
open Scale Param Strip Code Brief
open Filter
variable {I:Type} (n:I→ℕ)
theorem allow_ {f:I→ℝ} (h:∀ i,1≤f i) (i) : token n i≤ grant n f i:=
  le_mul_of_one_le_right (by unfold token; positivity) (h _)
noncomputable abbrev close := Volume (token n)
noncomputable abbrev Wood (p q:I→Tree) :=
  Carries (token n) (Strip.together (cell n) p) q
variable {n} {p q r S:I→Tree}
theorem dispatch (g:(Brief.city n).Small S): Carries (token n) (cell n) S :=
  (g.cooked (Brief.wealthy n)).larger (fun i=> by
    have p:Param.load (n i)≤ton n i := Nat.le_mul_of_pos_right _ (budget_p _)
    unfold token
    exact_mod_cast p)

theorem cityMark : close n (cell n):=
  (dispatch (Regime.self (r:=Brief.city n))).small

theorem me (u:close n p): Wood n p p :=
  Carries.dropLeft (chargep n) cityMark u
theorem scoop (u:close n p) : Wood n p (cell n) :=
  Carries.dropRight (chargep n) cityMark u
theorem inherit (g : Wood n p q){f:I→ℝ}(v:∀i,1≤f i):Spun n f p q :=
  g.larger (allow_ n v)

theorem transport {f:I→ℝ} (g:Spun n f p q)(t:Spun n f q r):Spun n f p r :=
  ((Carries.dropRight g.budget (Volume.left g.small) (Volume.right g.small)).twice g).chain t

-- cylinder cost f, stationary data must fit unit.  For loops use Dial on city with compressed header polynomial.
variable (n)
theorem allowance (i:ℕ): 1 ≤ Param.fund i := fund1 _
theorem eligible {w:ℕ→ℕ}(m:ℕ)(q:Large fun n=>w n≤ m*(budget n+1)):
    ∃ D:ℕ,∀ t,
      Grid.mercy scouts batches chunk border w chunk faces t≤ D*fund t := by
  obtain ⟨k,v⟩ := Param.paid w m q
  let r:= Grid.mercy scouts batches chunk border w chunk faces
  let a i:ℝ:= (k+1:ℕ)*Param.fund i
  have P (i):1≤a i:=one_le_mul_of_one_le_of_one_le (by exact_mod_cast (Nat.zero_lt_succ k)) (allowance i)
  obtain ⟨j,G⟩:= Brief.realConstant r a (v.mono (by
    intro i h
    refine h.trans ?_
    unfold a
    have t:= allowance i
    push_cast
    linarith)) P
  refine ⟨j*(k+1),fun i=>le_trans (G i) (le_of_eq ?_)⟩
  unfold a; push_cast <;> ring

theorem raise_paid : ∃ D:ℕ,∀ i,
    Grid.mercy scouts batches chunk border Scale.W chunk faces (n i)≤ D*fund (n i) := by
  obtain ⟨D,E⟩:= eligible (w:=Scale.W) 8192
    (Filter.Eventually.of_forall (by intro i; unfold Scale.W Scale.P; omega))
  exact ⟨D,fun i=>E (n i)⟩

end Bureau

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Bureau_Radar
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Bureau
open Scale Param Halo Strip Code Echo
variable {n:ℕ} (h:Season n)
include h
theorem place : 0<(Floorplan n).count := by
  have p : 0<load n:= Nat.pow_pos (by decide)
  rw [← metric h] at p; exact Nat.pos_of_mul_pos_right p
-- unit closeness
omit h
variable {I:Type} (n:I→ℕ)(a:(i:I)→Season (n i))
-- grouped
theorem ocean (x:(i:I)→ Cone.Farm (n i)): close n (fun i=>singlet (a i) (x i)) := by
  refine ⟨49000,fun i=>?_⟩
  let h0:=a i
  let k:=n i
  let q:=coda k (x i)
  let f(v:Floor k):=stripe (Peace k) (fun z=> send (q (Halo.uX h0 v.1 v.2 z)))
  have p : 1 ≤ P k:= budget_p _
  have u(v:Floor k) : (f v).count≤ wall k*(40000*P k)+1 :=
    le_trans (stripe_size (Peace k) _ (40000*P k-1) (fun j=>by
      change Code.size (Dusk.mark ..) ≤ _
      rw [Dusk.volume]; have Q:=near_ k; omega)) (by rw [tallZ,show 40000*P k-1+1=40000*P k by omega]) -- omega nonlinear
  have v:= stripe_size (Floorplan k) f _ u
  have t:0<wall k:= Nat.pow_pos (by decide)
  have M:=metric h0
  have R : 0<load k:= Nat.pow_pos (by decide)
  change (((stripe (Floorplan k) f).count:ℕ):ℝ)≤ (49000:ℕ)*token n i
  unfold token ton
  norm_cast
  change _ ≤ 49000*(load k * P k)
  change (Floorplan k).count * wall k = load k at M
  have W0 := Nat.le_mul_of_pos_right (Floorplan k).count t
  nlinarith
end Bureau

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Lyric
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Halo
open Param Scale Echo Cap IntegerMultiplication.Fourier Strip Dims Adic Loom Phase Hook Axon Dusk Cone Grid
open Earth Code
noncomputable section
variable {I:Type}
variable (n:I→ℕ)
noncomputable abbrev Hz : I→Tape := padN ∘ n
end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Bureau_Valor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Bureau
open Param Scale Halo Strip Dims Adic Phase Hook Code Brief Staff Net Loom
variable {I:Type}(n:I→ℕ)(h:∀ i,Season (n i))
noncomputable section

include h

noncomputable abbrev stageL (i:I):ℝ:= Grid.mercy (Hf n) (Hg n) (Hj n) (Hy n)
    (hw n) (Hj n) (faces ∘ n) i
variable {p q:I→Tree}
theorem allow_B (a:Breeze (stageL n) (journals n) (dim n) (fU n) p q):
    Carries (grant n (hue n)) p q := by
  obtain ⟨x,k,t⟩:= a
  obtain ⟨y,M⟩:= massCap n h k
  obtain ⟨c,V⟩:= raise_paid n
  exact Carries.times t (mint_ n (color_p n)) (y*c) (by
    intro i
    apply le_trans (mul_le_mul (M i) (V i) (by linarith [x i]:0≤ stageL n i)
      (by unfold token; positivity))
    unfold grant; push_cast; apply le_of_eq; unfold hue; ring)

omit h in
theorem paper {r:Regime I}(g:Guide r n):
    ArrayCards r Hp (Hz n) (hw n) :=
  ⟨Told.nil,Told.carrier (by decide) _ (g.reducedTensor n),
   fun _ a z=> edge0 _ a z,
   (Realizes.fix 8192).times (g.fund n)⟩

noncomputable abbrev gSlice (r:Regime I):=Hook.Slice r (Hook.norm (Hf n) (Hg n)
  (Hj n) (Hy n)) (chunk ∘ n) (faces ∘ n) (trace_ ∘ n) (hw n)
theorem card_ {r:Regime I}(g:Guide r n): gSlice n r where
  kn := g.generator n
  en := g.depth n
  mn := g.mod_ n
  shape:=funext (fun i=> by
    change Focn (n i)*altN (n i)=_
    rw [breadth (h i)]; exact (faces_shape (n i)).1.symm)
  pos i := (h i).face
  small i:=(faces_shape ..).2
  lock i:=(h i).safe.2.2
  range_ i:=fixRoom ..
  area i:=by
    change Focn (n i)*altN (n i)≤_
    rw [breadth (h i)]
    exact (face_margin _).2.trans ((digitRoom ..).trans (Nat.le_succ _))
end
end Bureau

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Tariff
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Strip Cap Halo Earth Loom Adic Packed Scale Bureau Thin Phase Param Hook Net Brief Staff
variable {I:Type}(n:I→ℕ)(h:∀i,Season (n i))
include h
theorem shaping (i):
    2^(0+ku n i+Nu n i+ku n i+0)=load (n i):=by
  let f:= fu n i; let k:=ku n i; let m:=ru n i
  let q:=(splash f k m).thenDo (Thin.bolt_ ..)
  have d:(bot (Echo.criterion (n i))).count=load (n i):= by rw [Series.total,Cap.card]; exact (h i).volume
  have u:(laid f k m).count=load _ := (topline (h i)).cost.trans (rim_ (h i) ▸ d)
  have v:= q.cost
  rw [Adic.lineSize,u] at v
  exact v.symm

end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Bureau_Remark
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Bureau
open Param Scale Brief Carry Strip Code Halo
variable {I:Type} {n:I→ℕ} {p q:I→Tree}
theorem dispatchT (f:I→ℕ)(g:Figure (city n) f)(v:∀ i,f i≤ton n i):
    Carries (token n) (cell n) (fun i=>send (tally (f i))) := by
  obtain ⟨x,e,w⟩:=g
  have t := dispatch e
  obtain ⟨j,E⟩:= t.out
  have d:= rice.on x
  simp only [w] at d
  apply t.sequence
  refine ⟨t.budget,_,d,j+2,fun i=>?_⟩
  have U:(f i:ℝ)≤token n i:=by unfold token; exact_mod_cast v i
  specialize E i
  change (size (x i):ℝ)≤_ at E
  push_cast <;> linarith [t.budget i]

theorem gig (a b:I→ℕ)(ha:Carries (token n) p (fun i=>send (tally (a i))))
    (hb: Carries (token n) p (fun i=>send (tally (b i))))
    (e : ∀ i,(a i+1)*(b i+1) ≤ 6*ton n i):
    Carries (token n) p (fun i=>send (List.replicate (a i) (tally (b i)))) := by
  let x(i:I):Tally×Tally:=(tally (a i),tally (b i))
  have v:= (generate (X:=Tally)).on x
  have p := ha.twice hb
  apply p.sequence
  unfold x at v
  simp only [tally_length,size_tally] at v
  refine ⟨ha.budget,_,v,15,fun i=>?_⟩
  have E:(a i+1)*size (tally (b i)) ≤ 12*ton n i:=by
    rw [size_tally,tally_length]; specialize e i; nlinarith
  rw [size_tally,tally_length] at E
  unfold token
  norm_cast
  nlinarith [tonp n i]

end Bureau

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Moira_Cube
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Moira
open Bureau Strip Code Param Halo Scale Brief Carry
variable {I:Type}(n:I→ℕ)
noncomputable abbrev amen {A:I→Type} (s:(i:I)→Series (A i)):= Figure (city n) (ct s)
variable {n}
variable {A B C:I→Type}(s:(i:I)→Series (A i))(t:(i:I)→Series (B i))(g:(i:I)→Series (C i))
structure bounded {A B:I→Type} (n:I→ℕ) (s:(i:I)→Series (A i))(t:(i:I)→Series (B i)):Prop where
  L(i):1 ≤ ct s i
  R(i):1 ≤ ct t i
  out(i):ct s i*ct t i≤ton n i
variable {s t}
namespace bounded
variable (v:bounded n s t)
include v
theorem first (i) : ct s i ≤ ton n i := le_trans (Nat.le_mul_of_pos_right _ (v.R i)) (v.out i)
theorem second (i): ct t i ≤ ton n i := le_trans (Nat.le_mul_of_pos_left _ (v.L i)) (v.out i)
end bounded
variable (s t)
theorem paidG (u:(i:I)→ A i×B i→ Tree) {x:I→Tree}(f:Wood n x (fun i=>stripe ((s i).cart (t i)) (u i)))
    (v:bounded n s t) (a:amen n s)(b:amen n t):
    Wood n x (fun i=>stripe (s i) (fun p=> stripe (t i) (fun z=>u i (p,z)))) := by
  have e:= gig _ _ (dispatchT _ a v.first) (dispatchT _ b v.second)
    (fun i=> by
      have Q:= v.out i; have M:=v.second i; have J:=v.first i; nlinarith [tonp n i])
  apply rows s t u
  exact ((scoop (Volume.right f.small)).chain e).twice f

end Moira

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Shuffle
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Param Scale Strip Code Dims Cap Halo Thin Loom Phase Earth Adic Packed Bureau Staff Curtain
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W]
variable (n:I→ℕ)(h:∀i,Season (n i))
variable (x:(i:I)→Look n i→ Cone.G (n i))
noncomputable section

include h
set_option maxHeartbeats 600000 in
theorem rifling :
    Spun n (hue n) (smoke n x) (smoke n (fun i=> x i ∘ flipV)) := by
  let r:=Brief.city n
  have g:=Brief.guide_city n
  let k:=ku n
  let N:=Nu n
  let d:=fun (_:I)=>0
  have F:=statesN n g
  have D:Realizes r d:=.fix 0
  let A i:=splash (fu n i) (k i) (ru n i)
  let a (i:I):Land (d i) (k i) (N i) (d i)→Tree := board n x i ∘ (A i).cast.symm
  have X:= Thin.rift (r:=r) d k N d (budget ∘ n) 40000 D (g.tensorSize n) F D a (by
    intro i v; change Code.size (Dusk.mark _ )≤_; rw [Dusk.volume]
    have p:=near_ (n i); change _≤40000*(budget (n i)+1)
    change Scale.W (n i)+1≤8193* Scale.P (n i) at p; unfold Scale.P at p; omega)
  obtain ⟨t,c,e⟩:=X
  obtain ⟨w,M⟩:= (Brief.wealthy n).2 c
  have A' (i:I) (f:Land (d i) (k i) (N i) (d i)→ Code.Tree) : stripe (_root_.OAI.Computability.IntegerMultiplication.Thin.lands (d i) (k i) (N i) (d i)) f=stripe (old n i) (f ∘ (A i).cast):= (A i).packet f
  let P:=rolls (Mn d k N d) (budget ∘ n)
  change Carries (runrate _ r single P c) (together (cell n) (fun i=>stripe (_root_.OAI.Computability.IntegerMultiplication.Thin.lands ..) (a i)))
    (fun i=>stripe (_root_.OAI.Computability.IntegerMultiplication.Thin.lands ..) (a i ∘ switch_)) at e
  simp_rw [A'] at e
  change Carries (runrate (fun i=>(k i:ℝ)+1) r single P c)
    (together (cell n) (fun i=>stripe (old n i) _)) (fun i=> stripe (old n i) _) at e
  have R (i:I): (a i ∘ (A i).cast)=board n x i:= funext fun v=> congrArg (board n x i) ((A i).cast.symm_apply_apply v)
  have Z (i:I) : (a i ∘ switch_) ∘ (A i).cast=board n x i ∘ flipV:= by
    funext v
    exact congrArg (board n x i) ((congrArg (⇑(A i).cast.symm) (others v).symm).trans ((A i).cast.symm_apply_apply _))
  simp_rw [Z,R] at e
  change Carries (runrate (fun i=>(k i:ℝ)+1) _ _ _ c) (together (cell n) (smoke n x))
    (smoke n (fun i=> x i ∘ flipV)) at e
  apply e.times (mint_ n (color_p n)) ((2+w)*2)
  intro i
  let y:=n i
  have W:=shaping n h i
  have S: P i=load y*(budget y+1) := by
    change 2^_*_=_; rw [← W]; rfl
  have Ts : mass r single P c i=P i+(((Brief.city n).scale i+1:ℝ)^c) := by unfold mass r; simp [Thin.single]
  unfold runrate; rw [Ts,S]
  specialize M i
  push_cast at *
  have v : (1:ℝ)≤ (budget y:ℝ):=by exact_mod_cast budget_p y
  have u : 0 ≤ (load y:ℝ):= by positivity
  have e0 : (c:ℝ)≥0:=by positivity
  have X : (k i:ℝ)+1 ≤ 2*fund y := by
    change (Param.span_ y:ℝ)+1 ≤ _
    have E: (Param.span_ y:ℝ)+1≤ 2*(lanes y:ℝ)^(31:ℕ):=by exact_mod_cast spanThrifty y
    exact E.trans (by gcongr; exact ranger _ _ (le_trans (by norm_num) allow.2.2.2))
  have B : (load y:ℝ)*((budget y:ℝ)+1)+((Brief.city n).scale i+1:ℝ)^c ≤ ((2:ℝ)+(w:ℝ))* (load y*(budget y:ℝ):ℝ):= by
    change _ ≤ (w:ℝ) * (load y:ℝ) at M
    have E0: (0:ℝ) ≤ w:=by positivity
    nlinarith [mul_le_mul_of_nonneg_left v (mul_nonneg E0 u)]
  unfold Bureau.grant _root_.OAI.Computability.IntegerMultiplication.Bureau.token ton hue Scale.P
  push_cast
  refine (mul_le_mul B X (by positivity) (by positivity)).trans_eq ?_
  unfold y
  ring
end
end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Squall
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Strip Scale Halo Thin Loom Phase Earth Adic Packed Bureau Staff Brief Curtain
open Net Param Code Dusk
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W] (d:Guild J W L Motif.sigma)(R:Series W)
variable (n:I→ℕ)(h:∀i,Season (n i))
variable (s t:(i:I)→Series (ShadeV n i))
variable (c:(i:I)→Adopt (s i) (PS n i))(v:(i:I)→Adopt (t i) (PS n i))
variable (q:(i:I)→Equiv.Perm (Fin (Nu n i))) (e:(logs n).Has (fun i=>Curtain.paint (q i)))
variable (p:∀ i x,Curtain.induce (q i) ((v i).cast x)=(c i).cast x)
variable (x:(i:I)→Look n i→ Cone.G (n i))
noncomputable section

include h d R v e p
set_option maxHeartbeats 680000 in
theorem crossing :
    Spun n (hue n) (horizonV n s x) (horizonV n t x) := by
  let r:=logs n
  let g:= guide_journals n
  let y (i:I):block_s (Pu n) (fun _=>[]) (Nu n) i→ dayV (n i)→Grain (Wa n i):=
    fun j z=> x i (((c i).cast.symm j).1,((c i).cast.symm j).2,z)
  have b:=Hook.ripple (r:=r) d R (Pu n) (fun _=>[]) (Nu n)
    (Cu n) (Eu n) (Du n) (Wa n) (paperB n g) (cardB n h g) (sk n) (fU n)
    (fun i=> by rw [sk,tallZ]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)) q e y
  have V:=tariffB n h b
  let k(i:I)(a: block_s (Pu n) (fun _=>[]) (Nu n) i):Tree:= stripe (sk n i) (send ∘ Dusk.mark ∘ y i a)
  change Carries _ (together (cell n) (fun i=>stripe (PS n i) (k i))) (fun i=>stripe (PS n i) (k i ∘ induce (q i))) at V
  have K0 (i:I): stripe (PS n i) (k i) = stripe (s i) (fun a=>stripe (sk n i) (wordV n x i a)):=by
    rw [(c i).packet]
    apply congrArg (stripe (s i)); funext a
    exact congrArg (fun m:ShadeV n i=> stripe (sk n i) (wordV n x i m)) ((c i).cast.symm_apply_apply _)
  have K1 (i:I): stripe (PS n i) (k i ∘ induce (q i)) = stripe (t i) (fun a=>stripe (sk n i) (wordV n x i a)):=by
    rw [(v i).packet]
    apply congrArg (stripe _); funext a
    apply congrArg (fun m:ShadeV n i=> stripe (sk n i) (wordV n x i m))
    exact (congrArg (⇑(c i).cast.symm) (p i a)).trans ((c i).cast.symm_apply_apply _)
  simp_rw [K0,K1] at V; exact V

omit v e p
omit [Fintype J] [DecidableEq J] [Fintype W] d R h in
theorem Tint :
    (logs n).Has (fun i=> Curtain.paint (curve n i)) ∧ (logs n).Has (fun i=> Curtain.paint (curve n i).symm):=
  let w := statesT n (guide_journals n)
  dyed w.1 w.2.1 w.2.2
theorem abroad :
    Spun n (hue n) (horizonV n (S0 n) x) (horizonV n (S1 n) x) :=
  crossing d R n h (S0 n) (S1 n) (fun i=>CvA (fu n i) (ku n i) (ru n i)) (fun _i=>CvB ..)
    (curve n) (Tint n |>.1) (fun _i a=>curtainV a) x
theorem aboard :
    Spun n (hue n) (horizonV n (S1 n) x) (horizonV n (S0 n) x) :=
  crossing d R n h (S1 n) (S0 n) (fun i=>CvB (fu n i) (ku n i) (ru n i)) (fun _i=>CvA ..)
    (fun i=>(curve n i).symm) (Tint n |>.2) (fun _i a=>curtainW a) x
end
end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Param Scale Strip Code Dims Cap Halo Thin Loom Phase Earth Adic Packed Bureau Staff Brief Moira
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W] (d:Guild J W L Net.Motif.sigma)(R:Series W)
variable (n:I→ℕ)(h:∀i,Season (n i))
variable (s:(i:I)→Series (ShadeV n i))(t:(i:I)→Series (Look n i))
variable (c:(i:I)→Adopt ((s i).cart (sk n i)) (t i))
variable (v:∀ i x,(c i).cast x=(x.1.1,x.1.2,x.2))
variable (u:∀ i,(s i).count=Bureau.dim n i)
variable (x:(i:I)→Look n i→ Cone.G (n i))
noncomputable section
include c v
theorem raw_r : hull n t x= flange n s x := by
  funext i
  rw [hull, stackRun,(c i).packet]
  change stripe _ _=stripe ((s i).cart (sk n i)) _
  apply congrArg (stripe _); funext a
  exact congrArg (board n x i) (v i a)
omit c v
include h u
theorem cS i:ct s i=(Floorplan (n i)).count:=(u i).trans (tallH (h i))
omit h u in
theorem cT i:ct (sk n) i=wall (n i):=tallZ _
theorem amen_ :
    amen n s:= by
  let g:=guide_city n
  have W:= g.side_long n
  let a:= (Carry.Figure.natural 2).repeated (g.exSize n)
  have F:ct s=(fun i=>load (n i)/wall (n i)):= by
    funext i
    rw [cS n h s u i,← metric (h i)]
    exact (Nat.mul_div_cancel _ (Nat.pow_pos (by decide) : 0<wall (n i))).symm
  change Carry.Figure (city n) (ct s)
  rw [F]
  exact a.quotients W
omit h u in
theorem amen_k :
    amen n (sk n) := by
  have F : ct (sk n) = wall ∘ n := funext (cT n)
  change Carry.Figure (city n) (ct (sk n))
  rw [F]
  exact (guide_city n).side_long n
omit h u in
theorem size_s(i:I)(p:Look n i):
    (board n x i p).count ≤ 40000*P (n i):=by
  change size (Dusk.mark _)≤_
  rw [Dusk.volume]; have q:= near_ (n i); have j:0<P (n i):=budget_p _; omega
theorem nail (i):
    ((s i).cart (sk n i)).count=load (n i):=
  (Series.count_cart ..).trans ((congrArg₂ Nat.mul (cS n h s u _) (cT n _)).trans (metric (h i)))
theorem fame : close n (flange n s x) := by
  refine ⟨41000,fun i=>?_⟩
  let k:=n i
  have e:=stripe_size ((s i).cart (sk n i))
    (fun p=> wordV n x i p.1 p.2) (40000*P k) (fun p=>size_s n x i (p.1.1,p.1.2,p.2))
  rw [nail n h s u] at e
  unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token ton
  norm_cast
  have M: (load k)*(40000*P k+1)+1≤41000*(load k* P k):=by
    have q:1≤P k:=budget_p _
    have g:1≤load k:=Nat.pow_pos (by decide)
    nlinarith
  exact e.trans M

theorem broad : close n (horizonV n s x):=by
  refine ⟨43000,fun i=>?_⟩
  let k:=n i
  have g (a:ShadeV n i):
      (stripe (sk n i) (wordV n x i a)).count ≤ wall k*(40000*P k+1)+1:= by
    have q:= stripe_size (sk n i) (wordV n x i a) (40000*P k) (fun z=> size_s n x i (a.1,a.2,z))
    change _ ≤ ct (sk n) i*(40000*P k+1)+1 at q; rwa [cT n] at q
  have e:=stripe_size (s i) _ _ g
  have M:= nail n h s u i
  rw [Series.count_cart] at M
  change _ * ct (sk n) _ = _ at M
  rw [cT n] at M
  unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token ton
  norm_cast
  have W: (s i).count*(wall k*(40000*P k+1)+1+1)+1≤43000*(load k*P k):=by
    have q:1≤P k:=budget_p _
    have g:1≤ wall k:=Nat.pow_pos (by decide)
    have m: 1 ≤ load k:= Nat.pow_pos (by decide)
    change _*wall k=load k at M
    have V: 1 ≤ (s i).count * wall k := M ▸ m
    rw [← M] at *
    nlinarith [(show (s i).count ≤ (s i).count*wall k from Nat.le_mul_of_pos_right _ g),
      Nat.mul_le_mul_left (s i).count ((Nat.le_mul_of_pos_right _ q) : wall k ≤ wall k*P k)]
  exact e.trans W

include c v
theorem port0 : Wood n (hull n t x) (horizonV n s x):= by
  rw [raw_r n s t c v x]
  have B: Moira.bounded n s (sk n) := by
    refine ⟨fun i=> cS n h s u i ▸ place (h i),fun i=>cT n i ▸ (Nat.pow_pos (by decide) : 1≤wall (n i)),fun i=>?_⟩
    change _ ≤ load _* Scale.P _
    rw [cS n h s u i,cT n i,metric (h i)]
    exact Nat.le_mul_of_pos_right _ (budget_p _)
  exact Moira.paidG s (sk n) (fun i p=>wordV n x i p.1 p.2)
    (me (fame n h s u x)) B (amen_ n h s u) (amen_k n)
theorem port1 : Wood n (horizonV n s x) (hull n t x):= by
  rw [raw_r n s t c v x]
  exact Strip.flatten s (sk n) (fun i p=>wordV n x i p.1 p.2) (me (broad n h s u x))

end
end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Opera
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Param Scale Strip Code Dims Echo Cap Halo Thin Loom Phase Earth Adic Packed Bureau Staff Brief Moira Net
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W] (d:Guild J W L Motif.sigma)(R:Series W)
variable (n:I→ℕ)(h:∀i,Season (n i))
noncomputable section
variable (x:(i:I)→Look n i→ Cone.G (n i))
include d R h
theorem transit : Spun n (hue n) (xA n x) (xB n (x1 n x)) :=
  let a:=x1 n x
  transport (rifling n h x) (transport
    (inherit (port0 n h (S0 n) (old n) (fun _i=>Acover ..) (fun _i _x=>rfl) (fun i=>(price_s n h i).1) a)
      (color_p n))
    (transport (abroad d R n h a) (inherit (port1 n h (S1 n) (new_v n) (fun _i=>Bcover ..) (fun _i _x=>rfl) (fun i=> (price_s n h i).2.1) a) (color_p n))))
theorem transiting : Spun n (hue n) (xB n x) (xA n (x1 n x)) :=
  transport
    (inherit (port0 n h (S1 n) (new_v n) (fun _i=>Bcover ..) (fun _i _x=>rfl) (fun i=>(price_s n h i).2.1) x)
      (color_p n))
    (transport (aboard d R n h x) (transport
      (inherit (port1 n h (S0 n) (old n) (fun _i=>Acover ..) (fun _i _x=>rfl) (fun i=> (price_s n h i).1) x) (color_p n))
      (rifling n h x)))

variable (z:(i:I)→ Cone.Farm (n i))
noncomputable abbrev tribute (i:I)(v:Look n i): Cone.G (n i):= z i (glean (h i) v)
omit d R
theorem curtainA:
    firstLayout n z=xA n (tribute n h z):=by
  funext i
  change stripe (bot (criterion (n i))) _=_
  rw [← rim_ (h i), (topline (h i)).packet]
  rfl
theorem curtainB :
    lastLayout n h z=xB n (x1 n (tribute n h z)):=by
  funext i
  change stripe (Halo.walk (h i)) _=_
  rw [(midline (h i)).packet]
  rfl
include d R
theorem journey : Spun n (hue n) (firstLayout n z) (LandN n h z) := by
  rw [curtainA n h]
  change Spun _ _ _ (lastLayout n h z)
  rw [curtainB n h]; exact transit d R n h (tribute n h z)
theorem returns_ : Spun n (hue n) (lastLayout n h z) (firstLayout n z):= by
  rw [curtainA n h,curtainB n h]
  exact transiting d R n h (x1 n (tribute n h z))

end
end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Rank
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.erased _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Strip Cap Echo
variable {d:ℕ} (s:Bounds d)

noncomputable def grade : Adopt (bot s) (Series.natural (space s)) where
  cast:=rank s
  route {O} f:=by
    have M : Runs ((bot s).via (rank s)) (Digit _):=
      transfer _ _ (worst _) (fun a b e=>sumFall s a b e)
    rw [← sameness _ M (clock _)]
    exact Series.tab_via _ _ f

theorem etd {A:Type} (x:Fin (space s)→A):
    (bot s).tab (x ∘ rank s) = List.ofFn x := by
  change (bot s).tab (x ∘ (grade s).cast)=_
  rw [←(grade s).route]
  change (List.finRange _).map x=_
  apply List.ext_getElem <;> simp

variable {s}
open IntegerMultiplication.Fourier
variable {t:Bounds d}(e:s≤t)

theorem original :
    (bot t).explore.filter (flag s t)=(bot s).tab (patch e):=
  filter_ e _ _ (worst _) (worst _) (building e)
end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Brief_Launch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Brief
open Interface Strip Code Bits Param Carry
variable {I : Type}

variable {n:I→ℕ} (x y : I→Word)
    (p:∀ i,(x i).length=n i) (q:∀ i,(y i).length=n i)
include p q

theorem launch :
    let f := (send ∘ (fun i=>(x i,y i)))
    Carries (measure n) f
      (together ((journals n).header) f) := by
  let z:= smallWords x y p q
  apply Carries.twice ?_ (Carries.idles (here n) z)
  let g (x:Word×Word):Word:= born x.1.length
  have i : Easy g := by
    have v := (Easy.ruler (X:=Bool) (Easy.fst (X:=Word) (Y:=Word))).compose Carry.easy_chart
    simpa only [ruler_length] using v
  have e := Carries.func (y:=fun i=>(x i,y i)) (here n) z g i
  change Carries _ _ (fun i=> send (born (n i)))
  simpa only [g,p,journals,messenger,Function.comp_def] using e

end Brief

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Well_Mist
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Well
open Bureau Scale Brief Strip Code Param Staff Carry
variable {I:Type}
variable (n:I→ℕ)
variable (r:Regime I)

variable {n r}
  {p q a:I→Tree}
variable {f:I→ℝ}(v:∀ i,1≤f i)
include v
omit v

section sweep
-- pull arbitrary labels
variable {X:Type} (u:X→I)

open Dial
-- extension by tick
variable (k:I→ℕ)(H:Realizes r k)
variable (T:I→Type)
noncomputable abbrev PxB:= Dial.Hi k T
end sweep
end Well

end IntegerMultiplication
end Computability
end OAI
end


