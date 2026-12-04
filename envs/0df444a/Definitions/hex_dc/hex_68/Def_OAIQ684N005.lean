-- Prove2me | Definitions.hex_dc.hex_68.Def_OAIQ684N005
-- name    : OAIQ684N005
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:24:35.233721+00:00
-- url     : https://prove2.me/theorems/dc68f3b1-1b90-54aa-9fc6-1046725536d7
-- title:
--   Definitions bundle OAIQ684N005 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1040 declarations of OpenAI's Lean: 502 definitions, 23 inductive types or structures, 4 instances and 511 theorems. The definitions and types are `OAI.Computability.IntegerMultiplication.Atoll.addTail`, `OAI.Computability.IntegerMultiplication.Atoll.cutH`, `OAI.Computability.IntegerMultiplication.Atoll.cutR`, `OAI.Computability.IntegerMultiplication.Atoll.cutX`, `OAI.Computability.IntegerMultiplication.Atoll.fee`, `OAI.Computability.IntegerMultiplication.Atoll.lastRoll`, `OAI.Computability.IntegerMultiplication.Atoll.midline`, `OAI.Computability.IntegerMultiplication.Atoll.topline`, `OAI.Computability.IntegerMultiplication.Brief.journals`, `OAI.Computability.IntegerMultiplication.Brief.messenger`, `OAI.Computability.IntegerMultiplication.Bureau.Spun`, `OAI.Computability.IntegerMultiplication.Bureau.cell`, `OAI.Computability.IntegerMultiplication.Bureau.dim`, `OAI.Computability.IntegerMultiplication.Bureau.edge0`, `OAI.Computability.IntegerMultiplication.Bureau.fU`, `OAI.Computability.IntegerMultiplication.Bureau.grant`, `OAI.Computability.IntegerMultiplication.Bureau.hue`, `OAI.Computability.IntegerMultiplication.Bureau.logs`, `OAI.Computability.IntegerMultiplication.Bureau.sU`, `OAI.Computability.IntegerMultiplication.Bureau.token`, `OAI.Computability.IntegerMultiplication.Bureau.ton`, `OAI.Computability.IntegerMultiplication.Code.Bank`, `OAI.Computability.IntegerMultiplication.Code.catalog`, `OAI.Computability.IntegerMultiplication.Code.crank`, `OAI.Computability.IntegerMultiplication.Code.deposit`, `OAI.Computability.IntegerMultiplication.Code.foldO`, `OAI.Computability.IntegerMultiplication.Code.hashPlan`, `OAI.Computability.IntegerMultiplication.Code.pluck`, `OAI.Computability.IntegerMultiplication.Code.shiftc`, `OAI.Computability.IntegerMultiplication.Code.stackValue`, `OAI.Computability.IntegerMultiplication.Code.stroke`, `OAI.Computability.IntegerMultiplication.Code.valid`, `OAI.Computability.IntegerMultiplication.Curtain.Attach`, `OAI.Computability.IntegerMultiplication.Curtain.Pin.gloss`, `OAI.Computability.IntegerMultiplication.Curtain.Rol`, `OAI.Computability.IntegerMultiplication.Curtain.coal`, `OAI.Computability.IntegerMultiplication.Curtain.countK`, `OAI.Computability.IntegerMultiplication.Curtain.face`, `OAI.Computability.IntegerMultiplication.Curtain.flood`, `OAI.Computability.IntegerMultiplication.Curtain.induce` and 485 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `IntegerMultiplication_Atoll_Cord`, `IntegerMultiplication_Atoll_Order`, `IntegerMultiplication_Atoll_Rafter`, `IntegerMultiplication_Atoll_Tariff`, `IntegerMultiplication_Binary`, `IntegerMultiplication_Brief_News`, `IntegerMultiplication_Bureau_Alcove`, `IntegerMultiplication_Bureau_Radar`, `IntegerMultiplication_Bureau_Valor`, `IntegerMultiplication_Cap_Mix`, `IntegerMultiplication_Carry_Small`, `IntegerMultiplication_Code_Binary`, `IntegerMultiplication_Code_Bound`, `IntegerMultiplication_Code_Decompose`, `IntegerMultiplication_Code_Oracle`, `IntegerMultiplication_Code_Recurse`, `IntegerMultiplication_Curtain_Choice`, `IntegerMultiplication_Curtain_Flux`, `IntegerMultiplication_Curtain_Freedom`, `IntegerMultiplication_Curtain_Produce`, `IntegerMultiplication_Curtain_Reflection`, `IntegerMultiplication_Curtain_Scanner`, `IntegerMultiplication_Direct`, `IntegerMultiplication_Dusk_Nerve`, `IntegerMultiplication_Dusk_Trail`, `IntegerMultiplication_Earth_Bolt`, `IntegerMultiplication_Earth_Charge`, `IntegerMultiplication_Earth_Climate`, `IntegerMultiplication_Earth_Fire`, `IntegerMultiplication_Earth_Half`, `IntegerMultiplication_Earth_Sea`, `IntegerMultiplication_Earth_Splint`, `IntegerMultiplication_Earth_Stamp`, `IntegerMultiplication_Fix_Expense`, `IntegerMultiplication_Fix_Palace`, `IntegerMultiplication_Fix_Permit`, `IntegerMultiplication_Fix_Recover`, `IntegerMultiplication_Fix_Roster`, `IntegerMultiplication_Fix_Shuffle`, `IntegerMultiplication_Halo_Diagram`, `IntegerMultiplication_Halo_Lyric`, `IntegerMultiplication_Haze_Algebra`, `IntegerMultiplication_Haze_Column`, `IntegerMultiplication_Haze_Padding`, `IntegerMultiplication_Haze_Pal`, `IntegerMultiplication_Haze_Paradigm`, `IntegerMultiplication_Haze_Sin`, `IntegerMultiplication_Haze_Song`, `IntegerMultiplication_Haze_Spruce`, `IntegerMultiplication_Hook_Epos`, `IntegerMultiplication_Hook_Gather`, `IntegerMultiplication_Hook_Swap`, `IntegerMultiplication_Invalid`, `IntegerMultiplication_Loom_Arrivals`, `IntegerMultiplication_Loom_Fare`, `IntegerMultiplication_Loom_Network`, `IntegerMultiplication_Loom_Pleat`, `IntegerMultiplication_Loom_Priority`, `IntegerMultiplication_Loom_Rotor`, `IntegerMultiplication_Loom_Shuttling`, `IntegerMultiplication_Loom_Skein`, `IntegerMultiplication_Loom_Slot`, `IntegerMultiplication_Loom_Thread`, `IntegerMultiplication_Match`, `IntegerMultiplication_Net_Account`, `IntegerMultiplication_Net_Bank`, `IntegerMultiplication_Net_Beat`, `IntegerMultiplication_Net_Butter`, `IntegerMultiplication_Net_Contract`, `IntegerMultiplication_Net_Count`, `IntegerMultiplication_Net_Festival`, `IntegerMultiplication_Net_First`, `IntegerMultiplication_Net_Itinerary`, `IntegerMultiplication_Net_Launch`, `IntegerMultiplication_Net_Local`, `IntegerMultiplication_Net_NetworkBasic`, `IntegerMultiplication_Net_Parallel`, `IntegerMultiplication_Net_Reward`, `IntegerMultiplication_Net_Scalar`, `IntegerMultiplication_Net_Schedule`, `IntegerMultiplication_Net_Special`, `IntegerMultiplication_Net_Stamp`, `IntegerMultiplication_Net_Triple`, `IntegerMultiplication_Net_Wiring`, `IntegerMultiplication_Packed_Active`, `IntegerMultiplication_Packed_Badger`, `IntegerMultiplication_Packed_Column`, `IntegerMultiplication_Packed_Completion`, `IntegerMultiplication_Packed_Council`, `IntegerMultiplication_Packed_Fore`, `IntegerMultiplication_Packed_Inter`, `IntegerMultiplication_Packed_Light`, `IntegerMultiplication_Packed_Mixture`, `IntegerMultiplication_Packed_Off`, `IntegerMultiplication_Packed_Offset`, `IntegerMultiplication_Packed_Prob`, `IntegerMultiplication_Packed_Rank`, `IntegerMultiplication_Packed_Rep`, `IntegerMultiplication_Packed_Route`, `IntegerMultiplication_Packed_Sequence`, `IntegerMultiplication_Packed_Tags`, `IntegerMultiplication_Param_Base`, `IntegerMultiplication_Param_Costs`, `IntegerMultiplication_Param_Cut`, `IntegerMultiplication_Param_Saves`, `IntegerMultiplication_Param_Shape`, `IntegerMultiplication_Peel`, `IntegerMultiplication_Phase_Align`, `IntegerMultiplication_Phase_Cam`, `IntegerMultiplication_Phase_Coast`, `IntegerMultiplication_Phase_Contact`, `IntegerMultiplication_Phase_Dawn`, `IntegerMultiplication_Phase_Dew`, `IntegerMultiplication_Phase_Estate`, `IntegerMultiplication_Phase_Frontier`, `IntegerMultiplication_Phase_Guild`, `IntegerMultiplication_Phase_Hammer`, `IntegerMultiplication_Phase_Layout`, `IntegerMultiplication_Phase_Moment`, `IntegerMultiplication_Phase_Morning`, `IntegerMultiplication_Phase_Plateau`, `IntegerMultiplication_Phase_Room`, `IntegerMultiplication_Phase_Rows`, `IntegerMultiplication_Phase_Stamp`, `IntegerMultiplication_Phase_Uturn`, `IntegerMultiplication_Port_Arms`, `IntegerMultiplication_Port_Lag`, `IntegerMultiplication_Port_Shot`, `IntegerMultiplication_Port_Span`, `IntegerMultiplication_Port_Specialize`, `IntegerMultiplication_Spindle_Mint`, `IntegerMultiplication_Spindle_Parcel`, `IntegerMultiplication_Strip_Adopt`, `IntegerMultiplication_Strip_Breeze`, `IntegerMultiplication_Strip_Index`, `IntegerMultiplication_Strip_Lens`, `IntegerMultiplication_Strip_Order`, `IntegerMultiplication_Strip_Pacing`, `IntegerMultiplication_Strip_Profile`, `IntegerMultiplication_Strip_Rails`, `IntegerMultiplication_Strip_Relay`, `IntegerMultiplication_Strip_Static`, `IntegerMultiplication_Strip_Steps`, `IntegerMultiplication_Thin_Mirror`.
--
--   **Imports.** It imports the published bundles `Def_OAIQ684E000`, `Def_OAIQ684E001`, `Def_OAIQ684E002` and `Def_OAIQ684E003`; the bundles `OAIQ684N000` and `OAIQ684N001` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N011`, `OAIQ684N012`, `OAIQ684N013`, `OAIQ684N014` and `OAIQ684N016`.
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
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_cb.hex_08.Def_OAIQ684N000
import Definitions.hex_41.hex_4d.Def_OAIQ684N001

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_NetworkBasic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

structure Hop (W L : Type) where
  label : W → L
  coeff : W → W → Amount

namespace Hop
variable {W L R : Type}
noncomputable def ok (a : Hop W L) : Prop :=
  ∀ w v, a.coeff w v ≠ Amount.none → a.label w = a.label v

-- inclusive add
variable [Fintype W] [Ring R]
noncomputable def run (a : Hop W L) (h : R) (x : W → R) : W → R :=
  fun w => x w + ∑ v, Amount.read h (a.coeff w v) * x v

end Hop

structure Circuit (W L : Type) where
  init : W → L
  ops : List (Hop W L)

namespace Circuit
variable {W L R : Type}
noncomputable def ok (c : Circuit W L) := ∀ x ∈ c.ops, Hop.ok x

noncomputable def sinkOf (i : W → L) (o : List (Hop W L)) : W → L :=
  o.foldl (fun _ e => e.label) i
noncomputable def sink (c : Circuit W L) := sinkOf c.init c.ops
noncomputable def costOf [AddMonoid R] (B : W → L → L → R) : (W → L) → List (Hop W L) → W → R
| _, [] => 0
| i, e::t => fun w => B w (i w) (e.label w) + costOf B e.label t w
noncomputable def cost [AddMonoid R] (c : Circuit W L) (B : W → L → L → R) : W → R := costOf B c.init c.ops
theorem cost_append [AddMonoid R] (B : W → L → L → R) (i : W → L)
    (o p : List (Hop W L)) (w : W) :
    costOf B i (o++p) w = costOf B i o w + costOf B (sinkOf i o) p w := by
  induction o generalizing i with
  | nil => simp [costOf, sinkOf]
  | cons e t ih =>
    simpa [costOf, sinkOf, add_assoc] using (congrArg (B w (i w) (e.label w) + ·) (ih e.label))

variable [Fintype W] [Ring R] {O : Type}
noncomputable def logical (c : Circuit W L) (h : R) (x : W → R) : W → R :=
  c.ops.foldl (fun b e => e.run h b) x

noncomputable def edges (i j : W → L) (D : Hop.Frames L O R) (x : W → O → R) : W → O → R :=
  fun v => D.act (j v) ((D.act (i v)).symm (x v))

end Circuit
end Net

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Parallel
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def join (a : P → W → L) (idle : G → L) : Row P W G → L
| .inl (p,w) => a p w
| .inr g => idle g
@[simp] theorem join_l (a : P → W → L) (b : G → L) (p : P) (w : W) :
    join a b (.inl (p,w)) = a p w := rfl
@[simp] theorem join_r (a : P → W → L) (b : G → L) (g : G) :
    join a b (.inr g) = b g := rfl

variable [DecidableEq P]
noncomputable def upC (a : P → W → W → Amount) :
    Row P W G → Row P W G → Amount
| .inl (p,w), .inl (p',v) => if p=p' then a p w v else .none
| _, _ => .none

noncomputable def hop (a : P → Hop W L) (idle : G → L) : Hop (Row P W G) L where
  label := join (fun p => (a p).label) idle
  coeff := upC fun p => (a p).coeff

noncomputable def shift (i : B ≃ W) (a : Hop W L) : Hop B L where
  label := a.label ∘ i
  coeff := fun b c => a.coeff (i b) (i c)

-- pd (plane descriptor)
structure Job (P W G L : Type) where
  start : P → W → L
  prog : List (P → Hop W L)
  idle : G → L

namespace Job
variable (j : Job P W G L)
noncomputable def child (p : P) : Circuit W L where
  init := j.start p
  ops := j.prog.map (fun a => a p)
noncomputable def weave (i : B ≃ Row P W G) : Circuit B L where
  init := join j.start j.idle ∘ i
  ops := j.prog.map fun a => shift i (hop a j.idle)
noncomputable def ok := ∀ p : P, (j.child p).ok

variable {I : Type} [AddMonoid I]
-- weight ignores role arg
theorem sink_weave (i : B ≃ Row P W G) :
    (j.weave i).sink =
      join (fun p => (j.child p).sink) j.idle ∘ i := by
  change Circuit.sinkOf (join j.start j.idle ∘ i) (j.prog.map _) = _
  unfold child Circuit.sink
  dsimp only
  generalize j.start = l, j.prog = o
  induction o generalizing l with
  | nil => rfl
  | cons e t ih =>
    simp only [List.map_cons, Circuit.sinkOf, List.foldl_cons]
    exact ih (fun p => (e p).label)

theorem cost_weave (i : B ≃ Row P W G) (Bgt : L → L → I) (h : ∀ l, Bgt l l = 0) :
    (j.weave i).cost (fun _ => Bgt) =
      join (fun p => (j.child p).cost (fun _ => Bgt)) (fun _ => 0) ∘ i := by
  unfold Circuit.cost weave child
  dsimp only
  generalize j.start = l, j.prog = o
  induction o generalizing l with
  | nil =>
    funext w
    simp only [Function.comp_apply]
    cases i w with
    | inl p => cases p; rfl
    | inr p => rfl
  | cons e t ih =>
    funext w
    have ih := congrFun (ih (fun p => (e p).label)) w
    simp only [List.map_cons, Circuit.costOf, Function.comp_apply, shift, hop]
    simp only [Function.comp_apply, shift, hop] at ih
    rw [ih]
    rcases i w with ⟨_,_⟩ | _
    · rfl
    exact by simp [join, h]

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
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Beat.rhythm_len _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Loom.copy_inr _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Loom.copy_pos _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Loom.inj_inr _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Loom.inj_pos _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Touch.invert_false _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Touch.invert_none _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Touch.readAux_neg _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Touch.readSrc_neg _root_.OAI.Computability.IntegerMultiplication.Net.Triple.read_spot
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

namespace View

noncomputable def store (p : PhysicalBank) (w : View T C R) (b : T → R) : View T C R :=
  match p with
  | .x => { w with x := b }
  | .y => { w with y := b }

end View

/-- Q t a describes additive bank/scratch interaction. 'in' means bank←scratch. -/
noncomputable def quadrant (p : PhysicalBank) (receive : Bool) (Q : T → Aux T C → Amount) :
    Local T C → Local T C → Amount :=
  let on : Local T C → Local T C → Amount := fun r s =>
    match p, r, s with
    | .x, .inl t, .inr (.inr a) => Q t a
    | .y, .inr (.inl t), .inr (.inr a) => Q t a
    | _, _, _ => .none
  if receive then on else (fun w v => on v w)

variable [Fintype T] [Fintype C] [Ring R]
/-- View interpreter -/
noncomputable def localCalc (h : R) (p : PhysicalBank) (receive : Bool) (Q : T → Aux T C → Amount)
    (z : View T C R) : View T C R :=
  let b := View.bank p z
  if receive then View.store p z
    (b + fun t => ∑ a, Amount.read h (Q t a) * z.scratch a)
  else { z with scratch := z.scratch + fun a => ∑ t, Amount.read h (Q t a) * b t }

theorem quadrant_view {L : Type} (p : PhysicalBank) (receive : Bool)
    (Q : T → Aux T C → Amount) (l : Local T C → L) (z : View T C R) (h : R) :
    Hop.run ⟨l, quadrant p receive Q⟩ h z.val = (localCalc h p receive Q z).val := by
  funext w
  rcases w with _|_|_
  all_goals
    cases p <;> cases receive <;>
      simp [Hop.run, Fintype.sum_sum_type, quadrant, localCalc, View.bank, View.store, View.val]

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
noncomputable def hop {L} (e : Touch T C) (l : Local T C → L) : Hop (Local T C) L :=
  ⟨l, quadrant e.which e.receive e.weight⟩

variable [Fintype T] [Fintype C] [Ring R]

noncomputable def step (e : Touch T C) (h : R) : View T C R → View T C R := localCalc h e.which e.receive e.weight

theorem run_hop {L : Type} (e : Touch T C) (l : Local T C → L) (z : View T C R) (h : R) :
    (e.hop l).run h z.val = (e.step h z).val := quadrant_view .. -- hmm

end Touch

namespace Pairing
variable {T C : Type}
open PhysicalBank (x y)
open Touch

variable [Fintype T] [Fintype C] {R : Type} [Ring R]

-- goal property for bank data
noncomputable def acts (q : Pairing T C) (h : R) :=
  ∀ v : T → R, let hits := readSrc h q.copy v + readSrc h q.gather v
    readAux h q.scatter hits + readAux h q.inj hits = v

noncomputable def evalStep (h : R) (z : View T C R) (e : Touch T C) := e.step h z

end Pairing
end Net.Motif

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Bank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Beat.march_len _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Beat.rhythm_len _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm' _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm'' _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.tail_none _root_.OAI.Computability.IntegerMultiplication.Net.Triple.read_spot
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
/-- sequence of labelled touches (per invocation supplied labels) -/
noncomputable def wrap (r : Touch T C) (l : Sub T → Local T C → L) (_j : S:=0) :
    Sub T → Hop (Local T C) L := fun p => r.hop (l p)
noncomputable def nothing (l : Sub T → Local T C → L) :
    Sub T → Hop (Local T C) L := fun p => ⟨l p, fun _ _ => .none⟩

variable [DecidableEq T] [Fintype T] [Fintype C] {R : Type} [Ring R]

omit [DecidableEq T] in
theorem ops_eval (rs : List (Touch T C)) (ls : List (Sub T → Local T C → L))
    (len : rs.length=ls.length) (F : Sub T → Local T C → L) (h : R) (z : View T C R)
    (p : Sub T) :
    ((List.zipWith (fun r l => wrap r l 0) rs ls ++ [nothing F]).map (fun a => a p)).foldl
      (fun b e => e.run h b) z.val =
      (rs.foldl (Pairing.evalStep h) z).val := by
  induction rs generalizing ls z with
  | nil =>
    simp only [List.zipWith_nil_left, List.nil_append, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]
    funext a
    simp [nothing, Hop.run]
  | cons r rs ih =>
    cases ls with
    | nil => simp at len
    | cons e ls =>
      simp only [List.zipWith_cons_cons, List.cons_append, List.map_cons,
        List.foldl_cons, wrap, Touch.run_hop]
      exact ih ls (by simpa using len) _

end Pad
end Net.Motif

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Wiring
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Beat.march_len _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Beat.rhythm_len _root_.OAI.Computability.IntegerMultiplication.Net.Triple.read_spot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Motif
open Finset
namespace Loom
variable {T C : Type}

variable [DecidableEq T] [Fintype T] [Fintype C] {R : Type} [Ring R]
open Touch
noncomputable def good (z : Loom T C) (h : R) :=
  ∀ e g : T, (∑ c, Amount.read h (z.putCoef g c) * Amount.read h (z.getCoef e c)) +
    (if z.near e g then Amount.read h (z.sideCoef e g) else 0) =
      if e=g then 1 else 0

noncomputable def hits (z : Loom T C) (h : R) (b : Bool) (v : T → R) : Aux T C → R :=
  readSrc h (z.pairs b).copy v + readSrc h (z.pairs b).gather v

omit [Fintype C] in
theorem hits_center (z : Loom T C) (h : R) (b : Bool) (v : T → R) (c : C) :
    z.hits h b v (.inr c) = ∑ t, Amount.read h (z.getCoef t c) * v t := by
  simp [hits, readSrc, pairs, copy]

omit [Fintype C] in
theorem hits_link (z : Loom T C) (h : R) (b : Bool) (v : T → R) (x y : T) :
    z.hits h b v (.inl (position b x y)) = if z.near x y then v x else 0 := by
  simp only [hits, Pi.add_apply, readSrc, copy_pos]
  cases n : z.near x y <;> simp [pairs, Amount.read, eq_comm]
  rw [Finset.sum_eq_single x]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  simp

omit [Fintype C] [DecidableEq T] in
theorem sum_positions (b : Bool) (g : T × T → R) :
    ∑ r, g r = ∑ x : T, ∑ y : T, g (position b x y) := by
  cases b
  · simp [Fintype.sum_prod_type, position]
  simp [Fintype.sum_prod_type, position]
  rw [Finset.sum_comm]

theorem center_effect (z : Loom T C) (h : R) (b : Bool) (v : T → R) (dst : T) :
    readAux h (z.pairs b).scatter (z.hits h b v) dst =
    ∑ t, (∑ c, Amount.read h (z.putCoef dst c) * Amount.read h (z.getCoef t c)) * v t := by
  rw [readAux, Fintype.sum_sum_type]
  change _ + (∑ c : C, Amount.read h (z.putCoef dst c) * z.hits h b v (.inr c)) = _
  simp_rw [hits_center, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
  rw [Finset.sum_comm (s:= (univ : Finset C))]
  simp [pairs]

theorem link_effect (z : Loom T C) (h : R) (b : Bool) (v : T → R) (dst : T) :
    readAux h (z.pairs b).inj (z.hits h b v) dst =
    ∑ t, (if z.near t dst then Amount.read h (z.sideCoef t dst) else 0) * v t := by
  rw [readAux, Fintype.sum_sum_type, sum_positions b]
  change _ + (∑ c : C, Amount.read h .none * z.hits h b v (.inr c)) = _
  simp only [Amount.read_none, zero_mul, sum_const_zero, add_zero]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_eq_single dst]
  · cases n : z.near i dst <;> simp [inj_pos, hits_link, n]
  · intro j _ hj
    simp [inj_pos, hj]
  simp

theorem pairs_act (z : Loom T C) (h : R) (b : Bool) (hz : z.good h) :
    (z.pairs b).acts h := by
  unfold good at hz
  intro v
  funext dst
  change readAux h (z.pairs b).scatter (z.hits h b v) dst +
    readAux h (z.pairs b).inj (z.hits h b v) dst = v dst
  rw [center_effect, link_effect, ← Finset.sum_add_distrib]
  simp_rw [← add_mul, hz]
  simp

end Loom
end Net.Motif

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Beat
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable def st : Local T C → Place T :=
  repr (fun t => xEntry j.val (fill j p t)) (fun t => .ybox j.val (fill j p t))
    (fun _ _ => .clear) (fun _ => .clear)
noncomputable def climax : Local T C → Place T :=
  repr (fun t => .box (j.val+1) (fill j p t)) (fun t => .ybox (j.val+1) (fill j p t))
    (fun _ _ => .full) (fun _ => .full)

variable [DecidableEq T]

noncomputable def plans (z : Loom T C) (j : S) (b : Bool) : Parallel.Job
    (Sub T) (Local T C) (Idler T C j) (Place T) where
  start := st j
  prog := List.zipWith (fun r l => Pad.wrap r l 0) (march z b) (rhythm z j) ++ [Pad.nothing (climax j)]
  idle g := if g.1.val.val < j.val then .full else .clear

-- label history without coefficients
theorem flight (b : Bool) :
    (((plans z j b).child p).ops.map Hop.label) =
      (rhythm z j).map (· p) ++ [climax j p] := by
  cases b <;> rfl
theorem concludes (b : Bool) :
    ((plans z j b).child p).sink = climax j p := by
  cases b <;> rfl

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

noncomputable def trail (c : Circuit W L) (w : W) := c.ops.map (fun e => e.label w)

theorem via (c : Circuit W L) [AddMonoid A] (B : L → L → A) (w : W) :
    cost c (fun _ => B) w = toll B (c.init w) (c.trail w) := by
  unfold cost trail
  induction c.ops generalizing c with -- generalizing c nonsense
  | nil => rfl
  | cons e es ih =>
    simp only [costOf, List.map_cons, toll]
    congr 1
    exact ih ⟨e.label,es⟩

/-- property of every edge -/
noncomputable def smooth (c : Circuit W L) (r : L → L → Prop) :=
  ∀ w, (c.init w :: c.trail w).IsChain r

noncomputable def con (c d : Circuit W L) : Circuit W L := ⟨c.init,c.ops++d.ops⟩
theorem con_sink (c d : Circuit W L) (h : c.sink=d.init) : (c.con d).sink = d.sink := by
  simp [con, sink, sinkOf, List.foldl_append, ← h]
theorem con_logical {R : Type} [Fintype W] [Ring R] (h : R)
    (c d : Circuit W L) (x : W → R) :
    (c.con d).logical h x = d.logical h (c.logical h x) := by
  simp [logical, con, List.foldl_append]
theorem con_cost {I : Type} [AddMonoid I] (B : L → L → I)
    (c d : Circuit W L) (h : c.sink=d.init) (w : W) :
    (c.con d).cost (fun _ => B) w = c.cost (fun _ => B) w +
      d.cost (fun _ => B) w := by
  simpa only [cost, ← h, con, sink] using
    cost_append (fun (_:W) => B) c.init c.ops d.ops w

open Parallel

end Net.Circuit

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Account
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm' _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm'' _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.tail_none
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
theorem trail_eq (w : Local T C) :
    ((plans z j b).child p).trail w =
    [r0 z j p w, r1 z j p w, r2 z j p w, r3 z j p w, r4 z j p w, r5 z j p w,
        r6 z j p w, r7 z j p w, climax j p w] := by
  unfold Circuit.trail
  rw [show (fun e : Hop (Local T C) (Place T) => e.label w) =
    (fun l : Local T C → Place T => l w) ∘ Hop.label from rfl,
    ← List.map_map, flight]
  rfl

theorem start_eq (w : Local T C) : ((plans z j b).child p).init w = st j p w := rfl

-- simplify tactic used below

-- accounting
noncomputable def stageBill (h : ℤ) : Local T C → ℤ :=
  fun w => charge h (climax j p w) - charge h (st j p w) +
    repr (fun _ => if j.val=0 then 1 else 0) (fun _ => 0) (fun _ _ => 0) (fun _ => 2*h) w

theorem powers (h : ℤ) (hh : 2 ≤ h) (j : S) :
    1 ≤ h^j.val ∧ h^(j.val+1) ≤ h^3 ∧ h^j.val + h - 1 ≤ h^(j.val+1) := by
  have hp : 1 ≤ h^j.val := one_le_pow₀ (by omega)
  refine ⟨hp, pow_le_pow_right₀ (by omega) (show j.val+1 ≤ 3 by omega), ?_⟩
  rw [pow_succ]
  nlinarith

theorem detailed (h : ℤ) (hh : 2 ≤ h) (w : Local T C) :
    ((plans z j b).child p).cost (fun _ => allowance h) w = stageBill (C:=C) j p h w := by
  have ⟨hp,hb,hc⟩ := powers h hh j
  have hq : 1 ≤ h^3 := one_le_pow₀ (by omega)
  rw [Circuit.via, start_eq, trail_eq]
  unfold stageBill
  rcases w with x|y|⟨u,v⟩|i
  all_goals
    (simp only [st, r0, r1, r2, r3, r4, r5, r6, r7, climax, repr])
  · simp only [Circuit.toll, stay_allowance]
    unfold allowance
    cases e : (decide (j.val=0))
    · have e := of_decide_eq_false e
      simp [xEntry, charge, isOp, e] -- abs
      simp (disch := omega) only [abs_of_nonneg]
      linarith
    · have e := of_decide_eq_true e
      simp [xEntry, charge, isOp, e]
      simp (disch := omega) only [abs_of_nonneg]
      linarith
  · simp [Circuit.toll, allowance, charge, isOp]
    simp (disch := omega) only [abs_of_nonneg]; omega
  · cases e : z.near u v
    · simp [Circuit.toll, allowance, charge, isOp, abs_of_nonneg (show 0 ≤ h^3 by omega)]
    simp [Circuit.toll, allowance, charge, isOp]
    simp (disch := omega) only [abs_of_nonneg]; omega
  simp [Circuit.toll, allowance, charge, isOp]
  simp (disch := omega) only [abs_of_nonneg]; omega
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
noncomputable def boundary (n : ℕ) : Bank T C → Place T
| .inl t => xEntry n t
| .inr (.inl t) => .ybox n t
| .inr (.inr (k,_,_)) => if k.val < n then .full else .clear

noncomputable def stage (j : S) (b : Bool) : Circuit (Bank T C) (Place T) :=
  (plans z j b).weave (parcel j)

theorem enter (j : S) (b : Bool) : (stage z j b).init =
    boundary j.val := by
  funext w
  rcases w with x|y|⟨k,p,a⟩
  · simp [stage, Job.weave, plans, join, st, splitBank, boundary, repr, lx]
  · simp [stage, Job.weave, plans, join, st, splitBank, boundary, repr, ly]
  by_cases e : k=j
  · subst k; cases a with
    | inl uv => cases uv; simp [stage, Job.weave, plans, st, repr, splitBank, boundary, aux]
    | inr r => simp [stage, Job.weave, plans, st, repr, splitBank, boundary, aux]
  simp [stage, Job.weave, plans, splitBank, boundary, e]

theorem leave (j : S) (b : Bool) : (stage z j b).sink =
    boundary (j.val+1) := by
  unfold stage; rw [Job.sink_weave]
  simp_rw [concludes]
  funext w
  rcases w with x|y|⟨k,p,a⟩
  · simp [plans, splitBank, boundary, climax, repr, lx, xEntry]
  · simp [plans, splitBank, boundary, climax, repr, ly]
  by_cases e : k=j
  · subst k; cases a with
    | inl uv => cases uv; simp [plans, splitBank, boundary, climax, repr, aux]
    | inr r => simp [plans, splitBank, boundary, climax, repr, aux]
  have hf : k.val < j.val + 1 ↔ k.val < j.val := by
    have : k.val ≠ j.val := fun x => e (Fin.ext x)
    omega
  simp [plans, splitBank, boundary, e, hf]

noncomputable def tribute (h : ℤ) (j : S) : Bank T C → ℤ
| .inl _ => if j.val=0 then 1 else 0
| .inr (.inl _) => 0
| .inr (.inr (_k,_,.inl _)) => 0
| .inr (.inr (k,_,.inr _)) => if k=j then 2*h else 0

theorem stage_cost (j : S) (b : Bool) (h : ℤ) (hh : 2 ≤ h) (w : Bank T C) :
    (stage z j b).cost (fun _ => allowance h) w =
      charge h (boundary (j.val+1) w) - charge h (boundary j.val w) +
        tribute h j w := by
  rw [stage, Job.cost_weave _ _ _ (stay_allowance _)]
  simp_rw [Function.comp_apply]
  rcases w with x|y|⟨k,p,a⟩
  · simp [splitBank, join, Beat.detailed z j _ _ h hh, stageBill, st, climax,
      repr, lx, boundary, tribute, xEntry]
  · simp [splitBank, join, Beat.detailed z j _ _ h hh, stageBill, st, climax,
      repr, ly, boundary, tribute]
  by_cases e : k=j
  · subst k; rcases a with ⟨x,y⟩|_ <;>
      simp [splitBank, join, Beat.detailed z j _ _ h hh, stageBill, st, climax,
        repr, aux, boundary, tribute]
  have hf : k.val < j.val + 1 ↔ k.val < j.val := by
    have : k.val ≠ j.val := fun x => e (Fin.ext x)
    omega
  cases a <;> simp [splitBank, join, boundary, tribute, e, hf]

variable [Fintype T] [Fintype C] {R : Type} [Ring R]

noncomputable def update (b : Bool) (w : Bank T C → R) : Bank T C → R
| .inl t => if b then w (xW t) - w (yW t) else w (xW t)
| .inr (.inl t) => if b then w (yW t) else w (yW t) + w (xW t)
| .inr (.inr r) => w (.inr (.inr r))

/-- fixed circuit -/
noncomputable def net : Circuit (Bank T C) (Place T) :=
  ((stage z 0 false).con (stage z 1 true)).con (stage z 2 false)
omit [Fintype T] [Fintype C] in
theorem bridge0 : (stage z 0 false).sink = (stage z 1 true).init :=
  (leave z 0 _).trans (enter z 1 _).symm
omit [Fintype T] [Fintype C] in
theorem bridge1 : ((stage z 0 false).con (stage z 1 true)).sink = (stage z 2 false).init :=
  (con_sink _ _ (bridge0 z)).trans ((leave z 1 _).trans (enter z 2 _).symm)

omit [Fintype T] [Fintype C] in
theorem init_net : (net z).init = boundary 0 := enter z 0 _
omit [Fintype T] [Fintype C] in
theorem sink_net : (net z).sink = boundary 3 :=
  (con_sink _ _ (bridge1 z)).trans (leave z 2 _)

noncomputable def perm : Bank T C → Bank T C
| .inl t => yW t
| .inr (.inl t) => xW t
| .inr (.inr r) => .inr (.inr r)
omit [DecidableEq T] [Fintype T] [Fintype C] in
theorem involutive : Function.Involutive (perm (T:=T) (C:=C)) := by rintro (_|_|_); all_goals rfl
noncomputable def route := Equiv.mk (perm (T:=T) (C:=C)) perm involutive involutive
noncomputable def sign : Bank T C → R
| .inr (.inl _) => -1
| _ => 1

omit [Fintype T] [Fintype C] in
theorem cost_net (h : ℤ) (hh : 2 ≤ h) (w : Bank T C) :
    (net z).cost (fun _ => allowance h) w =
    charge h ((net z).sink w) - charge h ((net z).init w) +
      (tribute h 0 w + tribute h 1 w + tribute h 2 w) := by
  rw [init_net, sink_net, net, con_cost _ _ _ (bridge1 z), con_cost _ _ _ (bridge0 z),
    stage_cost _ _ _ _ hh, stage_cost _ _ _ _ hh, stage_cost _ _ _ _ hh]
  -- numeric fin
  change (charge h (boundary 1 w) - charge h (boundary 0 w) + _ + (charge h (boundary 2 w) - charge h (boundary 1 w) + _) +
    (charge h (boundary 3 w) - charge h (boundary 2 w) + _)) = _
  abel

end Carnival
end Net.Motif

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Triple
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
theorem dotinc (a b : Triple J) (v : R) :
    ∑ c : J, (if c ∈ a.val then v else 0) * (if c ∈ b.val then 1 else 0) =
      common a b • v := by
  calc
   _ = ∑ c : J, if c ∈ a.val ∩ b.val then v else 0 := by
    refine sum_congr rfl ?_
    intro c _
    split_ifs <;> simp_all
   _ = common a b • v := by
    classical
    -- use sum_ite
    simp_rw [← Finset.sum_filter]
    have hh : (univ.filter fun x : J => x ∈ a.val ∩ b.val) = (a.val ∩ b.val : Finset J) := by ext; simp
    simp only [hh, sum_const, common]

end Triple
end Net

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Count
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
namespace Carnival
open Finset Place
variable {T C : Type} (z : Loom T C) [DecidableEq T] [Fintype T] [Fintype C]
noncomputable def bulk (h : ℤ) : ℤ :=
  ∑ w, (net z).cost (fun _ => allowance h) w

-- cost per kind of wire, surcharge only opening xdata
omit [Fintype T] [Fintype C] in
theorem bulk_data (h : ℤ) (hh : 2 ≤ h) (a : Keys T) :
    (net z).cost (fun _ => allowance h) (xW a) = h^3 ∧
    (net z).cost (fun _ => allowance h) (yW a) = h^3-1 := by
  simp [cost_net z h hh, sink_net, init_net, boundary, tribute, xW, yW, charge, xEntry]

omit [Fintype T] [Fintype C] in
theorem bulk_aux (h : ℤ) (hh : 2 ≤ h) (j : S) (p : Sub T) :
    (∀ x : T×T, (net z).cost (fun _ => allowance h) (qW j p (.inl x)) = h^3) ∧
    (∀ c : C, (net z).cost (fun _ => allowance h) (qW j p (.inr c)) = h^3+2*h) := by
  fin_cases j <;>
    (first | (simp [S, cost_net z h hh, sink_net, init_net, boundary, qW, charge, tribute]; all_goals first | (norm_num [S, cost_net z h hh, sink_net, init_net, boundary, qW, charge, tribute]; done) | rfl | decide) | (norm_num [S, cost_net z h hh, sink_net, init_net, boundary, qW, charge, tribute]; done) | norm_num [S, cost_net z h hh, sink_net, init_net, boundary, qW, charge, tribute])

theorem sum_total (h : ℤ) (hh : 2 ≤ h) :
    bulk z h = (Fintype.card (Bank T C) : ℤ)*h^3-(Fintype.card T)^3 +
      2*h*3*(Fintype.card T)^2*(Fintype.card C) := by
  unfold bulk
  simp_rw [Fintype.sum_sum_type]
  simp_rw [show ∀ a, (net z).cost (fun _ => allowance h) (.inl a) = h^3 from fun a => (bulk_data z h hh a).1,
    show ∀ a, (net z).cost (fun _ => allowance h) (.inr (.inl a)) = h^3-1 from fun a => (bulk_data z h hh a).2]
  simp_rw [Fintype.sum_prod_type]
  -- Sum Aux now
  simp_rw [Fintype.sum_sum_type]
  simp_rw [show ∀ j p a, (net z).cost (fun _ => allowance h) (.inr (.inr (j,p,.inl a))) =
        h^3 from fun j p a => (bulk_aux z h hh j p).1 a,
    show ∀ j p a, (net z).cost (fun _ => allowance h) (.inr (.inr (j,p,.inr a))) =
        h^3+2*h from fun j p a => (bulk_aux z h hh j p).2 a]
  simp [Bank, Keys, S, Sub, Aux]
  ring

end Carnival

theorem size (C : Type) [Fintype C] : Fintype.card (Bank Piece C) =
    2*4227952113000000 + 3*161700^2*(161700^2+Fintype.card C) := by
  simp only [Bank, Fintype.card_sum, Fintype.card_prod, Aux, Fintype.card_sum]
  simp only [S, Keys, Sub, Fintype.card_fun, v, Fintype.card_fin]
  ring

theorem gap {C : Type} [Fintype C] (e : Fintype.card C ≤ 101) (z : Loom Piece C) :
    (Carnival.bulk z 100 : ℝ) / (Fintype.card (Bank Piece C)) <
      (radix:ℝ) ^ sigma := by
  -- (radix)^sigma ≥ radix*(1 - radix/2^64)
  have r0 : (0:ℝ) < radix := by norm_num [radix]
  have hg : (radix:ℝ) * (1-(radix:ℝ)/(2^64)) ≤ (radix:ℝ)^sigma := by
    have hb : -(radix:ℝ) / 2^64 ≤ Real.log (radix:ℝ) * (-(1:ℝ)/2^64) := by
      have hl := Real.log_le_sub_one_of_pos r0
      linarith
    have := Real.add_one_le_exp (Real.log radix * (-(1:ℝ)/2^64))
    unfold sigma
    simp only [sub_eq_add_neg]; rw [ Real.rpow_add r0, Real.rpow_one,
      Real.rpow_def_of_pos r0]
    apply mul_le_mul_of_nonneg_left _ r0.le
    linarith
  apply lt_of_lt_of_le _ hg
  rw [Carnival.sum_total z 100 (by decide), size, v]
  push_cast
  norm_num [radix]
  -- linarith
  rw [div_lt_iff₀ (by positivity)]
  have e2 : (Fintype.card C : ℝ) ≤ 101 := by exact_mod_cast e
  linarith
end Net.Motif

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Reward
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Beat.march_len _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Beat.rhythm_len _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.book
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Triple
open Finset Tensor Matrix
variable {J R : Type} [Fintype J] [DecidableEq J] [CommRing R]

theorem dot_inc (a b : Triple J) :
    oneIn R a ⬝ᵥ oneIn R b = (common a b : R) := by
  simpa only [dotProduct, oneIn, nsmul_eq_mul, mul_one] using dotinc a b (1:R)
theorem measured (a b : Triple J) :
    back a ⬝ᵥ oneIn ℚ b = ((common a b : ℚ)-1)/2 := by
  simp only [back, smul_dotProduct, sub_dotProduct, smul_eq_mul, dot_inc, dot_total]
  ring

-- pick pivot interior avoiding second line for rational
omit [Fintype J] in
theorem exclusive (a b : Triple J) (d : a ≠ b) : ∃ i, i∈a.val ∧ i∉b.val := by
  by_contra! e
  have : a.val ⊆ b.val := fun i hi => e i hi
  exact d (Subtype.ext (eq_of_subset_of_card_le this (by rw [a.property,b.property])))

theorem ratPermission (t u : Triple J) (adj : t=u ∨ bit.near t u = true) :
    Nonempty (License (Triple J) J ℚ (fun _ => True) rational t u) := by
  have m : ∀ a, a=t ∨ a=u → ∀ b, b=t ∨ b=u →
      back a ⬝ᵥ oneIn ℚ b = if a=b then 1 else 0 := by
    intro a ha b hb
    rw [measured]
    by_cases q : a=b
    · subst b; norm_num
    have r : common a b = 1 := by
      rcases adj with rfl|x
      · simp_all
      simp [bit] at x
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      all_goals first | contradiction | exact x | exact common_symm _ _ |>.trans x
    simp [q,r]
  by_cases e : t=u
  · subst u
    obtain ⟨i,hi⟩ : t.val.Nonempty := card_pos.mp (by rw [t.property]; decide)
    apply License.byNotch (oneIn ℚ) back m (fun _ => i) (fun ht => by contradiction)
    intro a h b k
    simp_all [oneIn]
  obtain ⟨i, h1, h2⟩ := exclusive t u e
  obtain ⟨j, h3, h4⟩ := exclusive u t (Ne.symm e)
  let pid : Triple J → J := fun a => if a=t then i else j
  have ds : pid t ≠ pid u := by
    have : i ≠ j := fun o => h4 (o ▸ h1)
    simpa [pid, Ne.symm e]
  apply License.byNotch (oneIn ℚ) back m pid (fun _ => ds)
  intro a h b k
  -- target
  rcases h with h|h <;> rcases k with k|k <;> simp [h,k,pid,e,Ne.symm e,oneIn,h1,h2,h3,h4]

end Net.Triple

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
noncomputable abbrev FPbit := Bank Piece Core

theorem volume : Fintype.card Point = radix := by simp [Point,Core,S,radix]

noncomputable def circuit : Circuit FPbit Mark := net (Triple.bit)

theorem usage (a b : Mark) (x : Place.road align a b) : ∃ l : List (Outer Point ℚ),
    addressFrame b - addressFrame a = (l.map value).sum ∧ (l.length : ℤ) ≤ allow a b := by
  by_cases e : a=b
  · subst a
    exact ⟨[],by simp,by simp⟩
  let : Nonempty Piece := pieces
  have g : ∀ t u, align t u → t≠u := by
    rintro t u n q; subst u; simp [align, Triple.bit] at n
  have hs := Or.resolve_left
    (Halo.passes Triple.rational (fun _ => True) align (Triple.ratPermission) g a b x) e
  simpa only [addressFrame, Core, allow,Fintype.card_fin, Nat.cast_ofNat] using
    (release_order Triple.rational a b hs (notOpening a b x e))

theorem bound :
    ((∑ w : FPbit, circuit.cost (fun _ => allow) w : ℤ) : ℝ) / Fintype.card FPbit <
      (Fintype.card Point : ℝ)^Motif.sigma := by
  rw [volume]
  exact gap (C:=Core) (by simp [Core]) (Triple.bit)
end Net.Shuttle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Scalar
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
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
theorem back : c.ph (-1) = -c.i := rfl

end Quarter
end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Butter
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable def A (inv : Bool) : Mat B R := Matrix.of fun x y => if x=y then c.glaze inv else c.streak inv
end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Special
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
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

-- tensor product of direction shifts in every address bit. The weight flips
-- sign on coordinates in partnership with the endpoint correction vector.
noncomputable def tint (q : Addr J) (x : Addr J) := weight x + exp2 (q ⬝ᵥ x)

-- true unnormalized Hadamard via completed forward. Correction wrappers
-- swap inversion profile inv ↦ flipped inv (arbitrary by using identity
-- per coord where not flipped). ASM can generate diagonal multipliers.
noncomputable def allC (inv : J → Bool) : Walsh.Field J R := mat fun j => A c (inv j)
end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Stamp
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Walsh
open Finset Matrix Tensor Motif _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo
variable {J T : Type} [DecidableEq J] [Fintype J] [DecidableEq T]

structure Stamp (J : Type) where
  v : Addr J
  night : Bool

noncomputable def bill (v : Stamp J) : Addr J → Clock :=
  fun x => (if v.night then -1 else 1)*digit (v.v ⬝ᵥ x)

end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dusk_Trail
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.lift_congr _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Dusk
open Code Bits Net.Walsh

variable (k : ℕ)

theorem phased (j : Clock) (x : Grain k) :
    lunarPhase j (mark x)=mark ((gaunt k).ph j*x) := by
  unfold lunarPhase Quarter.ph
  split; simp
  split; exact lunatic ..
  split; simp
  simp [lunatic]

theorem shone (s : Bool) (x : Grain k) :
    join_ (!s) (mark x) = mark ((gaunt k).streak s*x) := by
  rw [joined]
  cases s <;> simp [Quarter.glaze,Quarter.streak, sub_eq_add_neg]

end Dusk

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Bound
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open Prog
variable {X Y Z : Type*}

namespace Sized
variable {a d : X → ℝ} {b c : X → ℕ} {p q r : X → Tree}
theorem natural (h : Task b p q) : Sized (fun x => (b x:ℝ)+1) p q :=
  ⟨fun x => by linarith [Nat.cast_nonneg (α:=ℝ) (b x)],
   b,h,1,by simp⟩

theorem release (h : Sized a p q) : Task (fun x => ⌈a x⌉₊) p q := by
  obtain ⟨_,b,ht,D,hd⟩ := h
  apply ht.bound D
  intro x
  suffices (b x:ℝ)+1 ≤ (D*(⌈a x⌉₊+1:ℕ) : ℕ) by exact_mod_cast this
  specialize hd x
  push_cast
  calc
   _ ≤ (D:ℝ)*a x := hd
   _ ≤ _ := by gcongr; linarith [Nat.le_ceil (a x)]

end Sized
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Order
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.later _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.later _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_check _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_exchange _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Finset

namespace Series
variable {A B C : Type}
noncomputable def arbitrary (A : Type) [Fintype A] : Series A :=
  fixed Finset.univ.toList (Finset.nodup_toList _) (by simp)

end Series
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Lens
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
/-! Math interface. Lens orders a selected address relative to the
contiguous tape address Ω. Does not by itself encode any complexity assumptions. -/
open Matrix Finset

namespace Optic
variable {A B O I K J L M R : Type}

/-- focus on a subfield (spectator extends on left) -/
noncomputable def dig (o : Lens O I K) (d : Lens I J L) : Lens O J (L × K) :=
  (o.trans (d.prodCongr (.refl K))).trans (Equiv.prodAssoc _ _ _)
theorem focus (o : Lens O I K) (d : Lens I J L)
    (m : (J→A)→(J→B)) :
    everywhere o (everywhere d m) = everywhere (dig o d) m := rfl

end Optic
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Relay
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
variable {I J : Type} {r : Regime I} {n l : I→ℕ}

namespace Station
variable {A B : I→Type} {s : (i:I)→Series (A i)} {t : (i:I)→Series (B i)}

theorem fixed (x : Series J) (h : 1 ≤ x.count) : Station r (fun _ => x) :=
  ⟨fun _ => h,Rip.header (fun _ => h) (Regime.fixed _)⟩

end Station
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Adopt
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.later _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.later _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_check _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_exchange _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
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
namespace Adopt
variable {s : Series I} {t : Series J} {u : Series K} {v : Series C}

theorem cost (e : Adopt s t) : s.count=t.count := by
  have eq := congrArg List.length (e.route (fun _ => Code.Tree.atom false))
  simpa [Series.card] using eq.symm -- simp to Fintype no instance, s t

theorem packet (e : Adopt s t) (f : J → Code.Tree) :
    stripe t f = stripe s (f ∘ e.cast) := by rw [stripe_eq,e.route,stripe_eq]

end Adopt
open Code
namespace Fleet
variable {A B M N : I→Type} {s : (i:I)→Series (A i)} {d : (i:I)→Series (B i)}
variable {t : (i:I)→Series (M i)} {u : (i:I)→Series (N i)}
variable {l : I → ℕ} {r : Regime I}
theorem align (f : (i:I)→A i→Tree) (g : (i:I)→B i→Tree)
    (hs : ∀ i,Adopt (s i) (t i)) (hd : ∀ i,Adopt (d i) (u i))
    (h : Fleet r l t u (fun i => f i ∘ (hs i).cast.symm)
        (fun i => g i ∘ (hd i).cast.symm)) :
    Fleet r l s d f g := by
  have a : stackRun t (fun i => f i ∘ (hs i).cast.symm)=stackRun s f := by
    funext i; simp [stackRun,(hs i).route,Function.comp_def] -- stripe eq simpl
  have b : stackRun u (fun i => g i ∘ (hd i).cast.symm)=stackRun d g := by
    funext i; simp [stackRun,(hd i).route,Function.comp_def]
  unfold Fleet at *
  rw [a,b] at h
  simpa only [(hs _).cost] using h

end Fleet
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Slot
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.pieces _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Dims
variable {A F T U C : Type} {D P R S B : Tape}
variable {a : Series A} {f : Series F} {t : Series T} {u : Series U} {c : Series C}

/-! Change of flat physical key to a run of variable-width fields,
with Dims segments on both sides. Adopt ensures tabulation byte-compatible.
Explicit Lens accessors make logic independent of any layout compatibility
assumptions. Insert/remove/tune one and two identical fields. -/

namespace Axis
variable {E : Axis a P t R u S}
noncomputable def tune (e : Axis a P t R u S) (d : (T × U) ≃ (T × U)) : A ≃ A where
  toFun x := e.bridge x (d (e.pair x))
  invFun x := e.bridge x (d.symm (e.pair x))
  left_inv _ := by simp
  right_inv _ := by simp

end Axis
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Thread
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable abbrev threads := (Track x n).via (fromOrder f X)
noncomputable abbrev pullback : Adopt (threads x f) (Track x n) := (Adopt.turn _ _).back

noncomputable def undye {d} (e : Seal x d) : Seal (threads x f) (Rack d n) :=
  (pullback x f).thenDo (park x d e n)

end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Pleat
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Dims
variable {X J : Type} (s : Series X)

theorem jack_n {m n} (e : m=n) (x : Fin m→X) (i : Fin m) :
    (jack s e).cast x (i.cast e) = x i := by subst n; rfl

variable {m n : ℕ}
-- state both orientations via left access and right access.
theorem spire_n (x : Fin m→X) (y : Fin n→X) :
    (∀i:Fin m,(spire s n m).cast (x,y) (Fin.castAdd n i)=x i) ∧
    (∀i:Fin n,(spire s n m).cast (x,y) (Fin.natAdd m i)=y i) := by
  induction m with
  | zero =>
    refine ⟨fun i => i.elim0,fun i => ?_⟩
    change (jack s _).cast y _=_
    rw [show Fin.natAdd 0 i = i.cast (Nat.zero_add _).symm by apply Fin.ext; simp ]
    exact jack_n s _ y i
  | succ m ih =>
    obtain ⟨e,f⟩ := ih (Loom.join.symm x |>.2)
    let v := Loom.join.symm x |>.2
    let a := (spire s n m).cast (v,y)
    let q : Fin (m+n+1) → X := Loom.join (x 0,a)
    have t : m+n+1=m+1+n := by omega
    change (∀i,(jack _ t).cast q _=_) ∧ (∀i,(jack _ t).cast q _=_)
    constructor
    · intro i; refine Fin.cases ?_ (fun j => ?_) i
      · rw [show Fin.castAdd n (0:Fin (m+1)) = (0:Fin (m+n+1)).cast t from rfl, jack_n]; rfl
      rw [show Fin.castAdd n j.succ = (Fin.castAdd n j).succ.cast t from rfl,jack_n]
      simpa only [q,Loom.tail_j,Loom.leave,a,v] using e j -- q unneeded
    intro i
    rw [show Fin.natAdd (m+1) i = (Fin.natAdd m i).succ.cast t by apply Fin.ext; simp only [Fin.val_natAdd,Fin.val_cast,Fin.val_succ]; omega,
      jack_n]
    simpa only [q,Loom.tail_j] using f i

theorem sheet_no (x : Fin m→Fin n→X) (i : Fin m) (k : Fin n) :
    (sheet s n m).cast x (finProdFinEquiv (i,k)) = x i k := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    let a := Loom.join.symm x |>.2
    let v := (sheet s n m).cast a
    have h : n+m*n=(m+1)*n := by ring
    change (jack s h).cast ((spire s (m*n) n).cast (x 0,v)) _=_
    obtain ⟨z,e⟩ := spire_n s (x 0) v -- left n right m*n
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [show finProdFinEquiv (0,k) = (Fin.castAdd (m*n) k).cast h by
          apply Fin.ext
          change _+n*0=_
          simp,
        jack_n,z]
    rw [show finProdFinEquiv (i.succ,k) = (Fin.natAdd n (finProdFinEquiv (i,k))).cast h by
        apply Fin.ext
        change k.val+n*(i.val+1)= n+(k.val+n*i.val)
        ring, jack_n,e]
    exact ih _ i

noncomputable def curl (f : J ≃ Fin m) (n : ℕ) :
    Adopt (threads (Track s n) f) (Track s (m*n)) :=
  (pullback _ _).thenDo (sheet s n m)

theorem curl_p (f : J ≃ Fin m) (x : J→Fin n→X) (i : J) (k : Fin n) :
    (curl s f n).cast x (finProdFinEquiv (f i,k)) = x i k := by
  change (sheet s n m).cast _ _ = _
  rw [sheet_no]
  change x (f.symm _) _=_
  rw [f.symm_apply_apply]

-- exponent succ
noncomputable def han (f : J ≃ Fin m) (n : ℕ) :
    Adopt (threads (Track s n) f) (Track s (n*m)) :=
  (curl s f n).thenDo (jack s (Nat.mul_comm ..))
theorem handled (f : J≃Fin m) (x : J→Fin n→X) (i : J) (k : Fin n) :
    (han s f n).cast x (place_ f n (i,k))=x i k := by
  change (jack s (Nat.mul_comm ..)).cast ((curl s f n).cast x) (Fin.cast (Nat.mul_comm ..) _) = _
  rw [jack_n]; exact curl_p ..
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Oracle
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open Prog
variable {X Y Z : Type*}
namespace Tunnel
variable {o : Oracle X} {w u : Y → ℝ} {a b : Y → List X} {p q r : Y → Tree}
theorem walkway (h : Sized w p q) : Tunnel o w (fun _ => []) p q := by
  obtain ⟨i,d,⟨c,K,e⟩,J,v⟩ := h
  refine ⟨i,c,K*J,fun x parent env D _ z => ?_⟩
  refine (Meter.cast (e x (parent::env) z)).mono ?_
  simp [Oracle.reserve]; rw [mul_assoc]
  gcongr
  exact v x

end Tunnel
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Recurse
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open Prog
variable {X Y Z : Type*}
namespace Tunnel
theorem solve (o : Oracle X) {w : X→ℝ} {a : X → List X}
    (h : Tunnel o w a o.query o.reply)
    (pos : ∀ x,1 ≤ o.fare x)
    (hw : ∀ x, w x ≤ o.fare x)
    (eps : ℝ) (he : 0<eps)
    (budget : ∀ x, o.reserve (a x)+eps*o.fare x ≤ o.fare x)
    (height : X→ℕ) (order : ∀ x y, y∈a x → height y < height x) :
    Sized o.fare o.query o.reply := by
  obtain ⟨_,c,K,g⟩ := h
  obtain ⟨D,t⟩ := exists_nat_gt ((K:ℝ)/eps)
  have ke : (K:ℝ) ≤ D*eps := by
    exact ((div_lt_iff₀ he).mp t).le
  have hh (x : X) (env : Env) : Acc (c::env) c (o.query x) (o.reply x) ((D:ℝ)*o.fare x) := by
    suffices hz : ∀ n, ∀ y, height y=n →
        Acc (c::env) c (o.query y) (o.reply y) ((D:ℝ)*o.fare y) by exact hz _ _ rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx r
      specialize g x c env D (fun y hy => ih _ (by rw [← hx]; exact order x y hy) _ rfl) r
      refine g.mono ?_
      calc
       _ ≤ ((D:ℝ)*eps)*o.fare x+D*o.reserve (a x) := by
        have f := pos x
        have wp := hw x
        -- K≥0 w≤fare, Ke, fare≥0
        exact add_le_add (le_trans (by gcongr : (K:ℝ)*w x ≤ (K:ℝ)*o.fare x)
          (mul_le_mul_of_nonneg_right ke (by linarith))) (le_refl _)
       _ ≤ _ := by
        rw [mul_assoc, ← mul_add,add_comm (eps*o.fare x)]
        gcongr; exact budget _
  -- directly wraps Fits, use ceil
  refine ⟨pos,fun x => ⌈(D:ℝ)*o.fare x⌉₊+1, ?_, D+3,fun x => ?_⟩
  · refine ⟨.tie c,1,fun x env r => ?_⟩
    obtain ⟨n,v,e⟩ := hh x env r
    apply (e.tie).mono
    dsimp only; rw [one_mul]
    have : n ≤ ⌈(D:ℝ)*o.fare x⌉₊ := by
      exact_mod_cast v.trans (Nat.le_ceil _)
    omega
  push_cast
  have z := pos x
  have p : 0≤(D:ℝ)*o.fare x := by exact mul_nonneg (by positivity) (by linarith)
  have v := Nat.ceil_lt_add_one p
  linarith

theorem drift (o : Oracle X) {w : X→ℝ} {a : X → List X}
    (h : Tunnel o w a o.query o.reply)
    (tight : ∀ x, w x + o.reserve (a x) ≤ o.fare x)
    (height : X→ℕ) (order : ∀ x y, y∈a x → height y < height x)
    (e : ∀ x, 1≤o.fare x) :
    Sized o.fare o.query o.reply := by
  obtain ⟨_,c,K,g⟩ := h
  have hh (x : X) (env : Env) : Acc (c::env) c (o.query x) (o.reply x) ((K:ℝ)*o.fare x) := by
    suffices hz : ∀ n, ∀ y, height y=n →
        Acc (c::env) c (o.query y) (o.reply y) ((K:ℝ)*o.fare y) by exact hz _ _ rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx r
      apply (g x c env K (fun y hy => ih _ (by rw [← hx]; exact order x y hy) _ rfl) r).mono
      rw [← mul_add]; gcongr; exact tight _
  refine ⟨e,fun x => ⌈(K:ℝ)*o.fare x⌉₊+1, ?_, K+3,fun x => ?_⟩
  · refine ⟨.tie c,1,fun x env r => ?_⟩
    obtain ⟨n,v,d⟩ := hh x env r
    apply (d.tie).mono
    dsimp only; rw [one_mul]
    have : n ≤ ⌈(K:ℝ)*o.fare x⌉₊ := by exact_mod_cast v.trans (Nat.le_ceil _)
    omega
  push_cast
  have z := e x
  have v := Nat.ceil_lt_add_one (show 0≤(K:ℝ)*o.fare x from mul_nonneg (by positivity) (by linarith))
  linarith
end Tunnel

namespace Sized
variable {w s : X → ℝ} {p f : X → Tree}
theorem suspend (g : X → Task.Event X)
    (h : Sized w p fun x => Task.Event.signal p f x (g x)) (hg : ∀ x, Task.Event.sound p f x (g x))
    (ss : ∀ x : X,1 ≤ s x)
    (ht : ∀ x : X, w x + (match g x with | .done => 0 | .jump y => s y | .ask y _ z => s y+s z) ≤ s x) :
    Sized s p f := by
  obtain ⟨po,b,d,D,v⟩ := h
  have pr (x) : 0 ≤ (D:ℝ)*s x := by
    exact mul_nonneg (by positivity) (by have := ss x; linarith)
  let m := fun x => ⌊(D:ℝ)*s x⌋₊
  have eq (x) : b x + 1 + Task.Event.more m (g x) ≤ m x := by
    unfold m; rw [Nat.le_floor_iff (pr x)]
    push_cast
    specialize ht x; specialize v x
    have he := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) D)
    cases e : g x with
    | done =>
      rw [e] at he; simp only [add_zero] at he; simpa [Task.Event.more] using le_trans v he
    | jump y =>
      rw [e] at he
      dsimp only [Task.Event.more] at *
      rw [mul_add] at he
      linarith [Nat.floor_le (pr y)]
    | ask y _ z =>
      rw [e] at he
      dsimp only [Task.Event.more] at *
      push_cast; simp_rw [mul_add] at he
      linarith [Nat.floor_le (pr y),Nat.floor_le (pr z)]
  refine ⟨ss,m, Task.loop g d hg eq,D+1,fun x => ?_⟩
  push_cast
  dsimp [m]
  linarith [ss x,Nat.floor_le (pr x)]

end Sized
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Binary
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
variable {I : Type}
namespace Tunnel
variable {f s : I→ℝ} {p q t : I→Tree}
variable (nest : I→ Option (I × I))

variable (start : Carries f p (crest nest p q t))
variable (finish : Carries (fun x:Twins nest => f x.main) (fun x => issue nest x q t) (fun x => q x.main))

theorem twin (u : ∀ i,1 ≤ s i)
    (paid : ∀ i,(f i + ((nest i).map (fun (a,b) => s a+s b)).getD 0) ≤ s i)
    (k : I→ℕ) (v : ∀ x:Twins nest,k x.x<k x.main ∧ k x.y<k x.main)
    (start : Carries f p (crest nest p q t))
    (finish : Carries (fun x:Twins nest => f x.main) (fun x => issue nest x q t) (fun x => q x.main)) :
    Sized s p q := by
  classical
  let o : Oracle I := ⟨s,p,q⟩
  let get i := wing nest p q t i
  let K i := (nest i).isSome
  let need i := ((nest i).map (fun (a,b) => [a,b])).getD []
  apply drift (w:=f) (a:=need) o (join (walkway start.runs) (fork (o:=o) (p:=get) K ?_ ?_))
    (fun i => ?_) k (fun i y d => ?_) u
  · let X := {i // K i=false}
    have eq (x:X) : nest x.val=Option.none := by
      have := x.property
      cases e:nest x.val <;> simp [K,e] at *
    have hv : (fun i:X => need i.val)=fun _ => [] := funext (by simp [need,eq])
    have e : (fun i:X => get i.val)=fun i => q i.val := funext (by simp [get,wing,eq])
    change Tunnel o _ (fun i:X => need i.val) (fun i => get i.val) _
    rw [hv,e]
    apply walkway
    exact (Sized.natural (Task.self (b:=fun _ => 0))).mono (by simpa using fun x:X => start.budget x.val)
  · let X := {i // K i=true}
    let b (x : X) : Twins nest :=
      { main := x.val
        x := ((nest x.val).get x.property).1
        y := ((nest x.val).get x.property).2
        agree := by
          rw [Prod.mk.eta,Option.some_get] }
    let y := fun x:X => f x.val
    have vl := fun x:X => start.budget x.val
    have hx := (summon (o:=o) (fun x:X => (b x).x) (w:=y) vl).surround (fun x=>Tree.fork (p (b x).y) (t x.val))
    have hd := ((summon (o:=o) (fun x:X => (b x).y) (w:=y) vl).surround (fun x=>t x.val)).surround
      (fun x=>q (b x).x)
    have bv : Carries y (fun x => crest nest p q t x.val) (fun x => crest nest p q t x.val) :=
      (Carries.idles (start.budget) start.out).slide (fun x:X => x.val)
    have hm := bv.out.right (p:=fun x => Tree.atom (K x.val)) (q:=fun x:X => wing nest p q t x.val) -- args?
    have eq (x:X) : nest x.val=some ((b x).x,(b x).y) := (b x).agree
    simp only [wing,eq] at hm
    have fy := finish.slide b
    have vh := fy.small.left (q:=fun x => Tree.fork (q (b x).y) (t x.val))
    have e1 := Carries.swap vl vh (Volume.right hm)
    let v2 := fy.small.right (p:=fun x => q (b x).x)
    have e2 := Carries.swap vl v2 vh
    have mv := (((hx.join (walkway (o:=o) e1.runs)).join hd).join
      (walkway (o:=o) (e2.runs.chain fy.runs)))
    simpa only [get,wing,need,eq,Option.map_some,Option.getD_some,List.append_nil,List.singleton_append,
      o,Function.comp_def] using mv
  · specialize paid i; cases e:nest i with
    | none => simpa [need,Oracle.reserve,e] using paid
    | some j =>
      obtain ⟨a,b⟩ := j
      simpa [need,Oracle.reserve,e,o] using paid
  · cases e:nest i with
    | none => simp [need,e] at d
    | some j =>
      obtain ⟨a,b⟩ := j
      have hs := v (⟨i,a,b,e⟩)
      simp [need,e] at d
      rcases d with rfl|rfl
      exacts [hs.1,hs.2]

end Tunnel
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fix_Roster
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fix
open Code

variable {A B : Type}
noncomputable def draw (y : Key) (l : Store A) := l.flatMap (leaf y)
noncomputable def select (b : Bool) (x : Key × A) : Store A :=
  x.1.casesOn [] fun c t => if c=b then [(t,x.2)] else []
noncomputable def filter (b : Bool) (x : Store A) := x.flatMap (select b)

theorem read_filter (b : Bool) (l : Store A) (t : Key) :
    draw t (filter b l)=draw (b::t) l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨_ | ⟨f,h⟩,a⟩ := q
    · simpa [draw,leaf,select,filter] using ih
    by_cases e : f=b <;> by_cases g : h=t <;>
      simpa [draw,filter,leaf,select,e,g] using ih

theorem less_length (b : Bool) (l : Store A) (k : ℕ)
    (h : ∀ i∈l,i.1.length=k+1) :
    ∀ i ∈ filter b l,i.1.length=k := by
  rintro ⟨i,f⟩ d
  obtain ⟨⟨_|⟨a,j⟩,x⟩,y,e⟩ := List.mem_flatMap.mp d <;> simp [select] at e
  have z := h _ y
  simp at *
  obtain ⟨rfl,rfl,rfl⟩ := e
  exact z

structure Schedule (A : Type) where
  height : ℕ
  src : Store A
  dest : Store A
  snug : ∀i∈src,i.1.length=height
  snug' : ∀i∈dest,i.1.length=height
  route i : draw i src = draw i dest

namespace Schedule
-- recurse children even when no data but keys lengths. handle height=0 OR src<> nonempty.
noncomputable def child (a : Schedule A) (h : 0<a.height) (b : Bool) : Schedule A where
  height := a.height-1
  src := filter b a.src
  dest := filter b a.dest
  snug := less_length _ _ _ (fun i v => by rw [a.snug i v]; omega)
  snug' := less_length _ _ _ (fun i v => by rw [a.snug' i v]; omega)
  route i := by simp only [read_filter,a.route]

noncomputable def empty (s : Schedule A) := s.src=[]
theorem miss (s : Schedule A) (h : empty s) : s.dest=[] := by
  by_contra q
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ q -- lemma
  have d := s.route x.1
  unfold draw at d
  rw [show s.src=[] from h] at d
  have : x.2∈s.dest.flatMap (leaf x.1) := List.mem_flatMap.mpr ⟨x,hx,by simp [leaf]⟩
  simp [← d] at this

theorem shallow (s : Schedule A) (h : s.height=0) :
    s.src.map Prod.snd=s.dest.map Prod.snd := by
  have d (l : Store A) (e : ∀i : Key × A, i∈l → i.1.length=0) : l.map Prod.snd= draw [] l := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      specialize ih (fun _ h => e _ (List.mem_cons_of_mem _ h))
      have y := e _ List.mem_cons_self
      simp only [List.length_eq_zero_iff] at y
      simp [draw, leaf,y] at *
      exact ih
  rw [d _ (fun _ e => h ▸ s.snug _ e), d _ (fun _ e => h ▸ s.snug' _ e), s.route]

noncomputable def hats (x : Key × A) : Bool × A :=
  (x.1.headD false,x.2)
theorem scattered (a : Schedule A) (e : 0<a.height) (b : Bool) :
    Ribbon.read b (a.dest.map hats) = (a.child e b).dest.map Prod.snd := by
  unfold child
  suffices h : ∀ l:Store A,(∀ i∈l,i.1.length=a.height) →
      Ribbon.read b (l.map hats) = (filter b l).map Prod.snd by exact h _ a.snug'
  intro l h
  induction l with
  | nil => rfl
  | cons q l ih =>
    specialize ih (fun i t => h _ (List.mem_cons_of_mem _ t))
    have : q.1≠[] := by have := h q List.mem_cons_self; intro t; rw [t,List.length_nil] at this; omega
    obtain ⟨_ | ⟨v,t⟩,x⟩ := q
    · contradiction
    by_cases g : v=b <;>
      simp only [filter,Ribbon.read] at * <;>
      simp [Ribbon.keep,hats,select,g,ih,-List.map_map]

end Schedule
end Fix

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fix_Shuffle
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Loom.instFiniteStateBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fix
open Code
variable {A B : Type}
noncomputable def chief (x : Key) : Bool := x.headD false
noncomputable def trunk (x : Key) : Key := x.tail
noncomputable def blot (l : Store A) := l.map Prod.fst
noncomputable def parcel (l : Store A) := l.map Prod.snd

-- operate on full or under keys.
variable [Codec A]
noncomputable def pick (b : Bool) (u : Key × A) :=
  bif decide (chief u.1=b) then [(trunk u.1,u.2)] else []
theorem easy_chief : Easy chief := by
  have := Easy.listCase (X:=Bool) false (Easy.fst (X:=Bool) (Y:=Key))
  suffices h : chief = fun (l:Key) => List.casesOn (motive:=fun _=>Bool) l false (fun a _ => a) from h ▸ this
  ext l; cases l <;> rfl
theorem easy_trunk : Easy trunk := by
  have := Easy.listCase (X:=Bool) ([]:Key) (Easy.snd (X:=Bool) (Y:=Key))
  suffices h : trunk = fun (l:Key) => List.casesOn (motive:=fun _=>Key) l [] (fun _ a => a) from h ▸ this
  ext l; cases l <;> rfl
theorem easy_pick (b : Bool) : Easy (pick (A:=A) b) := by
  have c := Easy.fst (X:=Key) (Y:=A) |>.compose easy_chief
  have l := Easy.fst (X:=Key) (Y:=A) |>.compose easy_trunk
  have h := c.compose (Easy.finite (fun i => decide (i=b)))
  -- true branch construction
  unfold pick
  exact ((h.pair (l.pair Easy.snd)).compose (Easy.ifst (Easy.const _) (by fun_prop : Easy (fun x : Key × A => [x]))))

noncomputable def grab (b : Bool) (l : Store A) := (l.map (pick b)).flatten
theorem easy_grab (b : Bool) : Easy (grab (A:=A) b) :=
  (easy_pick (A:=A) b |>.mapping).compose Easy.flatten
omit [Codec A] in
theorem grabbed (a : Store A) (h : ∀ i∈a,i.1≠[]) (b : Bool) :
    grab b a=filter b a := by
  induction a with
  | nil => rfl
  | cons t a ih =>
    have e := h _ List.mem_cons_self
    specialize ih (fun i g => h _ (List.mem_cons_of_mem _ g))
    obtain ⟨_ | ⟨j,u⟩,t⟩ := t
    · contradiction
    by_cases z : j=b <;> simp [pick,trunk,chief,grab,filter,select,z,-List.map_map] at *
    all_goals assumption
omit [Codec A] in
theorem active (k : ℕ) (h : 0<k) (l : Store A) (g : ∀ i∈l,i.1.length=k) :
    ∀ i∈l,i.1≠[] := by intro i e v; have := g i e; rw [v,List.length_nil] at this; omega

noncomputable def pairU (l : List Key) := l.map (fun v => (v,()))
noncomputable def inked (b : Bool) (l : List Key) := blot (grab b (pairU l))
omit [Codec A] in
theorem stores (b:Bool) (a : Schedule A) (h : 0<a.height) :
    inked b (blot a.dest) = blot (a.child h b).dest := by
  rw [inked,Schedule.child]
  dsimp only
  have hf := active a.height h a.dest a.snug'
  unfold pairU blot
  generalize a.dest=l at hf ⊢
  induction l with
  | nil => rfl
  | cons i l ih =>
    have e := hf i List.mem_cons_self
    specialize ih (fun i g => hf _ (List.mem_cons_of_mem _ g))
    obtain ⟨_ | ⟨x,v⟩,y⟩ := i
    · contradiction
    by_cases u:x=b <;> simp [grab,pick,select,filter,trunk,chief,u,-List.map_map] at *
    all_goals assumption
theorem easy_ink (b : Bool) : Easy (inked b) :=
  ((show Easy pairU from Easy.mapping (by fun_prop)).compose (easy_grab _)).compose Easy.fst.mapping

/- apply collected bins at holes -/
noncomputable def joinbins (l : List Bool × List A × List A) :=
  (Ribbon.unite (Ribbon.dress false (l.1,l.2.1),Ribbon.dress true (l.1,l.2.2))).flatten

theorem easy_join_bins : Easy (joinbins (A:=A)) := by
  let x := fun l : List Bool × List A × List A => Ribbon.dress false (l.1,l.2.1)
  let y := fun l : List Bool × List A × List A => Ribbon.dress true (l.1,l.2.2)
  have hx : Easy x := ((Easy.fst.pair (Easy.snd.compose Easy.fst))).compose (Ribbon.easyDress _)
  have hy : Easy y := ((Easy.fst.pair (Easy.snd.compose Easy.snd))).compose (Ribbon.easyDress _)
  exact (Ribbon.easyUnite (hx.pair hy)).compose Easy.flatten

omit [Codec A] in
theorem join_plates (l : List (Bool × A)) :
    joinbins (l.map Prod.fst,Ribbon.read false l,Ribbon.read true l)=l.map Prod.snd := by
  rw [joinbins,Ribbon.frame,Ribbon.frame,Ribbon.combine]
  induction l with
  | nil => rfl
  | cons v l ih =>
    rcases v with ⟨_ | _,v⟩ <;>
      simp only [List.map_cons,List.flatten_cons,ih] <;>
      rfl

noncomputable def question (s : Schedule A) := (s.src,blot s.dest)
noncomputable def input (s : Schedule A) := send (question s)
noncomputable def output (a : Schedule A) := send (parcel a.dest)
noncomputable def road (v : List Key) := v.map chief
noncomputable def side (a : Schedule A) := send (road (blot a.dest))

noncomputable def prepareFlag (l : Store A) :=
  List.casesOn (motive:=fun _=>Bool) l false fun x _ =>
    List.casesOn (motive:=fun _=>Bool) x.1 false fun _ _ => true
theorem look : Easy (prepareFlag (A:=A)) :=
  Easy.listCase _ (Easy.fst.compose (Easy.fst.compose (Easy.listCase _ (Easy.const _))))
noncomputable def prep (l : Store A × List Key) : Tree :=
  let next b := (grab b l.1,inked b l.2)
  send (prepareFlag l.1,(bif prepareFlag l.1 then
    send (next false,next true,road l.2)
    else send (parcel l.1)))
theorem easy_prep : Easy (prep (A:=A)) := by
  let j b := fun l : Store A × List Key => (grab b l.1,inked b l.2)
  have h b : Easy (j b) := (Easy.fst.compose (easy_grab _)).pair (Easy.snd.compose (easy_ink b))
  have t : Easy (fun l : Store A × List Key => (j false l,j true l,road l.2)) :=
    (h _).pair ((h _).pair (Easy.snd.compose easy_chief.mapping))
  have f (p) [Codec p] : Easy (send (X:=p)) := Code.Task.self
  have a := Easy.fst (X:=Store A) (Y:=List Key) |>.compose look
  have x := Easy.fst (X:=Store A) (Y:=List Key) |>.compose (Easy.snd.mapping)
  exact (a.pair ((a.pair (x.compose (f _) |>.pair (t.compose (f _)))).compose (Easy.ifst Easy.fst Easy.snd))).compose (f _)
-- branch twins
open Code.Tunnel
noncomputable def branch (a : Schedule A) : Option (Schedule A × Schedule A) :=
  if h : 0<a.height then (bif a.src.isEmpty then Option.none else some (a.child h false,a.child h true)) else .none
theorem made (a : Schedule A) :
    prep (question a)=crest branch input output side a := by
  by_cases e:a.src=[]
  · have h := a.miss e
    simp [question,output,parcel,prep,prepareFlag,crest,wing,branch,e,h] -- dif; split
    exact ⟨rfl,rfl⟩
  obtain ⟨x,l,z⟩ : ∃ x l,a.src=x::l := List.exists_cons_of_ne_nil e
  have h := a.snug x (z ▸ List.mem_cons_self)
  unfold prep question
  by_cases d0 : 0<a.height
  · obtain ⟨b,t,h'⟩ : ∃ b t,x.1=b::t := by
      cases e:x.1
      · simp [e] at h; omega
      · exact ⟨_,_,rfl⟩ -- e rw case?
    have p : prepareFlag a.src=true := by rw [z,prepareFlag]; simp only [h']
    rw [p]
    have pf (v:Bool) := grabbed a.src (active _ d0 _ a.snug) v
    have em : List.isEmpty a.src=false := by rw [z]; rfl
    change Tree.fork (send true) (send (send (_,_,_))) = _
    have pp (b:Bool) := stores b a d0
    simp only [crest,wing,branch,dite_eq_left d0,em,Bool.cond_false,Option.isSome_some,pp,pf]
    rfl
  have p : x.1=[] := by rw [← List.length_eq_zero_iff,h]; omega
  have g : prepareFlag a.src=false := by rw [z, prepareFlag]; simp [p]
  rw [g]
  simp [crest,wing,branch,d0,output,parcel,a.shallow (by omega)]
  exact ⟨rfl,rfl⟩

theorem helps :
    Task (fun a:Schedule A => size (question a)) input (crest branch input output side) := by
  have h := Task.on (easy_prep (A:=A)) question
  exact h.conform (fun _ => rfl) (fun _ => rfl) (fun i => by change prep _ = _; rw [made])

omit [Codec A] in
theorem restored (v : Twins (branch (A:=A))) :
    joinbins (road (blot v.main.dest), parcel v.x.dest,parcel v.y.dest)=parcel v.main.dest := by
  obtain ⟨a,x,y,h⟩ := v
  unfold branch at h
  split at h
  next i =>
    by_cases e : a.src.isEmpty
    · simp [e] at h
    simp [e] at h
    obtain ⟨rfl,rfl⟩ := h
    -- bins
    have d := join_plates (a.dest.map Schedule.hats)
    simp only [List.map_map] at d
    simpa only [Schedule.hats, Function.comp_def,chief,parcel,road,blot,List.map_map,← a.scattered i false,
      ← a.scattered i true] using d
  contradiction

end Fix

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fix_Recover
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fix
open Code Code.Tunnel
variable {A : Type} [Codec A]
namespace Schedule
noncomputable def mass (x : Schedule A) := total x.src + total x.dest

theorem between (l : Store A) :
    total (filter false l)+total (filter true l) ≤ total l := by
  induction l with
  | nil => simp [filter,total]
  | cons i l ih =>
    obtain ⟨_|⟨h,v⟩,w⟩ := i
    · simpa only [cons,filter,select,List.flatMap_cons,List.nil_append] using
         (ih.trans (Nat.le_add_left _ _): _ ≤ size (([]:Key),w)+1+total l) -- orientation
    cases h <;>
      simp only [cons,filter,select,List.flatMap_cons,Bool.true_eq_false,Bool.false_eq_true,
        ite_true, if_true,ite_false, if_false,List.singleton_append,List.nil_append,size_prod,size_cons,show ∀ b:Bool,size b=1 from fun _ => rfl]
    all_goals unfold filter at ih; omega

theorem moves (x : Schedule A) (h : 0<x.height) :
    mass (x.child h false)+mass (x.child h true) ≤ mass x := by
  simpa [mass,child,Nat.add_add_add_comm] using
    (Nat.add_le_add (between (l:=x.src)) (between (l:=x.dest)))

theorem passenger (x y z : Schedule A) (t : branch x=some (y,z)) :
    mass y+mass z ≤ mass x ∧ 1 ≤ mass x ∧ y.height < x.height ∧ z.height<x.height := by
  unfold branch at t
  split at t
  next h =>
    by_cases v : x.src.isEmpty
    · simp [v] at t
    simp [v] at t; obtain ⟨rfl,rfl⟩ := t
    have u : 1≤total x.src := by
      cases g:x.src with
      | nil => simp [g] at v
      | cons s l => simp only [cons]; omega
    exact ⟨moves _ h,u.trans (Nat.le_add_right ..), (show x.height-1< _ by omega), by change x.height-1<x.height; omega⟩
  contradiction

theorem tallyTotal (l : Store A) :
    size l=total l+1 := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [cons,size_cons,ih]; omega
theorem sourced (l : Store A) :
    size (parcel l) ≤ size l ∧ size (blot l) ≤ size l ∧ size (road (blot l)) ≤ size l := by
  induction l with
  | nil => simp [parcel,blot,road,size_nil]
  | cons x l ih =>
    unfold blot road parcel at *
    rw [List.map_cons,List.map_cons,List.map_cons]
    simp only [size_cons,size_prod]
    change _ ∧ _ ∧ 1+_+1 ≤ _
    have v := size_pos x.1
    omega

theorem resolve :
    Sized (fun i:Schedule A => ((3*(i.height+1)*mass i + 1 : ℕ):ℝ)) input output := by
  let w (i:Schedule A) := ((mass i+1:ℕ):ℝ)
  have w0 (i:Schedule A) : 1≤w i := by simp [w]
  refine Code.Tunnel.twin branch (f:=w) (t:=side) (fun i => by exact_mod_cast Nat.le_add_left ..)
    (fun i => ?cost) height (fun a => (passenger _ _ _ a.agree).2.2) ?start ?finish
  case cost =>
    unfold w
    cases v : branch i with
    | none =>
      simp only [Option.map_none,Option.getD_none,add_zero]
      have g : mass i+1 ≤ 3*(i.height+1)*mass i+1 := by
        have := Nat.mul_le_mul_right (mass i) (show 1 ≤ 3*(i.height+1) by omega)
        omega
      exact_mod_cast g
    | some v0 =>
      obtain ⟨x,y⟩ := v0
      have ⟨n,hx0,t,u⟩ := passenger _ _ _ v
      have hi :=
        Nat.add_le_add (Nat.mul_le_mul_right (mass x)
          (Nat.mul_le_mul_left 3 (show x.height+1 ≤ i.height from t)))
          (Nat.mul_le_mul_right (mass y)
          (Nat.mul_le_mul_left 3 (show y.height+1 ≤ i.height from u)))
      have hg := Nat.mul_le_mul_left (3*i.height) n
      rw [Nat.mul_add] at hg
      have e : mass i + 1+(3*(x.height+1)*mass x+1+(3*(y.height+1)*mass y+1))
          ≤ 3*(i.height+1)*mass i+1 := by
        rw [Nat.mul_add 3 i.height,Nat.mul_one,Nat.add_mul]; omega
      simp only [Option.map_some,Option.getD_some]
      exact_mod_cast e
  case start =>
    have u (i:Schedule A) : size (question i) ≤ 3*(mass i+1) := by
      unfold question mass
      rw [size_prod,tallyTotal]
      have v := (sourced i.dest).2.1
      rw [tallyTotal] at v
      change (total i.src+1)+size (blot i.dest)+1 ≤ _
      omega
    apply Carries.cheap w0 (show Volume _ _ from ⟨3,fun i => by unfold w; exact_mod_cast u i⟩)
    exact helps
  case finish =>
    let X := Twins (branch (A:=A))
    let y (x:X) := w x.main
    let input' := fun x:X => issue branch x output side
    have v : Volume y input' := by
      refine ⟨10,fun i => ?_⟩
      have xv := (passenger _ _ _ i.agree).1
      change (((size (parcel i.x.dest)+ (size (parcel i.y.dest)+size (road (blot i.main.dest))+1)+1):ℕ):ℝ) ≤ (10:ℕ)*y i
      have Xo (s:Schedule A) : size (parcel s.dest) ≤ s.mass + 1 ∧ size (road (blot s.dest)) ≤ s.mass +1 := by
        unfold mass
        have ⟨a,b,c⟩ := sourced s.dest
        rw [tallyTotal] at *
        omega
      unfold y w
      exact_mod_cast (by
        have := Xo i.x; have := Xo i.y; have := Xo i.main
        omega : size (parcel i.x.dest)+ (size (parcel i.y.dest)+size (road (blot i.main.dest))+1)+1 ≤ 10*(i.main.mass+1))
    let m (i:X) := (parcel i.x.dest,parcel i.y.dest,road (blot i.main.dest))
    have h := Carries.func (fun i : X => w0 i.main) (show Volume y (fun i:X=>send (m i)) from v)
      (fun x : List A × List A × List Bool => joinbins (x.2.2,x.1,x.2.1)) ((by fun_prop :
        Easy (fun x : List A × List A × List Bool => (x.2.2,x.1,x.2.1))).compose easy_join_bins)
    have d (i:X) := restored i
    simp only [m,d] at h; exact h

end Schedule
end Fix

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Port_Specialize
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.ahead_correct _root_.OAI.Computability.IntegerMultiplication.Adic.arrive _root_.OAI.Computability.IntegerMultiplication.Adic.arriveBack _root_.OAI.Computability.IntegerMultiplication.Adic.decode _root_.OAI.Computability.IntegerMultiplication.Adic.idx_nat _root_.OAI.Computability.IntegerMultiplication.Adic.inj _root_.OAI.Computability.IntegerMultiplication.Adic.move_nat _root_.OAI.Computability.IntegerMultiplication.Adic.reflects _root_.OAI.Computability.IntegerMultiplication.Adic.slide_spec _root_.OAI.Computability.IntegerMultiplication.Port.Nug.identifies _root_.OAI.Computability.IntegerMultiplication.Port.Nug.own_mul _root_.OAI.Computability.IntegerMultiplication.Port.Nug.own_one _root_.OAI.Computability.IntegerMultiplication.Port.Pinpoint.none _root_.OAI.Computability.IntegerMultiplication.Port.Pinpoint.one _root_.OAI.Computability.IntegerMultiplication.Port.Pinpoint.rev _root_.OAI.Computability.IntegerMultiplication.Port.Pinpoint.rscale _root_.OAI.Computability.IntegerMultiplication.Port.Span.declines _root_.OAI.Computability.IntegerMultiplication.Port.Span.fold_com _root_.OAI.Computability.IntegerMultiplication.Port.Span.fold_one _root_.OAI.Computability.IntegerMultiplication.Port.Span.fold_opp _root_.OAI.Computability.IntegerMultiplication.Port.Span.fold_rec _root_.OAI.Computability.IntegerMultiplication.Port.Span.land_com _root_.OAI.Computability.IntegerMultiplication.Port.Span.land_one _root_.OAI.Computability.IntegerMultiplication.Port.Span.land_opp _root_.OAI.Computability.IntegerMultiplication.Port.Span.land_rec _root_.OAI.Computability.IntegerMultiplication.Port.Span.reflex _root_.OAI.Computability.IntegerMultiplication.Port.Span.xority
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Port
open Finset
noncomputable section
noncomputable def read (p j : ℕ) (t : ℚ) : Tower p j :=
  (t.num : Tower p j) * ((t.den:Tower p j)⁻¹)

theorem neg_of_small {p : ℕ} (pr : Nat.Prime p) {n : ℕ}
    (hn : n≠0) (l : n<p) (j : ℕ) :
    IsUnit (n:Tower p j) := ZMod.isUnit_iff_coprime .. |>.2 <|
      (show Nat.Coprime n p from Nat.Coprime.symm
        ((Nat.Prime.coprime_iff_not_dvd pr).mpr fun h => by
          have := Nat.le_of_dvd (by omega : 0<n) h; omega)).pow_right j

theorem match_denom {p : ℕ} (pr : Nat.Prime p) (j : ℕ) (t : ℚ)
    (h : t.den < p) : Token t (read p j t) := by
  have d := t.den_ne_zero
  have e := neg_of_small pr d h j
  -- inv cancellation
  have inv : (t.den:Tower p j)*((t.den:Tower p j)⁻¹)=1 :=
    ZMod.mul_inv_of_unit _ e
  refine ⟨(t.den:ℤ),t.num,by simpa,?_,?_⟩
  · simp only [Int.cast_natCast, read, mul_left_comm _ (t.num:Tower p j), inv, mul_one]
  have k : (t.den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d
  rw [Int.cast_natCast,mul_comm]
  exact (eq_div_iff k).mp t.num_div_den.symm

theorem recorded {p : ℕ} (pr : Nat.Prime p) (j : ℕ) (t : ℚ) (h : t.den<p)
    (u : t.num.natAbs<p) (a : t≠0) :
    IsUnit (read p j t) := by
  have q : t.num ≠ 0 := by
    intro q
    apply a
    nth_rw 1 [← t.num_div_den]
    simp [q]
  have hu := neg_of_small pr (Int.natAbs_ne_zero.mpr q) u j
  have n : IsUnit (t.num:Tower p j) := by
    generalize hv : t.num = z at *
    cases z with
    | ofNat z => simpa using hu
    | negSucc z =>
      simp [Int.cast_negSucc] --?
      simpa using hu.neg
  have d := neg_of_small pr t.den_ne_zero h j
  exact n.mul (by
    -- ZMod.isUnit_inv
    let q : (Tower p j)ˣ := ⟨_,(t.den:Tower p j), ZMod.inv_mul_of_unit _ d, ZMod.mul_inv_of_unit _ d⟩
    exact ⟨q,rfl⟩)

end
end Port

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Port_Span
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.ahead_correct _root_.OAI.Computability.IntegerMultiplication.Adic.arrive _root_.OAI.Computability.IntegerMultiplication.Adic.arriveBack _root_.OAI.Computability.IntegerMultiplication.Adic.decode _root_.OAI.Computability.IntegerMultiplication.Adic.idx_nat _root_.OAI.Computability.IntegerMultiplication.Adic.inj _root_.OAI.Computability.IntegerMultiplication.Adic.move_nat _root_.OAI.Computability.IntegerMultiplication.Adic.part_len _root_.OAI.Computability.IntegerMultiplication.Adic.reflects _root_.OAI.Computability.IntegerMultiplication.Adic.slide_spec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Port
noncomputable section
namespace Nug
variable {p}
noncomputable def small (pr : Nat.Prime p) (m : ℕ) (h : m≠0) (e : m<p) : Nug p :=
  ⟨m,h,(pr.coprime_iff_not_dvd.mpr (fun x => by have := Nat.le_of_dvd (by omega : 0 < m) x; omega)).symm⟩
end Nug
namespace Pinpoint
variable {p j : ℕ}

theorem from_rat (x : ℚ) (pr : Nat.Prime p) (d : x.den<p) (n : x.num.natAbs < p) :
    ∃ s : Pinpoint p, ∀ j, Token x (s.stamp j) := by
  by_cases e : x.num=0
  · have ex : x=0 := by
      nth_rw 1 [← x.num_div_den]
      rw [e,Int.cast_zero,zero_div]
    refine ⟨Option.none, fun j => ?_⟩
    change Token x (0 : Tower p j)
    rw [ex]
    exact Token.zero
  let a := decide (x.num<0)
  let u := Nug.small pr x.num.natAbs (Int.natAbs_ne_zero.mpr e) n
  let v := Nug.small pr x.den x.den_ne_zero d
  refine ⟨some ⟨a,u,v⟩,fun j => ?_⟩
  let c : Tower p j := (Span.polarity p j a : (Tower p j)ˣ)
  have h0 : c*(u.count:Tower p j)=x.num := by
    dsimp only [a,c,u,Span.polarity,Nug.small]
    generalize ht : x.num=z
    cases z <;> simp
    simp [show ∀ k : ℕ, ¬(k:ℤ)<0 from by simp]
  refine ⟨↑x.den,x.num,?_,?_,?_⟩
  · simpa [v,Nug.small] using (v.own j).isUnit
  · change (↑(x.den:ℤ) : Tower p j) * (↑(Span.fold j ⟨a,u,v⟩) : Tower p j) = _
    rw [Int.cast_natCast, ← (show (v.own j:Tower p j)=x.den from rfl), Span.fold]
    simp only [Units.val_mul]
    change _ * (c * (u.own j:Tower p j) * _) = _
    rw [mul_comm (v.own j : Tower p j), mul_assoc (c*_), Units.inv_mul,mul_one]
    exact h0
  rw [Int.cast_natCast, mul_comm]
  exact (eq_div_iff (Nat.cast_ne_zero.mpr x.den_ne_zero)).mp x.num_div_den.symm

end Pinpoint
end
end Port

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Port_Lag
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.ahead_correct _root_.OAI.Computability.IntegerMultiplication.Adic.arrive _root_.OAI.Computability.IntegerMultiplication.Adic.arriveBack _root_.OAI.Computability.IntegerMultiplication.Adic.decode _root_.OAI.Computability.IntegerMultiplication.Adic.idx_nat _root_.OAI.Computability.IntegerMultiplication.Adic.inj _root_.OAI.Computability.IntegerMultiplication.Adic.move_nat _root_.OAI.Computability.IntegerMultiplication.Adic.reflects _root_.OAI.Computability.IntegerMultiplication.Adic.slide_spec _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Port
open Matrix Finset
noncomputable section
variable (p : ℕ) {J R : Type}

theorem hear_all {x y : Duplex J R} (h : ∀ s,hear x s=hear y s) : x=y :=
  Prod.ext (funext fun j => h (false,j)) (funext fun j => h (true,j))

inductive Lag (J : Type) (p : ℕ)
| width (at_ : Spot J) (alpha : Span p)
| gather (at_ ctrl : Spot J) (beta : Pinpoint p)
| pivot (h d : J)
namespace Lag
variable {p} [DecidableEq J]
noncomputable def early (rank : J→ℕ) (i s : Spot J) : Prop :=
  (i.1 = false ∧ s.1 = true) ∨ (i.1=s.1 ∧ rank i.2 < rank s.2)
noncomputable def legal (rank : J→ℕ) : Lag J p → Prop
| .width .. | .pivot .. => True
| .gather a k _ => early rank k a
noncomputable def prices : Lag J p → ℕ
| .pivot .. => 1
| _ => 0

noncomputable def fire (j : ℕ) (x : Duplex J (Tower p j)) : Lag J p → Duplex J (Tower p j)
| .width at_ a => place x at_ (a.land j * hear x at_)
| .gather at_ k b => place x at_ (hear x at_ + b.stamp j * hear x k)
| .pivot h d =>
  place (place x (false,h) (hear x (true,d))) (true,d) (hear x (false,h))

-- usable semantic inversion (gather only if k earlier)
noncomputable def rewind : Lag J p → Lag J p
| .width at_ a => .width at_ a.reciprocal
| .gather at_ k b => .gather at_ k b.opposite
| .pivot h d => .pivot h d

theorem loop (j : ℕ) (x : Duplex J (Tower p j)) (r : Lag J p) (rank : J→ℕ) (safe : r.legal rank) :
    fire j (fire j x r) r.rewind = x := by
  apply hear_all; intro k
  cases r with
  | width s a =>
    by_cases e : k=s
    · simp [fire,rewind,placed,e, mul_comm (a.reciprocal.land j)]
      rw [mul_right_comm,Span.land_rec,one_mul]
    simp [fire,rewind,placed,e]
  | gather s t b =>
    have hv : t≠s := by intro e; simp [legal,early,e] at safe
    by_cases e : k=s <;> simp [fire,rewind,e,hv]
  | pivot a b =>
    rcases k with ⟨_|_,i⟩
    all_goals by_cases x : i=a <;> by_cases y:i=b <;> simp_all [fire,rewind]

omit [DecidableEq J] in
theorem rewind_legal (rank : J→ℕ) (v : Lag J p) (h : v.legal rank) : v.rewind.legal rank := by
  cases v <;> exact h

theorem backlist (j : ℕ) (x : Duplex J (Tower p j)) (v : List (Lag J p)) (rank : J→ℕ)
    (h : ∀ r∈v,r.legal rank) :
    (v.reverse.map rewind).foldl (fire j) (v.foldl (fire j) x) = x := by
  induction v generalizing x with
  | nil => rfl
  | cons r v ih =>
    simp only [List.reverse_cons, List.map_append,List.map_cons,List.map_nil,List.foldl_append,
      List.foldl_cons,List.foldl_nil]
    rw [ih _ (fun q hq => h q (List.mem_cons_of_mem _ hq)),loop _ _ _ rank (h _ (by simp))]

end Lag
end
end Port

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Shuttling
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
omit [DecidableEq J] in
theorem well : Function.Injective (ranking f) := fun _ _ h => f.injective (Fin.ext h)
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Arrivals
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.field_length _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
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
theorem append (a : Told r s) (b : Told r t) :
    Told r (fun i => s i ++ t i) := by
  refine ⟨fun _ => (solid_cat ..).mpr ⟨a.solid _,b.solid _⟩,?_⟩
  have := (a.shape.pair b.shape).ez (Easy.append (X:=Tally)) -- binder?
  simpa [Function.comp_def,Dims.shape] using this
theorem nil : Told r (fun _ => []) :=
  ⟨fun _ _ h => False.elim (List.not_mem_nil h),Regime.fixed _⟩
theorem stacked (a : Told r s) (n : ℕ) : Told r (fun i => Rack (s i) n) := by
  induction n with
  | zero => exact Told.nil
  | succ n ih => exact a.append ih

include hq in
omit [NeZero q] in
theorem carrier (j : I→ℕ) (h : r.Has (tally ∘ j)) : Told r (fun i => field q (j i)) := by
  have eq (i : ℕ) : field q i = List.replicate i q := by
    induction i <;> simp_all [field,List.replicate_succ]
  refine ⟨?_,?_⟩
  · intro i n hn
    rw [eq] at hn
    have : n=q := List.eq_of_mem_replicate hn
    exact this ▸ hq
  have hv : (Dims.shape ∘ fun (i:I) => field q (j i)) =
      fun i => (tally (j i)).map (fun _ => tally q) := by
    funext i
    simp [Dims.shape,eq,tally]
  rw [hv]
  exact h.ez (show Easy (fun (k:Tally) => k.map fun _ => tally q) from by fun_prop)

theorem station (a : Told r s) : Station r (fun i => layout (s i)) := Station.tape a.solid a.shape

end Told

end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Contract
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.ahead_correct _root_.OAI.Computability.IntegerMultiplication.Adic.arrive _root_.OAI.Computability.IntegerMultiplication.Adic.arriveBack _root_.OAI.Computability.IntegerMultiplication.Adic.decode _root_.OAI.Computability.IntegerMultiplication.Adic.idx_nat _root_.OAI.Computability.IntegerMultiplication.Adic.inj _root_.OAI.Computability.IntegerMultiplication.Adic.move_nat _root_.OAI.Computability.IntegerMultiplication.Adic.reflects _root_.OAI.Computability.IntegerMultiplication.Adic.slide_spec _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.kernel_at _root_.OAI.Computability.IntegerMultiplication.Port.Nug.identifies _root_.OAI.Computability.IntegerMultiplication.Port.Nug.own_mul _root_.OAI.Computability.IntegerMultiplication.Port.Nug.own_one _root_.OAI.Computability.IntegerMultiplication.Port.Pinpoint.none _root_.OAI.Computability.IntegerMultiplication.Port.Pinpoint.one _root_.OAI.Computability.IntegerMultiplication.Port.Pinpoint.rev _root_.OAI.Computability.IntegerMultiplication.Port.Pinpoint.rscale _root_.OAI.Computability.IntegerMultiplication.Port.Span.declines _root_.OAI.Computability.IntegerMultiplication.Port.Span.fold_com _root_.OAI.Computability.IntegerMultiplication.Port.Span.fold_one _root_.OAI.Computability.IntegerMultiplication.Port.Span.fold_opp _root_.OAI.Computability.IntegerMultiplication.Port.Span.fold_rec _root_.OAI.Computability.IntegerMultiplication.Port.Span.land_com _root_.OAI.Computability.IntegerMultiplication.Port.Span.land_one _root_.OAI.Computability.IntegerMultiplication.Port.Span.land_opp _root_.OAI.Computability.IntegerMultiplication.Port.Span.land_rec _root_.OAI.Computability.IntegerMultiplication.Port.Span.reflex _root_.OAI.Computability.IntegerMultiplication.Port.Span.xority _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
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
-- Labels that occur; collect from ops or simply limit to past≤3
noncomputable abbrev live (m : Mark) : Prop := limit m

variable {T : Type} [DecidableEq T] [Fintype T]
attribute [local irreducible] fixture
theorem cardedG (m : (Place T)) (h : limit m) : m∈fixture := by
  simp only [fixture,mem_union]
  cases m with
  | opening x =>
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (?_))))))
    exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
  | box k a =>
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (?_))))))
    exact mem_image.mpr ⟨(⟨k,(by change k≤3 at h; omega)⟩,a),mem_univ _,rfl⟩
  | ybox k a =>
    refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (?_)))))
    exact mem_image.mpr ⟨(⟨k,(by change k≤3 at h; omega)⟩,a),mem_univ _,rfl⟩
  | low k a =>
    refine Or.inl (Or.inl (Or.inl (Or.inr (?_))))
    exact mem_image.mpr ⟨(k,a),mem_univ _,rfl⟩
  | leanOn k a t =>
    refine Or.inl (Or.inl (Or.inr (?_)))
    exact mem_image.mpr ⟨(k,a,t),mem_univ _,rfl⟩
  | high k a =>
    refine Or.inl (Or.inr (?_))
    exact mem_image.mpr ⟨(k,a),mem_univ _,rfl⟩
  | clear =>
    refine Or.inr (?_)
    simp
  | full =>
    refine Or.inr (?_)
    simp

-- choose bill-of-materials once
open Classical in
noncomputable def manifestQ (a b : Mark) :=
  if x : Place.road align a b then (usage a b x).choose else []
theorem obligation (a b : Mark) (x : Place.road align a b) :
    addressFrame b - addressFrame a = ((manifestQ a b).map value).sum ∧
      ((manifestQ a b).length : ℤ) ≤ allow a b := by
  rw [manifestQ,dite_eq_left x]
  exact (usage a b x).choose_spec

-- Need finite set of a,b either for live ones or those connected. road nonstation forces.
theorem checked (a b : Mark) (x : Place.road align a b) (d : a ≠ b) :
    live a ∧ live b := by
  have ht (j : S) : j.val+1 ≤ 3 := by omega
  let : Nonempty Piece := pieces
  have e : ∀ t u, align t u → t≠u := by rintro t u e rfl; simp [align, Triple.bit] at e
  obtain ⟨i,j,_⟩ := Or.resolve_left
    (Halo.passes Triple.rational (fun _ => True) align (Triple.ratPermission) e a b x) d
  exact ⟨i,j⟩

theorem mem_g {L I : Type} [DecidableEq I] [Fintype I]
    (F : Finset L) (M : L→Mat I ℚ) (book : L → L → List (Outer I ℚ)) (a b : L) (ha : a ∈ F) (hb : b∈F) (i l : I) :
    M a i l ∈ gather F M book ∧ ∀ v∈ book a b, v.1 i ∈ gather F M book ∧ v.2 i∈ gather F M book := by
  constructor
  · unfold gather
    apply Finset.mem_union_left
    exact mem_image.mpr ⟨⟨a,i,l⟩,by simp [ha],rfl⟩
  intro v h
  have hh : (a,b)∈F ×ˢ F := Finset.mem_product.mpr ⟨ha,hb⟩
  have e (r : ℚ) (h' : r∈univ.image v.1 ∪ univ.image v.2) : r∈gather F M book := by
    unfold gather
    exact mem_union_right _
      (mem_biUnion.mpr ⟨(a,b),hh,mem_biUnion.mpr ⟨v,by simpa using h,h'⟩⟩)
  exact ⟨e _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _))),e _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))⟩

noncomputable def catalog : Finset ℚ := gather fixture addressFrame manifestQ
theorem cited (a : Mark) (x : live a) (i j : Point) :
    addressFrame a i j ∈ catalog := (mem_g fixture addressFrame manifestQ a a (cardedG _ x) (cardedG _ x) i j).1
theorem partQ (a b : Mark) (x : live a) (y : live b) (v : Outer Point ℚ)
    (h : v ∈ manifestQ a b) (i : Point) : v.1 i ∈ catalog ∧ v.2 i ∈ catalog :=
    (mem_g fixture addressFrame manifestQ a b (cardedG _ x) (cardedG _ y) i i).2 v h

attribute [irreducible] catalog
noncomputable def base : ℕ := (eventually catalog).choose
theorem base_clause : base.Prime ∧ 2<base ∧ ∀ x∈catalog, x.den<base ∧ x.num.natAbs<base :=
  (eventually catalog).choose_spec
theorem base_prime : base.Prime := base_clause.1
theorem base_large : 2<base := base_clause.2.1
attribute [irreducible] base
theorem mTitle {x : ℚ} (h : x∈catalog) : x.den<base ∧ x.num.natAbs<base := base_clause.2.2 x h
theorem base_record {x : ℚ} (h : x∈catalog) (j : ℕ) : Token x (read base j x) ∧
    (x ≠ 0 → IsUnit (read base j x)) :=
  ⟨match_denom base_prime j _ (base_clause.2.2 x h).1,
    recorded base_prime _ _ (base_clause.2.2 x h).1 (base_clause.2.2 x h).2⟩

noncomputable def deck (j : ℕ) (a : Mark) : Mat Point (Tower base j) :=
  Matrix.of fun x y => read base j (addressFrame a x y)
noncomputable def vector (j : ℕ) (v : Vec Point ℚ) : Vec Point (Tower base j) :=
  fun x => read base j (v x)
noncomputable def component (j : ℕ) (v : Outer Point ℚ) : Mat Point (Tower base j) :=
  vecMulVec (vector j v.1) (vector j v.2)
theorem sum_from (a b : Mark) (x : Place.road align a b) (j : ℕ) :
    ((manifestQ a b).map (component j)).sum = deck j b - deck j a := by
  have e := (obligation _ _ x).1
  by_cases d : a=b
  · subst b
    have : manifestQ a a=[] := List.eq_nil_of_length_eq_zero (by
      have z := (obligation a a x).2; simp only [allow,Place.stay_allowance] at z; omega)
    simp [this]
  obtain ⟨la,lb⟩ := checked a b x d
  ext i k
  have ih : ∀ s : List (Outer Point ℚ), (∀ v∈s, ∀ l, v.1 l∈catalog ∧ v.2 l∈catalog) →
    Token ((s.map value).sum i k) ((s.map (component j)).sum i k) := by
    intro s; induction s with
    | nil => intro _; exact Token.zero
    | cons f s ih =>
      intro h
      simp only [List.map_cons, List.sum_cons,Matrix.add_apply]
      apply Token.add _ (ih _)
      · exact ((base_record (h f List.mem_cons_self i).1 j).1).mul ((base_record (h f List.mem_cons_self k).2 j).1)
      exact fun f z l => h f (List.mem_cons_of_mem _ z) l
  have hs := ih (manifestQ a b) (partQ a b la lb)
  rw [← e] at hs
  apply hs.unique
  exact Token.sub (base_record (cited _ lb i k) j).1 (base_record (cited _ la i k) j).1

open Carnival

end
end Net.Shuttle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Port_Arms
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.ahead_correct _root_.OAI.Computability.IntegerMultiplication.Adic.arrive _root_.OAI.Computability.IntegerMultiplication.Adic.arriveBack _root_.OAI.Computability.IntegerMultiplication.Adic.decode _root_.OAI.Computability.IntegerMultiplication.Adic.idx_nat _root_.OAI.Computability.IntegerMultiplication.Adic.inj _root_.OAI.Computability.IntegerMultiplication.Adic.move_nat _root_.OAI.Computability.IntegerMultiplication.Adic.reflects _root_.OAI.Computability.IntegerMultiplication.Adic.slide_spec _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Port.Lag
open Finset
variable {p : ℕ} {J : Type} [DecidableEq J]
noncomputable section
noncomputable abbrev H (i:J) : Spot J := (false,i)
noncomputable abbrev D (i:J) : Spot J := (true,i)
noncomputable def repeatA (t : J) (c : List J) (b : J → Pinpoint p) : List (Lag J p) :=
  c.map fun k => gather (D t) (D k) (b k)
theorem active (t) (c : List J) (r : t∉c) (b : J→Pinpoint p) (j) (x : Duplex J (Tower p j)) :
    (repeatA t c b).foldl (fire j) x =
      (x.1, Function.update x.2 t (x.2 t + (c.map (fun k => (b k).stamp j*x.2 k)).sum)) := by
  apply hear_all
  intro s
  suffices ∀ a : Spot J, hear ((repeatA t c b).foldl (fire j) x) a =
      if a=D t then x.2 t+(c.map fun k => (b k).stamp j*x.2 k).sum else hear x a by
    rw [this]; rcases s with ⟨_|_,k⟩
    · simp [D,hear]
    by_cases e : k=t <;> simp [D,hear,e]
  clear s
  induction c generalizing x with
  | nil =>
    intro a
    split_ifs with h
    · subst a; simp [repeatA,hear,D]
    rfl
  | cons k c ih =>
    intro a
    simp only [List.mem_cons,not_or] at r
    rw [repeatA,List.map_cons,List.foldl_cons]
    specialize ih r.2 (fire j x (gather (D t) (D k) (b k))) a
    rw [repeatA] at ih
    rw [ih]
    by_cases e : a=D t
    · subst a
      simp only [ite_true, if_true,List.map_cons,List.sum_cons,fire,place,hear,D]
      simp only [Function.update_self]
      have g : List.map (fun i => (b i).stamp j*(Function.update x.2 t (x.2 t+(b k).stamp j*x.2 k)) i) c =
          List.map (fun i => (b i).stamp j*x.2 i) c := List.map_inj_left.mpr (fun i hi => by
            simp [Function.update_of_ne (show i ≠ t from fun eq => r.2 (eq ▸ hi))])
      simp [g,add_assoc]
    rw [ite_eq_right e,fire,placed,ite_eq_right e,ite_eq_right e]

noncomputable def wave (t : J) (c : List J) (b : J → Pinpoint p) : List (Lag J p) :=
  c.map fun k => gather (H k) (H t) (b k)
theorem progress (t : J) (c : List J) (r : t∉c) (n : c.Nodup) (b : J → Pinpoint p)
    (j) (x : Duplex J (Tower p j)) :
    (wave t c b).foldl (fire j) x =
      ((fun k => x.1 k + if k∈c then (b k).stamp j*x.1 t else 0), x.2) := by
  induction c generalizing x with
  | nil =>
    apply Prod.ext
    · ext; simp [wave]
    rfl
  | cons k c ih =>
    simp only [List.nodup_cons] at n
    simp only [List.mem_cons,not_or] at r
    rw [wave,List.map_cons,List.foldl_cons, ← wave, ih r.2 n.2]
    refine Prod.ext ?_ rfl
    funext i
    by_cases e : i=k
    · subst k; simp [fire,place,hear,n.1]
    simp [fire,place,hear,e, r.1]

/-- actual middle shear with one pivot. -/
noncomputable def peak (h t : J) (a : Span p) : List (Lag J p) :=
  [width (D t) a,
   gather (D t) (H h) Pinpoint.unit,
   pivot h t,
   width (D t) a.reciprocal.opposite,
   gather (D t) (H h) (some a.reciprocal)]
theorem middle (h t) (a : Span p) (j) (x : Duplex J (Tower p j)) :
    (peak h t a).foldl (fire j) x =
      (Function.update x.1 h (x.1 h + a.land j * x.2 t), x.2) := by
  apply Prod.ext
  · funext i
    by_cases hv : i=h
    · rw [hv]
      simp [peak,fire,place,hear,H,D, Pinpoint.unit,Pinpoint.stamp,add_comm]
    simp [peak,fire,place,hear,H,D,hv]
  funext i
  by_cases hv : i=t
  · rw [hv]
    simp [peak,fire,place,hear,H,D,Pinpoint.unit,Pinpoint.stamp]
    have hh := a.land_rec (j:=j)
    linear_combination (x.2 t) * hh
  simp [peak,fire,place,hear,H,D,hv]

omit [DecidableEq J] in
theorem peakLegal (rank : J→ℕ) (i t) (a : Span p) :
    ∀ x∈peak i t a,x.legal rank := by simp [peak,legal,early,D,H]

end
end Port.Lag

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Port_Shot
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.ahead_correct _root_.OAI.Computability.IntegerMultiplication.Adic.arrive _root_.OAI.Computability.IntegerMultiplication.Adic.arriveBack _root_.OAI.Computability.IntegerMultiplication.Adic.decode _root_.OAI.Computability.IntegerMultiplication.Adic.idx_nat _root_.OAI.Computability.IntegerMultiplication.Adic.inj _root_.OAI.Computability.IntegerMultiplication.Adic.move_nat _root_.OAI.Computability.IntegerMultiplication.Adic.reflects _root_.OAI.Computability.IntegerMultiplication.Adic.slide_spec _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Port.Lag
open Finset Matrix
variable {p : ℕ} {J : Type} [DecidableEq J] [Fintype J]
noncomputable section

noncomputable def others (u : J → Pinpoint p) (i : J) :=
  (univ.erase i).filter fun j => u j ≠ Option.none
@[simp] theorem active_iff (u : J→Pinpoint p) (i j) :
    j∈others u i ↔ j≠i ∧ u j≠Option.none := by simp [others]

noncomputable def direct (i : J) (u : J → Pinpoint p) (a : Span p) :=
  width (D i) a :: repeatA i (others u i).toList u
noncomputable def point (e : J→Pinpoint p) (j : ℕ) : J→Tower p j :=
  fun i => (e i).stamp j

theorem directing (i : J) (u : J→Pinpoint p) (a : Span p) (e : u i=some a) (j)
    (s : Duplex J (Tower p j)) :
    (direct i u a).foldl (fire j) s =
      (s.1,Function.update s.2 i ((point u j) ⬝ᵥ s.2)) := by
  rw [direct,List.foldl_cons, Lag.active i _ (by simp),fire,place,hear]
  have hh :
      (List.map (fun k => (u k).stamp j * Function.update s.2 i (a.land j*s.2 i) k)
        (others u i).toList).sum =
      (∑ k ∈ univ.erase i, (u k).stamp j*s.2 k) := by
    rw [Finset.sum_map_toList,others, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have ne := ne_of_mem_erase hk
    cases hu : u k with
    | none => simp
    | some c => simp [ne]
  have ht := Finset.add_sum_erase (f:=fun k => (u k).stamp j*s.2 k) univ (mem_univ i)
  simp only [ite_true, if_true,Function.update_self,dotProduct,point]
  rw [hh, ← ht,e]
  simp [Pinpoint.stamp]

theorem restore (i : J) (u : J→Pinpoint p) (a : Span p) (e : u i=some a)
    (rank : J→ℕ) (leR : ∀ k∈others u i,rank k < rank i)
    (j) (s : J→Tower p j) (x : J→Tower p j) :
    ((direct i u a).reverse.map rewind).foldl (fire j)
      (x,Function.update s i ((point u j) ⬝ᵥ s)) = (x,s) := by
  rw [show (x,Function.update s i ((point u j) ⬝ᵥ s)) =
    (direct i u a).foldl (fire j) (x,s) from (directing i u a e j (x,s)).symm]
  apply backlist j (x,s) _ rank
  intro y h
  rcases List.mem_cons.mp h with eq|q
  · subst y; trivial
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp q
  change early rank (D c) (D i)
  exact Or.inr ⟨rfl,leR c (by simpa using hc)⟩

noncomputable def slope (down : Bool) (a : Span p) (v : Pinpoint p) :=
  let z := v.right a.reciprocal
  if down then Pinpoint.opposite z else z

noncomputable def throwUp (i : J) (u : J→Pinpoint p) (a : Span p) (d : Bool) :=
  wave i (others u i).toList (fun k => slope d a (u k))

theorem throwing (i : J) (u : J→Pinpoint p) (a : Span p) (d : Bool)
    (j) (s : Duplex J (Tower p j)) :
    (throwUp i u a d).foldl (fire j) s = ((fun k => s.1 k +
      if k=i then 0 else
        (if d then (-(u k).stamp j) else (u k).stamp j)*a.reciprocal.land j*s.1 i),s.2) := by
  rw [throwUp,Lag.progress _ _ (by simp) (Finset.nodup_toList _)]
  refine Prod.ext ?_ rfl
  funext k
  change _+_ = _+_
  congr 1
  by_cases he : k=i
  · simp [he]
  simp only [he,ite_false, if_false,Finset.mem_toList, active_iff]
  cases t : u k <;> cases d <;> simp [slope,Pinpoint.rscale,he]

/-- full script for one outer product. -/
noncomputable def shot (k t : J) (u v : J→Pinpoint p) (a b : Span p) :=
  direct t v b ++ throwUp k u a true ++ peak k t a ++ throwUp k u a false ++
    (direct t v b).reverse.map rewind

theorem strikes (k t : J) (u v : J→Pinpoint p) (a b : Span p)
    (ha : u k=some a) (hb : v t=some b)
    (rank : J→ℕ) (hv : ∀ l∈others v t,rank l < rank t)
    (j) (s : Duplex J (Tower p j)) :
    (shot k t u v a b).foldl (fire j) s =
      (s.1 + fun i => point u j i*((point v j) ⬝ᵥ s.2), s.2) := by
  simp only [shot,List.foldl_append]
  rw [directing t v b hb,throwing,middle,throwing]
  rw [restore t v b hb rank hv]
  let B := point v j ⬝ᵥ s.2
  refine Prod.ext ?_ rfl
  funext l
  by_cases el : l=k
  · subst l
    simp [point,ha,Pinpoint.stamp]
  simp only [Function.update_of_ne el, el, ite_false, if_false,
    ite_true, if_true, Bool.false_eq_true, Function.update_self, Pi.add_apply,add_zero,point]
  have g := a.land_rec (j:=j)
  linear_combination (((v |> fun _ => u) l).stamp j * ((point v j ⬝ᵥ s.2))) * g

theorem passes (k t : J) (u v : J→Pinpoint p) (a b : Span p) (rank : J→ℕ)
    (hu : ∀ j∈others u k,rank k < rank j)
    (hv : ∀ l∈others v t,rank l < rank t) :
    (∀ r ∈ shot k t u v a b,r.legal rank) ∧
      ((shot k t u v a b).map prices).sum=1 := by
  constructor
  · have hh (d : Bool) (x) (e : x∈throwUp k u a d) : x.legal rank := by
      obtain ⟨w,y,rfl⟩ := List.mem_map.mp e
      exact Or.inr ⟨rfl,hu _ (by simpa using y)⟩
    have ht (x) (e : x∈direct t v b) : x.legal rank := by
      rcases List.mem_cons.mp e with f|g
      · subst x; trivial
      obtain ⟨w,y,rfl⟩ := List.mem_map.mp g
      exact Or.inr ⟨rfl,hv _ (by simpa using y)⟩
    intro x e
    simp only [shot,List.mem_append,List.mem_map,List.mem_reverse] at e
    rcases e with (((h|h)|h)|h)|⟨l,h,rfl⟩
    · exact ht x h
    · exact hh true x h
    · exact peakLegal rank k t a x h
    · exact hh false x h
    exact rewind_legal _ _ (ht l h)
  simp [shot,direct,repeatA,peak,throwUp,wave,prices,Function.comp_def,List.map_reverse,rewind]
end
end Port.Lag

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Launch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.ahead_correct _root_.OAI.Computability.IntegerMultiplication.Adic.arrive _root_.OAI.Computability.IntegerMultiplication.Adic.arriveBack _root_.OAI.Computability.IntegerMultiplication.Adic.decode _root_.OAI.Computability.IntegerMultiplication.Adic.idx_nat _root_.OAI.Computability.IntegerMultiplication.Adic.inj _root_.OAI.Computability.IntegerMultiplication.Adic.move_nat _root_.OAI.Computability.IntegerMultiplication.Adic.reflects _root_.OAI.Computability.IntegerMultiplication.Adic.slide_spec _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Shuttle
open Matrix Tensor Finset IntegerMultiplication.Port Motif _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo
noncomputable section
variable {J : Type} [DecidableEq J] [Fintype J]

namespace Rank
variable {p : ℕ}
noncomputable abbrev present (r : J→Pinpoint p) := univ.filter fun j => r j ≠ Option.none

theorem high (r : J→Pinpoint p) (k : J→ℕ) (e : Function.Injective k) :
    (∀ i, r i=Option.none) ∨
    ∃ i t, r i=some t ∧ ∀ j∈Lag.others r i,k j < k i := by
  by_cases n : (present r).Nonempty
  · right
    obtain ⟨i,hi,v⟩ := exists_max_image _ k n
    obtain ⟨m,hm⟩ : ∃ m, r i = some m := by
      cases g : r i <;> simp_all [present]
    refine ⟨i,m,hm,fun j hj => ?_⟩
    have h := (Lag.active_iff ..).mp hj -- issue
    exact lt_of_le_of_ne (v j (by simp [present,h])) (fun z => h.1 (e z))
  exact .inl fun i => by
    by_contra g; exact n ⟨i,by simp [present,g]⟩

theorem low (r : J→Pinpoint p) (k : J→ℕ) (e : Function.Injective k) :
    (∀ i,r i=Option.none) ∨
    ∃ i t,r i=some t ∧ ∀ j∈Lag.others r i,k i < k j := by
  by_cases n : (present r).Nonempty
  · right
    obtain ⟨i,hi,v⟩ := exists_min_image _ k n
    obtain ⟨m,hm⟩ : ∃ m, r i=some m := by
      cases g : r i <;> simp_all [present]
    refine ⟨i,m,hm,fun j hj => ?_⟩
    have h := (Lag.active_iff ..).mp hj
    exact lt_of_le_of_ne (v j (by simp [present,h])) (fun z => h.1 (e z).symm)
  exact .inl fun i => by
    by_contra g; exact n ⟨i,by simp [present,g]⟩

theorem emit (u v : J→Pinpoint p) (k : J→ℕ) (e : Function.Injective k) :
    ∃ l : List (Lag J p), (∀ r∈l,r.legal k) ∧
      (l.map Lag.prices).sum≤1 ∧ ∀ j s,
      l.foldl (Lag.fire j) s =
        shear (vecMulVec (Lag.point u j) (Lag.point v j)) s := by
  have mid {j} (x : J→Tower p j) : vecMulVec (Lag.point u j) (Lag.point v j) *ᵥ x =
      (fun i => Lag.point u j i*((Lag.point v j) ⬝ᵥ x)) := by
    funext i
    simp [vecMulVec,mulVec,dotProduct,Finset.mul_sum,mul_assoc]
  rcases high v k e with h|⟨t,b,g,hb⟩
  · refine ⟨[],by simp,by simp,fun j x => ?_⟩
    rw [shear,mid,show Lag.point v j=0 by funext; simp [Lag.point,h]]; simp [← Pi.zero_def]
  rcases low u k e with h|⟨i,a,f,ha⟩
  · exact ⟨[],by simp,by simp,fun _ _ => by
      rw [shear,mid]
      simp [Lag.point,h,← Pi.zero_def]⟩
  have d := Lag.passes _ _ _ _ a b k ha hb
  exact ⟨_,d.1,d.2.le,fun j s => by simpa [shear,mid] using Lag.strikes i t u v a b f g k hb j s⟩

theorem table {m : ℚ} (h : m∈catalog) :
    ∃ s : Pinpoint base, ∀ j, s.stamp j = read base j m := by
  -- use base records den limit need export
  obtain ⟨s,r⟩ := Pinpoint.from_rat m base_prime (mTitle h).1 (mTitle h).2
  exact ⟨s,fun j => (r j).unique (base_record h j).1⟩
theorem compileQ (x : Outer Point ℚ) (h : ∀ i : Point, x.1 i ∈ catalog ∧ x.2 i∈catalog)
    (k : Point→ℕ) (e : Function.Injective k) :
    ∃ l : List (Lag Point base), (∀ r∈l,r.legal k) ∧
      (l.map Lag.prices).sum ≤ 1 ∧ ∀ j s,l.foldl (Lag.fire j) s = shear (component j x) s := by
  choose u he using fun i : Point => table (h i).1
  choose v hf using fun i : Point => table (h i).2
  have eu (j) : Lag.point u j=vector j x.1 := funext (fun i => he i j)
  have ev (j) : Lag.point v j=vector j x.2 := funext (fun i => hf i j)
  simpa only [eu,ev,component] using emit u v k e
end Rank

theorem choiceSchedule (a b : Mark) (rank : Point → ℕ) (e : Function.Injective rank)
    (x : Place.road align a b) :
    ∃ l : List (Lag Point base), (∀ r∈l,r.legal rank) ∧
      ((l.map Lag.prices).sum:ℤ) ≤ allow a b ∧ ∀ j s,
        l.foldl (Lag.fire j) s = Rank.shear (deck j b-deck j a) s := by
  by_cases q : a=b
  · subst b; exact ⟨[],by simp,by simp,by intro _ _; simp [Rank.shear]⟩
  obtain ⟨A,B⟩ := checked _ _ x q
  have study : ∀ t : List (Outer Point ℚ), (∀ v ∈ t,v∈manifestQ a b) →
      ∃ l : List (Lag Point base), (∀ r∈l,r.legal rank) ∧
      (l.map Lag.prices).sum ≤ t.length ∧ ∀ j s,
        l.foldl (Lag.fire j) s = Rank.shear ((t.map (component j)).sum) s := by
    intro t h
    induction t with
    | nil => exact ⟨[],by simp,by simp,fun _ _ => by simp [Rank.shear]⟩
    | cons f t ih =>
      obtain ⟨l,e1,e2,e3⟩ := ih (fun z v => h z (List.mem_cons_of_mem _ v))
      obtain ⟨k,n1,n2,n3⟩ := Rank.compileQ f (partQ _ _ A B f (h f List.mem_cons_self)) rank e
      refine ⟨k++l,fun r hx => (List.mem_append.mp hx).elim (n1 r) (e1 r),
        by simp only [List.length_cons,List.map_append,List.sum_append]; omega,fun _ _ => ?_⟩
      rw [List.foldl_append,n3,e3,Rank.sheen,List.map_cons,List.sum_cons]
  obtain ⟨l,h,c,g⟩ := study (manifestQ a b) fun _ => id
  exact ⟨l,h, (by exact_mod_cast c : (((l.map Lag.prices).sum:ℕ):ℤ)≤(manifestQ a b).length) |>.trans (obligation a b x).2,
    by simpa only [sum_from a b x] using g⟩
end
end Net.Shuttle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Network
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
structure Passage (p : ℕ) (f : J ≃ Fin (dim J)) (M : (j:ℕ) → Matrix J J (Tower p j)) (quota : ℤ) where
  moves : List (Lag J p)
  ok : ∀ v∈moves,v.legal (ranking f)
  paid : ((moves.map Lag.prices).sum:ℤ) ≤ quota
  goal j x : moves.foldl (Lag.fire j) x = Net.Shuttle.Rank.shear (M j) x

/-- Tune any number of bits along each role stream. -/
structure Design (p : ℕ) (discount : ℝ) where
  large : 2≤p
  occupancy : 2≤dim J
  roles : 1≤dim W
  order : J≃Fin (dim J)
  train : Circuit W L
  face : (j:ℕ)→L→Matrix J J (Tower p j)
  way : L→L→Prop
  quota : L→L→ℤ
  curve l k : way l k → Nonempty (Passage J p order (fun j => face j k-face j l) (quota l k))
  assigned : train.smooth way
  polite : train.ok
  route : W ≃ W
  arrived (x : W→ZMod 2) w : train.logical 0 x (route w)=x w
  ascend j (w : W) : face j (train.sink (route w))-face j (train.init w)=1
  saved : ((∑ w:W, train.cost (fun _ => quota) w : ℤ) : ℝ)/dim W < (dim J:ℝ)^discount

end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Rails
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.later _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.later _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_check _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.sole_exchange _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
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
theorem fixture (h : Volume w input) (hw : ∀x,1≤w x) (a : Tree) :
    Carries w input (fun _ => a) :=
  Carries.cheap hw h _ (Task.const ..)

theorem finite_cell (s : Series K) (v : I→K→Tree)
    (r : Carries w input (stackRun (fun _ => s) v)) (k : K) :
    Carries w input (fun i => v i k) := by
  apply r.chain
  suffices hh : ∀ l : List K, k∈l → Volume w (fun i => forest (v i) l) →
      Carries w (fun i => forest (v i) l) (fun i => v i k) by
    unfold stackRun
    simpa only [stackRun, stripe_simple] using
      hh s.explore (s.complete k)
        (by
          have ht := r.out
          unfold stackRun at ht
          simpa only [stripe_simple] using ht)
  intro l he h
  induction l with
  | nil => simp at he
  | cons a s ih =>
    simp only [forest_cons] at *
    rcases List.mem_cons.mp he with eq|q
    · subst a
      exact Carries.dropRight r.budget (Volume.left h) (Volume.right h)
    exact (Carries.dropLeft r.budget (Volume.left h) (Volume.right h)).chain (ih q h.right)

end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Fare
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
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

namespace Fatigue
-- elementary consequences
theorem act {X : Type*} [Codec X] [Codec Y] {x : I→X} (h : Rip r n l p (send ∘ x))
    (f : X→Y) (e : Easy f) : Rip r n l p (fun i => send (f (x i))) := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,h.chain (Carries.func h.budget h.out _ e)⟩

theorem dry (s : Series X) (v : I→X→Tree) (p' : Alive r n l p)
    (h : ∀ x,Rip r n l p (fun i => v i x)) :
    Rip r n l p (stackRun (fun _ => s) v) := by
  unfold stackRun
  simp only [stripe_simple]
  induction s.explore with
  | nil =>
    obtain ⟨k,h⟩ := p'
    exact ⟨k,fixture h.out h.budget _⟩
  | cons a w ih => exact (h a).twice ih
theorem drill (s : Series X) (v : I→X→Tree) (h : Rip r n l p (stackRun (fun _ => s) v)) (x) :
    Rip r n l p (fun i => v i x) := by
  obtain ⟨k,h⟩ := h; exact ⟨k,finite_cell s v h x⟩

theorem entire (s : Series X) (v : I→X→Tree)
    (h : ∀ i,1≤n i)
    (z : ∀x, Alive r n l (fun i => v i x)) :
    Alive r n l (stackRun (fun _ => s) v) := by
  unfold stackRun
  simp only [stripe_simple]
  induction s.explore with
  | nil =>
    refine ⟨0,Carries.idles (unit_mass h _) ⟨1,fun i => ?_⟩⟩
    simpa [Task.forest_nil,Tree.count] using unit_mass (l:=l) (r:=r) h 0 i
  | cons a w ih => exact Rip.alivePair (z _) ih
end Fatigue

theorem Tunnel.monoT {w e : I→ℝ} {o : Oracle X} {a : I→List X}
    (h : Tunnel o w a p q) (z : ∀ i,w i ≤ e i) :
    Tunnel o e a p q := by
  obtain ⟨y,c,K,b⟩ := h
  exact ⟨fun i => (y i).trans (z i),c,K,fun i parent env D l j => (b i parent env D l j).mono
    (by gcongr; exact z i)⟩

/-- Tape contractors use a job docket even when the cost allocation remains to
be determined. Exponent must be selected independently of choice of allocation. -/
structure Job (X : Type) where
  issue : X → Tree
  reply : X → Tree

end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Peel
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open Strip
variable {X K : Type} [Codec X]
/-- Fixed compiled stride k and rank i. -/
noncomputable def pluck (k i : ℕ) (l : List X) : List X :=
  let units := l.map (fun _ => tally k)
  let groups := (Piecework.segment units l).1
  (groups.map (fun g => (cutLists (tally 1,(cutLists (tally i,g)).2)).1)).flatten
theorem easyPluck (k i : ℕ) :
    Easy (pluck (X:=X) k i) := by
  let g (l : List X) := (l.map (fun _ => tally k))
  let e := fun l => (Piecework.segment (g l) l).1
  let q := fun (l : List X) => (cutLists (tally 1,(cutLists (tally i,l)).2)).1
  have h : Easy e := by unfold e g; fun_prop
  have m : Easy q := by
    have h' : Easy (fun (x:List X) => (cutLists (tally i,x)).2) :=
      (easy_cut (Easy.pair (Easy.const _) easy_id)).sndCompose
    exact (easy_cut (Easy.pair (Easy.const _) h')).fstCompose
  change Easy (fun l => ((e l).map q).flatten)
  exact (h.compose m.mapping).compose Easy.flatten

omit [Codec X] in
theorem sealed (l : List Tally) :
    (Piecework.segment (X:=X) l []).1 = List.replicate l.length [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Piecework.segment,cutLists, ih,List.replicate_succ]

omit [Codec X] in
theorem funded (l : List (List X)) (R : List Tally) :
    (Piecework.segment ((l.map (tally ∘ List.length))++R) l.flatten).1 =
      l ++ List.replicate R.length [] := by
  induction l with
  | nil => simp [sealed]
  | cons a l ih =>
    simp only [List.map_cons,List.cons_append,List.flatten_cons,Piecework.segment]
    simp [Piecework.cut_of_length,Function.comp_def, show
      (l.map (fun x => tally (x.length))) = l.map (tally ∘ List.length) from rfl,ih] -- rewriting comp normal
omit [Codec X] in
theorem token (l : List X) (i : ℕ) (h : i<l.length) :
    (l.drop i).take 1=[l[i]] := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i
    · rfl
    rw [List.drop_succ_cons]
    exact ih _ (by simp at h; omega)

open List in
omit [Codec X] in
theorem plucked (l : List (List X)) (k i : ℕ) (h : ∀ d∈l,d.length=k)
    (u : List X) (e : l.map (fun d => (d.drop i).take 1) = u.map fun x => [x]) :
    pluck k i l.flatten=u := by
  cases l with
  | nil =>
    have t : u.length=0 := by have := congrArg List.length e; simpa using this.symm
    have t : u=[] := List.length_eq_zero_iff.mp t
    simp [t,pluck,Piecework.segment]
  | cons a l =>
    have hi : 1≤k := by
      -- e gives? possibly k=0 and e l = [[]] but u map singleton, impossible
      cases u with
      | nil => simp at e
      | cons b u =>
        have q := List.cons.inj e |>.1
        have hz := congrArg List.length q
        have hm := h a List.mem_cons_self
        simp at hz
        omega
    let t := a::l
    change ∀ d∈t,d.length=k at h
    change pluck k i t.flatten=u
    generalize ht : List.length t.flatten - t.length=f
    have len : t.flatten.length=t.length*k := by
      generalize t=b at *
      clear e ht
      induction b with
      | nil => simp
      | cons x l ih =>
        have v := h x List.mem_cons_self
        have w := ih (fun d r => h _ (List.mem_cons_of_mem _ r))
        simp [v,w,Nat.add_mul,Nat.add_comm]
    have ht2 : t.length + f = t.flatten.length := by
      have : t.length≤t.length*k := Nat.le_mul_of_pos_right _ hi
      omega
    have hm : t.flatten.map (fun _ => tally k) =
        t.map (tally ∘ List.length) ++ List.replicate f (tally k) := by
      have j : t.map (tally ∘ List.length)=t.map fun _ => tally k := by
        apply List.map_congr_left; intro a ha; rw [Function.comp_apply,h a ha]
      rw [j,List.map_const',List.map_const',← List.replicate_add,ht2]
    simp only [pluck,hm,funded,cutLists,tally_length,List.map_append]
    change List.map (fun d : List X => _) t = _ at e
    simp [e]
    generalize u=m
    induction m <;> simp_all only [List.map_cons,List.flatten_cons,List.singleton_append,List.map_nil,List.flatten_nil]
variable {W L : Type}
omit [Codec X] in
theorem take_series (s : Series W) (b : Series L) (v : L×W→X) (w : W) :
    pluck s.count (s.index w).val ((b.cart s).tab v) = b.tab (fun i => v (i,w)) := by
  -- pluck chunks
  rw [Series.grouped]
  refine plucked _ _ _ ?_ _ ?_
  · intros d hd
    obtain ⟨i,rfl⟩ := (Series.elements ..).mp hd
    simp
  simp_rw [Series.map_tab]
  apply congrArg (b.tab)
  funext i
  unfold Function.comp
  have h : (s.index w).val < (s.tab (fun r => v (i,r))).length := by
    rw [Series.card]; exact Fin.isLt _
  dsimp only
  rw [token _ _ h,Series.get _ _ (s.index w),Equiv.symm_apply_apply]
end Code

namespace Loom
open Code Strip Dims
variable {I X W : Type} [Codec X] {T A : I→Type} {r : Regime I} {n l : I→ℕ} {p : I→Tree}
variable (d : Series W) (s : (i:I)→Series (A i)) (t : (i:I)→Series (T i))
variable (v : (i:I)→A i→T i × W → X)
theorem extract (_g : Rip r n l p (stackRun s (fun i a => strip ((t i).cart d) (v i a)))) :
    Rip r n l p (stackRun (fun _ => d) (fun i w => stripe (s i)
      fun a => strip (t i) (fun b => v i a (b,w)))) :=
  Fatigue.dry d _ _g.again fun w => by
    unfold stackRun strip at _g; unfold strip
    simp only [stripe_eq'] at _g ⊢
    have h := Fatigue.act (x:=fun i => (s i).tab fun a => ((t i).cart d).tab (v i a)) _g
      (List.map (pluck d.count (d.index w))) ((easyPluck ..).mapping)
    simpa only [Series.map_tab,Function.comp_def,take_series] using h
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Match
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open Strip
variable {X Y Z K : Type} [Codec X] [Codec Y] [Codec Z]

omit [Codec Z] in
omit [Codec X] [Codec Y] in
theorem paired (f : X × Y→Z) (l : K→X) (t : K→Y) (k : Series K) (x y) :
    lock f x y (k.tab l,k.tab t)=k.tab (fun i => f (l i,t i)) := by
  rw [lock,Series.tab,Series.tab,fair,List.map_map]; rfl -- not k.tab after fair... expand
end Code

namespace Loom
open Code Strip
variable {I A X Y Z : Type} [Codec X] [Codec Y] [Codec Z] {T U : I→Type}
variable (s : (i:I)→Series (T i)) (t : (i:I)→Series (U i))
variable {r : Regime I} {n h : I→ℕ} {p : I→Tree}

variable (x : (i:I)→T i→U i→X) (y : (i:I)→T i→U i→Y)
theorem map_open (v : X→Y) (q : Easy v) (e : Rip r n h p (cloth s t x)) :
    Rip r n h p (cloth s t (fun i a b => v (x i a b))) := by
  unfold cloth stackRun at *
  simp only [stripe_eq'] at *
  simpa only [Series.map_tab,Function.comp_def] using Fatigue.act
    (x:=fun i => (s i).tab (fun a => (t i).tab (x i a))) e _ q.mapping.mapping
theorem duo_open (v : X × Y → Z) (a : Rip r n h p (cloth s t x))
    (b : Rip r n h p (cloth s t y)) (e : Easy v) (c : X) (d : Y) :
    Rip r n h p (cloth s t (fun i w m => v (x i w m,y i w m))) := by
  unfold cloth stackRun at *
  simp only [stripe_eq'] at *
  simpa only [paired,Function.comp_def] using
    Fatigue.act (x:=fun i => ((s i).tab (fun w => (t i).tab (x i w)),(s i).tab (fun w => (t i).tab (y i w))))
      (a.twice b) (lock (lock v c d) [] []) (easy_lock _ (easy_lock _ e ..) ..)

variable {W : Type} (z : Series W) (v : (i:I)→T i→U i × W→X)
-- recombine!
theorem restore (x0 : X) (d : W)
    (e : ∀ w, Rip r n h p (cloth s t (fun i a b => v i a (b,w)))) :
    Rip r n h p (stackRun s (fun i a => strip ((t i).cart z) (v i a))) := by
  let use (l : List W) := (fun i a (b : U i) => l.map (fun y => v i a (b,y)))
  have assemble (l : List W) :
      Rip r n h p (cloth s t (use l)) := by
    induction l with
    | nil => exact map_open s t (fun i a b => v i a (b,d)) (fun _ => []) (Easy.const _) (e _)
    | cons k l ih =>
      exact duo_open s t (fun i a b => v i a (b,k)) (use l)
        (fun q : X × List X => q.1::q.2) (e _) ih (by fun_prop) x0 []
  have g := assemble z.explore
  unfold cloth stackRun at g
  simp only [stripe_eq'] at g
  have fh := Fatigue.act (x:=fun i => (s i).tab (fun a => (t i).tab (use z.explore i a))) g
    (List.map List.flatten) Easy.flatten.mapping
  unfold stackRun strip
  simp only [stripe_eq',Series.grouped]
  simp only [Series.map_tab,Function.comp_def] at fh
  exact fh
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Skein
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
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

open Net

variable (W)
-- estimates independent of d
variable {W}
theorem bulk (s : Series J) (f : J→Bead) :
    (strip s f).count ≤ 2*s.count+1 := by
  simpa [Nat.mul_comm] using stripe_size s _ 1
    (show ∀ i,(send (f i)).count≤1 from fun _ => Nat.le_refl 1)
theorem visible (v : (i:I)→A i→T i→Bead) (h : ∀ i,(t i).count≤l i) :
    Manifest A l (fun i a => strip (t i) (v i a)) := by
  refine ⟨3,fun i a => ?_⟩
  have q := bulk (t i) (v i a)
  specialize h i
  omega
theorem cloth_size (d : Station r s) (v : (i:I)→A i→T i→Bead) (h : ∀ i,(t i).count≤l i) :
    Alive r (fun i => (s i).count) l (cloth s t v) := (visible t v h).lives d -- s variable?

end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Priority
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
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
noncomputable abbrev SpanKey (T : Type) := Pin P × T × Pin G × T × Pin B
noncomputable abbrev swapper {T : Type} (x : SpanKey P G B T) : SpanKey P G B T :=
  (x.1,x.2.2.2.1,x.2.2.1,x.2.1,x.2.2.2.2)
noncomputable abbrev stock (j) := Path P (line p j) G (line p j) B

variable {p}
namespace Stair
variable {D k : ℕ}
theorem beacon_size (D k) (h : 2≤D) : (beacon D k).count ≤ 16*D^k := by
  induction k with
  | zero => rw [pow_zero]; change 7≤16*1; decide
  | succ k ih =>
    rw [beacon,Tree.count,Tree.count,Tree.count, show (send (tally _)).count=size (tally _) from rfl,
      size_tally,tally_length,pow_succ]
    have : D^k * 2 ≤ D^k*D := Nat.mul_le_mul_left _ h
    have hi : 1≤D^k := one_le_pow₀ (by omega)
    omega
theorem entry_size (v : Tape) (h : ∀a∈v,a≤p) :
    size (shape v) ≤ (2*p+2)*v.length+1 := by
  induction v with
  | nil => simp
  | cons a v ih =>
    specialize ih (fun i hi => h _ (List.mem_cons_of_mem _ hi))
    specialize h a List.mem_cons_self
    rw [shape_cons,size_cons,size_tally,tally_length,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega
end Stair

end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Rotor
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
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

variable (p k : ℕ) (f : J ≃ Fin (dim J)) (P G B : Tape)

variable {p k P G B}
theorem ivory {p j : ℕ} (h : 2≤p) : ∀ a∈field p j,2≤a ∧ a≤p := by
  induction j with
  | zero => intro _ e; simp [field] at e
  | succ j ih => intro a e; exact (List.mem_cons.mp e).elim (fun e => by rw [e]; exact ⟨h,le_rfl⟩) (ih _)

end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Spindle_Mint
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Code Strip
variable (b : ℕ)

/-- manufacture tally(b^length) and beacon. To fit into polynomial time on
 scale, use only where b^length bounded below a polynomial. -/
noncomputable def assembly (l : Tally) : Tally × Tree :=
  (tally (b^l.length),Loom.beacon b l.length)
noncomputable def times (x : Tally) := ((x.map fun _ => tally b).flatten)
theorem easyTimes : Easy (times b) := by unfold times; fun_prop
theorem times_length (x : Tally) : times b x=tally (x.length*b) := by
  unfold times
  rw [List.map_const']; simp [Dims.tallies]

theorem pair_easy : Easy (fun x : Tally × Tree => let y := times b x.1; (y,Tree.fork (.atom true) (Tree.fork (send y) x.2))) := by
  let Y := (fun x : Tally × Tree => times b x.1)
  have g : Easy Y := Easy.fst.compose (easyTimes b)
  -- send/Tree.fork operations
  have j {X} [Codec X] : Easy (send (X:=X)) := Code.Task.self
  have e : Easy (fun k : Tree × Tree => Tree.fork k.1 k.2) := Code.Task.self
  exact g.pair (((Easy.const _).pair (((g.compose j).pair Easy.snd).compose e)).compose e)

theorem ay (d : 2≤b) :
    Computes (fun x : Tally => b^x.length) (assembly b) := by
  have he := Task.foldRight (p:=fun (_:Unit) => send (X:=Unit)) (f:=fun l _ => send (assembly b l))
    (seed:=fun _ => send (assembly b [])) (b:=fun _ => 0)
    (a:=fun u l _ => size (assembly b l)) (D:=fun (_:Tally) (_:Unit)=>True)
    (fun _ _ _ _ => trivial) Code.Task.self (by
      have h := Task.on (Easy.snd (X:=Unit) (Y:=Tally×Tree) |>.compose (pair_easy b))
        (fun i : {s:Unit × Tally × Unit // True} => (i.val.1, assembly b i.val.2.1))
      simp_rw [assembly] at *
      apply (h.bound 3 (fun i => ?_)).conform (by intro; rfl) (by intro; rfl) (fun i => ?_)
      · -- h bound infers wrap b'?
        rw [Code.size_prod,show size i.val.1=1 from rfl]
        change 1+size (tally (b^i.val.2.1.length),Loom.beacon b i.val.2.1.length)+1+1 ≤ 3*(size (tally (b^i.val.2.1.length),Loom.beacon b i.val.2.1.length)+1)
        omega
      ·
        rw [times_length,tally_length,List.length_cons,pow_succ,Loom.beacon]
        rw [pow_succ])
  have u := (Task.supply (send (assembly b [])) send).compose
    (Task.exchange (fun _ => send (assembly b [])) (send (X:=Tally)))
  simp_rw [Task.forest_send] at he
  apply (u.compose (he.on fun (i:Tally) => ⟨(i,()),trivial⟩)).bound
    (80+size (assembly b []))
  have hh (l : Tally) : Task.foldCost (fun (x:Unit) s => size (assembly b s)+(send x).count) l ≤
      48*b^l.length := by
    induction l with
    | nil => change 1≤48*b^0; simp
    | cons x l ih =>
      rw [Task.foldCost,List.length_cons,pow_succ]
      have hs := IntegerMultiplication.Loom.Stair.beacon_size b l.length d
      have e := Nat.one_le_pow l.length b (by omega)
      rw [assembly,size_prod,size_tally,tally_length]
      change 2*b^l.length+1+_+1+1+1+_ ≤ _
      have ht (l) : size (Loom.beacon b l)=(Loom.beacon b l).count := rfl
      rw [ht]
      have : (b^l.length)*2 ≤ (b^l.length)*b := Nat.mul_le_mul_left _ d
      omega
  intro i
  have g : i.length+1 ≤ b^i.length := by
    suffices h : ∀ k, k+1≤b^k from h _
    intro k; induction k with
    | zero => simp
    | succ k h => rw [pow_succ]; have := Nat.mul_le_mul h d; omega
  change 0+((size (assembly b []))+(size i))+(0+Task.foldCost _ i)+1≤ _
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,size_tally] -- one_mul maybe no
  specialize hh i
  omega

theorem drawn (d : 2 ≤ b) : Computes (fun x : Tally => b^x.length) (assembly b) := ay b d
theorem juge {I} (r : Regime I) (k : I→ℕ) (h : 2≤b)
    (f : r.Has (tally ∘ k)) (t : Dom r.scale (fun i => b^k i)) :
    r.Has (fun i => tally (b^k i)) ∧ r.Small (Loom.beacon b ∘ k) := by
  have u := Task.on (ay b h) (fun i:I => tally (k i))
  simp only [assembly,tally_length] at u
  have y : r.Has (fun (i:I) => (tally (b^k i),Loom.beacon b (k i))) :=
    Regime.Small.chain f (⟨_,t,u⟩ : Task.BT r.scale _ _)
  exact ⟨y.ez Easy.fst,y.ez Easy.snd⟩

end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Decompose
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open Strip
variable (D : ℕ) (d : 2 ≤ D)
noncomputable def shiftc (_ : Unit) (v : Finger D) : Finger D × Tally :=
  if e : v.val+1 < D then (⟨v.val+1,e⟩,[]) else (begin0 D d,[()])
noncomputable def catalog (u : Tally) : Tally × Finger D :=
  machine (shiftc D d) (u,begin0 D d)
theorem easy_catalog : Easy (catalog D d) :=
  Easy.machine (Easy.pair easy_id (Easy.const _))

theorem len_catalog (s : Tally) :
    s.length = D*(catalog D d s).1.length + (catalog D d s).2.val := by
  have e (l : Tally) (v : Finger D) :
      let c := machine (shiftc D d) (l,v)
      l.length+v.val=D*c.1.length+c.2.val := by
    dsimp only
    induction l generalizing v with
    | nil => simp [machine_nil]
    | cons u l ih =>
      rw [List.length_cons,machine_cons,shiftc]
      by_cases h : v.val+1 < D
      · rw [dite_eq_left h]
        specialize ih ⟨_,h⟩

        generalize hm : machine (shiftc D d) (l,(⟨_,h⟩:Fin D)) = p at ih ⊢
        obtain ⟨a,b⟩ := p
        dsimp at *
        rw [hm]; dsimp only
        omega
      · rw [dite_eq_right h]
        specialize ih (begin0 D d)
        generalize hm : machine (shiftc D d) (l,begin0 D d) = p at *
        obtain ⟨a,b⟩ := p
        dsimp [begin0] at *
        simp [Nat.mul_add]
        have := v.isLt
        rw [hm]; dsimp only
        omega
  simpa only [begin0,Nat.add_zero,catalog] using e s (begin0 D d)
-- state begins with supply e, degree 0. peel rem, promote.
noncomputable abbrev Bank (_D : ℕ) := Tally × Tally × List Tally
noncomputable def deposit (z : Finger D × Tally) := List.replicate z.1.val z.2
noncomputable def stroke (z : Bank D) : Bank D :=
  let y := catalog D d z.1
  (y.1, ()::z.2.1, (deposit D (y.2,z.2.1)) ++ z.2.2)
theorem easy_deposit : Easy (deposit D) := by
  let u := fun z : Finger D × Tally => tally z.1.val
  let v := fun z : Finger D × Tally => List.replicate D z.2
  have h : Easy u := Easy.fst.compose (Easy.finite (fun i : Finger D => tally i.val))
  have a : Easy v := by
    suffices hz : ∀ n:ℕ, Easy (fun z : Finger D × Tally => List.replicate n z.2) from hz D
    intro n ; induction n with
    | zero => exact Easy.const _
    | succ n ih => simp [List.replicate_succ]; fun_prop
  suffices dep : deposit D = fun z => (cutLists (u z,v z)).1 by
    rw [dep]; exact (easy_cut (h.pair a)).fstCompose
  ext z : 1
  have e := z.1.isLt
  simp [deposit,cutLists,u,v]
theorem easy_stroke : Easy (stroke D d) := by
  have h := easy_deposit D
  have v := easy_catalog D d
  unfold stroke
  fun_prop

noncomputable def crank (u : Bank D) (_ : Unit) := stroke D d u
noncomputable def hashPlan (l : Tally) : List Tally :=
  (l.foldl (crank D d) (l,[],[])).2.2

-- crude polynomial bound for fold. D constant. Bound encoding direct via per-step additive.
theorem size_stroke (u : Bank D) :
    size (stroke D d u) ≤ size u + (D*(2*u.2.1.length+2)+2) := by
  have h1 := len_catalog D d u.1
  have e := (catalog D d u.1).2.isLt
  have h0 : (catalog D d u.1).1.length ≤ u.1.length := by
    have := Nat.le_mul_of_pos_left ((catalog D d u.1).1.length) (by omega : 0 < D)
    omega
  simp only [stroke,size_prod,size_cons,size_tally, show size ()=1 from rfl]
  have app := size_append_right (deposit D ((catalog D d u.1).2,u.2.1)) u.2.2
  have h (l:Tally) (j) : size (List.replicate j l)=(size l+1)*j+1 := by
    induction j with
    | zero => simp
    | succ i ih => rw [List.replicate_succ,size_cons,ih,Nat.mul_add,Nat.mul_one]; omega
  unfold deposit at app
  rw [h,size_tally] at app
  -- size (deposit...) occurrences? term LHS stroke keeps deposit
  simp only [deposit]
  have hz := Nat.mul_le_mul_left (2*u.2.1.length+2) e.le
  rw [Nat.mul_comm D]
  dsimp only at app
  simp only [Nat.add_assoc, show 1+1=2 from rfl] at app
  omega

theorem poly_plan : Poly (hashPlan D d) := by
  have e := Poly.fold_left (f:=fun x : Bank D × Unit => crank D d x.1 x.2)
    (Easy.fst.compose (easy_stroke D d) |>.poly) (8*(D+1)) 3 (fun s l h => ?_)
  exact ((Easy.pair easy_id (Easy.pair easy_id (Easy.const _))).poly.compose e).sndCompose.sndCompose
  change size (l.foldl (crank D d) s.2) ≤ _
  have len (l:Tally) (u : Bank D) :
      size (l.foldl (crank D d) u) ≤ size u + (D*(2*u.2.1.length+2*l.length)+2)*l.length := by
    induction l generalizing u with
    | nil => simp
    | cons a l ih =>
      rw [List.foldl_cons,List.length_cons]
      obtain t := ih (crank D d u a)
      have hs := size_stroke D d u
      unfold crank at *
      rw [show ((stroke D d u).2.1).length = u.2.1.length+1 from rfl] at t
      apply t.trans
      rw [Nat.mul_add _ l.length, Nat.mul_one]
      have r : 2*(u.2.1.length+1)+2*l.length=2*u.2.1.length+2*(l.length+1) := by ring
      rw [r]
      have re := Nat.mul_le_mul_left D (show 2*u.2.1.length+2 ≤ 2*u.2.1.length+2*(l.length+1) by omega)
      omega
  let p := size s
  have a : l.length ≤ p := by
    unfold p
    rw [size_prod,size_tally]
    have := List.IsPrefix.length_le h
    omega
  have t : size s.2 ≤ p := by unfold p; exact (by change size s.2 ≤ size (s.1,s.2); simp only [size_prod]; omega)
  have j : s.2.2.1.length ≤ p := by
    change size (s.2.1,s.2.2.1,s.2.2.2) ≤ _ at t
    simp only [size_prod,size_tally] at t
    omega
  apply (len ..).trans
  calc
   _ ≤ p+ (D*(2*p+2*p)+2)*p := by gcongr
   _ ≤ 8*(D+1)*(p+1)^3 := by
    rw [← Nat.add_zero p] -- remove
    nlinarith [Nat.zero_le (p*p*p), Nat.zero_le (D*p*p*p)]

theorem volume_cat (l g) : volume D (l++g)=volume D l+volume D g := by simp [volume]
theorem volume_rep (v:Tally) (i) :
    volume D (List.replicate i v)=i*D^v.length := by
  induction i with
  | zero => simp [volume]
  | succ i ih => simp only [List.replicate_succ,volume,List.map_cons,List.sum_cons] at *; rw [ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

noncomputable def stackValue (u : Bank D) :=
  u.1.length * D^u.2.1.length + volume D u.2.2
-- preserved in stroke
theorem stroke_eq (u) : stackValue D (stroke D d u)=stackValue D u := by
  have h := len_catalog D d u.1
  simp only [stackValue, stroke,List.length_cons,pow_succ, volume_cat,deposit,volume_rep]
  conv_rhs => rw [h] -- occurrences u.1.length inside h? expression only one
  ring

noncomputable abbrev valid (u : Bank D) :=
  (∀ t∈u.2.2,t.length<u.2.1.length) ∧ ∀ x,u.2.2.count x<D
-- by proof that copied remain below only, length k strictly greater
theorem stroke_valid {u} (h : valid D u) : valid D (stroke D d u) := by
  constructor
  · intro t v
    simp only [stroke,deposit,List.mem_append,List.mem_replicate] at v
    rcases v with t|t
    · simp [stroke,t.2] -- name
    change _ < u.2.1.length+1
    have := h.1 _ t; omega
  intro i
  simp only [stroke,deposit,List.count_append,List.count_replicate] -- beq?
  by_cases e : i=u.2.1
  · subst i
    have hz : u.2.1∉u.2.2 := by intro e; have := h.1 _ e; omega
    simpa only [beq_self_eq_true, ↓reduceIte, List.count_eq_zero.mpr hz,
      add_zero] using ((catalog D d u.1).2.isLt)
  have hb : (u.2.1 == i) = false := beq_eq_false_iff_ne.mpr (Ne.symm e)
  simp only [hb, Bool.false_eq_true, ite_false, if_false, zero_add]
  exact h.2 i

theorem safePlan (l : Tally) :
    volume D (hashPlan D d l)=l.length ∧ ∀ i, (hashPlan D d l).count i < D := by
  have e (v:Tally) (u : Bank D) (h : valid D u) :
      let p := v.foldl (crank D d) u
      stackValue D p=stackValue D u ∧ p.2.1.length=v.length+u.2.1.length ∧ valid D p := by
    dsimp only; induction v generalizing u with
    | nil => simp; exact h
    | cons x v ih =>
      simp only [List.length_cons,List.foldl_cons,crank]
      specialize ih (stroke D d u) (stroke_valid D d h)
      simp only [stroke_eq] at ih
      refine ⟨ih.1, ?_, ih.2.2⟩
      have hz := ih.2.1
      rw [show (stroke D d u).2.1.length = u.2.1.length+1 from rfl, show v.length+(u.2.1.length+1) = v.length+1+u.2.1.length by omega] at hz
      exact hz
  obtain ⟨u,y,_,c⟩ := e l (l,[],[]) ⟨(by simp),fun _ => by simp; omega⟩
  let b := l.foldl (crank D d) (l,[],[])
  change stackValue D b = _ at u
  unfold stackValue at u
  change b.2.1.length=l.length+0 at y
  simp only [List.length_nil,pow_zero,Nat.mul_one,volume,List.map_nil,List.sum_nil,Nat.add_zero] at u
  change b.1.length * D^b.2.1.length+volume D (hashPlan D d l)=_ at u
  rw [y, Nat.add_zero] at u
  suffices v : b.1.length=0 from ⟨by rw [v,Nat.zero_mul,Nat.zero_add] at u; exact u,c⟩
  have h0 : ∀ n:ℕ,n+1 ≤ D^n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; have := Nat.mul_le_mul ih d; omega
  have z := h0 l.length
  by_contra q
  have := Nat.le_mul_of_pos_left (D^l.length) (by omega : 0<b.1.length)
  omega
end Code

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

theorem rate_higher (i : I) (z : 1≤f i) {a b : ℕ} (v : a≤b) :
    runrate f r n l a i ≤ runrate f r n l b i := by unfold runrate; gcongr; exact mass_le v _

namespace Breeze
theorem launch (h : Rip r n l p q) (x : ∀ i,1≤f i) :
    Breeze f r n l p q := by
  obtain ⟨k,f⟩ := h
  exact ⟨x,k,f.larger (fun i => le_mul_of_one_le_right (show 0 ≤ mass _ _ _ _ _ by have := f.budget i; linarith) (x i))⟩
theorem next (h : Breeze f r n l p q) (x : Breeze f r n l q v) :
    Breeze f r n l p v := by
  obtain ⟨z,a,u⟩ := h; obtain ⟨_,b,t⟩ := x
  exact ⟨z,a+b,(u.larger (fun i => rate_higher i (z _) (by omega : a≤a+b))).chain
    (t.larger (fun i => rate_higher i (z _) (by omega : b≤a+b)))⟩
theorem pair (h : Breeze f r n l p q) (x : Breeze f r n l p v) :
    Breeze f r n l p (together q v) := by
  obtain ⟨z,a,u⟩ := h; obtain ⟨_,b,t⟩ := x
  exact ⟨z,a+b,(u.larger (fun i => rate_higher i (z _) (by omega : a≤a+b))).twice
    (t.larger (fun i => rate_higher i (z _) (by omega : b≤a+b)))⟩
theorem raise (h : Breeze f r n l p q) (x : ∀ i,f i≤g i) :
    Breeze g r n l p q := by
  obtain ⟨z,a,u⟩ := h; refine ⟨fun i => (z i).trans (x i),a,u.larger fun i => ?_⟩
  unfold runrate; exact mul_le_mul_of_nonneg_left (x i) (by unfold mass; positivity)
theorem along_cast {A : Type} (h : Breeze f r n l p q) (a : A→I) :
    Breeze (f ∘ a) (r.pull a) (n ∘ a) (l ∘ a) (p ∘ a) (q ∘ a) := by
  obtain ⟨z,k,h⟩ := h; exact ⟨fun _ => z _,k,h.slide _⟩
end Breeze
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Spindle_Parcel
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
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

variable {a : Tally} {l : List Tally}

variable {t : I→List Tally}
  {r : Regime I}

theorem wall {l : I→List Tally} (hd : 2≤D) (e : r.Has l)
    (h : Dom r.scale (volume D ∘ l)) :
    r.Has (tally ∘ volume D ∘ l) := by
  have ty := Computes.mapping (drawn D hd)
  have ge : r.Has (fun i => List.map (assembly D) (l i)) :=
    Regime.Small.chain e ⟨_, (Regime.Small.extent e).add h, ty.on l⟩
  have f : Easy (fun x : List (Tally × Code.Tree) => (x.map Prod.fst).flatten) := by
    exact Easy.fst.mapping.compose Easy.flatten
  have hz := ge.ez f
  have eq (l : List Tally) : tally (volume D l)=((l.map (assembly D)).map Prod.fst).flatten := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [plus, List.map_cons, List.flatten_cons,← ih,assembly,Dims.mergeTally]
  simpa only [eq,Function.comp_def] using hz

end Bounds
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fix_Permit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fix
open Code Strip
variable {A : Type} [Codec A]
variable {I : Type} {T U : I→Type}
variable (s : (i:I)→Series (T i)) (t : (i:I)→Series (U i))
-- marker includes key even on untouched entries (ignored).
noncomputable abbrev Info := Bool × Key
variable (m : (i:I)→T i→Info) (z : (i:I)→U i→Info)
variable (x : (i:I)→T i→A) (y : (i:I)→U i→A)
noncomputable def stamps {T} (m : T → Info) (x : T→A) (list : Series T) : List (Bool × (Key × A)) :=
  list.tab (fun i => ((m i).1,(m i).2,x i))
noncomputable def batch {T} (b : Bool) (m : T → Info) (x : T→A) (list : Series T) := Ribbon.read b (stamps m x list)
noncomputable def hot i := batch true (m i) (x i) (s i)

omit [Codec A] in
theorem smaller {B : Type} (l : List (Bool × (Key × A))) (f : Key×A→B) (b : Bool) :
    List.map f (Ribbon.read b l) = Ribbon.read b (l.map fun x => (x.1,f x.2)) := by
  unfold Ribbon.read
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases e:x.1=b <;> simp [Ribbon.keep,ih,e,-List.map_map] at *

noncomputable def name {T} (m : T→Info) (s : Series T) := s.tab m
omit [Codec A] in
theorem binLabel {T} (m:T→Info) (s : Series T) (x:T→A) (b) :
    blot (batch b m x s) = Ribbon.read b (name m s) := by
  rw [blot,batch,smaller,stamps,name,Series.map_tab]
  simp [Function.comp_def]
omit [Codec A] in
theorem binValue {T} (m:T→Info) (s : Series T) (x:T→A) (b) :
    parcel (batch b m x s) = Ribbon.read b (s.tab (fun i => ((m i).1,x i))) := by
  rw [parcel,batch,smaller,stamps,Series.map_tab]; rfl
omit [Codec A] in
theorem reunite {T} (m:T→Info) (s : Series T) (x:T→A) :
    joinbins (s.tab (fun i => (m i).1),parcel (batch false m x s), parcel (batch true m x s)) =
      s.tab x := by
  rw [binValue,binValue]
  have h := join_plates (s.tab fun i => ((m i).1,x i))
  simp_rw [Series.map_tab] at h
  exact h

-- linear preprocessing
variable {r : Regime I} {n l : I→ℕ} {q : I→Tree}
theorem binWord (b : Bool)
    (a : Rip r n l q (stackRun s (fun i j => send (x i j))))
    (h : Rip r n l q (stackRun s (fun i j => send (m i j)))) :
    Rip r n l q (fun i => send (batch b (m i) (x i) (s i))) := by
  have z := Rip.coalesce _ _ h a
  unfold stackRun together at z
  change Rip r n l q (fun i => stripe (s i) (fun t => send (m i t, x i t))) at z
  simp_rw [stripe_eq'] at z
  let f := fun p : Info × A => (p.1.1,p.1.2,p.2)
  have u : Easy f := by unfold f; fun_prop
  have y := Loom.Fatigue.act (x:=fun i => (s i).tab (fun t => (m i t,x i t))) z _ (Ribbon.easyRead b u.mapping)
  unfold batch stamps
  simpa only [Series.map_tab,Function.comp_def,f] using y
theorem repack (h : Rip r n l q (stackRun s fun i j => send (m i j)))
    (wv w : (i:I)→List A)
    (a : ∀ i,wv i=parcel (batch false (m i) (x i) (s i)) ∧ w i=parcel (batch true (m i) (x i) (s i)))
    (pV : Rip r n l q (send ∘ wv)) (pv : Rip r n l q (send ∘ w)) :
    Rip r n l q (stackRun s (fun i j => send (x i j))) := by
  unfold stackRun at *
  simp only [stripe_eq'] at *
  have e := Loom.Fatigue.act (x:=fun i => (s i).tab (m i)) h _ (Easy.fst (X:=Bool) (Y:=Key)).mapping
  simp only [Series.map_tab,Function.comp_def] at e
  have y := Loom.Fatigue.act (x:=fun i => ((s i).tab (fun p => (m i p).1),wv i,w i)) (e.twice (pV.twice pv)) _ easy_join_bins
  simpa only [(a _).1,(a _).2,reunite] using y

/-- Sparse relabel, with sorting temporary measure expressed per actual
exceptional key count and record size. No complete-key assumption.
Untouched stream may retain ordered content without any key checks. -/
structure Rule (d : I→ℕ) : Prop where
  snag i : ∀ r∈hot s m x i,r.1.length=d i
  tagEnd i : ∀ r∈hot t z y i,r.1.length=d i
  same i k : draw k (hot s m x i)=draw k (hot t z y i)
  stationary i : parcel (batch false (m i) (x i) (s i))=parcel (batch false (z i) (y i) (t i))

theorem Rule.patch {d : I→ℕ}
    (g : Rule s t m z x y d)
    (a : Rip r n l q (stackRun s fun i j => send (x i j)))
    (v : Rip r n l q (stackRun s fun i j => send (m i j)))
    (v' : Rip r n l q (stackRun t fun i j => send (z i j)))
    (ok : ∃ u C : ℕ, ∀ i, ((3*(d i+1)*(Schedule.total (hot s m x i)+
      Schedule.total (hot t z y i))+1:ℕ):ℝ) ≤ (C:ℝ)*mass r n l u i) :
    Rip r n l q (stackRun t fun i j => send (y i j)) := by
  let G (i:I) : Schedule A :=
    ⟨d i,hot s m x i,hot t z y i,g.snag _,g.tagEnd _,g.same _⟩
  have h := Schedule.resolve.along G
  have sta := binWord s m x false a v
  have go0 := binWord s m x true a v
  have sta' := Loom.Fatigue.act (x:=fun i=>batch false (m i) (x i) (s i)) sta _ (Easy.snd (X:=Key) (Y:=A)).mapping
  have f : Rip r n l q (send ∘ fun i => (t i).tab (z i)) := by
    unfold stackRun at v'
    simpa only [stripe_eq',Function.comp_def] using v'
  have zd := Loom.Fatigue.act f _ (Ribbon.easyRead true easy_id)
  have hi : Rip r n l q (input ∘ G) := by
    unfold input question G
    simp only [Function.comp_def,hot,binLabel,name]
    exact Rip.twice go0 zd
  have y0 :
      Rip r n l q (output ∘ G) := by
    obtain ⟨u,CV,x⟩ := ok
    obtain ⟨k,hq⟩ := hi
    let cost := mass r n l (k+u)
    have ik := hq.larger (mass_le (by omega : k≤k+u))
    exact ⟨k+u,ik.sequence (h.adapts ik.budget CV fun i => (x i).trans (by gcongr; exact mass_le (by omega) i))⟩
  apply repack t z y v' _ _ (fun i => ⟨g.stationary i,rfl⟩)
  · exact sta'
  exact y0
end Fix

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fix_Expense
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fix
open Code Strip
variable {A T : Type} [Codec A]
theorem length_key (r : Key) : size r=2*r.length+1 := by
  induction r with
  | nil => rfl
  | cons x l ih => rw [size_cons,List.length_cons,ih,show size x=1 from rfl]; omega

omit [Codec A] in
theorem length_hot (s : Series T) (m : T→Info) (x : T→A) :
    (batch true m x s).length=(s.explore.filter fun i => (m i).1).length := by
  unfold batch Ribbon.read stamps Series.tab
  induction s.explore with
  | nil => rfl
  | cons i l ih =>
    cases e : (m i).1 <;>
      simp [Ribbon.keep,e,-List.map_map,ih]

omit [Codec A] in
theorem came {s : Series T} {m : T→Info} {x:T→A} {v : Key×A} :
    v∈batch true m x s ↔ ∃ i,(m i).1=true ∧ v=((m i).2,x i) := by
  unfold batch Ribbon.read
  simp only [List.mem_flatten,List.mem_map]
  constructor
  · rintro ⟨l,⟨u,e,rfl⟩,f⟩
    rw [stamps,Series.elements] at e
    obtain ⟨i,rfl⟩ := e
    cases d : (m i).1
    · simp [Ribbon.keep,d] at f
    exact ⟨i,d,by simpa [Ribbon.keep,d] using f⟩
  rintro ⟨i,e,rfl⟩
  exact ⟨_,⟨_,(Series.elements ..).mpr ⟨i,rfl⟩,rfl⟩,by simp [Ribbon.keep,e]⟩

theorem rate (s : Series T) (m : T→Info) (x:T→A) {d R : ℕ}
    (a : ∀ i, size (x i) ≤ R) (h : ∀i∈batch true m x s,i.1.length=d) :
    Schedule.total (batch true m x s) ≤ (2*d+R+3)*
      (s.explore.filter fun i => (m i).1).length := by
  rw [← length_hot s m x]
  let l := batch true m x s
  have t : ∀i∈l,size i+1≤2*d+R+3 := by
    intro i e
    rw [size_prod, length_key, h i e]
    obtain ⟨x,e,rfl⟩ := came.mp e
    specialize a x
    simp
    omega
  change Schedule.total l ≤ _*l.length
  generalize l=l at *
  induction l with
  | nil => simp [Schedule.total]
  | cons r l ih =>
    rw [Schedule.cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    specialize ih (fun i g => t _ (List.mem_cons_of_mem _ g))
    specialize t r List.mem_cons_self
    omega

variable {I : Type} {S T : I→Type}
variable (s : (i:I)→Series (S i)) (t : (i:I)→Series (T i))
variable (m : (i:I)→S i→Info) (z : (i:I)→T i→Info)
variable (x : (i:I)→S i→A) (y : (i:I)→T i→A)
noncomputable def rarity i := ((s i).explore.filter fun a => (m i a).1).length
variable {r : Regime I} {n l d : I→ℕ} {q : I→Tree}

/-- Uniform sparse work sufficient. -/
theorem allocate (g : Rule s t m z x y d)
    (a : Rip r n l q (stackRun s fun i j => send (x i j)))
    (v : Rip r n l q (stackRun s fun i j => send (m i j)))
    (v' : Rip r n l q (stackRun t fun i j => send (z i j)))
    (_sn : ∀ i,(s i).count≤n i) (_tn : ∀ i,(t i).count≤n i)
    (H : Dom r.scale d)
    (C : ℕ) (X0 : ∀ i j,size (x i j) ≤ C*(l i+1)) (Y0 : ∀ i j,size (y i j)≤C*(l i+1))
    (S0 : ∃ N : ℕ, ∀ i, (d i+1)*((rarity s m i)+(rarity t z i))≤N*n i) :
    Rip r n l q (stackRun t fun i j => send (y i j)) := by
  obtain ⟨J,u⟩ := S0
  apply g.patch s t m z x y a v v'
  obtain ⟨k,F,h⟩ := H
  obtain ⟨hi,_⟩ : (∀i,1≤n i) ∧ True := by -- from a
    obtain ⟨k,v⟩ := a
    refine ⟨fun i => ?_,trivial⟩
    by_contra e
    have h : n i=0 := by omega
    have t := v.budget i
    simp [Strip.mass,h] at t
    linarith
  refine ⟨k, (F+C+3)*6*J+1, fun i => ?_⟩
  have e := rate (s i) (m i) (x i) (X0 i) (g.snag i)
  have b := rate (t i) (z i) (y i) (Y0 i) (g.tagEnd i)
  let V := l i+(r.scale i+1)^k
  have h0 : 1 ≤ (r.scale i+1)^k := Nat.one_le_pow _ _ (by omega)
  have h1 : 2*d i + C*(l i+1)+3 ≤ 2*(F+C+3)*V := by
    specialize h i
    have c : C*(l i+1) ≤ C*V := Nat.mul_le_mul_left _ (by dsimp [V]; omega)
    have f : F*(r.scale i+1)^k ≤ F*V := Nat.mul_le_mul_left _ (by unfold V; omega)
    have h2 : 1 ≤ V := by unfold V; omega
    have hv : 0 ≤ C*V := Nat.zero_le _
    nlinarith
  suffices v : 3*(d i+1)*(Schedule.total (hot s m x i)+Schedule.total (hot t z y i))+1 ≤
      ((F+C+3)*6*J+1)*(n i*V) by
    unfold V at v
    unfold Strip.mass
    exact_mod_cast v
  calc
   _ ≤ 3*((2*d i+C*(l i+1)+3)*((d i+1)*(rarity s m i + rarity t z i)))+1 := by
    rw [Nat.mul_assoc 3]
    rw [Nat.mul_left_comm (2*d i+C*(l i+1)+3) _ _,Nat.mul_add (2*d i+C*(l i+1)+3)]
    gcongr; exacts [e,b]
   _ ≤ 3*((2*(F+C+3)*V)*(J*n i))+1 := by exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 (u i))) _
   _ ≤ _ := by
    have h : 1≤n i*V := Nat.mul_pos (hi i) (by unfold V; omega)
    rw [show ((F+C+3)*6*J+1)*(n i*V)=(3*(2*(F+C+3)*V*(J*n i))+(n i*V)) by ring]
    omega
end Fix

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Profile
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code _root_.OAI.Computability.IntegerMultiplication.Fix
variable {I J O T K B A C X : Type}
structure File (s : Series O) (I) [DecidableEq I] (t : Series B) where
  focus : Lens O I B
  sees {A : Type} (i : I) (v : O→A) :
    (s.tab (intercept (Prod.fst ∘ ⇑focus) i v)).flatten =
      t.tab (fun b => v (focus.symm (i,b)))
namespace File
variable [DecidableEq I] [DecidableEq J]
variable {s : Series O} {b : Series B} {t : Series T} {c : Series C}
noncomputable def look (s : Series I) : File s I Series.one where
  focus := (Equiv.prodPUnit _).symm
  sees {_} i v := by
    have h : ∀ l : List I, l.Nodup →
        (l.map (fun x => if x=i then [v x] else [])).flatten = if i∈l then [v i] else [] := by
      intro l u
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.nodup_cons] at u
        by_cases e : a=i
        · subst i; simp [ih u.2,u.1]
        simp [ih u.2,e,Ne.symm e]
    change (List.map (fun x:I => if x=i then [v x] else []) _).flatten=[v i]
    rw [h _ s.nodup,ite_eq_left (s.complete _)]

noncomputable def shade (s : Series O) : File s Unit s where
  focus := (Equiv.punitProd _).symm
  sees {_} i v := by
    change (s.explore.map (fun x => if ()=(i:PUnit) then [v x] else [])).flatten=s.explore.map v
    cases i
    induction s.explore <;> simp_all

noncomputable def grids (f : Lens O I B) (g : Lens T J C) :
    Lens (O × T) (I × J) (B × C) where
  toFun x := (((f x.1).1,(g x.2).1),(f x.1).2,(g x.2).2)
  invFun x := (f.symm (x.1.1,x.2.1),g.symm (x.1.2,x.2.2))
  left_inv v := by simp
  right_inv v := by simp

theorem squash (s : Series A) (f : A→List (List X)) :
    ((s.tab f).flatten).flatten=(s.tab (fun i => (f i).flatten)).flatten := by
  unfold Series.tab
  induction s.explore with
  | nil => rfl
  | cons x l ih => simp [ih,List.flatten_append]

noncomputable def unite (u : File s I b) (w : File t J c) : File (s.cart t) (I × J) (b.cart c) where
  focus := grids u.focus w.focus
  sees {X} x v := by
    rw [Series.grouped,b.grouped]
    have out (u0 : O) : ((t.tab (fun b : T => intercept
        (Prod.fst ∘ ⇑(grids u.focus w.focus)) x v (u0,b)))).flatten =
        if (u.focus u0).1=x.1 then c.tab (fun a => v (u0,w.focus.symm (x.2,a))) else [] := by
      by_cases e:(u.focus u0).1=x.1
      · rw [ite_eq_left e]
        have d := w.sees x.2 fun b => v (u0,b)
        obtain ⟨x,y⟩ := x
        simp only [grids,Function.comp_def,intercept,Equiv.coe_fn_mk,Prod.mk.injEq,e,true_and]
        exact d
      rw [ite_eq_right e]
      suffices eq : (fun b : T => intercept (Prod.fst ∘ ⇑(grids u.focus w.focus)) x v (u0,b))=fun _=>[] by
        rw [eq]
        unfold Series.tab
        induction t.explore <;> simp_all
      funext b
      unfold intercept grids
      obtain ⟨j,k⟩ := x
      simp [e]
    rw [squash]
    simp only [out]
    -- filtered prefix via treating list c.tab as atom
    let a i := c.tab (fun y => v (i,w.focus.symm (x.2,y)))
    have key : (s.tab (fun i => if (u.focus i).1=x.1 then a i else [])).flatten =
        ((b.tab (fun i => a (u.focus.symm (x.1,i))))).flatten := by
      rw [← u.sees x.1 a,squash]
      congr 2
      ext i
      unfold intercept
      by_cases e:(u.focus i).1=x.1 <;> simp [e]
    rw [key]
    rfl

end File
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Direct
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fix
open Strip Code Optic
variable {O A B X : Type} [DecidableEq X] [Codec A]
variable {s : Series O} {t : Series B} (g : File s X t)
noncomputable def slot (x : O) := (g.focus x).1
noncomputable def sheet (bad : X→Bool) (ids : X→Key) (x : O) : Info :=
  (bad (slot g x),ids (slot g x))

omit [Codec A] in
theorem partial_agg
    (bad : X→Bool) (ids : X→Key) (f : O→A) (k : Key) :
    draw k (batch true (sheet g bad ids) f s)=
      (s.tab (fun x => if bad (slot g x)=true ∧ ids (slot g x)=k then [f x] else [])).flatten := by
  unfold draw batch stamps Ribbon.read Series.tab
  induction s.explore with
  | nil => rfl
  | cons x l ih =>
    by_cases e:bad (slot g x)=true <;> by_cases r:ids (slot g x)=k <;>
      simp [sheet,List.map_cons,List.flatten_cons,Ribbon.keep,e,r,leaf,-List.map_map] <;> exact ih
omit [Codec A] in
theorem crystal
    (bad : X→Bool) (ids : X→Key) (hi : Function.Injective ids) (f : O→A) (x : X) (h : bad x=true) :
    draw (ids x) (batch true (sheet g bad ids) f s)=
    t.tab (fun i => f (g.focus.symm (x,i))) := by
  rw [partial_agg, ← g.sees x f]
  simp only [hi.eq_iff,Function.comp_def,slot]
  have e : (fun i : O => if bad (g.focus i).1=true ∧ (g.focus i).1=x then [f i] else []) =
      (fun i : O => if (g.focus i).1=x then [f i] else []) := by
    funext i; by_cases e:(g.focus i).1=x <;> simp [*]
  rw [e]; rfl
omit [Codec A] in
theorem unrealized
    (bad : X→Bool) (ids : X→Key) (f : O→A) (k)
    (h : ¬∃ x,bad x=true ∧ ids x=k) :
    draw k (batch true (sheet g bad ids) f s)=[] := by
  rw [partial_agg]
  have e : (fun x : O => if bad (slot g x)=true ∧ ids (slot g x)=k then [f x] else []) =
      fun _=> [] := funext (fun x => ite_eq_right (fun z => h ⟨_,z⟩))
  rw [e]; unfold Series.tab
  induction s.explore <;> simp_all

variable (q : X≃X) (bad : X→Bool) (ids : X→Key) (hi : Function.Injective ids)
variable (f : O→A)
-- correction support-only if external x good
variable (S : ∀ x,bad x=false → q x=x)
include S

include hi
omit [Codec A] in
theorem intend (k) :
    draw k (batch true (sheet g bad (ids ∘ q)) f s) =
    draw k (batch true (sheet g bad ids) (travel (Optic.field g.focus q) f) s) := by
  by_cases d : ∃ x,bad x=true ∧ ids x=k
  · obtain ⟨x,e,rfl⟩ := (show ∃ x,bad x=true ∧ k=ids x from by obtain ⟨x,e,h⟩:=d; exact ⟨x,e,h.symm⟩)
    rw [crystal g _ _ hi _ _ e, show ids x=(ids ∘ q) (q.symm x) by simp]
    have h : bad (q.symm x)=true := by rw [← tail_works q bad S,Equiv.apply_symm_apply,e]
    rw [crystal g _ _ (hi.comp q.injective) _ _ h]
    simp [travel]
  rw [unrealized g _ _ _ _ d] -- looks for LHS? underscore infer wrong
  apply unrealized
  rintro ⟨x,e,f⟩
  exact d ⟨_,tail_works q bad S _ |>.trans e,f⟩

omit hi [Codec A] in
theorem untreated :
    parcel (batch false (sheet g bad (ids ∘ q)) f s) =
    parcel (batch false (sheet g bad ids) (travel (Optic.field g.focus q) f) s) := by
  rw [binValue,binValue]
  unfold Ribbon.read sheet Series.tab
  induction s.explore with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons,List.flatten_cons,ih]
    congr 1
    cases e : bad (slot g x)
    · obtain ⟨⟨i,k⟩,rfl⟩ := g.focus.symm.surjective x
      simp only [slot,Equiv.apply_symm_apply] at e
      simp [Ribbon.keep,travel,invert q bad S i e]
    simp [Ribbon.keep] -- e slot but simp unfolding
variable [Fintype O] [Fintype X] [Fintype B] [DecidableEq O]
omit hi S in
theorem filter_rate :
    (s.explore.filter fun i => bad (slot g i)).length =
      (Finset.univ.filter fun i => bad i).card * t.count := by
  classical
  -- careful DecidableEq O
  let e := fun i : O => bad (slot g i)
  let p : Finset O := (Finset.univ.filter fun i => e i)
  let r : Finset X := Finset.univ.filter fun i => bad i
  have z : (s.explore.filter e).length=p.card := by
    rw [← List.toFinset_card_of_nodup (s.nodup.filter _)]
    congr 1
    ext i; simp [p,s.complete, Finset.mem_filter]
  rw [z]
  rw [Series.total]
  rw [← Finset.card_univ (α:=B), ← Finset.card_product]
  apply Finset.card_equiv g.focus
  intro i
  simp [p,e,slot]
  change i ∈ (Finset.univ.filter (fun x : O => bad (g.focus x).1 = true)) ↔
    bad (g.focus i).1 = true
  simp

end Fix
namespace Strip
variable {I J K L : Type} [DecidableEq I] [DecidableEq J]
variable {A : Type} {s : Series A} {k : Series K}
namespace File
noncomputable def selectCongr (f : File s I k) (e : I≃J) : File s J k where
  focus := f.focus.trans (e.prodCongr (Equiv.refl K))
  sees {_} i v := by
    have t := f.sees (e.symm i) v
    suffices h : intercept
        (Prod.fst ∘ ⇑(f.focus.trans (e.prodCongr (Equiv.refl K)))) i v =
          intercept (Prod.fst ∘ ⇑f.focus) (e.symm i) v by
      rw [h,t]
      rfl
    funext x
    simp [intercept, Equiv.eq_symm_apply]
end File
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fix_Palace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fix
open Strip Code Optic
variable {I A : Type} [Codec A] {O X B : I→Type} [(i:I)→DecidableEq (X i)]
variable {s : (i:I)→Series (O i)} {t : (i:I)→Series (B i)}
variable (g : (i:I)→File (s i) (X i) (t i)) (q : (i:I)→X i≃X i)
variable (bad : (i:I)→X i→Bool) (ids : (i:I)→X i→Key)
variable (hi : ∀ i,Function.Injective (ids i))
variable (f : (i:I)→O i→A)
variable (S : ∀ i x,bad i x=false → q i x=x) {d : I→ℕ}
variable (eq : ∀ i a,(ids i a).length=d i)

include S hi eq
omit [Codec A] in
theorem ruling :
    Rule s s (fun i => sheet (g i) (bad i) (ids i ∘ q i))
      (fun i => sheet (g i) (bad i) (ids i)) f
      (fun i => Optic.travel (Optic.field (g i).focus (q i)) (f i)) d where
  snag i _ h :=
    let ⟨a,_ha,hh⟩ := came.mp h
    hh ▸ eq i (q i (slot (g i) a))
  tagEnd i _ h :=
    let ⟨_a,_ha,hh⟩ := came.mp h
    hh ▸ eq i _
  same i k := intend (g i) (q i) (bad i) (ids i) (hi i) (f i) (S i) k
  stationary i := untreated (g i) (q i) (bad i) (ids i) (f i) (S i)

variable [(i:I)→Fintype (X i)] [(i:I)→Fintype (B i)] [(i:I)→Fintype (O i)] [(i:I)→DecidableEq (O i)]
variable {r : Regime I} {n l : I→ℕ} {p : I→Tree}
theorem Palace
    (dataR : Rip r n l p (stackRun s fun i a => send (f i a)))
    (tagsR : Rip r n l p (stackRun s fun i a => send (sheet (g i) (bad i) (ids i ∘ q i) a)))
    (tagsQ : Rip r n l p (stackRun s fun i a => send (sheet (g i) (bad i) (ids i) a)))
    (size0 : ∀ i,(s i).count ≤ n i)
    (H : Dom r.scale d)
    (C : ℕ) (f0 : ∀ i j,size (f i j) ≤ C*(l i+1))
    (few : ∃ N : ℕ,∀ i,(d i+1)*((Finset.univ.filter fun x => (bad i x)).card)≤
      N*Fintype.card (X i)) :
    Rip r n l p (stackRun s fun i a => send (Optic.travel (Optic.field (g i).focus (q i)) (f i) a)) := by
  apply allocate _ _ (fun i => sheet (g i) (bad i) (ids i ∘ q i)) (fun i => sheet (g i) (bad i) (ids i)) f _
    (ruling g q bad ids hi f S eq) dataR tagsR tagsQ size0 size0 H C f0 (fun i _ => f0 i _)
  obtain ⟨N,g0⟩ := few
  refine ⟨2*N,fun i => ?_⟩
  have z := filter_rate (g i) (bad i)
  obtain x := (Fintype.card_congr (g i).focus)
  simp only [Fintype.card_prod] at x
  have e := Nat.mul_le_mul_right ((t i).count) (g0 i)
  unfold rarity sheet
  simp only [z,Nat.mul_add]
  rw [← Nat.mul_assoc]
  specialize size0 i
  simp only [Strip.Series.total] at *
  rw [x] at size0 -- second maybe no
  -- convert
  have := Nat.mul_le_mul_left (2*N) size0
  simp only [← Nat.mul_assoc, two_mul,Nat.add_mul] at *
  omega
end Fix

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Rep
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Loom.field_length _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.empty_len _root_.OAI.Computability.IntegerMultiplication.Packed.empty_rev _root_.OAI.Computability.IntegerMultiplication.Packed.empty_val _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Loom Strip Dims Adic
variable {p n m i : ℕ}

variable (p n : ℕ) {A : Type} (x : Series A)
variable {p n}
theorem wind_none (d : Adopt x (line p n)) (r : Fin 0→A) :
    most ((wound p n x d 0).cast r)=[] :=
  List.length_eq_zero_iff.mp (by rw [Adic.length,Nat.zero_mul])
theorem wind_naught (d : Adopt x (line p n)) (r : Fin 0→A) :
    number ((wound p n x d 0).cast r)=0 := by simp [number,least,wind_none,Adic.code]

-- a chunk of H+1+L=K bits; chosen bit (offset L, counted from LSU) embedded between. use Fin 2.
variable (H L : ℕ)
theorem chip_word (f : Fin p) :
    most ((chip p).cast f)=[f] := rfl
theorem chip_n (f : Fin p) :
    number ((chip p).cast f)=f.val := by simp [number,least,chip_word,Adic.code]
theorem flag_word (f : Top H) :
    most ((flag H).cast f) = most f.1 ++ [f.2] := by
  change most ((tile _ _ _).cast (_, _))= _
  rw [tile_most]; rfl
theorem flag_n (f : Top H) :
    number ((flag H).cast f)=2*number f.1+f.2.val := by
  change number ((tile 2 _ _).cast (_, _))= _
  rw [tile_n, pow_one,chip_n]; rfl
noncomputable def guard (x : Seg L H) : Block 2 (L+H) := (tile 2 L H).cast (x.1,x.2.1)
theorem furrow_word (x : Seg L H) :
    most ((furrow H L).cast x)=most (guard H L x) ++ [x.2.2] := by
  change most ((castN _ _ _ _).cast ((tile 2 _ _).cast (_, _)))= _
  rw [castN_most,tile_most,flag_word,guard,tile_most,List.append_assoc]; rfl
theorem furrow_n (x : Seg L H) :
    number ((furrow H L).cast x)=2*number (guard H L x)+x.2.2.val := by
  change number ((castN _ _ _ _).cast ((tile 2 L _).cast (x.1, (flag H).cast x.2)))= _
  rw [castN_n,tile_n,flag_n,guard,tile_n,pow_succ]; ring
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Inter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Strip Dims Loom Adic
-- general alternate weaving
variable {A B : Type} (v : Series A) (w : Series B)
noncomputable abbrev oddcar (i) := Track (v.cart w) (i+1)
variable {i : ℕ}
variable {G P : Tape} (g : Seal v G) (p : Seal w P)
noncomputable def joinS (q : Adopt v (layout G)) (t : Adopt w (layout P)) :
    Seal (v.cart w) (G++P) := (q.split t).thenDo (unite _ _)
-- odd→even by tail recursion
noncomputable def weaveGrid : (i : ℕ) → Adopt (oddcar v w i) (evencar v w i)
| 0 =>
  let h := _root_.OAI.Computability.IntegerMultiplication.Loom.step (v.cart w) 0
  let e := ((Adopt.same (v.cart w)).split (_root_.OAI.Computability.IntegerMultiplication.Loom.park _ (G++P) (joinS v w g p) 0)).thenDo (Adopt.skip _)
  let f := (_root_.OAI.Computability.IntegerMultiplication.Loom.park _ (P++G) (joinS w v p g) 0).back
  (h.thenDo e).thenDo ((Adopt.same v).split
    ((Adopt.omitL w).back.thenDo (f.split (Adopt.same w))))
| i+1 =>
  -- (Av×Bw) × Odd(i), recurse→ A_i × B_l. then fold w × A_i into new Track
  let d := (Track (w.cart v) i).cart w
  let h := Adopt.rotate v w (v.cart d)
  let k := (Adopt.rotate w v d).back.thenDo
    ((Adopt.rotate (w.cart v) (Track (w.cart v) i) w).back.thenDo
      ((_root_.OAI.Computability.IntegerMultiplication.Loom.step (w.cart v) i).back.split (Adopt.same _)))
  ((_root_.OAI.Computability.IntegerMultiplication.Loom.step _ (i+1)).thenDo ((Adopt.same _).split (weaveGrid i))).thenDo
    (h.thenDo ((Adopt.same _).split k))
theorem begins (x : Fin (i+1) → A × B) :
    ((weaveGrid v w g p i).cast x).1=(x 0).1 := by
  cases i <;> rfl
theorem correspond (x : Fin (i+1) → A × B) (j : Fin i) :
    ((weaveGrid v w g p i).cast x).2.1 j = ((x j.castSucc).2, (x j.succ).1) := by
  induction i with
  | zero => exact j.elim0
  | succ i ih =>
    induction j using Fin.cases with
    | zero =>
      change Loom.join ((x 0).2 |> fun u => (u, ((weaveGrid v w g p i).cast (fun j => x j.succ)).1), _) 0=_
      rw [first_j,begins]; rfl
    | succ j =>
      change Loom.join (_,((weaveGrid v w g p i).cast (fun j => x j.succ)).2.1) j.succ=_
      rw [tail_j,ih]
      rfl
theorem tails (x : Fin (i+1) → A × B) :
    ((weaveGrid v w g p i).cast x).2.2 = (x (Fin.last i)).2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change ((weaveGrid v w g p i).cast (fun j => x j.succ)).2.2=(x (Fin.last _)).2
    rw [ih]
    rfl

variable (H L : ℕ)
noncomputable def baton (i : ℕ) : Adopt (oddcar (dart H) (line 2 L) i) (lineQ H L i) :=
  weaveGrid _ _ (flag H) (Adopt.same _) i

theorem packed (x : Queue H L i) :
    number ((package H L i).cast x)=
      2^(i*width H L+L)*number ((flag H).cast x.1)+
        (2^L*number ((wound 2 (width H L) (segments H L) (furrow H L) i).cast x.2.1)+number x.2.2) := by
  change number ((castN _ _ _ _).cast ((tile 2 (H+1) _).cast (_,(tile 2 _ _).cast (_,_)))) = _
  rw [castN_n,tile_n,tile_n]; rfl
theorem labels (x : Queue H L i) :
    most ((package H L i).cast x)=
      most ((flag H).cast x.1) ++ most ((wound 2 (width H L) (segments H L) (furrow H L) i).cast x.2.1) ++ most x.2.2 := by
  change most ((castN _ _ _ _).cast ((tile 2 (H+1) _).cast (_,(tile 2 _ _).cast (_,_)))) = _
  rw [castN_most,tile_most,tile_most,List.append_assoc]; rfl

end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Sequence
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Loom.field_length _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.period _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Adic Strip Dims Loom IntegerMultiplication.Port
variable {H L i : ℕ}
noncomputable def sumSeq {R : Type} [CommRing R] (H L : ℕ) : (i : ℕ) → Span R i → R
| 0,_ => 0
| i+1,v => ((2^(i*width H L):ℕ):R)*v 0+sumSeq H L i (fun j => v j.succ)
theorem combine {R : Type} [CommRing R] (a b : Span R i) :
    sumSeq H L i (a+b)=sumSeq H L i a+sumSeq H L i b := by
  induction i with
  | zero => simp [sumSeq]
  | succ i ih =>
    simp only [sumSeq]
    rw [Pi.add_apply, left_distrib, show (fun (j:Fin i) => (a+b) j.succ)=(fun j=>a j.succ)+(fun j=>b j.succ) from rfl,
       ih]; ring
theorem liftSeq {R : Type} [CommRing R] (v : Span ℤ i) :
    sumSeq H L i (fun j => (v j:R))=(sumSeq H L i v : ℤ) := by
  induction i with
  | zero => simp [sumSeq]
  | succ i ih => simp only [sumSeq]; rw [ih]; push_cast; rfl
noncomputable section
noncomputable def totient (z : Seg L H) : ℤ := (number ((furrow H L).cast z):ℕ)
theorem parity (z : Seg L H) :
    totient z=2*(number (guard H L z):ℤ)+z.2.2.val := by
  unfold totient; rw [furrow_n]; push_cast; rfl
noncomputable def small (H L : ℕ) (x : ℤ) := 0≤x ∧ x<(2^(width H L):ℕ)

theorem represent (v : ℤ) (h : small H L v) :
    ∃ z : Seg L H, totient z=v := by
  have i : NeZero (2^(width H L)) := inferInstance
  have g : v.toNat < 2^(width H L) := by obtain ⟨a,b⟩ := h; omega
  let a := (index 2 (width H L)).symm (v.toNat:ZMod (2^width H L))
  refine ⟨(furrow H L).cast.symm a,?_⟩
  have a0 := h.1
  unfold totient a
  rw [Equiv.apply_symm_apply,Adic.decode,ZMod.val_natCast_of_lt g]; omega

theorem unique : Function.Injective (totient (H:=H) (L:=L)) :=
  fun x y h => (furrow H L).cast.injective (number_inj 2 (width H L) (by unfold totient at h; exact_mod_cast h))

theorem echo_repr {R : Type} [CommRing R] (v : Fin i→Seg L H) :
    (number ((wound 2 (width H L) (segments H L) (furrow H L) i).cast v):R) =
      sumSeq H L i (fun j => (totient (v j):R)) := by
  induction i with
  | zero => rw [wind_naught]; simp [sumSeq]
  | succ i ih =>
    rw [wind,sumSeq]
    rw [Nat.cast_add,Nat.cast_mul,ih]
    unfold totient
    push_cast
    rfl

noncomputable def offsets (v : Span ℤ i) : Omega H L i :=
  (↑(2^L:ℕ):Omega H L i)*(sumSeq H L i v:ℤ)

theorem drift (x : Queue H L i) (y : Span (Seg L H) i) (v : Span ℤ i)
    (agreement : ∀ j,totient (y j)=totient (x.2.1 j)+v j) :
    plane (show Queue H L i from (x.1,y,x.2.2)) =
      plane x+offsets v := by
  simp only [flown,flight, Adic.idx_nat,packed,Nat.cast_add,Nat.cast_mul,echo_repr,agreement,
    Int.cast_add, offsets,← liftSeq]
  let a (j : Fin i) : Omega H L i := (totient (x.2.1 j):ℤ)
  let b (j : Fin i) : Omega H L i := (v j:ℤ)
  have hh := combine (H:=H) (L:=L) a b
  change sumSeq (R:=Omega H L i) H L i (fun j => ↑(totient (x.2.1 j))+↑(v j))=_+_ at hh
  rw [hh]; ring

noncomputable def slide (v : Span ℤ i) : Queue H L i ≃ Queue H L i :=
  plane.trans ((Equiv.addRight (offsets v)).trans plane.symm)
theorem dress (x : Queue H L i) (y : Span (Seg L H) i) (v : Span ℤ i)
    (agreement : ∀ j,totient (y j)=totient (x.2.1 j)+v j) :
    slide v x = (x.1,y,x.2.2) := by
  apply plane.injective
  rw [drift x y v agreement]
  rw [slide,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply]; rfl
end
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Off
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.allbits _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.readcap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Strip Dims Adic
variable {H L i : ℕ}
noncomputable abbrev Plate (H L i : ℕ) := Triple (Queue H L i)
noncomputable def phase (x : Queue H L i) (j : Fin i) :=
  ((x.2.1 j).2.2.val:ℤ)
noncomputable section

-- vector of mask displacements (MSB order segments)
noncomputable def start (t : Turn) (x y : Queue H L i) :
    Span ℤ i := fun j => compare_ t (phase x j) (totient (y.2.1 j))

noncomputable def walk (t : Turn) : Equiv.Perm (Plate H L i) :=
  if t.wing = true then
    { toFun p := (p.1,p.2.1,slide (start t p.1 p.2.1) p.2.2)
      invFun p := (p.1,p.2.1,(slide (start t p.1 p.2.1)).symm p.2.2)
      left_inv p := by simp
      right_inv p := by simp }
  else
    { toFun p := (p.1,slide (start t p.1 p.2.2) p.2.1,p.2.2)
      invFun p := (p.1,(slide (start t p.1 p.2.2)).symm p.2.1,p.2.2)
      left_inv p := by simp
      right_inv p := by simp }
-- arbitrary list perm (chronological)
noncomputable def cruise : List Turn → Equiv.Perm (Plate H L i)
| [] => Equiv.refl _
| h::t => (walk h).trans (cruise t)
theorem last (v : List Turn) (t) (x : Plate H L i) :
    cruise (v++[t]) x = walk t (cruise v x) := by
  induction v generalizing x with
  | nil => rfl
  | cons s v ih =>
    change cruise (v++[t]) (walk s x)=_
    rw [ih]; rfl

noncomputable abbrev meter (x : Plate H L i) (j : Fin i) : Twirl :=
  (totient (x.2.1.2.1 j),totient (x.2.2.2.1 j))
noncomputable abbrev tried (x : Plate H L i) (j : Fin i) (t) :=
  dance t (phase x.1 j) (meter x j)
noncomputable abbrev quiet (x : Queue H L i) := (x.1,x.2.2)

theorem step (x : Plate H L i) (t : Turn)
    (q : ∀ j, small H L (tried x j t).1 ∧ small H L (tried x j t).2) :
    (walk t x).1=x.1 ∧ (∀ j,meter (walk t x) j=tried x j t) ∧
      quiet (walk t x).2.1=quiet x.2.1 ∧ quiet (walk t x).2.2=quiet x.2.2 := by
  cases e:t.wing
  · choose y h using fun j => represent _ (q j).1
    have move : ∀ j, totient (y j)=totient (x.2.1.2.1 j)+ start t x.1 x.2.2 j :=
      fun j => by simpa only [tried,dance,e,start,Bool.cond_false] using h j
    simp only [walk,e,Bool.false_eq_true,ite_false, if_false,Equiv.coe_fn_mk,dress _ y _ move,tried,
      meter,dance,move, start,quiet,Bool.cond_false,true_and,and_true]
    exact fun _ => trivial
  choose y h using fun j => represent _ (q j).2
  have move : ∀ j, totient (y j)=totient (x.2.2.2.1 j)+start t x.1 x.2.1 j :=
    fun j => by simpa only [tried,dance,e,start,Bool.cond_true] using h j
  simp only [walk,e,ite_true, if_true,Equiv.coe_fn_mk,dress _ y _ move,tried,
    meter,dance,move,start, quiet,Bool.cond_true,true_and,and_true]
  exact fun _ => trivial
noncomputable def good (x : Plate H L i) : Prop :=
  ∀ j : Fin i, (8≤(meter x j).1 ∧ (meter x j).1 < (2^width H L:ℕ)-8 -- nat sub? coercions
  ) ∧ (8≤(meter x j).2 ∧ (meter x j).2 < (2^width H L:ℕ)-8)
theorem main (x : Plate H L i) (q : good x) (l : List Turn) (h : l <+: order) :
    (cruise l x).1=x.1 ∧ (∀ j,meter (cruise l x) j = ball (phase x.1 j) (meter x j) l) ∧
    quiet (cruise l x).2.1=quiet x.2.1 ∧ quiet (cruise l x).2.2=quiet x.2.2 := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨rfl,fun _=>rfl,rfl,rfl⟩
  | append_singleton l t ih =>
    obtain ⟨a,b,c,d⟩ := ih (by
      obtain ⟨z,e⟩ := h
      exact ⟨[t]++z,List.append_assoc .. |>.symm.trans e⟩)
    let p := cruise l x
    have f (j) : tried p j t = ball (phase x.1 j) (meter x j) (l++[t]) := by
      rw [tried, ball,List.foldl_append,List.foldl_cons,List.foldl_nil]; rw [show p.1=x.1 from a,b j]
    have u j := stretch (l++[t]) (fun s e => List.IsPrefix.subset h e) (phase x.1 j)
      (meter x j).1 (meter x j).2
    obtain ⟨w,e,m,y⟩ := step p t (fun j => by
      rw [f]
      specialize u j; specialize q j
      have hc : (l++[t]).length≤8 := h.length_le
      simp only [meter] at u q ⊢
      unfold small; omega)
    rw [last]
    exact ⟨w.trans a, fun j => (e j).trans (f j),m.trans c,y.trans d⟩
theorem transition (a c : Fin 2) : ((other a c).val:ℤ) =
    if (c.val:ℤ)=1 then (a.val:ℤ)+ (1-2*((a.val:ℤ)%2)) else (a.val:ℤ) := by
  fin_cases a <;> fin_cases c <;> decide
noncomputable def ideal : Equiv.Perm (Plate H L i) where
  toFun p := (p.1,guide p.1 p.2.1,p.2.2)
  invFun p := (p.1,guide p.1 p.2.1,p.2.2)
  left_inv p := by simp
  right_inv p := by simp

theorem qusame {x y : Queue H L i} (h : quiet x=quiet y)
    (e : ∀ j,totient (x.2.1 j) = totient (y.2.1 j)) : x=y :=
  Prod.ext ((Prod.ext_iff.mp h).1) (Prod.ext (funext (fun j=> unique (e j))) ((Prod.ext_iff.mp h).2))

theorem parallel (x : Plate H L i) (e : good x) : cruise order x=ideal x := by
  obtain ⟨q,v,w,g⟩ := main x e order (by simp)
  refine Prod.ext q (Prod.ext (qusame w fun j=> ?_) (qusame g fun j=>?_))
  · have h := Prod.ext_iff.mp (show meter (cruise order x) j = (if phase x.1 j=1 then
        (meter x j).1+(1-2*((meter x j).1%2)) else (meter x j).1,(meter x j).2) by rw [v,← all])
    refine h.1.trans ?_
    change _= totient ((guide x.1 x.2.1).2.1 j)
    rw [parity]
    change _ = 2* (↑(number (guard H L (x.2.1.2.1 j))):ℤ)+↑(other (x.2.1.2.1 j).2.2 (x.1.2.1 j).2.2).val
    rw [transition]
    unfold phase meter
    rw [parity]
    have hz := Int.add_emod (2*(↑(number (guard H L (x.2.1.2.1 j))):ℤ))
        (↑((x.2.1.2.1 j).2.2.val)) 2
    omega
  · have a := (v j).trans (all ..)
    exact Prod.ext_iff.mp a |>.2
end
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Prob
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Packed.allbits _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.period _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Strip Strip.Dims Adic Finset
-- low margin test. excludes 4 guard values each side.
variable {H L i n : ℕ}
noncomputable def short (x : Block 2 n) := decide (number x < 4)
noncomputable def hazard (x : Seg L H) : Bool :=
  short (guard H L x) || short (mirror (guard H L x))
open Classical in
noncomputable def taint (x : Queue H L i) := decide (∃ j, hazard (x.2.1 j)=true)
noncomputable def spotted (x : Plate H L i) := taint x.2.1 || taint x.2.2
theorem valid (x : Plate H L i) (h : spotted x=false) : good x := by
  simp [spotted,taint] at h
  intro j
  have u {x : Seg L H} (h : hazard x=false) :
      8 ≤ totient x ∧ totient x < (2^width H L:ℕ)-8 := by
    have g : number (mirror (guard H L x)) + number (guard H L x) + 1 = 2^(L+H) := Adic.order .. -- mirrors?
    simp only [hazard,Bool.or_eq_false_iff,short,decide_eq_false_iff_not,not_lt] at h
    have e := parity x
    have ht : 2^width H L=2*(2^(L+H)) := by unfold width; rw [show H+1+L=L+H+1 by omega,Nat.pow_succ]; ring
    rw [ht]
    have hv := x.2.2.isLt
    obtain hr := Adic.order (guard H L x)
    omega
  exact ⟨u (h.1 j),u (h.2 j)⟩

theorem stays (x : Plate H L i) :
    spotted (ideal x)=spotted x := by
  unfold spotted taint
  have e : ∀ j,hazard (((ideal x).2.1).2.1 j)= hazard (x.2.1.2.1 j) := fun _ => rfl
  simp_rw [e]
  rfl

noncomputable def repair : Equiv.Perm (Plate H L i) :=
  (cruise order).symm.trans ideal
theorem valid_repair (x : Plate H L i) (h : spotted x=false) : repair x=x := by
  have ht := stays (ideal.symm x)
  rw [Equiv.apply_symm_apply,h] at ht
  have e := parallel _ (valid _ ht.symm)
  unfold repair
  rw [Equiv.trans_apply,show x=cruise order (ideal.symm x) from (e.trans (Equiv.apply_symm_apply ..)).symm,
    Equiv.symm_apply_apply,e]

-- one segment short count
theorem few (n : ℕ) :
    (univ.filter fun i : Block 2 n => short i=true).card≤4 := by
  apply le_trans _ (Finset.card_range 4).le
  exact Finset.card_le_card_of_injOn number (by
    intro x e; simp [short] at e; simpa)
    (number_inj _ _ |>.injOn)
theorem hazards :
    (univ.filter fun i : Seg L H => hazard i=true).card ≤ 16 := by
  classical
  let A : Finset (Block 2 (L+H)) := univ.filter fun i => short i=true
  let B : Finset (Block 2 (L+H)) := univ.filter fun i => short (mirror i)=true
  let f (x : Seg L H) := (guard H L x,x.2.2)
  have he : Function.Injective f := by
    intro x y h
    obtain ⟨v,m⟩ := Prod.mk.inj h
    obtain ⟨u,t⟩ := Prod.mk.inj ((tile 2 L H).cast.injective v)
    exact Prod.ext u (Prod.ext t m)
  have v :
      (univ.filter fun i : Seg L H => hazard i=true).card ≤
        ((A∪B) ×ˢ (univ : Finset (Fin 2))).card :=
    Finset.card_le_card_of_injOn f (by intro i e; simp [hazard] at e; simpa [A,B,f]) he.injOn
  have hb : B.card=A.card := by
    apply Finset.card_equiv mirror; intro; simp [B,A]
  have g := Finset.card_union_le A B
  have t : A.card≤4 := few _
  rw [card_product,Finset.card_univ,Fintype.card_fin] at v
  omega

theorem spotted_rate :
    ((univ.filter (fun p : Plate H L i => spotted p=true)).card * 2^(width H L)) ≤
      32*i*Fintype.card (Plate H L i) := by
  classical
  let V := Plate H L i
  let a (b:Bool) (j:Fin i) := (univ:Finset V).filter fun x =>
    hazard ((bif b then x.2.1.2.1 j else x.2.2.2.1 j)) = true
  have e (b) (j) : (a b j).card*Fintype.card (Seg L H) ≤
      16*Fintype.card V := by
    let T := Top H × ({x : Fin i // x≠j}→Seg L H) × Tail L
    let u : Queue H L i ≃ Seg L H × T :=
      ( ((Equiv.refl _).prodCongr ((Equiv.piSplitAt j (fun _ => Seg L H)).prodCongr (Equiv.refl (Tail L)))).trans
        ((Equiv.refl (Top H)).prodCongr (Equiv.prodAssoc (Seg L H) _ _))).trans
          { toFun := fun (x : Top H × Seg L H × ({x:Fin i // x≠j}→Seg L H) × Tail L) => (x.2.1,x.1,x.2.2)
            invFun := fun x => (x.2.1,x.1,x.2.2)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
    let t : V ≃ (Queue H L i × Queue H L i) × Queue H L i :=
      bif b then
        {
        toFun := fun x => ((x.1,x.2.2),x.2.1)
        invFun := fun x => (x.1.1,x.2,x.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        }
      else (Equiv.prodAssoc ..).symm
    let s := (t.trans ((Equiv.refl _).prodCongr u)).trans
      {
      toFun := fun x : (Queue H L i × Queue H L i) × Seg L H × T => (x.2.1,x.1,x.2.2)
      invFun := fun x => (x.2.1,x.1,x.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      }
    have d := projected s (fun a=>hazard a=true)
    have h (x:V) : (s x).1=(bif b then x.2.1.2.1 j else x.2.2.2.1 j) := by cases b <;> rfl
    simp_rw [h] at d
    exact le_trans (le_of_eq d) (by gcongr; exact hazards)
  let J := (univ:Finset (Fin i)).biUnion fun j => a false j ∪ a true j
  have q : (univ.filter fun x : V => spotted x=true) ⊆ J := by
    intro x v
    simp [spotted,taint] at v
    simp only [J,Finset.mem_biUnion, Finset.mem_univ,true_and,a,Finset.mem_union,mem_filter,true_and]
    rcases v with ⟨j,e⟩ | ⟨j,e⟩
    exact ⟨j,.inr e⟩
    exact ⟨j,.inl e⟩
  have hs := Finset.card_biUnion_le (s:=univ) (t:=fun j => a false j ∪ a true j)
  have z : Fintype.card (Seg L H)=2^width H L := by
    simpa using ((Fintype.card_congr (furrow H L).cast).trans count)
  rw [← z]
  calc
   _ ≤ (∑ j : Fin i, (a false j ∪ a true j).card)*Fintype.card (Seg L H) :=
     Nat.mul_le_mul_right _ ((Finset.card_le_card q).trans hs)
   _ ≤ ∑ _j : Fin i, (32*Fintype.card V) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum; intro j _
    have u := (e false j); have v := (e true j)
    apply (Nat.mul_le_mul_right _ (Finset.card_union_le ..)).trans
    rw [Nat.add_mul]; omega
   _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]; change i*(32*Fintype.card V)=32*i*Fintype.card V; ring
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Index
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Code.Task
variable {I : Type} {r : Regime I}

namespace Trace
variable {A B : I→Type} {s : (i:I)→Series (A i)} {f m : (i:I)→A i→Tree}
variable {b : (i:I)→Series (B i)} {q : (i:I)→B i→Tree}
/-- run on single keys via local regime -/
theorem tune (h : Trace r s f)
    (e : Regime.Small (onboard r f h.meter) (fun i:Sigma A => m i.1 i.2)) :
    Trace r s m := by
  refine ⟨h.valid, Regime.Small.extent e,?_⟩
  let N i := (s i).count
  obtain ⟨u,z⟩ := h.offer
  let g : Rip r N (fun _ => 0) r.header (stackRun s fun i _ => r.header i) :=
    clones h.valid (fun _ => le_rfl) _ Regime.self
  obtain ⟨k,d⟩ := g
  let K := onboard r f h.meter
  obtain ⟨j,T⟩ := Rip.header (r:=K) (l:=fun _=>0) (n:=fun _=>1) (fun _=>le_rfl) e
  let p (i:I) := mass r (fun _=>1) (fun _=>0) j i
  have hw := liftoff s (fun i a => Tree.fork (r.header i) (f i a)) m p T
  -- via liftoff and coalesce
  let w := mass r N (fun _=>0) (u+k+j)
  have dn := d.larger (d:=w) (mass_le (by omega : k≤u+k+j))
  have zn := z.larger (d:=w) (mass_le (by omega : u≤u+k+j))
  exact ⟨u+k+j,(coalesce s _ _ dn zn).chain (hw.times dn.budget 2 (fun i => by
    have v := Nat.one_le_pow (u+k+j) (r.scale i+1) (by omega)
    have hj := h.valid.1 i
    have hs := mass_le (r:=r) (l:=fun _=>0) (n:=N) (by omega : j≤u+k+j) i
    unfold p w
    have h0 := dn.budget i
    simp only [p,w,mass,N,Nat.cast_zero,zero_add,Nat.cast_one,one_mul,Nat.cast_ofNat] at *
    linarith))⟩

theorem always (h : Station r s) (k : Tree) : Trace r s (fun _ _ => k) :=
  ⟨h,Dom.const _ _, clones h (fun _=>le_rfl) _ (Regime.fixed (Y:=Tree) k)⟩

-- transfer along adopted order
theorem via (h : Trace r s f) (e : ∀ i, Adopt (b i) (s i)) :
    Trace r b (fun i => f i ∘ (e i).cast) := by
  have eq : (fun i => (b i).count)=(fun i => (s i).count) := funext (fun i => (e i).cost)
  refine ⟨?_,h.meter.map (fun i:Sigma B => ⟨i.1,(e i.1).cast i.2⟩),?_⟩
  · unfold Station
    simp_rw [(e _).cost]
    exact h.valid
  have z := h.offer
  unfold stackRun at z ⊢
  simp_rw [eq,← Adopt.packet]
  exact z

-- expand through suffix. grouped
theorem stretch (h : Trace r s f) (hb : Station r b) :
    Trace r (Fleet.cartS s b) (fun i y => f i y.1) := by
  refine ⟨h.valid.product hb, h.meter.map (fun i:Sigma fun i => A i × B i => ⟨i.1,i.2.1⟩), ?_⟩
  let N i := (s i).count
  let M i := (b i).count
  let C := fun i => N i * M i
  have e0 i : N i ≤ C i := Nat.le_mul_of_pos_right _ (hb.1 i)
  have n0 i := h.valid.1 i
  let X := Sigma A
  -- supply array of pairs (tally M, leaf)
  have z := (Strip.Rip.coalesce (fun i _ => send (tally (M i))) f
    (show Rip r C (fun _=>0) r.header (stackRun s fun i _ => send (tally (M i))) from ?_)
    (h.offer.monoSize e0 (fun _=>le_rfl)))
  · obtain ⟨k,F,U⟩ := h.meter
    let P := Regime.pull r (Sigma.fst : X → I)
    let S0 := fun i:X => mass r M (fun _=>0) k i.1
    have SS (i) : 1≤ S0 i := unit_mass hb.1 _ _
    have a : Carries S0 (fun i:X => Tree.fork (send (tally (M i.1))) (f i.1 i.2))
        (stackRun (fun i:X => b i.1) (fun i _ => f i.1 i.2)) := by
      have u0 : Volume S0 (fun i:X => send (tally (M i.1))) := by
        refine ⟨3,fun i => ?_⟩
        change (size (tally _):ℝ)≤_
        rw [size_tally,tally_length]
        unfold S0 mass; push_cast
        have h := hb.1 i.1; simp
        nlinarith [one_le_pow₀ (n:=k) (show 1≤(r.scale i.1:ℝ)+1 by simp),
          show 1≤(M i.1:ℝ) by exact_mod_cast h]
      have h1 (i:X) : (((f i.1 i.2).count : ℕ):ℝ) ≤ (F:ℝ)*((r.scale i.1+1:ℝ)^k) := by exact_mod_cast U i
      have u2 : Volume S0 (fun i:X => f i.1 i.2) := by
        refine ⟨F,fun i => ?_⟩
        unfold S0 mass
        simp only [Nat.cast_zero,zero_add]
        rw [← mul_assoc]
        apply (h1 i).trans
        gcongr
        exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hb.1 i.1)
      apply spread
      · exact Carries.idles SS (u0.fork u2 SS)
      refine ⟨2*F,fun i => ?_⟩
      change ((M i.1:ℝ)+1)*(f i.1 i.2).count≤_
      have he : (1:ℝ)≤M i.1 := by exact_mod_cast hb.1 _
      calc
       _ ≤ (2*(M i.1:ℝ))*((F:ℝ)*((r.scale i.1+1:ℝ)^k)) := by gcongr; exacts [by linarith,h1 i]
       _ = _ := by unfold S0 mass; push_cast <;> ring
    have u := liftoff s (fun i x => Tree.fork (send (tally (M i))) (f i x)) (fun i x => stripe (b i) fun _ => f i x) (mass r M (fun _=>0) k) a
    have y : Rip r C (fun _=>0)
        (stackRun s (fun i x => Tree.fork (send (tally (M i))) (f i x)))
        (stackRun s (fun i a => stripe (b i) (fun _ => f i a))) :=
      ⟨k,u.times (unit_mass (fun i => (n0 i).trans (e0 i)) _) 2 (fun i => by
        have c0 (i) := unit_mass (r:=r) (l:=fun _ => 0) (n:=C) (fun i => (n0 i).trans (e0 i)) k i
        have P (i) : mass r C (fun _ => 0) k i =
            (N i)*mass r M (fun _=>0) k i := by unfold mass C N; push_cast <;> ring
        simp only [P,Nat.cast_ofNat]
        specialize c0 i; rw [P] at c0; unfold N at *; linarith)⟩
    simp only [Fleet.cartS,Series.count_cart]
    exact Strip.Rip.flatten _ _ (fun i x => f i x.1) (z.chain y)
  have hr : Rip r C (fun _=>0) r.header (fun i => Tree.fork (send (tally (N i))) (send (tally (M i)))) :=
    (h.valid.supply e0).twice (Station.supply hb (fun i => Nat.le_mul_of_pos_left _ (n0 _)))
  obtain ⟨j,v⟩ := hr
  have d := unit_mass (r:=r) (l:=fun _=>0) (n:=C) (fun i => (n0 i).trans (e0 i)) j
  refine ⟨j,spread s (fun i => send (tally (M i))) v ⟨6,fun i => ?_⟩⟩
  have he : 1 ≤ (r.scale i+1:ℝ)^j := one_le_pow₀ (by simp)
  have t : 1 ≤ (M i:ℝ) := by exact_mod_cast hb.1 _
  have u : 1 ≤ (N i:ℝ) := by exact_mod_cast n0 _
  calc
   _ = ((N i:ℝ)+1)*(2*(M i:ℝ)+1) := by change (_:ℝ)*(size (tally _):ℝ)=_; rw [size_tally,tally_length]; push_cast; rfl
   _ ≤ (2*(N i:ℝ))*(3*(M i:ℝ)) := by gcongr <;> linarith
   _ = 6*((C i:ℕ):ℝ) := by unfold C; push_cast <;> ring
   _ ≤ _ := by
    unfold mass; simp
    exact le_mul_of_one_le_right (by positivity) he

-- through prefix: replicate suffix stripe entirely
theorem across (h : Trace r b q) (hs : Station r s) :
    Trace r (Fleet.cartS s b) (fun i y => q i y.2) := by
  refine ⟨hs.product h.valid,h.meter.map (fun i : Sigma fun i => A i × B i => ⟨i.1,i.2.2⟩),?_⟩
  let N i := (s i).count
  let M i := (b i).count
  let C := fun i => N i*M i
  have s0 i := hs.1 i
  have m0 i := h.valid.1 i
  have sn i : N i ≤ C i := Nat.le_mul_of_pos_right _ (m0 i)
  have mn i : M i ≤ C i := Nat.le_mul_of_pos_left _ (s0 i)
  have v := hs.supply (l:=fun _ => 0) sn
  -- preserve volume bound at k from h.offer
  obtain ⟨k,D⟩ := h.offer
  obtain ⟨e,U⟩ := v
  let P (k:ℕ) := mass r C (fun _=>0) k
  have z : Carries (P (k+e)) r.header (stackRun s fun i _ => stripe (b i) (q i)) := by
    have c (i:I): mass r M (fun _=>0) k i ≤ P (k+e) i := (show _ ≤ mass r C (fun _=>0) k i by
      unfold mass
      gcongr
      exact_mod_cast mn i).trans (mass_le (by omega) _)
    have f := (U.larger (mass_le (by omega : e≤k+e))).twice (D.larger c)
    apply spread _ _ f
    obtain ⟨H,G⟩ := D.out
    refine ⟨2*H,fun i => ?_⟩
    have g0 := G i
    change ((stripe _ _).count:ℝ) ≤ _ at g0
    have a : 1 ≤ (N i:ℝ) := by exact_mod_cast s0 i
    calc
     _ ≤ (2*(N i:ℝ))*((H:ℝ)*mass r M (fun _=>0) k i) := by
      apply mul_le_mul (by change (N i:ℝ)+1≤_; linarith) g0 (by positivity) (by positivity)
     _ = ↑(2*H)*mass r C (fun _=>0) k i := by unfold C mass; push_cast <;> ring
     _ ≤ _ := by gcongr; exact mass_le (by omega) _
  simp only [Fleet.cartS,Series.count_cart]
  exact Rip.flatten _ _ (fun i p=>q i p.2) ⟨k+e,z⟩

theorem pair (v : Trace r s f) (h : Trace r s m) :
    Trace r s (fun i => together (f i) (m i)) := by
  refine ⟨h.valid,?_, Strip.Rip.coalesce _ _ v.offer h.offer⟩
  exact (v.meter.add h.meter).add (Dom.const _ _)

theorem product (v : Trace r s f) (h : Trace r b q) :
    Trace r (Fleet.cartS s b) (fun i x => Tree.fork (f i x.1) (q i x.2)) :=
  (stretch v h.valid).pair (across h v.valid)
end Trace
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Mixture
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.empty_len _root_.OAI.Computability.IntegerMultiplication.Packed.empty_rev _root_.OAI.Computability.IntegerMultiplication.Packed.empty_val _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Strip Dims Adic Loom Code Code.Task
variable {I : Type} {H L i : ℕ}

noncomputable def segment (v : Seg L H) := most ((furrow H L).cast v)
noncomputable def lines (v : Queue H L i) : Script :=
  (most ((flag H).cast v.1),List.ofFn (fun j => segment (v.2.1 j)),most v.2.2)
noncomputable def flatten_ (v : Script) :=
  (v.1 ++ v.2.1.flatten ++ v.2.2).reverse
theorem easy_flat : Easy flatten_ := by unfold flatten_; fun_prop -- flatten
theorem rows (s : Span (Seg L H) i) :
    most ((wound 2 (width H L) (segments H L) (furrow H L) i).cast s) =
      (List.ofFn (fun j => segment (s j))).flatten := by
  induction i with
  | zero => rw [wind_none]; simp
  | succ i ih =>
    rw [weave_step, ih, List.ofFn_succ,List.flatten_cons]; rfl
theorem restored (v : Queue H L i) : badge v=flatten_ (lines v) := by
  simp only [badge,least,labels,rows,flatten_,lines]

noncomputable def panels (v : Dim) (x : Raw 2) := Piecework.segment (v.2.2.map fun _ => rulersK v) x
noncomputable def cut (v : Dim × Raw 2) : Script :=
  let a := cutLists (rulersH v.1,v.2.reverse)
  let f := panels v.1 a.2
  (a.1,f.1,f.2)
-- can't map param ruler when v bigger; Poly
theorem easyH : Easy rulersH := by unfold rulersH; fun_prop
theorem easyK : Easy rulersK := by have := easyH; unfold rulersK; fun_prop
theorem poly_cut : Code.Poly cut := by
  have k : Poly (fun v : Dim × Raw 2 => cutLists (rulersH v.1,v.2.reverse)) :=
    (easy_cut ((Easy.fst.compose easyH).pair (Easy.snd.compose Easy.reverse))).poly
  have x : Poly (fun i:Dim => i.2.2.map fun _ => rulersK i) :=
    (Easy.pair (Easy.snd.compose Easy.snd) easyK |>.poly).compose chamber
  let p := fun v : Dim × Raw 2 => panels v.1 (cutLists (rulersH v.1,v.2.reverse)).2
  have f : Poly p := ((Easy.fst.poly.compose x).pair k.sndCompose).compose Piecework.easy.poly
  exact k.fstCompose.pair (f.fstCompose.pair f.sndCompose)
theorem underlying {A : Type} (w : Tally) (l : List (List A)) (r : List A)
    (h : ∀g∈l,g.length=w.length) :
    Piecework.segment (List.replicate l.length w) (l.flatten ++ r)=(l,r) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.length_cons,List.flatten_cons,List.append_assoc,List.replicate_succ,Piecework.segment]
    rw [Piecework.cut_of_length _ _ _ (h v List.mem_cons_self).symm]
    dsimp only
    rw [ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]
theorem peeled (v : Queue H L i) :
    cut (signs H L i, badge v)=lines v := by
  let Y := lines v
  rw [cut,restored]
  dsimp only [flatten_,List.reverse_reverse]
  rw [List.append_assoc,List.reverse_reverse]
  have ha : (rulersH (signs H L i)).length=(lines v).1.length := by
    change _ = (most _).length
    rw [Adic.length]; simp [rulersH,signs]
  rw [Piecework.cut_of_length _ _ _ ha]
  dsimp only
  rw [panels,List.map_const']
  have g : (signs H L i).2.2.length=(lines v).2.1.length := by simp [signs,lines]
  rw [g,underlying]
  intro b hb
  simp only [lines,List.mem_ofFn] at hb
  obtain ⟨_,rfl⟩ := hb
  rw [period,segment, Adic.length]

end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Offset
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Strip Adic Code
variable {H L i : ℕ}
noncomputable abbrev digit (x : Seg L H) := x.2.2
theorem toll_reads (x : Seg L H) :
    toll (most ((furrow H L).cast x))=x.2.2 := by simp [toll,furrow_word]
noncomputable abbrev coin_ (s t : Seg L H) (x) := coin x (digit s,digit t)
theorem mapped (s t : Queue H L i) (j : Fin i) (x : Turn) :
    start x s t j = x.shift * (coin_ (s.2.1 j) (t.2.1 j) x).val := by
  unfold start compare_ phase coin_ coin digit
  rw [parity]
  dsimp only
  have t := (t.2.1 j).2.2.isLt
  split
  next v =>
    rw [ite_eq_left (by constructor <;> omega)]; simp
  next v => rw [ite_eq_right (by rintro ⟨a,b⟩; apply v; constructor <;> omega)]; simp

noncomputable def onehot (t) (p : Raw 2 × Raw 2) :=
  empty_ p.1.tail ++ [coin t (toll p.1,toll p.2)]
theorem easy_onehot (t) : Easy (onehot t) := by
  have h := facile_toll
  have e : Easy (fun p : Raw 2 => p.tail) := by
    suffices z : (fun p : Raw 2 => p.tail)=(fun x => List.casesOn (motive:=fun _=>Raw 2) x [] (fun _ a => a)) from
      z ▸ (Easy.listCase _ Easy.snd)
    funext x; cases x <;> rfl
  have u := Easy.finite (coin t)
  have f : Easy (fun p : Raw 2 × Raw 2 => coin t (toll p.1,toll p.2)) :=
    ((Easy.fst.compose h).pair (Easy.snd.compose h)).compose u
  have v : Easy (fun p : Raw 2 × Raw 2 => p.1.tail) := Easy.fst.compose e
  unfold onehot empty_
  fun_prop
theorem hot_value (t : Turn) (w z : Seg L H) :
    let l := onehot t (most ((furrow H L).cast w),most ((furrow H L).cast z))
    code (l.reverse)=(coin_ w z t).val ∧ l.length=width H L := by
  dsimp only
  have hv : 0<width H L := by unfold width; omega
  simpa [onehot, Adic.length,toll_reads,code,coin_,digit] using
    (show width H L - 1 + 1 = width H L by omega)

noncomputable def loose (t : Turn) (p : Script × Script) : Script :=
  (empty_ p.1.1, lock (onehot t) [] [] (p.1.2.1,p.2.2.1), empty_ p.1.2.2)
theorem easy_loose (t) : Easy (loose t) := by
  have e := Code.easy_lock _ (easy_onehot t) ([]:Raw 2) []
  let u := fun p : Script × Script => (p.1.2.1,p.2.2.1)
  have v : Easy u := by unfold u; fun_prop
  have z := v.compose e
  unfold loose empty_
  apply Easy.pair (by fun_prop); exact z.pair (by fun_prop)

theorem stated {A B C : Type} [Codec A] [Codec B] [Codec C] (f : A×B→C) (a b) (x : Fin i→A) (y : Fin i→B) :
    lock f a b (List.ofFn x,List.ofFn y)=List.ofFn (fun j => f (x j,y j)) := by
  have e : ∀ {A : Type} (x : Fin i→A), (Series.natural i).tab x=List.ofFn x := by
    intro A x; unfold Series.natural Series.tab Series.fixed
    -- finRange is ofFn id
    change List.map x (List.ofFn id) = _
    rw [List.map_ofFn]
    rfl
  simpa only [e] using (paired (X:=A) f x y (Series.natural i) a b) -- needs Codec? included section [Codec] in paired. create noncomputable instance arbitrary constant tree
noncomputable def unsigned (t : Turn) (p : Dim × (Raw 2 × Raw 2)) : Raw 2 :=
  flatten_ (loose t (cut (p.1,p.2.1),cut (p.1,p.2.2)))
theorem poly_us (t) : Poly (unsigned t) := by
  have h : Poly (fun p : Dim × Raw 2 × Raw 2 => (p.1,p.2.1)) := by fun_prop
  have g : Poly (fun p : Dim × Raw 2 × Raw 2 => (p.1,p.2.2)) := by fun_prop
  exact ((h.compose poly_cut).pair (g.compose poly_cut)).compose ((easy_loose t |>.compose easy_flat).poly)

theorem worth (t : Turn) (a b : Fin i→Seg L H) :
    let l := List.ofFn (fun j : Fin i => onehot t (most ((furrow H L).cast (a j)),
      most ((furrow H L).cast (b j))))
    l.flatten.length=i*width H L ∧ (code (l.flatten.reverse):ℤ)=sumSeq H L i
      (fun j => ((coin_ (a j) (b j) t).val:ℤ)) := by
  dsimp only
  induction i with
  | zero => simp [Adic.code,sumSeq]
  | succ i ih =>
    rw [List.ofFn_succ]
    obtain ⟨e,h⟩ := ih (fun j=>a j.succ) (fun j=>b j.succ)
    have ⟨v,u⟩ := hot_value t (a 0) (b 0)
    simp only [List.flatten_cons,List.length_append,u,e,Nat.add_mul,Nat.one_mul,List.reverse_append,
      Adic.cat,List.length_reverse,v,sumSeq,Nat.cast_add,Nat.cast_mul,h]
    simp only [add_comm]
    simp
theorem sum_shift (r : ℤ) (a : Span ℤ i) :
    sumSeq H L i (fun j => r*a j) = r*sumSeq H L i a := by
  induction i with
  | zero => simp [sumSeq]
  | succ i ih => simp only [sumSeq]; rw [ih]; ring
theorem weight (t : Turn) (x y : Queue H L i) :
    let z := unsigned t (signs H L i,badge x,badge y)
    z.length=cap i H L ∧
      t.shift*(code z:ℤ)= (2^L:ℕ)*sumSeq H L i (start t x y) := by
  dsimp only
  simp only [unsigned,peeled,loose,lines,stated,flatten_,List.reverse_append]
  let l := List.ofFn fun j : Fin i => onehot t (most ((furrow H L).cast (x.2.1 j)),
    most ((furrow H L).cast (y.2.1 j)))
  change ((empty_ (most x.2.2)).reverse ++ (l.flatten.reverse ++ _)).length=_ ∧
    t.shift* (code ((empty_ (most x.2.2)).reverse ++ (l.flatten.reverse ++ _)) : ℤ)=_
  obtain ⟨u,v⟩ := worth t x.2.1 y.2.1
  change l.flatten.length=_ at u
  change (code l.flatten.reverse:ℤ)=_ at v
  simp only [empty_rev,List.length_append,List.length_reverse,empty_len,u,Adic.length,Adic.cat,empty_val,v,
    Nat.cast_mul,mul_zero,add_zero,zero_add]
  constructor
  · unfold width cap; ring
  rw [show start t x y = fun j => t.shift*(coin_ (x.2.1 j) (y.2.1 j) t).val from funext fun j => mapped x y j t, sum_shift]
  rw [mul_left_comm]

end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Active
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Strip Dims Code Adic Loom
variable {I : Type} {r : Regime I}
variable (H L i : I→ℕ)
variable (htt : r.Has (fun v => signs (H v) (L v) (i v)))
variable (t : Turn) (hl : t.shift=1 ∨ t.shift = -1)
noncomputable def turnStamp (t : Turn) (v : Raw 2) :=
  if t.shift=(-1) then negative v else v
theorem easy_turn : Easy (turnStamp t) := by
  unfold turnStamp
  by_cases h : t.shift=-1
  · simp_rw [h,ite_true]; exact easy_negative easy_id
  simp_rw [ite_eq_right h]
  exact easy_id
noncomputable abbrev Run := fun a:I => Queue (H a) (L a) (i a)
variable (x y : (a:I) → Run H L i a)
variable (e : r.Has fun a=> badge (x a)) (m : r.Has fun a=> badge (y a))
include htt e m

noncomputable section

theorem revealed (t : Turn) (hl : t.shift=1 ∨ t.shift = -1) :
    ∃ v : I→Raw 2, r.Has v ∧ ∀ a,Holds (cap (i a) (H a) (L a)) (v a) (offsets (start t (x a) (y a))) := by
  let v a := unsigned t (signs (H a) (L a) (i a),badge (x a),badge (y a))
  have h : r.Has v := (htt.pair (e.pair m)).thenDo (poly_us _)
  refine ⟨fun a => turnStamp t (v a),h.ez (easy_turn t),fun a=>?_⟩
  obtain ⟨u,g⟩ := weight t (x a) (y a)
  let Z := Omega (H a) (L a) (i a)
  change t.shift*(code (v a):ℤ)=_ at g
  have e : Holds _ (v a) (code (v a):Z) := ⟨u,rfl⟩
  have hh := congrArg (fun i:ℤ => (i:Z)) g
  change ((t.shift*(code (v a):ℤ):ℤ):Z) = ↑(((2^(L a):ℕ):ℤ)*(sumSeq _ _ _ _)) at hh
  dsimp [Z] at hh; push_cast at hh
  rcases hl with h|h
  · simp [turnStamp,h] -- assumption reduces equality?
    unfold offsets; simp [h] at hh; push_cast; rw [← hh]; exact e
  simp only [turnStamp,h,ite_true, if_true]

  have t := neg_correct e
  simp [h] at hh
  unfold offsets
  push_cast
  rw [← hh]
  exact t

variable (z : (a:I) → Run H L i a)
include hl t in
theorem ripple (w : r.Has fun a=> badge (z a)) :
    r.Has (fun a => badge (slide (start t (x a) (y a)) (z a))) ∧
      r.Has (fun a => badge ((slide (start t (x a) (y a))).symm (z a))) := by
  obtain ⟨b,h,g⟩ := revealed H L i htt x y e m t hl
  have u (a : I) : Holds (cap (i a) (H a) (L a)) (badge (z a)) (flight (z a)) := Holds.std _
  constructor
  · suffices j : (fun a => badge (slide (start t (x a) (y a)) (z a))) =
        fun a => add 1 1 0 (by decide) (badge (z a),b a) by
      rw [j]
      exact (w.pair h).ez (easy_mix _ _ _ _ easy_id)
    ext a : 1
    apply (Holds.std _).single
    change Holds _ _ (plane _)
    -- plane _ def unfolds to index but rw?
    unfold slide; simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
    change Holds _ _ (plane (z a)+offsets _)
    simpa [flown] using sum 1 1 0 (by decide) (u a) (g a)
  suffices j : (fun a => badge ((slide (start t (x a) (y a))).symm (z a))) =
        fun a => add 1 1 0 (by decide) (badge (z a),negative (b a)) by
    rw [j]
    exact (w.pair (h.ez (easy_negative easy_id))).ez (easy_mix _ _ _ _ easy_id)
  ext a : 1
  apply (Holds.std _).single
  change Holds _ _ (plane _)
  unfold slide
  simp only [Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.apply_symm_apply]
  change Holds _ _ (plane (z a) + -offsets _)
  simpa [flown,sub_eq_add_neg] using sum 1 1 0 (by decide) (u a) (neg_correct (g a))
end
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Invalid
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
-- or fold
noncomputable def foldO (i : Bool) (p : Bool) := (i || p,([]:Tally))
theorem arity_easy : Easy arity := by
  suffices g : arity = fun (l : List Bool) => (machine foldO (l,false)).2 from
    g ▸ (Easy.machine (step:=foldO) ((Easy.pair easy_id (Easy.const _)))).sndCompose
  have h (l : List Bool) (v : Bool) : (machine foldO (l,v)).2=(arity l || v) := by
    induction l generalizing v with
    | nil => simp [machine_nil,arity]
    | cons a l ih =>
      rw [machine_cons,foldO]
      -- match product reduction
      obtain ⟨p,t,h⟩ : ∃ p t,machine foldO (l,a||v)=(p,t) := ⟨_,_,rfl⟩
      simp only [arity,List.any_cons,id_eq,h]
      specialize ih (a||v)
      rw [h] at ih
      simp only at ih
      simp [← Bool.or_assoc,Bool.or_comm,ih,arity]
  funext l; rw [h]; simp
end Code

namespace Packed
open Code Adic Strip
variable {H L i : ℕ}
theorem nonz (l : Raw 2) :
    code l = 0 ↔ l.any (fun i => decide (i≠0))=false := by
  induction l with
  | nil => simp [Adic.code]
  | cons f l ih =>
    fin_cases f
    · simpa [code] using ih
    · simp [code]
noncomputable def flip_ (l : Raw 2) := veil l
noncomputable def any4 (l : Raw 2) :=
  arity ((l.drop 2).map fun i => decide (i ≠ 0))
theorem near (l : Raw 2) : any4 l=false ↔ code l<4 := by
  have eq : any4 l=(l.drop 2).any fun i => decide (i≠0) := by apply Bool.eq_iff_iff.mpr; simp only [any4,arity,List.any_eq_true,List.mem_map] <;> simp
  rw [eq,← nonz]
  have q := Adic.cat (l.take 2) (l.drop 2)
  rw [List.take_append_drop] at q
  have e := limit (l.take 2)
  by_cases v : l.length≤2
  · have f : l.drop 2=[] := List.drop_eq_nil_iff.mpr v
    have hx : code l < 4 := (limit l).trans_le (le_trans (Nat.pow_le_pow_right (by decide) v) (by decide : 2^2≤4))
    simp [f, Adic.code, hx]
  rw [List.length_take,Nat.min_eq_left (by omega)] at *
  norm_num at e q
  omega

theorem easy_4 : Easy any4 := by
  have q : Easy (fun l : Raw 2 => l.drop 2) :=
    (easy_cut ((Easy.const (tally 2)).pair easy_id)).sndCompose
  unfold any4
  exact (q.compose ((Easy.finite _).mapping)).compose arity_easy

-- segment syndrome requires deciding if guards after reversing and dropping parity are near 0 or near max
noncomputable def defect (x : Raw 2) :=
  let a := x.reverse.tail
  !any4 a || !any4 (flip_ a)

theorem tail_eq_mirror (x : Seg L H) :
    least (mirror (guard H L x)) = flip_ (least (guard H L x)) := by
  exact (Holds.std _).single (by rw [reflects]; exact turned (Holds.std _))

theorem defect_eq (x : Seg L H) :
    defect (most ((furrow H L).cast x)) = hazard x := by
  simp only [defect,furrow_word,List.reverse_append,hazard,short]
  rw [number,number,tail_eq_mirror]
  cases g : any4 (least (guard H L x)) <;> cases h : any4 (flip_ (least (guard H L x)))
  all_goals
    have e := near (least (guard H L x)); have d := near (flip_ (least (guard H L x)))
    simp only [least] at *
    simp_all
    all_goals
      have he : ¬ code (List.reverse (most (guard H L x))) < 4 := Nat.not_lt.mpr e
      have hd : ¬ code (flip_ (List.reverse (most (guard H L x)))) < 4 := Nat.not_lt.mpr d
      simp [he, hd]

theorem easy_defect : Easy defect := by
  have h : Easy (fun l : Raw 2 => l.reverse.tail) := by
    have h : Easy (fun l:Raw 2 => l.tail) := by
      have u := Easy.listCase (X:=Fin 2) ([]:Raw 2) Easy.snd
      have v : (fun l:Raw 2=>l.tail)=
          (fun x => List.casesOn (motive:=fun _=>Raw 2) x [] fun _ a => a) :=
        funext fun l => by cases l <;> rfl
      exact v ▸ u
    exact Easy.reverse.compose h
  let f := fun (v:Bool × Bool)=> (!v.1 || !v.2)
  have x : Easy flip_ := by unfold flip_ veil; exact (Easy.finite _).mapping
  exact ((h.compose easy_4).pair ((h.compose x).compose easy_4)).compose (Easy.finite f)

noncomputable def trap (v : Dim × Raw 2) := arity ((cut v).2.1.map defect)
theorem easy_trap : Poly trap :=
  ((poly_cut.sndCompose.fstCompose).compose easy_defect.mapping.poly).compose arity_easy.poly
theorem trap_hold (x : Queue H L i) :
    trap (signs H L i,badge x) = taint x := by
  unfold trap
  rw [peeled]
  unfold taint
  apply Bool.eq_iff_iff.mpr
  simp [arity,lines]
  -- private segment remains
  apply exists_congr
  intro x_1
  exact (by
    erw [defect_eq])

noncomputable def regions (p : Dim × Raw 2 × Raw 2) :=
  trap (p.1,p.2.1)||trap (p.1,p.2.2)
theorem easy_regions : Poly regions := by
  exact (((by fun_prop : Poly (fun p : Dim × Raw 2 × Raw 2 => (p.1,p.2.1))).compose easy_trap).pair
    ((by fun_prop : Poly (fun p : Dim × Raw 2 × Raw 2 => (p.1,p.2.2))).compose easy_trap)).compose
      ((Easy.finite (fun x:Bool×Bool=>x.1||x.2)).poly)
theorem zone (x : Plate H L i) :
    regions (signs H L i,badge x.2.1,badge x.2.2) = spotted x := by simp [regions,trap_hold,spotted]
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Tags
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Code Strip Adic
variable {H L i : ℕ}
noncomputable def ending (t : Fin 2) (l : Raw 2) :=
  ((t:: (cutLists (tally 1,l.reverse)).2): Raw 2).reverse
noncomputable def amend (x : Raw 2 × Raw 2) :=
  ending (other (toll x.2) (toll x.1)) x.2
theorem easy_amend : Easy amend := by
  have h : Easy (fun z : Fin 2 × Raw 2 => ending z.1 z.2) := by
    have v := easy_cut ((Easy.const (tally 1)).pair
      (Easy.snd (X:=Fin 2) (Y:=Raw 2) |>.compose Easy.reverse)) |>.sndCompose
    exact ((Easy.fst.pair v).compose Easy.cons).compose Easy.reverse
  exact (((Easy.snd (X:=Raw 2) (Y:=Raw 2) |>.compose facile_toll).pair (Easy.fst.compose facile_toll)
    |>.compose (Easy.finite (fun i : Fin 2 × Fin 2 => other i.1 i.2))
    |>.pair Easy.snd).compose h)
theorem amends (s t : Seg L H) :
    amend (most ((furrow H L).cast s),most ((furrow H L).cast t)) =
      most ((furrow H L).cast (t.1,t.2.1,other t.2.2 s.2.2)) := by
  rw [amend,toll_reads,toll_reads,furrow_word,furrow_word H L _,furrow_word]
  simp [ending,cutLists]
  rfl

noncomputable def white (x : Script × Script) : Script :=
  (x.2.1, lock amend [] [] (x.1.2.1,x.2.2.1), x.2.2.2)
theorem lamp (x y : Queue H L i) :
    white (lines x,lines y) = lines (guide x y) := by
  -- use stated via map series here
  have e {A B C : Type} [Codec A] [Codec B] [Codec C] (v : Fin i → A) (w : Fin i → B)
      (f : A×B→C) a b :
      lock f a b (List.ofFn v,List.ofFn w)=List.ofFn (fun j => f (v j,w j)) := by
    have e : ∀ {A : Type} (x : Fin i→A), (Series.natural i).tab x=List.ofFn x := by
      intro A x; unfold Series.natural Series.tab Series.fixed
      change List.map x (List.ofFn id)=_; rw [List.map_ofFn]; rfl
    simpa only [e] using (paired (X:=A) f v w (Series.natural i) a b)
  unfold white lines
  dsimp only
  rw [e]
  -- guide folds
  refine Prod.ext (by rfl) (Prod.ext ?_ (by rfl))
  simp only
  apply congrArg List.ofFn
  funext j
  exact amends ..

noncomputable def bright (a : Dim × Raw 2 × Raw 2) :=
  flatten_ (white (cut (a.1,a.2.1),cut (a.1,a.2.2)))
theorem easy_bright : Poly bright := by
  suffices t : Easy white from
    (((by fun_prop : Poly fun p : Dim × Raw 2 × Raw 2 => (p.1,p.2.1)).compose poly_cut).pair
      ((by fun_prop : Poly fun p : Dim × Raw 2 × Raw 2 => (p.1,p.2.2)).compose poly_cut)).compose
        ((t.compose easy_flat).poly)
  have e := Code.easy_lock _ easy_amend ([]:Raw 2) []
  let u := fun p : Script × Script => (p.1.2.1,p.2.2.1)
  have v : Easy u := by unfold u; fun_prop
  exact ((by fun_prop : Easy (fun x : Script×Script=>x.2.1))).pair
    ((v.compose e).pair (by fun_prop))
theorem bright_eq (x y : Queue H L i) :
    bright (signs H L i,badge x,badge y)=badge (guide x y) := by
  simp only [bright,peeled,lamp,← restored] -- restored Packed, Mirror

noncomputable abbrev Act := Triple (Raw 2)
noncomputable def emblem (x : Act) :=
  (x.1.map title) ++ (x.2.1.map title) ++ x.2.2.map title
theorem easy_emblem : Easy emblem := by
  have := Easy.finite title
  unfold emblem; fun_prop
noncomputable def names (x : Plate H L i) : Act :=
  (badge x.1,badge x.2.1,badge x.2.2)

theorem size_key (x : Plate H L i) :
    (emblem (names x)).length = 3*cap i H L := by simp [emblem,names] <;> ring
theorem identify : Function.Injective (emblem ∘ (names (H:=H) (L:=L) (i:=i))) := by
  rintro ⟨x,y,u⟩ ⟨x',y',u'⟩ e
  unfold Function.comp emblem names at e
  have sep {a b c d : List Bool} (g : a.length=b.length) (e : a++c=b++d) : a=b ∧ c=d := by
    have x := congrArg (List.take a.length) e
    have y := congrArg (List.drop b.length) e
    rw [List.take_left,g,List.take_left] at x
    rw [List.drop_left,← g,List.drop_left] at y
    exact ⟨x,y⟩
  simp only [List.append_assoc] at e
  obtain ⟨xv,e⟩ := sep (show (List.map title (badge x)).length=(List.map title (badge x')).length by simp) e
  obtain ⟨yv,uv⟩ := sep (show (List.map title (badge y)).length=(List.map title (badge y')).length by simp) e
  have hi : Function.Injective (List.map title ∘ @badge _ _ i) := List.map_injective_iff.mpr title_identify
    |>.comp (fun x y h => (package H L i).cast.injective
      (number_inj 2 (cap i H L) (congrArg Adic.code h)))
  exact Prod.ext (hi xv) (Prod.ext (hi yv) (hi uv))

end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Council
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Code Strip Strip.Dims Loom
variable {H L i : ℕ} {I : Type} {r : Regime I}
noncomputable section
variable {H L i : I→ℕ} -- shadow
noncomputable abbrev Atlas (x:I) := Plate (H x) (L x) (i x)
variable (s : r.Has fun x=> signs (H x) (L x) (i x))
variable (v : (x:I)→Atlas (H:=H) (L:=L) (i:=i) x)
variable (a : r.Has fun x=> names (v x))
include s a
theorem night : r.Has fun x => spotted (v x) := by
  suffices h : r.Has (fun x => regions (signs (H x) (L x) (i x),(names (v x)).2)) by
    simpa only [show ∀ x : I, (names (v x)).2=(badge (v x).2.1,badge (v x).2.2) from fun _=>rfl, zone] using h
  exact (s.pair (a.ez Easy.snd)).thenDo easy_regions

theorem when (t : Turn) (g : t∈order) :
    r.Has fun x => names ((walk t).symm (v x)) := by
  have f : t.shift=1 ∨ t.shift=-1 := by
    simp only [order,List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with e|e|e|e|e|e|e|e <;> subst t <;> decide
  have k : r.Has (fun x => badge (v x).1) := a.ez Easy.fst
  have b : r.Has (fun x => badge (v x).2.1) := (a.ez Easy.snd).ez Easy.fst
  have c : r.Has (fun x => badge (v x).2.2) := (a.ez Easy.snd).ez Easy.snd
  unfold walk names
  cases e : t.wing
  · simp only [Bool.false_eq_true,ite_false, if_false,Equiv.coe_fn_symm_mk]
    exact k.pair ((ripple H L i s t f (fun x => (v x).1) (fun x => (v x).2.2) k c (fun x => (v x).2.1) b).2.pair c)
  simp only [ite_true, if_true,Equiv.coe_fn_symm_mk]
  exact k.pair (b.pair (ripple H L i s t f (fun x => (v x).1) (fun x => (v x).2.1) k b (fun x => (v x).2.2) c).2)

attribute [local irreducible] order
theorem arrive (o : List Turn) (h0 : ∀ t∈o,t∈order) :
    r.Has fun x=> emblem (names (ideal ((cruise o).symm (v x)))) := by
  have h : ∀ o : List Turn,(∀t∈o,t∈order) → r.Has fun x => names ((cruise o).symm (v x)) := by
    intro l e
    induction l with
    | nil => exact a
    | cons t l ih =>
      simp only [cruise,Equiv.symm_trans_apply]
      exact «when» s (fun x => (cruise l).symm (v x)) (ih (fun t z=>e _ (List.mem_cons_of_mem _ z))) t (e _ List.mem_cons_self)
  have x := h o h0
  let k t := (cruise o).symm (v t)
  have u : r.Has fun x=> badge (k x).1 := x.ez Easy.fst
  have y : r.Has fun x=> badge (k x).2.1 := (x.ez Easy.snd).ez Easy.fst
  have z : r.Has fun x=> badge (k x).2.2 := (x.ez Easy.snd).ez Easy.snd
  have g :
      r.Has fun x=> badge (guide (k x).1 (k x).2.1) := by
    simpa only [bright_eq] using (s.pair (u.pair y)).thenDo easy_bright
  exact (u.pair (g.pair z)).ez easy_emblem

theorem park : r.Has fun x=> emblem (names (repair (v x))) :=
  arrive s v a order (fun _ => id)

theorem send0 :
    r.Has (fun x => (spotted (v x),emblem (names (repair (v x))))) := (night s v a).pair (park s v a)
theorem send1 :
    r.Has (fun x => (spotted (v x),emblem (names (v x)))) := (night s v a).pair (a.ez easy_emblem)
end
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Rank
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Packed.under _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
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
noncomputable def flute : Lens (Dome P G R S K) (Triple K) (Pin P × Pin G × Pin R × Pin S) where
  toFun x := (peek x,x.1,x.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.2)
  invFun x := (x.2.1,x.1.1,x.2.2.1,x.1.2.1,x.2.2.2.1,x.1.2.2,x.2.2.2.2)
  left_inv := fun _=>rfl
  right_inv := fun _=>rfl
noncomputable def invoke (q : Triple K ≃ Triple K) (P G R S : Tape) : Equiv.Perm (Dome P G R S K) :=
  Optic.field flute q
theorem gone (q : Triple K ≃ Triple K) (x : Dome P G R S K) :
    (invoke q _ _ _ _).symm x= wipe x (q.symm (peek x)) := rfl

open Pos

theorem agent_id (q : Pos≃Pos) :
    agent q (Equiv.refl (Triple K))=Equiv.refl _ := by
  ext x : 1; simp only [agent,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.refl_apply]
-- after renaming changed physical order.
theorem conjugate (u d : Equiv.Perm Pos) (e : Equiv.Perm (Triple K)) :
    ((arrange d.symm).trans (agent (u.trans d) e)).trans (arrange d)=agent u e := by
  unfold agent
  rw [Equiv.trans_assoc] -- wrong direction
  -- use ext by evaluations, via mark
  apply Equiv.ext; intro x
  simp only [arrange,Equiv.trans_apply,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,noted]
  simp [Function.comp_def]

end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Binary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Strip Loom Code Dims Adic
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W] {p : ℕ}
variable [NeZero p] {τ : ℝ} (R : Series W) (d : Design J W L p τ)
variable {n M : I→ℕ}
noncomputable section

theorem Breeze.pipe {f r n l} {s t u : I→Tree}
    (A : Breeze f r n l (together r.header s) t) (B : Breeze f r n l (together r.header t) u)
    (h : Drive r n l s r.header) : Breeze f r n l (together r.header s) u :=
  ((Strip.Breeze.launch h A.1).pair A).next B

end
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Badger
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.under _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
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
noncomputable abbrev domeQ (H L i) := layouts P G R S (lineQ H L i)
noncomputable def capseal (H L i) : Seal (lineQ H L i) (field 2 (cap i H L)) :=
  package H L i

open Pos
noncomputable def broad (H L i : ℕ) (a : Pos) :=
  if a = sun then P++([]:Tape) else P ++ (field 2 (cap i H L) ++ (G ++ []))
noncomputable def cross (H L i : ℕ) (a : Pos) :=
  if a = noon then ([]:Tape) ++ (R ++ [])
  else ([]:Tape) ++ (G ++ (field 2 (cap i H L) ++ (R ++ [])))

-- only swaps involving last (others via up to three applications)
noncomputable def barrier (H L i : ℕ) (a : Pos) (q : a ≠ moon) :
    Axis (domeQ P G R S H L i) (broad P G H L i a) (line 2 (cap i H L))
      (cross G R H L i a) (line 2 (cap i H L)) ([]++S) :=
  let t := capslot H L i
  let z := t.exit (Adopt.same (layout S))
  match a with
  | sun =>
    let g := Adopt.same (layout R)
    let x := Adopt.same (layout G)
    (Axis.both t (((z.enter g).enter (capseal H L i)).enter x)).enter (Adopt.same _)
  | noon =>
    ((((Axis.both t (z.enter (Adopt.same (layout R)))).enter (Adopt.same (layout G))).enter
      (capseal H L i)).enter (Adopt.same _))
  | moon => False.elim (q rfl)

theorem barrier_main (x : Dome P G R S (Queue H L i)) (a : Pos) (q : a≠moon) :
    let e := barrier P G R S H L i a q
    (e.tune (Equiv.prodComm _ _)).symm x =
      wipe x (arrange (Equiv.swap a moon) (peek x)) := by
  let k := capslot H L i
  let z := k.exit (Adopt.same (layout S))
  let Q := capseal H L i
  obtain ⟨c,u,f,v,g,w,b⟩ := x
  obtain _|_|_ := a
  all_goals first | contradiction | skip
  · let e := (Axis.both k (((z.enter (Adopt.same (layout R))).enter Q).enter (Adopt.same (layout G)))).enter (Adopt.same (layout P))
    change e.bridge (c,u,f,v,g,w,b) ((e.pair _).2,(e.pair _).1)=_
    simp only [e,z,Axis.enter_pair,Axis.both_pair,Slot.enter_read,Slot.exit_read,
      Axis.enter_bridge,Axis.both_bridge,Slot.enter_alter,Slot.exit_alter,k,
      readcap,altercap,Equiv.symm_apply_apply]
    simp [wipe,peek,mark,note,arrange,Equiv.swap_apply_def]
  let e := (((Axis.both k (z.enter (Adopt.same (layout R)))).enter (Adopt.same (layout G))).enter Q).enter (Adopt.same (layout P))
  change e.bridge (c,u,f,v,g,w,b) ((e.pair _).2,(e.pair _).1)=_
  simp only [e,z,Axis.enter_pair,Axis.both_pair,Slot.enter_read,Slot.exit_read,
    Axis.enter_bridge,Axis.both_bridge,Slot.enter_alter,Slot.exit_alter,k,
    readcap,altercap,Equiv.symm_apply_apply]
  simp [wipe,peek,mark,note,arrange,Equiv.swap_apply_def]

variable {X : Type} (P G R S : X→Tape) (H L i : X→ℕ) {r : Regime X}
variable (hP : Told r P) (hG : Told r G) (hR : Told r R) (hS : Told r S)
variable (guard : ∀ x a,a∈P x ++ G x ++ R x ++ S x → a≤Net.Shuttle.base)
variable (h : r.Has fun x => tally (cap (i x) (H x) (L x)))
noncomputable abbrev Series0 := fun x:X => domeQ (P x) (G x) (R x) (S x) (H x) (L x) (i x)
noncomputable abbrev Addr := fun x:X => Dome (P x) (G x) (R x) (S x) (Queue (H x) (L x) (i x))
noncomputable abbrev rate := fun x:X => (Series0 P G R S H L i x).count
noncomputable abbrev modes := Spindle.modes (τ:=Net.Motif.sigma) fun x:X => cap (i x) (H x) (L x)
variable {l : X→ℕ}
noncomputable abbrev Sail (from_ to_ : X→ Code.Tree) :=
  Breeze (modes H L i) r (rate P G R S H L i) l (together r.header from_) to_

include hP hG hR hS h
theorem port : Station r (Series0 P G R S H L i) := by
  have z := terminal (p:=2) (by decide) (fun x:X=>cap (i x) (H x) (L x)) h
  let Q := fun x:X => lineQ (H x) (L x) (i x)
  have e : Station r Q := by
    have hp x : (Q x).count=(line 2 (cap (i x) (H x) (L x))).count := (package (H x) (L x) (i x)).cost -- fail
    unfold Station; simp_rw [hp]; exact z
  exact hP.station.product (e.product (hG.station.product (e.product (hR.station.product (e.product hS.station)))))

end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Fore
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Strip Code Dims Adic Loom
variable {P G R S : Tape} {H L i : ℕ} {A : Type}
noncomputable def eye (v : fore P G R A) := (v.2.1,v.2.2.2.1)

variable {X : Type} (P G R : X→Tape) (H L i : X→ℕ) {r : Regime X}
variable (hP : Station r (fun x => layout (P x))) (hG : Station r (fun x => layout (G x)))
    (hR : Station r (fun x => layout (R x)))
variable (d : r.Has (fun x => tally (cap (i x) (H x) (L x))))

include d
noncomputable abbrev Qt i0 := lineQ (H i0) (L i0) (i i0)
noncomputable abbrev extent i0 := cap (i i0) (H i0) (L i0)

theorem initiative :
    Strip.Trace r (Qt H L i) (fun _x a => send (badge a)) := by
  let v := fun x => line 2 (cap (i x) (H x) (L x))
  have e := terminal (p:=2) (by decide) (extent H L i) d
  have z : Strip.Trace r v (fun _ a => send (least a)) := by
    obtain ⟨C,E⟩ : ∃ C:ℕ,∀ a:Fin 2,size a+1 ≤ C :=
      ⟨∑ a:Fin 2,(size a+1),fun a => Finset.single_le_sum (f:=fun a:Fin 2 => size a+1) (fun _ _=>Nat.zero_le _) (Finset.mem_univ a)⟩
    have hd : Dom r.scale (extent H L i) := (Regime.Small.extent (k:=fun x => send (tally (extent H L i x))) (r:=r) d).mono
      (fun x => by change _ ≤ size (tally _); rw [size_tally,tally_length]; omega)
    let T := fun x:X=>Block 2 (extent H L i x)
    refine ⟨e, ((Dom.const _ C).mul (hd.map (Sigma.fst:Sigma T→X)) |>.add (Dom.const _ 1)).mono ?_,
      Adic.marked (p:=2) (by decide) (extent H L i) d (fun x => (lineSize ..).ge)⟩
    intro x; change size _ ≤ C*_+1; simpa only [length'] using raw_size 2 C E (least x.2)
  exact z.via (fun x => package _ _ _)

omit d in
theorem tells {I Y Z : Type} [Codec Y] [Codec Z] {A:I→Type} {r:Regime I} {s : (i:I)→Series (A i)}
    (m : (i:I)→A i→Y) (h : Strip.Trace r s (fun i a => send (m i a)))
    (f : Y → Z) (u : Easy f) :
    Strip.Trace r s (fun i a => send (f (m i a))) :=
  h.tune (Regime.Has.ez (r:=onboard r (fun i a => send (m i a)) h.meter) (onboard_hat (r:=r) (fun i a => send (m i a)) h.meter : Regime.Has (onboard r (fun i a => send (m i a)) h.meter) (fun x => m x.1 x.2)) u)
include hP hG hR
theorem scout : Strip.Trace r (fun x => foreOrder (P x) (G x) (R x) (Qt H L i x))
    (fun _x a => send (badge (eye a).1,badge (eye a).2)) := by
  have t := initiative H L i d
  let y (s : Tree) := s
  have a := (Trace.always hP (.atom false)).product
    (t.product ((Trace.always hG (.atom false)).product (t.product (Trace.always hR (.atom false)))))
  let U := Raw 2
  let m := fun x:X => fore (P x) (G x) (R x) (Queue (H x) (L x) (i x))
  exact tells (fun i (v:m i) => (false,badge v.2.1,false,badge v.2.2.2.1,false)) a
    (fun (a:Bool × U × Bool × U × Bool) => (a.2.1,a.2.2.2.1)) (by fun_prop)

theorem inspect (S : X→Tape) (g : Station r (fun x=>layout (S x))) :
    Strip.Trace r (Series0 P G R S H L i) (fun _x v => send (names (peek v))) := by
  have a := scout P G R H L i hP hG hR d
  have b := (initiative H L i d).product (Trace.always g (send false))
  have h := a.product b
  have j := h.via (fun x => joinD (Qt H L i x) _ _ _ _)
  let V := Addr P G R S H L i
  let T := Raw 2
  exact tells (fun i (v:V i) => ((badge (peek v).1,badge (peek v).2.1),badge (peek v).2.2,false)) j
    (fun (p : (T×T) × T×Bool) => (p.1.1,p.1.2,p.2.1)) (by fun_prop)
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Route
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
variable {U : X → Type} (u : (x:X)→Series (U x)) (z : ∀ x,(u x).count≤l x)
noncomputable abbrev Action (E : ∀x:X,Equiv.Perm (Plate (H x) (L x) (i x))) :=
  ∀ (f : (x:X) → Addr P G R S H L i x→U x→Bead),
    Sail (l:=l) P G R S H L i (r:=r) (cloth (Series0 P G R S H L i) u f)
      (cloth (Series0 P G R S H L i) u (fun x=> travel (invoke (E x) ..) (f x)))
include hP hG hR hS c z
theorem follow (q : Equiv.Perm Pos) :
    Action P G R S H L i (r:=r) (l:=l) u (fun _ => agent q (Equiv.refl _)) := by
  intro v
  let s := port P G R S H L i hP hG hR hS c
  have us := Spindle.belly (extent H L i) Net.Motif.sigma_range.1.le
  simp_rw [agent_id]
  exact Breeze.launch (Drive.self s.1 (cloth_size _ u s v z)) us

theorem job_pipe {m n} (a : Action P G R S H L i (r:=r) (l:=l) u m)
    (b : Action P G R S H L i (r:=r) (l:=l) u n) :
    Action P G R S H L i (r:=r) (l:=l) u (fun x=> (m x).trans (n x)) :=
  fun f =>
    let s := port P G R S H L i hP hG hR hS c
    have h := a f
    have g := b (fun x=>travel (invoke (m x) ..) (f x))
    Spindle.Breeze.pipe h g (Drive.fetch s.1 (cloth_size _ u s f z))

end
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Completion
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

set_option synthInstance.maxSize 1000
namespace Packed
open Strip Dims Loom Code _root_.OAI.Computability.IntegerMultiplication.Fix Strip.Optic
variable (P G R S : Tape) {K : Type} (k : Series K)
variable [DecidableEq K]
noncomputable abbrev Apart := Pin P × Unit × Pin G × Unit × Pin R × Unit × Pin S
noncomputable abbrev closet := (layout P).cart (Series.one.cart ((layout G).cart (Series.one.cart ((layout R).cart
  (Series.one.cart (layout S))))))
noncomputable def close : File (layouts P G R S k) (Triple K) (closet P G R S) :=
  let H := File.look k
  let g := (File.shade (layout P)).unite (H.unite ((File.shade (layout G)).unite (H.unite
    ((File.shade (layout R)).unite (H.unite (File.shade (layout S)))))))
  let t : (Unit × K × Unit × K × Unit × K × Unit) ≃ Triple K :=
    { toFun x := (x.2.1,x.2.2.2.1,x.2.2.2.2.2.1)
      invFun x := ((),x.1,(),x.2.1,(),x.2.2,())
      left_inv _ := rfl
      right_inv _ := rfl }
  g.selectCongr t

variable {X : Type} (P G R S : X→Tape) (H L i : X→ℕ) {r : Regime X}
variable (hP : Told r P) (hG : Told r G) (hR : Told r R) (hS : Told r S)
variable (h : r.Has fun x=>signs (H x) (L x) (i x)) (c : r.Has (tally ∘ extent H L i))
variable {l : X→ℕ}
variable (spar : ∀ x, (3*extent H L i x+1)*(32*i x)≤ 2^width (H x) (L x))
variable {U:X→Type} (u : (x:X)→Series (U x)) (z : ∀ x,(u x).count≤l x)
noncomputable section
open Pos
include hP hG hR hS h c
-- trace tunes names arranged by Enum q
omit hP hG hR hS h c in
theorem turn_easy {A : Type} [Codec A] (q : Equiv.Perm Pos) :
    Easy (arrange (K:=A) q : Triple A → Triple A) := by
  have h (i : Pos) : Easy (fun x : Triple A => note x i) := by
    cases i <;> unfold note <;> fun_prop
  exact (h (q Pos.sun)).pair ((h (q Pos.noon)).pair (h (q Pos.moon)))
omit h in
theorem bypass (q0 : Equiv.Perm Pos) :
    Strip.Trace r (Series0 P G R S H L i)
      (fun _x v => send (names (arrange q0 (peek v)))) := by
  have m := inspect P G R H L i hP.station hG.station hR.station c S hS.station
  let D := Addr P G R S H L i
  let label (x:X) (i:D x) := send (names (peek i))
  apply m.tune
  let rt := onboard r label m.meter
  have v : rt.Has (fun w:Sigma D => names (peek w.2)) := onboard_hat label m.meter
  have eq (x) (i:D x) : names (arrange q0 (peek i))=arrange q0 (names (peek i)) := by
    let t := peek i
    have e (j : Pos) : badge (note t j)=note (names t) j := by cases j <;> rfl
    exact Prod.ext (e _) (Prod.ext (e _) (e _))
  simp_rw [eq]
  exact v.ez (turn_easy q0) -- included crap?
include z spar
variable (f : (x:X)→Addr P G R S H L i x→U x→Bead)
attribute [local irreducible] repair

set_option maxHeartbeats 400000 in
theorem shower (q0 : Equiv.Perm Pos) :
    let A := Series0 P G R S H L i
    Drive r (rate P G R S H L i) l (cloth A u f) (cloth A u
      fun x=> travel (invoke (agent q0 repair) ..) (f x)) := by
  let g (x:X) := (close (P x) (G x) (R x) (S x) (lineQ (H x) (L x) (i x))).selectCongr (arrange q0)
  let a := fun (x:X) (p:Addr P G R S H L i x) => _root_.OAI.Computability.IntegerMultiplication.Fix.slot (g x) p
  have eq (x:X) (p:Addr P G R S H L i x) : a x p=arrange q0 (peek p) := rfl
  have v := bypass P G R S H L i hP hG hR hS c q0
  let D := Addr P G R S H L i
  let hat (x:X) (i:D x) := send (names (a x i))
  let hs0 : Strip.Trace r (Series0 P G R S H L i) hat := v
  let rt := onboard r hat hs0.meter
  let V (x:Sigma D) := a x.1 x.2
  have e : rt.Has fun x:Sigma D=>names (V x) := onboard_hat hat hs0.meter
  have E : rt.Has fun x:Sigma D => signs (H x.1) (L x.1) (i x.1) :=
    onboard_small hat hs0.meter (send ∘ _) h
  let iden (x:X) := emblem ∘ (names : Plate (H x) (L x) (i x) → _)
  have x0 :=
    Strip.Trace.tune (m:=fun (x:X) (y:D x) => send (_root_.OAI.Computability.IntegerMultiplication.Fix.sheet (g x) spotted (iden x ∘ repair) y)) hs0 (send0 (H:=fun x:Sigma D=>H x.1) (L:=fun x:Sigma D=>L x.1) (i:=fun x:Sigma D=>i x.1) E V e)
  have x1 :=
    Strip.Trace.tune (m:=fun (x:X) (y:D x) => send (_root_.OAI.Computability.IntegerMultiplication.Fix.sheet (g x) spotted (iden x) y)) hs0 (send1 (H:=fun x:Sigma D=>H x.1) (L:=fun x:Sigma D=>L x.1) (i:=fun x:Sigma D=>i x.1) E V e)
  have m := hs0.valid
  have hv := cloth_size _ _ m f z
  let H0 := extent H L i
  have vP :=
    Drive.fetch m.1 hv
  let f0 := (fun (x:X) (i:D x) => (u x).tab (f x i))
  let s0 := Series0 P G R S H L i
  let Q0 := cloth s0 u f
  have V0 : Drive r (fun i=>(s0 i).count) l Q0 (stackRun s0 fun x y => send (f0 x y)) := by
    have ht := Drive.self m.1 hv
    suffices t : stackRun s0 (fun x y=>send (f0 x y))=Q0 from t.symm ▸ ht -- ht type malign; simp
    unfold Q0 cloth stackRun; funext i; apply congrArg (stripe _); funext x; exact (stripe_eq' ..).symm
  let E0 := fun x:X => Queue (H x) (L x) (i x)
  have p :=
    letI : (x:X)→DecidableEq (Plate (H x) (L x) (i x)) := fun _=>inferInstance
    letI : (x:X)→DecidableEq (Addr P G R S H L i x) := fun _=> Classical.decEq _
    letI : (x:X)→Fintype (Addr P G R S H L i x) := fun _=>inferInstance
    letI : (x:X)→Fintype (Plate (H x) (L x) (i x)) := fun _=>inferInstance
    letI : (x:X)→Fintype (Apart (P x) (G x) (R x) (S x)) := fun _=>inferInstance
    Palace g (fun _=>repair) (fun _=>spotted) iden (fun _=>identify)
    f0 (fun _=>valid_repair)
    (d:=fun x => 3*H0 x) (fun _ i=> size_key i)
    V0 (vP.chain (x0.offer.monoSize (fun _=>le_rfl) (fun _=>Nat.zero_le _))) (vP.chain
      (x1.offer.monoSize (fun _=>le_rfl) (fun _=>Nat.zero_le _)))
    (fun _=>le_rfl) (by
      have vt : Dom r.scale H0 :=
        (Regime.Small.extent (k:=fun i=>send (tally (H0 i))) (r:=r) c).mono
          (fun i=>by change _≤ size (tally (H0 i)); rw [size_tally,tally_length]; omega)
      exact (Dom.const _ 3).mul vt)
    3 (fun x y => by
      have exp := bulk (u x) (f x y)
      simp only [Loom.strip,stripe_eq'] at exp
      change (send ((u x).tab (f x y))).count ≤ _
      specialize z x; omega)
    (by
      refine ⟨1,fun x=> ?_⟩
      have z := @spotted_rate (H x) (L x) (i x)
      rw [Nat.one_mul]
      apply Nat.le_of_mul_le_mul_right (c:=2^width (H x) (L x))
      rw [Nat.mul_assoc]
      calc
       _ ≤ (3*H0 x+1)*((32*i x)*_) := Nat.mul_le_mul_left _ z
       _ ≤ _ := by
        change _ ≤ Fintype.card (Plate (H x) (L x) (i x)) * _
        rw [← Nat.mul_assoc,Nat.mul_comm (Fintype.card _)]
        exact Nat.mul_le_mul_right _ (spar x)
      exact pow_pos (by decide) _)
  unfold stackRun at p
  -- transport invoke = field g rotation
  change Drive r _ l _ (fun x => stripe _ (fun y => strip _ (travel (invoke ..) (f x) y)))
  simp only [Loom.strip,stripe_eq']
  -- use p
  simp only [stripe_eq'] at p
  exact p -- field.selectCongr op defeq
end
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Static
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open _root_.OAI.Computability.IntegerMultiplication.Fix Code
variable {I A : Type} [Codec A] [FiniteState A] [Fintype A] [DecidableEq A]
variable {B X : I → Type} {s : (i:I)→Series (B i)} {t : (i:I)→Series (X i)}
variable [(i:I)→Fintype (B i)] [(i:I)→Fintype (X i)] [(i:I)→DecidableEq (B i)]
variable (g : (i:I)→File (s i) A (t i)) (f : A≃A)
variable {r : Regime I} {n : I→ℕ}
variable (q : (i:I)→B i→Tree) (hq : Manifest _ n q)
include hq
/-- A finite halo within an arbitrary file. Linear (under fat allowance).
send needn't be bounded by n in statement since alphabet is fixed. -/
theorem localAction
    (v : Strip.Trace r s fun i a => send (slot (g i) a)) :
    Fleet r n s s q (fun i => Optic.travel (Optic.field (g i).focus f) (q i)) := by
  let e := Series.arbitrary A
  let key (a : A) := e.tab fun b => decide (a=b)
  let D := e.count
  have dk a : (key a).length=D := Series.card ..
  have k : Function.Injective key := by
    intro a b t
    have z := congrFun (e.faithful t) b
    simpa using z
  have tag (u : A→Bool × Key) : Strip.Trace r s fun i b => send (u (slot (g i) b)) :=
    v.tune (Regime.Has.ez (r:=onboard r (fun i b => send (slot (g i) b)) v.meter) (g:=fun x=> slot (g x.1) x.2)
      (onboard_hat (fun i b => send (slot (g i) b)) v.meter) (Easy.finite u))
  let x := Drive.fetch (l:=n) v.valid.1 (hq.lives v.valid)
  let y := Drive.self (l:=n) v.valid.1 (hq.lives v.valid)
  obtain ⟨C,P⟩ := hq.size
  exact Palace g (fun _=>f) (fun _ _=>true) (fun _=>key) (fun _=>k) q
    (fun _ _ e => Bool.noConfusion e) (d:=fun _=>D) (fun _=>dk)
    y
    (x.chain ((tag (fun a=>(true,key (f a)))).offer.monoSize (fun _ => le_rfl) (fun _=>Nat.zero_le _)))
    (x.chain ((tag (fun a=>(true,key a))).offer.monoSize (fun _=>le_rfl) (fun _=>Nat.zero_le _)))
    (fun _=>le_rfl) (Dom.const _ _) C P ⟨D+1,by simp⟩
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Light
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

set_option synthInstance.maxSize 5000
namespace Packed
open Strip Dims Code Adic Loom
variable {H L i : ℕ}
noncomputable abbrev Wires := Triple (Fin 2)
noncomputable def xor : Equiv.Perm Wires where
  toFun x := (x.1,other x.2.1 x.1,x.2.2)
  invFun x := (x.1,other x.2.1 x.1,x.2.2)
  left_inv p := by simp
  right_inv p := by simp
noncomputable abbrev heat (x : Queue H L i) : Fin 2 := x.1.2
noncomputable def touch (x : Queue H L i) (k : Fin 2) : Queue H L i :=
  ((x.1.1,k),x.2)
noncomputable def Fire (x : Plate H L i) :=
  (x.1,touch x.2.1 (other (heat x.2.1) (heat x.1)),x.2.2)
noncomputable def streak : Equiv.Perm (Plate H L i) where
  toFun := Fire
  invFun := Fire
  left_inv i := by simp [Fire,touch,heat]
  right_inv i := by simp [Fire,touch,heat]

noncomputable def forge (u : Equiv.Perm Wires) (x : Plate H L i) :=
  let v := u (allThree heat x)
  (touch x.1 v.1,touch x.2.1 v.2.1,touch x.2.2 v.2.2)
theorem forges (x : Plate H L i) :
    Fire x=forge xor x := rfl
@[simp]
theorem onPos (x : Pos) (f : Equiv.Perm Wires) (p : Plate H L i) :
    note (forge f p) x = touch (note p x) (note (f (allThree heat p)) x) :=
  match x with
  | .sun | .noon | .moon => rfl
theorem commuted (x : Plate H L i) (u : Equiv.Perm Pos) (f : Equiv.Perm Wires) :
    arrange u (forge f x) = forge (agent u.symm f) ((arrange u) x) := by
  suffices h : note (arrange u (forge f x)) = note (forge (agent u.symm f) ((arrange u) x)) by
    simpa only [marked] using congrArg mark h
  have v (q : Pos) (u : Equiv.Perm Pos) {K : Type} (p : Triple K) :
      note ((arrange u) p) q= note p (u q) := by
    unfold arrange; simp
  funext q
  simp only [v,onPos,agent,Equiv.trans_apply,arrange_symm]
  apply congrArg _; change _ = note _ (u q); apply congrArg (fun x => note (f x) (u q)); symm
  apply (show Function.Injective (note (K:=Fin 2)) from fun x y p => by simpa only [marked] using congrArg mark p)
  funext p
  simp [v]
theorem agency (x : Plate H L i) (u : Equiv.Perm Pos) :
    (agent u streak).symm x=forge ((agent u xor).symm) x := by
  change (arrange u).symm (Fire (arrange u x))=_
  rw [forges]
  change arrange u.symm (forge xor (arrange u x))=_
  rw [commuted, show (arrange u.symm) (arrange u x)=x from Equiv.symm_apply_apply (arrange u) x]
  rfl -- inv of conjugate defeq?

noncomputable abbrev spore (H L i : ℕ) :=
  ((line 2 H).cart Series.one).cart ((Loom.Track (segments H L) i).cart (line 2 L))
noncomputable abbrev rest (H L i : ℕ) :=
  (Pin (field 2 H) × Unit) × (Fin i→Seg L H) × Tail L
noncomputable def fileDot (H L i : ℕ) : File (lineQ H L i) (Fin 2) (spore H L i) :=
  let a := File.unite (File.shade (line 2 H)) (File.look (Series.natural 2))
  let b := a.unite (File.shade ((Loom.Track (segments H L) i).cart (line 2 L)))
  b.selectCongr ((Equiv.prodPUnit (Unit × Fin 2)).trans (Equiv.punitProd _))
noncomputable abbrev kept (P G R S : Tape) (H L i : ℕ) :=
  Pin P × rest H L i × Pin G × rest H L i × Pin R × rest H L i × Pin S
noncomputable abbrev keel (P G R S : Tape) (H L i : ℕ) :=
  layouts P G R S (spore H L i)
noncomputable def fileAcross (P G R S : Tape) (H L i : ℕ) : File (domeQ P G R S H L i) Wires (keel P G R S H L i) :=
  let q := fileDot H L i
  let m := (File.shade (layout P)).unite (q.unite ((File.shade (layout G)).unite (q.unite
    ((File.shade (layout R)).unite (q.unite (File.shade (layout S)))))))
  let t : (Unit × Fin 2 × Unit × Fin 2 × Unit × Fin 2 × Unit) ≃ Wires :=
    { toFun x := (x.2.1,x.2.2.2.1,x.2.2.2.2.2.1)
      invFun x := ((),x.1,(),x.2.1,(),x.2.2,())
      left_inv _ := rfl
      right_inv _ := rfl }
  m.selectCongr t
theorem fed {P G R S : Tape} (x : Dome P G R S (Queue H L i)) (u : Equiv.Perm Pos) :
    (Strip.Optic.field (fileAcross ..).focus (agent u xor)).symm x =
      (invoke (agent u streak) P G R S).symm x := by
  rw [gone,agency]
  rfl

noncomputable def front (i : Dim × Adic.Raw 2) := toll (cut i).1
theorem poly_front : Poly front :=
  poly_cut.fstCompose.compose facile_toll.poly
theorem detect (x : Queue H L i) :
    front (signs H L i,badge x)=heat x := by
  rw [front,peeled,lines]; simp only; rw [flag_word]; simp [heat,toll]

variable {X : Type} (P G R S : X→Tape) (H L i : X→ℕ) {r : Regime X}
variable (hP : Told r P) (hG : Told r G) (hR : Told r R) (hS : Told r S)
variable (h : r.Has fun x=>signs (H x) (L x) (i x)) (c : r.Has (tally ∘ extent H L i))
noncomputable section
include hP hG hR hS h c
theorem supervisor :
    Strip.Trace r (Series0 P G R S H L i) (fun _x a => send (allThree heat (peek a))) := by
  have v := inspect P G R H L i hP.station hG.station hR.station c S hS.station
  let D := Addr P G R S H L i
  let hat (x:X) (v:D x) := send (names (peek v))
  apply v.tune
  let rt := onboard r hat v.meter
  have a : rt.Has fun x:Sigma D=> names (peek x.2) := onboard_hat hat v.meter
  have E : rt.Has fun x:Sigma D=> signs (H x.1) (L x.1) (i x.1) :=
    onboard_small hat v.meter (send ∘ _) h
  let n := a.ez Easy.fst
  let m := (a.ez Easy.snd).ez Easy.fst
  let l := (a.ez Easy.snd).ez Easy.snd
  have u (x : (v:Sigma D)→Queue (H v.1) (L v.1) (i v.1))
      (g : rt.Has fun v => badge (x v)) :
      rt.Has fun v=>heat (x v) := by simpa only [detect] using (E.pair g).thenDo poly_front
  exact (u _ n).pair ((u _ m).pair (u _ l))

variable {l : X→ℕ} {U:X→Type} (u : (x:X)→Series (U x)) (z : ∀ x,(u x).count≤l x)
include z
set_option maxHeartbeats 1000000 in
theorem theory (p : Equiv.Perm Pos) :
    Action P G R S H L i (r:=r) (l:=l) u (fun _x=> agent p streak) := by
  intro f
  let q (x:X) := fileAcross (P x) (G x) (R x) (S x) (H x) (L x) (i x)
  have b :=
    letI : (x:X) → DecidableEq (Addr P G R S H L i x) := fun _=>Classical.decEq _
    letI : (x:X) → Fintype (Addr P G R S H L i x) := fun _=>inferInstance
    letI : (x:X) → Fintype (kept (P x) (G x) (R x) (S x) (H x) (L x) (i x)) := fun _=>inferInstance
    localAction q (agent p xor) _ (visible u f z) (supervisor P G R S H L i hP hG hR hS h c)
  have hx := Breeze.launch b (Spindle.belly _ Net.Motif.sigma_range.1.le :
    ∀ x, 1≤ Packed.modes H L i x)
  unfold  stackRun at hx -- then rewrite Optic
  unfold Strip.Optic.travel at *
  have e :
      (fun (a:X) (x:Addr P G R S H L i a)=> strip (u a)
        (f a ((Strip.Optic.field (q a).focus (agent p xor)).symm x))) =
        fun a x=> strip (u a) (f a ((invoke (agent p streak) ..).symm x)) := by
    funext a x
    apply congrArg _
    apply congrArg _
    exact fed _ _
  change Breeze _ _ _ _ _ (fun a=> stripe _ (fun x => strip _ (f a ((Strip.Optic.field (q a).focus (agent p xor)).symm x)))) at hx
  simp_rw [congrFun (congrFun e _) _] at hx -- need correct simp
  exact hx
end
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Column
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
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

-- xor selected in chunks on actual Slot Q
noncomputable def move {H L i} :=
  (ideal (H:=H) (L:=L) (i:=i)).trans streak

attribute [local irreducible] order

end

-- transfer packet from actual layout
variable {h j n : ℕ}
noncomputable abbrev slot (h j n : ℕ) := Fin (n+1)→Chunk h j
noncomputable def replace_ (x y : slot h j n) : slot h j n :=
  fun i => bind (x i) (y i)
noncomputable def addRow (x : Triple (slot h j n)) := (x.1,replace_ x.1 x.2.1,x.2.2)
noncomputable def plusRow : Equiv.Perm (Triple (slot h j n)) where
  toFun := addRow
  invFun := addRow
  left_inv := by rintro ⟨x,v,y⟩; simp [addRow]; funext i; exact retains ..
  right_inv := by rintro ⟨x,v,y⟩; simp [addRow]; funext i; exact retains ..
noncomputable section
noncomputable abbrev net (x : slot h j n) := (baton h j n).cast x
theorem warp (x y : slot h j n) :
    let k := guide (net x) (net y)
    let b := touch k (other (heat (net y)) (heat (net x)))
    b=net (replace_ x y) := by
  dsimp only [touch,heat,guide]
  let v := fun (f : slot h j n) => net f
  have e (f:slot h j n) : (v f).1 = (f 0).1 := begins ..
  have z (f:slot h j n) (i:Fin n) : (v f).2.1 i=((f i.castSucc).2,(f i.succ).1) := correspond ..
  have d (f:slot h j n) : (v f).2.2=(f (Fin.last n)).2 := tails ..
  refine Prod.ext ?_ (Prod.ext (funext fun i=>?_) ?_)
  · change ((v y).1.1,other (v y).1.2 (v x).1.2)=(v _).1
    rw [e,e,e]; rfl
  · change ((v y).2.1 i |>.1,((v y).2.1 i).2.1,other _ ((v x).2.1 i).2.2)=(v _).2.1 i -- inferred other arg
    rw [z,z,z]; rfl
  change (v y).2.2=(v _).2.2; rw [d,d]; rfl

theorem portal (u : Equiv.Perm Pos) (x : Triple (slot h j n)) :
    (arrange u) (allThree net x) = allThree net (arrange u x) := by
  change mark _ = _
  refine Prod.ext (under ..) (Prod.ext (under ..) (under ..))
theorem rode (v : Triple (slot h j n)) (p : Equiv.Perm Pos) :
    (agent p move) (allThree net v)=allThree net ((agent p plusRow) v) := by
  suffices t : ∀ z:Triple (slot h j n), move (allThree net z) = allThree net (plusRow z) by
    unfold agent
    rw [Equiv.trans_apply,Equiv.trans_apply,portal,t,arrange_symm,portal]
    rfl
  rintro ⟨x,y,z⟩
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact warp _ _
theorem back (v : Triple (slot h j n)) (p : Equiv.Perm Pos) :
    (agent p move).symm (allThree net v) = allThree net ((agent p plusRow).symm v) := by
  obtain ⟨x,rfl⟩ := (agent p plusRow).surjective v
  rw [← rode,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

noncomputable def build0 (P G R S : Tape) (h j n : ℕ) : Adopt (layouts P G R S (chunks h j |> fun x => Loom.Track x (n+1))) (domeQ P G R S h j n) :=
  let b := baton h j n
  (Adopt.same _).split (b.split ((Adopt.same _).split (b.split ((Adopt.same _).split (b.split (Adopt.same _))))))
theorem appear {P G R S : Tape} (x : Dome P G R S (slot h j n)) (p : Equiv.Perm Pos) :
    let B := (build0 P G R S h j n).cast
    B.symm ((invoke (agent p move) _ _ _ _).symm (B x))=(invoke (agent p plusRow) _ _ _ _).symm x := by
  dsimp only
  rw [gone,gone,show peek _=allThree net (peek x) from rfl,back]
  let m := (agent p plusRow).symm (peek x)
  change (build0 P G R S h j n).cast.symm (wipe _ (allThree net m))=wipe x m
  apply (build0 P G R S h j n).cast.injective
  rw [Equiv.apply_symm_apply]
  rfl

variable {X : Type} (P G R S : X→Tape) (H L i : X→ℕ) {r : Regime X}
variable (hP : Told r P) (hG : Told r G) (hR : Told r R) (hS : Told r S)
variable (h0 : r.Has fun x=>signs (H x) (L x) (i x)) (c : r.Has (tally ∘ extent H L i))
variable (guard : ∀ x a,a∈P x++G x++R x++S x→a≤Net.Shuttle.base)
variable {l : X→ℕ}
variable (spar : ∀ x, (3*extent H L i x+1)*(32*i x)≤ 2^width (H x) (L x))
variable {U:X→Type} (u : (x:X)→Series (U x)) (z : ∀ x,(u x).count≤l x)

noncomputable abbrev enable x := layouts (P x) (G x) (R x) (S x) (Loom.Track (chunks (H x) (L x)) (i x+1))
end
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Align
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen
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

omit [CommRing R] [DecidableEq J] [Fintype J] [DecidableEq I] [Fintype I] [DecidableEq K] [Fintype K] in
/-- two forms of specifying the same field, not constrained by layout. -/
theorem same_on (a : Lens O I J) (b : Lens O I K)
    (hf : ∀ i,(a i).1=(b i).1)
    (hs : ∀ i j,(a i).2=(a j).2 → (b i).2=(b j).2)
    (m : (I→R)→I→R) :
    everywhere a m = everywhere b m := by
  funext x y
  change m (fiber a x (a y).2) _ = m (fiber b x (b y).2) _
  rw [hf y]
  suffices e : fiber a x (a y).2 = fiber b x (b y).2 by rw [e]
  funext t
  unfold fiber
  suffices a.symm (t,(a y).2) = b.symm (t,(b y).2) by rw [this]
  apply b.injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · rw [← hf,Equiv.apply_symm_apply]
  change (b _).2=(b y).2
  exact hs _ y (by simp)

noncomputable def grid (s : Lens I J K) (m : Mat J R) : Mat I R :=
  Matrix.of fun x y => if (s x).2=(s y).2 then m (s x).1 (s y).1 else 0

omit [DecidableEq J] [DecidableEq I] in
theorem align (s : Lens I J K) (m : Mat J R) :
    (grid s m *ᵥ ·) = everywhere s (m *ᵥ ·) := by
  funext x y
  change ∑ i, (grid s m) y i * x i = ∑ j, m _ j*x (s.symm (j,(s y).2))
  let q i := (grid s m) y i * x i
  change ∑ i, q i = _
  rw [← s.symm.sum_comp q, Fintype.sum_prod_type]
  simp [grid,q,eq_comm] -- check
omit [DecidableEq J] [DecidableEq I] in
theorem beneath (f : Lens O I L) (s : Lens I J K) (m : Mat J R) :
    operate f (grid s m) = operate (Strip.Optic.dig f s) m := by
  rw [operate,align,Strip.Optic.focus]
  rfl

variable {N : Type} [Fintype N] [DecidableEq N]

/-- parallel lens, one per outer index -/
noncomputable def gang (s : Lens I J K) : Lens (N→I) (N→J) (N→K) where
  toFun x := (fun n => (s (x n)).1,fun n => (s (x n)).2)
  invFun x := fun n => s.symm (x.1 n,x.2 n)
  left_inv x := by funext n; dsimp; exact s.symm_apply_apply _
  right_inv x := by
    rcases x with ⟨x,y⟩
    dsimp <;> simp

omit [DecidableEq J] [Fintype J] [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq N] in
theorem grid_batch (s : Lens I J K) (m : N→ Mat J R) :
    Net.Tensor.mat (fun n => grid s (m n)) = grid (gang s) (Net.Tensor.mat m) := by
  classical
  ext x y
  change ∏ n, (if (s (x n)).2=(s (y n)).2 then m n (s (x n)).1 (s (y n)).1 else 0) = _
  by_cases h : (gang s x).2=(gang s y).2
  · have e (n : N) : (s (x n)).2=(s (y n)).2 := congrFun h n
    simp only [e, ite_true, if_true, grid,of_apply,h,app]
    rfl --?
  have e : ∃ n, (s (x n)).2 ≠ (s (y n)).2 :=
    not_forall.mp (fun t => h (funext t))
  obtain ⟨n,t⟩ := e
  rw [grid,of_apply, ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ n)]
  simp [t]

/-- e_j for direction basis -/
noncomputable def lad (j : J) : Addr J := fun t => if t=j then 1 else 0
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Room
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.lightning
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

-- same XOR on rows of J, directed via one privileged source.
noncomputable def sync (j : J) (b : J→B) (x : Addr J) : Addr J :=
  fun k => x k + b k*x j
noncomputable def convey (j : J) (b : J→B) (t : b j=0) : Equiv.Perm (Addr J) where
  toFun := sync j b
  invFun := sync j b
  left_inv x := by
    funext k
    simp [sync,t,add_assoc,show ∀ z:B,z+z=0 by decide]
  right_inv x := by
    funext k
    simp [sync,t,add_assoc, show ∀ z:B,z+z=0 by decide]
noncomputable def reduced (v : Addr J) (j : J) : Addr J := v - lad j
omit [Fintype J] in
theorem forfeit (v : Addr J) (j : J) (h : v j=1) : (reduced v j) j=0 := by
  simp [reduced,lad,h]
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Layout
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Shuttle Net.Walsh Net.Tensor Strip Strip.Dims Strip.Optic Packed Loom
open Finset Matrix
variable {J N R K I : Type} {h g n m : ℕ} {P T D S : Tape}
variable [Fintype J] [DecidableEq J]
variable [Fintype N] [DecidableEq N] [CommRing R]

noncomputable abbrev Glow (h g : ℕ) := Adic.Block 2 h × Adic.Block 2 g
noncomputable def pulse : Lens (Chunk h g) Walsh.B (Glow h g) where
  toFun x := (x.1.2,(x.1.1,x.2))
  invFun x := ((x.2.1,x.1),x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable abbrev Remote (P T : Tape) h g (I : Type) := Base P T (I→Glow h g)
noncomputable def target (P T : Tape) (h g) (I : Type) :
    Lens (Base P T (Screen h g I)) (Addr I) (Remote P T h g I) where
  toFun x := ((fun i => (pulse (x.2.1 i)).1),x.1,(fun i => (pulse (x.2.1 i)).2),x.2.2)
  invFun x := (x.2.1,(fun i => pulse.symm (x.1 i,x.2.2.1 i)),x.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable abbrev Panels (P T : Tape) (h g : ℕ) (J : Type) (n : ℕ) :=
  Base P T (J → Screen h g (Fin n))
noncomputable abbrev front (P T : Tape) (h g n : ℕ) (f : J≃Fin m) :=
  order P T (threads (Track (chunks h g) n) f)

noncomputable abbrev Lock (P T : Tape) h g (J : Type) (n : ℕ) := Base P T (J → Fin n → Glow h g)
noncomputable def joint (P T : Tape) (h g : ℕ) (J : Type) (n : ℕ) :
    Optic.Layout (Panels P T h g J n) (Fin n) J (Lock P T h g J n) where
  toFun x := ((fun i j => (pulse (x.2.1 j i)).1),x.1,(fun j i => (pulse (x.2.1 j i)).2),x.2.2)
  invFun x := (x.2.1,(fun j i => pulse.symm (x.1 i j,x.2.2.1 j i)),x.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable (P T) (h g n) (f : J≃Fin m)

noncomputable def bright :
    Adopt (front P T h g n f) (plain P T h g (n*m)) :=
  (Adopt.same _).split ((Loom.han (chunks h g) f n).split (Adopt.same _))
omit [Fintype J] [DecidableEq J] in
theorem lit (x) (j : J) (i : Fin n) :
    ((bright h g n P T f).cast x).2.1 (place_ f n (j,i))
      = x.2.1 j i := handled _ f _ j i

omit [Fintype J] [DecidableEq J] in
theorem reassigned (x) :
    (bright h g n P T f).cast x = (x.1,huge n f _ x.2.1,x.2.2) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext a
  obtain ⟨⟨j,i⟩,rfl⟩ := (place_ f n).surjective a
  rw [lit]
  dsimp only [huge,Equiv.coe_fn_mk]
  rw [Equiv.symm_apply_apply]

noncomputable def corona : Batch (Fin n) J ≃ Addr (Fin (n*m)) :=
  let Z : Batch (Fin n) J ≃ (J → Fin n → B) :=
    { toFun := Function.swap, invFun := Function.swap, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  Z.trans (huge n f _)
noncomputable def near : Lock P T h g J n ≃ Remote P T h g (Fin (n*m)) :=
  (Equiv.refl _).prodCongr ((huge n f _).prodCongr (Equiv.refl _))

omit [Fintype J] [DecidableEq J] in
theorem equalLayout (x) :
    target _ _ _ _ _ ((bright h g n P T f).cast x) =
      ((corona n f).prodCongr (near h g n P T f) (joint _ _ _ _ _ _ x)) := by
  rw [reassigned]; rfl

-- pullback of moving entire tensor lens
omit [DecidableEq J] in
theorem counterpart {O V C : Type} [DecidableEq I] [Fintype I]
    (a : Mat I R) (b : Mat J R) (t : I≃J)
    (d : O≃V) (p : Lens O I C) (q : Lens V J K)
    (z : C≃K)
    (e : ∀ i, q (d i)=(t.prodCongr z) (p i))
    (ht : ∀ i j,b (t i) (t j)=a i j)
    (x : V→R) :
    operate q b x ∘ d = operate p a (x ∘ d) := by
  funext i
  have r i j : d (p.symm (i,j))=q.symm (t i,z j) := by
    apply q.injective; rw [e,Equiv.apply_symm_apply,Equiv.apply_symm_apply]; rfl
  change ∑ u, b (q (d i)).1 u * x (q.symm (u,(q (d i)).2)) =
    ∑ u, a (p i).1 u*x (d (p.symm (u,(p i).2)))
  rw [e]
  change ∑ u, b (t (p i).1) u * x (q.symm (u,z (p i).2)) = _
  let M u := b (t (p i).1) u * x (q.symm (u,z (p i).2))
  change ∑ u, M u = _
  rw [← t.sum_comp M]
  simp only [M,ht,← r]

omit [DecidableEq J] in
theorem crossing (w : Mat B R) :
    let t := Tensor.mat (fun _ : Fin (n*m) => w)
    let a := Tensor.mat (fun _ : Fin n => Tensor.mat (fun _ : J => w))
    ∀ (i j : Batch (Fin n) J), t (corona n f i) (corona n f j) = a i j := by
  dsimp only; intro x y
  simp only [Tensor.app]
  let u := ((Equiv.prodComm (Fin n) J).trans (place_ f n))
  have e (x : Batch (Fin n) J) i j : (corona n f x) (u (i,j))=x i j := by
    change (Function.swap x) ((place_ f n).symm ((place_ f n) (j,i))).1 ((place_ f n).symm ((place_ f n) (j,i))).2 = _
    rw [Equiv.symm_apply_apply]
  let c i := w (corona n f x i) (corona n f y i)
  change ∏ i,c i=_
  rw [← u.prod_comp c,Fintype.prod_prod_type]
  simp only [c,e]

theorem combination (c : Quarter R)
    (x : Base P T (Screen h g (Fin (n*m))) → R) :
    operate (target P T h g _) (allC c (fun _=>false)) x ∘ (bright _ _ n _ _ f).cast =
    pipe (joint _ _ _ _ _ _) (allC c (fun _=>false)) (x ∘ (bright h g n P T f).cast) :=
  counterpart _ _ (corona n f) _
    _ _ _ (equalLayout h g n P T f) (crossing n f _) _
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Contact
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Code Net Net.Walsh Loom Adic Packed Strip Finset
-- fin4 instance
noncomputable section

-- first high segment flag ends at first selected bit; then middle segments
-- terminate in successive directed bits
variable {p b k : ℕ}
theorem heard (x : Packed.slot p b k) :
    panel (cut (signs p b k,Packed.badge ((baton p b k).cast x))) =
      ∑ i, readX ((x i).1.2 : Fin 2) := by
  let r := (baton p b k).cast x
  change panel (cut (signs ..,badge r))=_
  rw [peeled]
  have s : toll (lines r).1=(x 0).1.2 := by
    change toll (most ((flag p).cast r.1))=_
    rw [flag_word, show r.1 = (x 0).1 from begins ..]
    simp [toll]
  have l : ((lines r).2.1.map toll).map (fun i=> readX (i:Fin 2)) =
      List.ofFn (fun j : Fin k=> readX ((x j.succ).1.2:Fin 2)) := by
    change ((List.ofFn (fun j => most ((furrow p b).cast (r.2.1 j)))).map toll).map _=_
    simp only [List.map_ofFn]
    apply congrArg List.ofFn
    funext a
    rw [Function.comp_apply,Function.comp_apply,toll_reads, show r.2.1 a=((x a.castSucc).2,(x a.succ).1)
      from correspond ..]
  unfold panel count4
  rw [s,l,List.sum_cons,Fin.sum_univ_succ]
  congr 1
  exact List.sum_ofFn

-- Trace assembly
variable {I : Type} {r : Regime I} (H L n : I → ℕ)
noncomputable abbrev scope := fun i => Track (chunks (H i) (L i)) (n i+1)
variable (c : r.Has fun i=> signs (H i) (L i) (n i)) (y : r.Has (tally ∘ extent H L n))
include y c
noncomputable abbrev pin (x : Screen p b (Fin k)) := weight (fun i => (pulse (x i)).1)
theorem sight :
    Strip.Trace r (scope H L n) (fun _ a=> send (pin a)) := by
  let X i := Packed.slot (H i) (L i) (n i)
  let a (i:I) := (baton (H i) (L i) (n i)).cast
  let b i (v:X i) := badge (a i v)
  have v : Strip.Trace r (scope H L n) (fun i v=>send (b i v)) :=
    (initiative H L n y).via (fun i=> baton ..)
  apply v.tune
  let Z := Sigma X
  let s (i:I) (t:X i) := send (b i t)
  let V := onboard r s v.meter
  have h : V.Has fun i:Z=> b i.1 i.2 := onboard_hat s v.meter
  have q : V.Has fun i:Z=> signs (H i.1) (L i.1) (n i.1) :=
    onboard_small _ v.meter _ c
  have d := (q.pair h).thenDo (poly_cut.compose easy_panel.poly)
  dsimp only [b,a] at d
  simp_rw [heard] at d; exact d
end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dusk_Nerve
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.lift_congr _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Dusk
open Code Bits Strip Loom
noncomputable section
theorem tied (x y : Pair) (e : x.1.length=y.1.length) :
    tore x (tie y) = y := by
  simp only [tore,tie,List.map_map]
  have q : (notify ∘ ⇑notify.symm)=id := by funext; simp
  simp [q,cutLists,e,List.map_id_fun]
theorem tie_length (x) : (tie x).length=x.1.length+x.2.length := by simp [tie]

variable {k : ℕ} {I : Type}
theorem pays (s : Series I) (v a : I→Pair)
    (h : ∀ i,(a i).1.length=(v i).1.length)
    (g : ∀ i,(a i).2.length=(v i).2.length) :
    storm (s.tab a,spool (s.tab v))=s.tab v := by
  have p (i) : ruler ((a i).1++(a i).2)=tally (tie (v i)).length := by
    suffices d : ∀ (l : Tally),l=tally l.length by simpa only [List.length_append,ruler_length,tie_length,h,g] using d (ruler ((a i).1++(a i).2))
    intro l; exact List.eq_replicate_length.mpr (by simp)
  have q : ((s.tab a).map (fun w => ruler (w.1++w.2))) =
      ((s.tab v).map tie).map (tally ∘ List.length) := by
    simp [Series.map_tab,Function.comp_def,p]
  unfold storm spool
  dsimp only
  rw [q,Piecework.prescribed,Series.map_tab,paired]
  simp [Function.comp_apply,tied _ _ (h _)]

theorem film (x : Grain k) : (tie (mark x)).length=2*(k+1) := by
  rw [tie_length,mark,trip_length,trip_length,Nat.two_mul]
noncomputable def stock (x : Grain k) := (Series.natural (2*(k+1))).untab (tie (mark x))
  (by simpa only [Series.count_natural] using film x)
theorem stockera (x : Grain k) :
    (Series.natural (2*(k+1))).tab (stock x)=tie (mark x) :=
  (Series.natural _).recover _ _

noncomputable def spark (x : I→Grain k) (i : I × Fin (2*(k+1))) : Bead := stock (x i.1) i.2
noncomputable def goods (s : Series I) (k : ℕ) :=
  s.cart (Series.natural (2*(k+1)))
theorem investment (s : Series I) (x : I→Grain k) :
    spool (s.tab (mark ∘ x))=(goods s k).tab (spark x) := by
  simp [spool, goods,Series.grouped,spark,stockera,Series.map_tab,Function.comp_def]
theorem uncover (s : Series I) (a b : I→Grain k) :
    storm (s.tab (mark ∘ a), (goods s k).tab (spark b))=s.tab (mark ∘ b) := by
  rw [← investment]; exact pays s _ _ (by simp [mark]) (by simp [mark])

variable {r : Regime I} {n l : I→ℕ} {q : I→Tree}
variable {T F : I→Type} (s : (i:I)→Series (T i)) (f : (i:I)→Series (F i))
variable (w : I→ℕ) (v a : (i:I)→T i → F i → Grain (w i))
noncomputable abbrev orchid :=
  cloth s f (fun i j => mark ∘ v i j)
noncomputable abbrev agency :=
  cloth s (fun i => goods (f i) (w i)) (fun i j => spark (v i j))
theorem eruption (u : Rip r n l q (orchid s f w v)) :
    Rip r n l q (agency s f w v) := by
  unfold orchid cloth stackRun at u
  simp only [stripe_eq'] at u
  have d := Fatigue.act
    (x:=fun i => (s i).tab (fun a => (f i).tab (mark ∘ v i a))) u _ spool_easy.mapping
  unfold agency cloth stackRun
  simp only [stripe_eq']
  have H (i:I) (y:T i) : spool ((f i).tab (fun j => mark (v i y j)))=(goods (f i) (w i)).tab (spark (v i y)) := investment ..
  simpa only [Series.map_tab,Function.comp_apply,Function.comp_def,H] using d -- comp_def before investment?
theorem autumn (p : I→Tree)
    (u : Rip r n l p (orchid s f w v)) (h : Rip r n l p (agency s f w a)) :
    Rip r n l p (orchid s f w a) := by
  unfold orchid agency cloth stackRun at *
  simp only [stripe_eq'] at *
  have d := Fatigue.act
    (x:=fun i => ((s i).tab (fun x => (f i).tab (mark ∘ v i x)),(s i).tab (fun x => (goods (f i) (w i)).tab (spark (a i x)))))
    (u.twice h) (lock storm [] []) (easy_lock _ storm_easy [] [])
  have H (i:I) (y:T i) : storm (((f i).tab (fun j => mark (v i y j))), (goods (f i) (w i)).tab (spark (a i y)))=(f i).tab (fun j => mark (a i y j)) := uncover ..
  simp only [paired, H,Function.comp_def] at d; exact d

theorem volume (i : Grain k) : size (mark i)=4*(k+1)+3 := by
  simp [mark,size_word, size_prod, trip_length]; omega
theorem structure_ (z : ∀ i,(f i).count*(w i+1)≤l i) :
    Manifest T l (fun i a => strip (f i) (mark ∘ v i a)) := by
  refine ⟨10,fun i t => ?_⟩
  have q := stripe_size (f i) (send ∘ (mark ∘ v i t)) (4*(w i+1)+3)
    (fun x => show (send (mark _)).count≤_ from (volume _).le)
  specialize z i
  have y : (f i).count ≤ (f i).count*(w i+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change (strip (f i) _).count ≤ _
  exact q.trans (by nlinarith)
theorem shelter (t : Station r s) (z : ∀ i,(f i).count*(w i+1)≤l i) :
    Alive r (fun i=>(s i).count) l (orchid s f w v) :=
  (structure_ _ w v z).lives t
end
end Dusk

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Rows
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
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
noncomputable abbrev ratio i := (front (P i) (T i) (H i) (G i) (n i+1) f).count
noncomputable abbrev capsule i := Adic.field 2 (extent H G n i)
noncomputable abbrev aH i := Track (chunks (H i) (G i)) (n i+1)
noncomputable def gph i : Seal (aH H G n i) (capsule H G n i) :=
  Packed.wound 2 (width ..) _ (chord ..) _

-- station from Told even for current shape
omit [DecidableEq J] [Fintype J] in
theorem lit_r (p : Told r P) (t : Told r T) (h : r.Has (tally ∘ extent H G n)) :
    Station r (fun i=> front (P i) (T i) (H i) (G i) (n i+1) f) := by
  let s i := undye _ f (gph H G n i)
  let o i := Rack (capsule H G n i) m
  have ht : Told r (fun i => capsule H G n i) := Told.carrier (by decide) (extent H G n) h
  have st := p.station.product ((ht.stacked m).station.product t.station)
  constructor
  · intro i; change 1 ≤ ratio P T H G n f i;  erw [show ratio P T H G n f i = (((layout (P i)).cart ((layout (o i)).cart (layout (T i)))).count) from ?_]
    · exact st.1 _
    exact ((Adopt.same _).split ((s i).split (Adopt.same _))).cost
  unfold front order Loom.Board
  -- simp rw counts via dee
  have h0 i := ((Adopt.same (layout (P i))).split ((s i).split (Adopt.same (layout (T i))))).cost
  simp_rw [h0] -- rewrite fields
  exact st.2

variable (p : Told r P) (t : Told r T) (h : r.Has (tally ∘ extent H G n))
variable (y : r.Has fun i=> signs (H i) (G i) (n i))
variable (c : ∀ i a, a∈P i ++ T i → a≤base)
variable (z : ∀ i, (3*extent H G n i+1)*(32*n i) ≤ 2^width (H i) (G i))
variable {F : I→Type} (s : (i:I) → Series (F i))
variable (x : ∀ i, (s i).count*(2*(w i+1))≤l i)

noncomputable abbrev school i := Panels (P i) (T i) (H i) (G i) J (n i+1)
noncomputable abbrev ocean i := front (P i) (T i) (H i) (G i) (n i+1) f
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

/-- regenerate fourth-root clock per key, no mask communication at runtime. -/
noncomputable abbrev wish (s : (i:I)→Series (T i)) (u : (i:I)→T i→Clock) := Strip.Trace r s (fun i j=>send (u i j))

theorem hint [Codec A] (u : (i:I)→T i→X) (g : Strip.Trace r s (fun i j=>send (u i j)))
    (f : X→A) (h : Easy f) :
    Strip.Trace r s (fun i j=> send (f (u i j))) :=
  g.tune (Regime.Has.ez (r:=onboard r (fun i j=>send (u i j)) g.meter)
    (onboard_hat (r:=r) (fun i j=> send (u i j)) g.meter : Regime.Has _ (fun i:Sigma T=> u i.1 i.2)) h)

theorem w_left (g : Station r s)
    (u : (i:I)→S i→Clock) (e : wish (r:=r) t u) :
    wish (r:=r) (fun i => (s i).cart (t i)) (fun i k => u i k.2) :=
  hint (fun i=> (s i).cart (t i)) (fun i (j:T i×S i) => (false,u i j.2)) ((Trace.always g (send false)).product e)
    _ Easy.snd

theorem w_right (u : (i:I)→T i→Clock) (e : wish (r:=r) s u) (g : Station r t) :
    wish (r:=r) (fun i=> (s i).cart (t i)) (fun i k=>u i k.1) :=
  hint (fun i=> (s i).cart (t i)) (fun i (j:T i×S i)=> (u i j.1,false)) (e.product (Trace.always g (send false)))
    _ Easy.fst

-- extend the slot trace to clock per parent, aligned
variable {m : ℕ} [Fintype J] [DecidableEq J] (f : J≃Fin m)
variable (P V : I→Tape) (H G n : I→ℕ)
variable (p : Told r P) (d : Told r V) (h : r.Has (tally ∘ extent H G n))
variable (y : r.Has fun i=> signs (H i) (G i) (n i))

theorem glow :
    Told r P→ Told r V→ r.Has (tally ∘ extent H G n) →
    r.Has (fun i=>signs (H i) (G i) (n i))→
    wish (r:=r) (fun i=>plain (P i) (V i) (H i) (G i) (n i+1)) (fun _i a => pin a.2.1) := by
  intro p d h y
  exact w_left _ _ p.station _ (w_right _ _ (fun _=>pin) (sight _ _ _ y h) d.station)

include p d h y
-- get focus to child slot for every address, preserving spectators.
noncomputable abbrev beforeB (j:J) (i:I) := P i ++ leftF f (capsule H G n i) j
noncomputable abbrev afterB (j:J) (i:I) := (rightF f (capsule H G n i) j)++V i

end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Guild
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho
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
/-- directional instructions interpreted polymorphically in gaussian dyadics -/
structure menu (a b : Addr J→Clock) (n : ℤ) where
  roster : List (Stamp J)
  norm j : j∈roster → j.v ⬝ᵥ j.v=1
  entries : (roster.map bill).sum=b-a
  many : (roster.length:ℤ)≤n
structure Guild (g : ℝ) where
  large : 3 ≤ dim J
  order : J≃Fin (dim J)
  rank : 1≤dim W
  engine : Circuit W U
  civil : engine.ok
  band : U→Addr J→Clock
  edge : U→U→Prop
  ticket : U→U→ℤ
  direction : engine.smooth edge
  pay a b : edge a b → Nonempty (menu J (band a) (band b) (ticket a b))
  witness : W→Addr J
  scar : W→Bool
  due : W≃W
  answer {R : Type} [CommRing R] (c : Quarter R) (x : W→R) w :
    engine.logical c.half x (due w) = c.ph (if scar w then 2 else 0)*x w
  result w : band (engine.sink (due w))-band (engine.init w)=tint (witness w)
  less : ((∑ w:W, engine.cost (fun _ => ticket) w : ℤ) : ℝ)/dim W < (dim J:ℝ)^g

noncomputable section
open Net.Shuttle Net.Motif Net.Motif.Carnival

variable {J W U} {b : ℝ} (d : Guild J W U b)
noncomputable def agenda {a b : U} (e : d.edge a b) := Classical.choice (d.pay a b e)
variable {N O P : Type} [Fintype N] [DecidableEq N] (l : Layout O N J P)
variable {R : Type} [CommRing R] (c : Quarter R)
noncomputable def active (v : Addr J) (i : J) := decide (v i≠0)
theorem ph_pow (k : ℕ) (v : Clock) :
    (c.ph v)^k = c.ph ((k:Clock)*v) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,ih,Nat.cast_add,Nat.cast_one,add_mul,one_mul,c.of_add]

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
structure Year (j : Job J) (m : I→ℝ) (r : Regime I) (n l : I→ℕ)
    (zone : I→J→Prop) (h : ℤ) (inlet outlet : I→Tree) : Prop where
  safer : ∀ i,1≤ m i
  keys : ∃ k : ℕ,∃ uses : I → List J,
    (∀ i,∀ x∈uses i,zone i x) ∧ (∀ i,(uses i).length≤h) ∧
      ∀ z,Tunnel ⟨z,j.issue,j.reply⟩ (runrate m r n l k) uses inlet outlet

namespace Year

theorem open_ (t : Breeze m r n l p u) :
    Year j m r n l y 0 p u := by
  obtain ⟨d,k,g⟩ := t
  exact ⟨d,k,fun _=>[],by simp,by simp,fun _=> Code.Tunnel.walkway g.runs⟩
theorem fr (t : Rip r n l p u) (h : ∀ i,1≤ m i) :
    Year j m r n l y 0 p u :=
  open_ (Breeze.launch t h)
theorem extend (t : Year j m r n l y a p u) (e : Year j m r n l y b u q) :
    Year j m r n l y (a+b) p q := by
  obtain ⟨d,k,z,v,T,S⟩ := t
  obtain ⟨_,h,w,x,U,P⟩ := e
  refine ⟨d,k+h,fun i=> z i++w i,fun i j m => ?_,fun _=>?_, fun Z=>?_⟩
  · cases List.mem_append.mp m with
    | inl a => exact v i j a
    | inr b => exact x i j b
  · dsimp only; rw [List.length_append]; push_cast; exact add_le_add (T _) (U _)
  exact (Loom.Tunnel.monoT (S Z) (fun i=>rate_higher i (d i) (by omega : k ≤ k+h))).join
    (Loom.Tunnel.monoT (P Z) (fun i=>rate_higher i (d i) (by omega : h ≤ k+h)))

theorem relax (t : Year j m r n l y a p u) (e : a≤b) :
    Year j m r n l y b p u := by
  obtain ⟨d,k,w,z,x,h⟩ := t
  exact ⟨d,k,w,z,fun _=> (x _).trans e,h⟩
theorem strap (t : Year j m r n l y a p u) (v : I → Tree) :
    Year j m r n l y a (together p v) (together u v) := by
  obtain ⟨d,k,w,z,x,h⟩ := t
  exact ⟨d,k,w,z,x,fun Z=>(h Z).surround v⟩
theorem openFirst (t : Year j m r n l y a p u)
    (h : Rip r n l v p) :
    Year j m r n l y a v u := by simpa only [zero_add] using (fr h t.safer).extend t
theorem openLast (t : Year j m r n l y a p u)
    (h : Rip r n l u v) :
    Year j m r n l y a p v := by simpa only [add_zero] using t.extend (fr h t.safer)

theorem splitPath (U : Year j m r n l y a p u) (V : Year j m r n l y b p v)
    (H : Alive r n l p) (A : Alive r n l u) (B : Alive r n l v) :
    Year j m r n l y (a+b) p (together u v) := by
  have sweep (p q : I → Tree) (hp : Alive r n l p) (hz : Alive r n l q) :
      Rip r n l (together p q) (together q p) :=
    (Rip.split (Rip.alivePair hp hz)).2.twice (Rip.split (Rip.alivePair hp hz)).1
  exact ((((U.strap p).openLast (sweep u p A H)).extend
    (V.strap u)).openLast (sweep v u B A)).openFirst (H.twice H)
variable {W : Type} [Fintype W]
theorem static (s : Series W) (b : W → ℤ) (v : I → W→Tree)
    (f : ∀ w,Year j m r n l y (b w) p (fun i=> v i w))
    (H : ∀ i,1≤ m i) (z : Alive r n l p)
    (a : ∀ w,Alive r n l (fun i => v i w))
    (_hn : ∀ i,1≤n i) :
    Year j m r n l y (∑ w:W,b w) p (stackRun (fun _=>s) v) := by
  classical
  unfold stackRun
  simp_rw [stripe_simple]
  have w : s.explore.toFinset=Finset.univ := by ext; simp [s.complete]
  rw [← w]
  suffices t : ∀ (U : List W),U.Nodup→
      Alive r n l (fun i=> Task.forest (v i) U) ∧
      Year j m r n l y (U.toFinset.sum b) p (fun i=>Task.forest (v i) U) from (t _ s.nodup).2
  intro U e
  induction U with
  | nil =>
    have u : Rip r n l p (fun i => Task.forest (v i) []) := by
      obtain ⟨k,d⟩ := z; exact ⟨k,fixture d.out d.budget _⟩
    exact ⟨u.idle,by simpa using (fr u H : Year j m r n l y 0 _ _)⟩
  | cons w L ih =>
    rw [List.nodup_cons] at e
    obtain ⟨h,d⟩ := ih e.2
    exact ⟨Rip.alivePair (a w) h,by
      simpa only [Task.forest_cons,together,List.toFinset_cons,Finset.sum_insert (show w ∉ L.toFinset by simpa using e.1)] using (f w).splitPath d z (a w) h⟩

end Year

/-- retains header for arrivals -/
noncomputable abbrev Quarterback (j : Job J) (m : I→ℝ) (r : Regime I) (n l : I→ℕ) (y : I→J→Prop)
    (a : ℤ) (v p : I→Tree) := Year j m r n l y a (together r.header v) p
namespace Quarterback
theorem run (t : Quarterback j m r n l y a p u) (e : Quarterback j m r n l y b u v)
    (h₀ : ∀ i,1 ≤ n i)
    (H : Alive r n l p) (A : Alive r n l u) :
    Quarterback j m r n l y (a+b) p v := by
  let F := Year.fr (j:=j) (y:=y) (Drive.fetch h₀ H) t.safer
  have z : Year j m r n l y a (together r.header p) (together r.header u) := by
    simpa only [zero_add] using (F.splitPath t (Rip.alivePair (Drive.started h₀) H)
      (Drive.started h₀) A)
  exact z.extend e
end Quarterback
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Uturn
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

-- shared C
noncomputable abbrev pointed {p v : Tape} {h g n : ℕ} {w : ℕ}
    (b : Bool)
    (x : Base p v (Screen h g (Fin n))→Grain w) :=
  operate (target p v h g (Fin n)) (allC (gaunt w) (fun _=>b)) x

noncomputable section
variable {Q : Type} {r : Regime I} {z : Job Q} {Y : I→Q→Prop}
variable {f : I→ℝ} (p v : I→Tape) (h g n w : I→ℕ)
variable {S : I→ Type} (s : (i:I)→Series (S i)) (L : I→ℕ)
variable (hp : Told r p) (hv : Told r v) (q : r.Has (tally ∘ extent h g n))
    (d : r.Has fun i => signs (h i) (g i) (n i))

noncomputable abbrev state (i:I) := Base (p i) (v i) (Screen (h i) (g i) (Fin (n i+1)))
noncomputable abbrev throng i := plain (p i) (v i) (h i) (g i) (n i+1)
noncomputable def runOn {A X : Type} (m : (A→R)→(A→R)) (x : A→X→R) : A→X→R :=
  fun a b=>m (fun a=>x a b) a
noncomputable abbrev transfer (b : Bool) (x : (i:I)→state p v h g n i→S i→Grain (w i)) :=
  fun (i:I)=> runOn (pointed b) (x i)
noncomputable abbrev DriveC (z₁ : I→ℕ) (b : Bool) := ∀ x,
    Quarterback z f r z₁ L Y 1 (orchid (throng p v h g n) s w x)
      (orchid (throng p v h g n) s w (transfer p v h g n w b x))

end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Cam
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

-- issue on any chosen slot in order normal
noncomputable abbrev Step := ∀ j, DriveC (beforeB guide.order p h g n j) (afterB guide.order v h g n j)
  h g n w s L (fun i=>(throng (beforeB guide.order p h g n j)
    (afterB guide.order v h g n j) h g n i).count) false
  (z:=z) (f:=modes h g n) (r:=r) (Y:=Y)

variable (t : Step p v h g n w s L guide (z:=z) (r:=r) (Y:=Y))
noncomputable abbrev Node (a : ℤ) (M u : I → Tree) :=
  Quarterback z (modes h g n) r (ratio p v h g n guide.order) L Y a M u
noncomputable abbrev image (V : (i:I)→ school (J:=J) p v h g n i→S i→Grain (w i)) :=
  Dusk.orchid (ocean p v h g n guide.order) s w V

include guide m hp hv q -- station
omit [DecidableEq J] in
theorem vivid (V) :
    Alive r (ratio p v h g n guide.order) L (image p v h g n w s guide V) :=
  shelter _ s w _ (lit_r p v h g n guide.order hp hv q) (fun i=>
    (Nat.mul_le_mul_left _ (show w i+1 ≤2*(w i+1) by omega)).trans (m i))

end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Moment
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

-- wire representation
noncomputable abbrev full := (i:I)→ W→school (J:=J) p v h g n i→S i→Grain (w i)
variable (V : full p v h g n w (W:=W) (J:=J) (S:=S)) (R : Series W)
noncomputable abbrev air := stackRun (fun _:I=>R) (fun i r=> image p v h g n w s guide (fun i=> V i r) i)

include guide hp hv q m
omit [DecidableEq J] in
theorem lived :
    Alive r (ratio p v h g n guide.order) L (air p v h g n w s guide V R) :=
  Fatigue.entire R _ (lit_r p v h g n guide.order hp hv q).1
    (fun _j => vivid p v h g n w s L hp hv q m guide _)

-- coefficient arithmetic
omit guide hp hv q m

-- gate, raw coefficientwise
include guide hp hv q m
include V R

noncomputable abbrev suspense i :=
  codec (joint (p i) (v i) (h i) (g i) J (n i+1)) guide.band (gaunt (w i))

noncomputable def arm (e y : W → U) : full p v h g n w (W:=W) (J:=J) (S:=S) :=
  fun i j b c => Circuit.edges e y (suspense p v h g n w guide i) (fun j b => V i j b c) j b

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
noncomputable abbrev square_ i := joint (p i) (v i) (h i) (g i) J (n i+1)
include hp hv q d guide

include V R m c x t
-- release, restoring role sources
noncomputable abbrev Forward (x : full p v h g n w (W:=W) (J:=J) (S:=S)) :=
  fun i j=> runOn (pipe (square_ p v h g n i) (allC (gaunt (w i)) (fun _=>false))) (x i j)

noncomputable abbrev charges := ∑ w:W,guide.engine.cost (fun _ => guide.ticket) w

-- split physical fields and flatten role result, restoring key order
noncomputable abbrev double_ i := (s i).cart R

end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Dawn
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

-- variant over F>0 instead of F+1, and regroup via bright
noncomputable abbrev dect (i:I) := e i * width (h i) (g i)

noncomputable section
noncomputable abbrev white := Spindle.modes (τ:=Motif.sigma) (dect h g e)
variable (m₀ : ∀ i,1≤e i) (ρ : r.Has (tally ∘ dect h g e))
variable (j0 : r.Has fun i=> signs (h i) (g i) (e i-1))
variable (m : ∀ i,(s i).count*(2*(w i+1))≤L i)
variable (guide : Guild J W U σ)
variable (c : ∀ i a,a∈p i ++ v i → a≤base)
variable (u : ∀ i,safe (e i) (width (h i) (g i)))

noncomputable abbrev land (i:I) (b : ℕ) := Adic.field 2 (b*width (h i) (g i))
noncomputable abbrev north (j:J) (i:I) := p i++leftF guide.order (land h g i (e i)) j
noncomputable abbrev south (j:J) (i:I) := rightF guide.order (land h g i (e i)) j++v i

noncomputable abbrev sky i := Base (p i) (v i) (Screen (h i) (g i) (Fin (e i)))
noncomputable abbrev night i := plain (p i) (v i) (h i) (g i) (e i)
noncomputable abbrev press := orchid (night p v h g e) s w
noncomputable abbrev viewOn (x : (i:I)→ sky p v h g e i → S i→Grain (w i)) :=
  fun i=> runOn (pointed false) (x i)
noncomputable abbrev Lesson (k : ℕ) :=
  ∀ x : (i:I)→sky p v h g e i → S i→Grain (w i),
      Quarterback z (white h g e) r (fun i=>(night p v h g e i).count) L Y k
        (press p v h g e w s x) (press p v h g e w s (viewOn p v h g e w x))
noncomputable abbrev subroutine := ∀ j : J, Lesson (north p h g e guide j) (south v h g e guide j)
  h g e w s L 1 (z:=z) (Y:=Y) (r:=r)

noncomputable def zI (i:I) : ℕ := e i*dim J
include m₀
omit m₀

include m₀ hp hv ρ j0 m guide c u

noncomputable abbrev taller {m : ℕ} (_f : J≃Fin m) i :=
  plain (p i) (v i) (h i) (g i) (e i*m)
end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Estate
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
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

structure Estate (D e : ℕ) where
  metres : ℕ
  shade : ℕ -- w word count -1
  tops : ℕ
  foot : ℕ
  sunrise : Tape
  sunset : Tape
  radix : ∀ a∈sunrise++sunset, 2≤a ∧ a≤base
  range : sunrise.length + e*width tops foot + sunset.length + shade +1 ≤ metres
  okay : safe e (width tops foot)
namespace Estate
variable {D e : ℕ}
noncomputable abbrev keys (x : Estate D e) := Base x.sunrise x.sunset (Screen x.tops x.foot (Fin e))
noncomputable abbrev terrain (x : Estate D e) := plain x.sunrise x.sunset x.tops x.foot e
theorem rays (x : Estate D e) :
    (∀a∈x.sunrise, 2≤a ∧ a≤base) ∧ (∀a∈x.sunset,2≤a ∧ a≤base) := by
  simpa only [List.forall_mem_append] using x.radix

noncomputable def cert (d : ℕ) (x : Estate D e) :=
  Tree.fork (beacon D d) (send (tally x.tops,tally x.foot,shape x.sunrise,shape x.sunset))

theorem pid {d : ℕ} (x : Estate D e) (h : 2 ≤ D) (z : D^d=e) :
    (x.cert d).count ≤ (2*base+28)*(x.metres+1) := by
  have v := Stair.entry_size x.sunrise (p:=base) (fun _ g=>(x.rays.1 _ g).2)
  have g := Stair.entry_size x.sunset (p:=base) (fun _ g=>(x.rays.2 _ g).2)
  have t := Stair.beacon_size D d h
  rw [z] at t
  change (beacon D d).count+size (_,_,_,_)+1 ≤ _
  simp only [size_prod,size_tally,tally_length,Nat.mul_add]
  have m := x.range
  have w₀ : 1≤width x.tops x.foot := by unfold width; omega
  have e₀ : 1≤e := z ▸ one_le_pow₀ (by omega)
  have eq : e≤e*width x.tops x.foot := Nat.le_mul_of_pos_right _ w₀
  have vq : x.tops+x.foot ≤ e*width x.tops x.foot := by unfold width at *; nlinarith
  have b := Nat.mul_le_mul_left (2*base+2)
    (show x.sunrise.length+x.sunset.length ≤ x.metres from by omega)
  -- avoid nlinarith unfolding base
  simp only [Nat.mul_add,Nat.add_mul] at b v g ⊢; omega
end Estate

noncomputable section
variable {W : Type} (D : ℕ) [Fintype W]
structure Prairie (D : ℕ) (W : Type) (k : ℕ) where
  plot : Estate D (D^k)
  radio : ℕ
  silo : plot.keys → Frame W radio k→Grain plot.shade

noncomputable abbrev QuestP := Sigma (Prairie D W)

noncomputable abbrev tapes (Y : QuestP (W:=W) D) := Y.2.plot -- "tapes" structure
noncomputable abbrev cargo (R : Series W) (Y : QuestP (W:=W) D) :=
  skein W R Y.2.radio Y.1
noncomputable abbrev goodsP (R : Series W) (Y : QuestP (W:=W) D) :=
  stripe Y.2.plot.terrain (fun x=> Loom.strip (cargo D R Y) fun v=> Dusk.mark (Y.2.silo x v))

noncomputable def map_ (u : 2 ≤ D) : Regime (QuestP (W:=W) D) where
  scale t := t.2.plot.metres
  header t := t.2.plot.cert t.1
  gauge := ⟨1,2*base+28,fun t=> by simp [t.2.plot.pid u rfl]⟩

noncomputable def oracle (R : Series W) : Job (QuestP (W:=W) D) where
  issue x := Tree.fork (x.2.plot.cert x.1) (goodsP D R x)
  reply x := stripe x.2.plot.terrain (fun a=> Loom.strip (cargo D R x) fun v=>
    Dusk.mark (runOn (pointed false) x.2.silo a v))

-- obtain Normal descriptor
variable {D} {I : Type}
variable {r : Regime I}
noncomputable abbrev roof (Y : I→QuestP (W:=W) D) i := (Y i).2.plot.cert (Y i).1
-- in outdoor Regime, read dimensions
theorem pieces {v w : I→Tree} (h : Regime.Small r (together v w)) :
    r.Small v ∧ r.Small w := by
  have e := h.extent
  exact ⟨h.chain ⟨_,e, (Code.Task.dropRight v w).mono (by simp [Tree.count])⟩,
    h.chain ⟨_,e,(Code.Task.dropLeft v w).mono (by simp [Tree.count]; omega)⟩⟩

variable (Y : I→QuestP (W:=W) D)
variable (h : r.Small (roof Y))
include h
omit [Fintype W] in
theorem split_ :
    r.Small (fun i => beacon D (Y i).1) ∧
    r.Has (fun i => (tally (Y i).2.plot.tops,tally (Y i).2.plot.foot,shape (Y i).2.plot.sunrise,shape (Y i).2.plot.sunset)) := pieces h

omit [Fintype W] in
theorem profiles :
    Told r (fun i => (Y i).2.plot.sunrise) ∧ Told r (fun i => (Y i).2.plot.sunset) ∧
    r.Has (fun i=>tally (Y i).2.plot.tops) ∧ r.Has (fun i=>tally (Y i).2.plot.foot) := by
  obtain ⟨a,b⟩ := split_ Y h
  refine ⟨⟨fun i a g=>((Y i).2.plot.rays.1 _ g).1,?_⟩,⟨fun i a g=>((Y i).2.plot.rays.2 _ g).1,?_⟩,
    b.ez Easy.fst,(b.ez Easy.snd).ez Easy.fst⟩
  · exact (((b.ez Easy.snd).ez Easy.snd).ez Easy.fst)
  exact (((b.ez Easy.snd).ez Easy.snd).ez Easy.snd)
noncomputable abbrev violet i := (Y i).1
omit [Fintype W] in
theorem children :
    r.Has (green ∘ violet Y) ∧ r.Has (fun i=> tally (D^violet Y i)) ∧ r.Small (trunk D ∘ violet Y) := by
  have e := (split_ Y h).1
  change r.Small (fun i=> beacon D (violet Y i)) at e
  simp_rw [nook] at e
  have i0 := pieces (v:=send ∘ green ∘ violet Y) (w:=fun i =>
    Tree.fork (send (tally (D^violet Y i))) (trunk D (violet Y i))) e
  exact ⟨i0.1,pieces i0.2⟩

omit h
theorem controlFiber (H G f : I→ℕ)
    (u : r.Has (tally ∘ H)) (z : r.Has (tally ∘ G)) (q : r.Has (tally ∘ f)) :
    r.Has (tally ∘ dect H G f) ∧ r.Has fun i => signs (H i) (G i) (f i-1) := by
  constructor
  · have y := (u.pair z).ez (show Easy (fun x:Tally×Tally=> ()::x.1++x.2) from by fun_prop)
    have s := (q.pair y).thenDo (Packed.chamber (X:=Tally))
    have a : ∀ l : Tally,tally l.length=l := by
      intro l
      symm; exact List.eq_replicate_length.mpr (by simp)
    have χ (i:I) :
        tally (dect H G f i) = List.flatten ((tally (f i)).map (fun _ : Unit=> ()::(tally (H i))++tally (G i))) := by
      let M := ()::(tally (H i))++tally (G i)
      let c := tally (f i)
      change _ = (c.map (fun _ => M)).flatten
      have E (e : Tally) : ((e.map (fun _=> M)).flatten).length=e.length*M.length := by
        induction e <;> simp_all [Nat.add_mul]; omega
      conv_rhs => rw [← a (List.flatten _),E,tally_length]
      congr 2
      simp [M,width,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] --?
    simp_rw [Function.comp_def,χ]
    exact s.ez Easy.flatten
  let dec := fun t:Tally => (cutLists ([()],t)).2
  have e := q.ez (show Easy dec from (easy_cut ((Easy.const [()]).pair easy_id)).sndCompose)
  have a (i:ℕ) : dec (tally i)= tally (i-1) := by simp [dec,cutLists,tally]
  exact u.pair (z.pair (by simpa only [Function.comp_def,a] using e))
end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Coast
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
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

variable {J W I : Type} {k : ℕ} [Fintype J]
noncomputable section
variable (x : Estate (dim J) ((dim J)^(k+1))) (φ : J≃Fin (dim J)) (j : J)

variable (Y : I→QuestP (W:=W) (dim J)) [Fintype W]
variable {r : Regime I} (h : r.Small (roof Y))
noncomputable abbrev sun i := (tapes _ (Y i)).sunrise
noncomputable abbrev moon i := (tapes _ (Y i)).sunset
theorem held (_D : ℕ) {K:I→ℕ} (h : ∀ i, 1≤K i) (p q : I→Tape)
    (H G : I→ℕ) (hp : Told r p) (hq : Told r q)
    (a : r.Has (fun i=> signs (H i) (G i) (K i-1)))
    (b : r.Has fun i=> tally (dect H G K i)) :
    Station r (fun i=>plain (p i) (q i) (H i) (G i) (K i)) := by
  obtain ⟨n,f⟩ : ∃ n:I→ℕ,K=fun i=>n i+1 :=
    ⟨fun i=>K i-1,funext fun i=>by dsimp; specialize h i; omega⟩
  subst K
  simp at a
  exact (glow p q H G n hp hq b a).valid
include h
omit [Fintype W] in
theorem climate (d : 1≤dim J) :
    Station r (fun i=>(tapes (dim J) (Y i)).terrain) := by
  obtain ⟨_,v,_⟩ := children Y h
  obtain ⟨a,g,t,r0⟩ := profiles Y h
  obtain ⟨y,σ⟩ := controlFiber (fun i=>(tapes _ (Y i)).tops)
    (fun i=>(tapes _ (Y i)).foot) (fun i=>dim J^violet Y i) t r0 v
  exact held 0 (fun i=> one_le_pow₀ (n:=violet Y i) d) (sun Y) (Phase.moon Y) _ _ a g σ y

omit h
noncomputable def users {D : ℕ} (Y : QuestP D (W:=W)) : ℕ := Y.2.radio*dim W^Y.1
noncomputable abbrev timeMark {D : ℕ} (Y : QuestP D (W:=W)) := users Y * (2*(Y.2.plot.shade+1))

structure Range {D : ℕ} (x y : QuestP D (W:=W)) where
  close : y.1+1=x.1
  common : y.2.plot.metres=x.2.plot.metres
  sense : y.2.plot.shade=x.2.plot.shade
  rows : y.2.plot.terrain.count=x.2.plot.terrain.count
  radio : y.2.radio=x.2.radio
  K : width y.2.plot.tops y.2.plot.foot=width x.2.plot.tops x.2.plot.foot
end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Dew
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.lift_congr _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Walsh Net.Tensor Strip Strip.Optic Strip.Dims Code Packed Loom Dusk
open Matrix Finset
variable {p v : Tape} {h g w : ℕ} {A : Type}
-- two element base case math
noncomputable section
noncomputable def pls : Equiv.Perm (Addr (Fin 1)) where
  toFun x i := x i+1
  invFun x i := x i+1
  left_inv x := by ext i; exact (show ∀ a: Walsh.B,a+1+1=a by decide) (x i)
  right_inv x := by ext i; exact (show ∀ a: Walsh.B,a+1+1=a by decide) (x i)

theorem heard_r {R : Type} [CommRing R] (c : Quarter R) :
    allC (J:=Fin 1) c (fun _=>false) = kernel c false (fun _=>1) := by
  ext x y
  simp only [kernel,allC,Walsh.A,Walsh.shade,of_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Tensor.app, smul_eq_mul]
  rw [Fintype.prod_unique]
  have n x y : (x:Addr (Fin 1)) = y ↔ x 0=y 0 :=
    ⟨fun e => congrFun e 0,fun e=>funext fun i=>by rwa [Subsingleton.elim i (0:Fin 1)]⟩
  -- default i =0
  simp only [n]
  change (if x 0=y 0 then _ else _) =
    _* (if x 0=y 0 then 1 else 0)+_*(if y 0=x 0+1 then 1 else 0)
  by_cases e : x 0=y 0 <;> simp [e,show ∀ a b:B,b=a+1 ↔ a≠b by decide]
noncomputable def xchg := Strip.Optic.field (target p v h g (Fin 1)) pls

theorem bud (x : Base p v (Screen h g (Fin 1)) → A → Grain w) (i) (a) :
    runOn (pointed false) x i a =
      (gaunt w).glaze false*x i a + (gaunt w).streak false*travel xchg x i a := by
  unfold runOn pointed operate everywhere beamAll Optic.attach
  rw [heard_r]; dsimp only; rw [kernel_at]
  unfold travel xchg Strip.Optic.field fiber
  simp only [Function.comp_apply,Equiv.symm_trans_apply,Equiv.symm_symm,
    Prod.mk.eta, Equiv.symm_apply_apply]
  rfl

-- Rig File normalized
noncomputable abbrev Lot p v h g := Base p v (Chunk h g)
noncomputable abbrev pack_lot p v h g := order p v (chunks h g)
noncomputable def normT (P V : Tape) (H G : ℕ) : Adopt (plain P V H G 1) (pack_lot P V H G) :=
  let X := chunks H G
  let Z : Adopt (Track X 1) X :=
    ((Loom.step X 0).thenDo ((Adopt.same X).split (sealZero X))).thenDo (Adopt.skip X)
  (Adopt.same _).split (Z.split (Adopt.same _))
noncomputable def pinC (H G : ℕ) := ((File.shade (Adic.line 2 H)).unite
  (File.look (Series.natural 2))).unite (File.shade (Adic.line 2 G))
noncomputable def pic (p v : Tape) h g :=
  (File.shade (layout p)).unite ((pinC h g).unite (File.shade (layout v)))
noncomputable abbrev lamp (x : Chunk h g) : Tiny := ((),(((),x.1.2),()),())
noncomputable def sce := Strip.Optic.field (pic p v h g).focus switch_

theorem dwarf (x : Base p v (Screen h g (Fin 1))) :
    (normT p v h g).cast (xchg.symm x) = (sce (p:=p) (v:=v) (h:=h) (g:=g)).symm ((normT p v h g).cast x) := rfl

variable {I : Type} {r : Regime I} (H G : I→ℕ) (p v : I→Tape)
theorem initF (u : r.Has (tally ∘ H)) (e : r.Has (tally ∘ G))
    (f : Told r p) (w : Told r v) :
    Strip.Trace r (fun i=>pack_lot (p i) (v i) (H i) (G i))
      (fun _ x=> send (lamp x.2.1)) := by
  have c : Station r (fun i=>Adic.line 2 (H i)) := Adic.terminal (by decide) _ u
  have d : Station r (fun i=>Adic.line 2 (G i)) := Adic.terminal (by decide) _ e
  let S := Series.natural 2
  have hS : 1≤S.count := by simp [S]
  let k : Strip.Trace r (fun _ : I=>S) (fun _ a=> send a) := ⟨Station.fixed _ hS,
    ?_, Rip.header (fun _ => hS) (Regime.fixed (Y:=Tree) (stripe S send))⟩
  · exact (Trace.always f.station (send ())).product
      ((( (Trace.always c (send ())).product k |>.product (Trace.always d (send ()))).product (Trace.always w.station (send ()))))
  obtain ⟨C,h⟩ : ∃ K : ℕ,∀ i:Fin 2,(send i).count≤ K :=
    ⟨∑ i:Fin 2,(send i).count,fun i=>Finset.single_le_sum (f:=fun i:Fin 2=>(send i).count) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)⟩
  exact (Dom.const _ C).mono (fun i=> h _)

variable {L w : I→ℕ}
variable {T:I→ Type} (s : (i:I)→Series (T i))
theorem mirror (u : r.Has (tally ∘ H)) (e : r.Has (tally ∘ G))
    (f : Told r p) (B : Told r v) (a : ∀i,(s i).count*(w i+1)≤L i)
    (z : (i:I)→Base (p i) (v i) (Screen (H i) (G i) (Fin 1))→ T i→Grain (w i)) :
    let N := fun i=> plain (p i) (v i) (H i) (G i) 1
    Drive r (fun i=>(N i).count) L (orchid N s w z) (orchid N s w
      (fun _=> travel xchg (z _))) := by
  let N i := plain (p i) (v i) (H i) (G i) 1
  let n i := pack_lot (p i) (v i) (H i) (G i)
  let α i := normT (p i) (v i) (H i) (G i)
  let Z := fun i => z i ∘ (α i).cast.symm
  have Me := initF H G p v u e f B
  have t :=
    letI : (i:I)→ Fintype (Lot (p i) (v i) (H i) (G i)) := fun i=> by unfold Lot Base; infer_instance
    localAction (s:=n)
      (fun i=> pic (p i) (v i) (H i) (G i)) switch_
      (fun i a=> strip (s i) (Dusk.mark ∘ Z i a)) (Dusk.structure_ _ w Z a) Me
  have ee := Fleet.align (r:=r) (l:=L) (fun i a=> strip (s i) (Dusk.mark ∘ z i a))
    (fun i a=> strip (s i) (Dusk.mark ∘ travel xchg (z i) a)) (s:=N) (d:=N) (t:=n) (u:=n) α α
  apply ee
  have q : (fun i k=> strip (s i) (Dusk.mark ∘ (z i (xchg.symm ((α i).cast.symm k))))) =
      (fun i k=> strip (s i) (Dusk.mark ∘ (z i ((α i).cast.symm (sce.symm k))))) := by
    funext i k
    have e :=
      dwarf (p:=p i) (v:=v i) (h:=H i) (g:=G i) ((α i).cast.symm k)
    change (α i).cast (xchg.symm _) = sce.symm ((α i).cast ((α i).cast.symm k)) at e
    rw [Equiv.apply_symm_apply] at e
    rw [show xchg.symm ((α i).cast.symm k)=(α i).cast.symm (sce.symm k) from ((α i).cast.eq_symm_apply).2 e]
  change Fleet r L n n _ (fun i k=> strip (s i) (Dusk.mark ∘ (z i (xchg.symm ((α i).cast.symm k)))))
  rw [q]
  exact t
variable {D : ℕ} {J W : Type} [Fintype J] [Fintype W] (R : Series W)
variable (X : I → Prairie (dim J) W 0)
theorem dawn (h : r.Small fun i => (X i).plot.cert 0) (eH : r.header = fun i => (X i).plot.cert 0) (m : 1≤dim J) :
    let p (i:I) : QuestP (W:=W) (dim J) := ⟨0,X i⟩
    Rip r (fun i=>(X i).plot.terrain.count) (timeMark ∘ p)
      ((oracle (dim J) R).issue ∘ p) ((oracle (dim J) R).reply ∘ p) := by
  dsimp only
  let x (i:I) := Sigma.mk 0 (X i)
  change r.Small (roof x) at h
  have N := climate (J:=J) x h m
  let A (i:I) := (X i).plot.terrain
  let B i := cargo (dim J) R (x i)
  let W0 i := (X i).plot.shade
  let v i := (X i).silo
  let F := timeMark ∘ x
  have s0 i : (B i).count*(W0 i+1)≤F i := by
    rw [show (B i).count=_ from strands ..]
    unfold F timeMark users x
    change _ ≤ _ * _^0 * _
    rw [← dim,pow_zero]
    simp
    nlinarith [(X i).plot.radix] --?
  obtain ⟨p,b,a,d⟩ := profiles x h
  have hdr : Alive r (fun i=>(A i).count) F (roof x) :=
    (Rip.header N.1 h).idle
  let Y := orchid A B W0 v
  have q : Alive r (fun i=> (A i).count) F Y := shelter A B W0 v N s0
  have j := Drive.self N.1 q
  have u : r.Has (tally ∘ (fun i=>(X i).plot.tops)) := a
  have w : r.Has (tally ∘ (fun i=>(X i).plot.foot)) := d
  have e := mirror _ _ _ _ B u w p b s0 v
  let op (x : Dusk.Pair × Dusk.Pair) := gather (join_ false x.1,join_ true x.2)
  have ez : Easy op := (((Easy.fst.compose (join_easy false)).pair
    (Easy.snd.compose (join_easy true))).compose gather_easy)
  have res := duo_open A B (fun i a b=> Dusk.mark (v i a b)) (fun i a b=> Dusk.mark (travel xchg (v i) a b)) op j e ez ([],[]) ([],[])
  -- currently input header = r.header, problem issue = child cert, require r.header equal h (use end). Add equality.
  have z {k} (x y : Grain k) : op (Dusk.mark x,Dusk.mark y)=Dusk.mark ((gaunt k).glaze false*x+(gaunt k).streak false*y) := by
    change gather _=_
    rw [joined,← show (!false)=true from rfl, shone,meet]
  simp only [z] at res
  have hb (i : I) (a : (X i).plot.keys) (b : Frame W (X i).radio 0) :
      (gaunt (X i).plot.shade).glaze false * v i a b +
        (gaunt (X i).plot.shade).streak false * travel xchg (v i) a b =
          runOn (pointed false) (v i) a b := (bud (v i) a b).symm
  simp_rw [hb] at res
  rw [eH] at res -- rewriting header inside Drive? unfold
  change Rip r (fun i => (X i).plot.terrain.count) F
    ((oracle (dim J) R).issue ∘ x) ((oracle (dim J) R).reply ∘ x) at res
  exact res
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
noncomputable abbrev α (i:I) : QuestP (W:=W) (dim J) := ⟨k i+1,X i⟩
variable (H : r.Small (roof (α k X)))
noncomputable abbrev moon_ i := (X i).plot.sunset
noncomputable abbrev foot_ i := (X i).plot.foot
noncomputable abbrev tops_ i := (X i).plot.tops
noncomputable abbrev rate_ (R : Series W) i := skein W R (X i).radio (k i)
noncomputable abbrev ahead := white (tops_ k X) (foot_ k X) (gArea (J:=J) k)
noncomputable abbrev lSize := timeMark ∘ α k X

noncomputable abbrev ground i := (X i).plot.terrain

end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Morning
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
noncomputable abbrev Data0 (D : ℕ) (W : Type) := QuestP (W:=W) D
noncomputable abbrev Za (J W : Type) [Fintype J] := Data0 (dim J) W
noncomputable abbrev day1 (D : ℕ) (W : Type) := Sigma fun k=> Prairie D W (k+1)

noncomputable def elbow (x : Za J W) := (((dim J):ℝ)^θ)^x.1
noncomputable def sizeK {D : ℕ} (x : Data0 D W) : ℝ := (width x.2.plot.tops x.2.plot.foot:ℕ)+ (1:ℝ)
noncomputable def pullout {D : ℕ} (r : ℕ) (x : Data0 D W) : ℝ :=
  x.2.plot.terrain.count*(timeMark x+((x.2.plot.metres:ℝ)+1)^r*(dim W:ℝ)^x.1)
noncomputable def tariff (r : ℕ) (x : Za J W) : ℝ := pullout r x * (sizeK x* elbow x)

omit [Fintype W] in
theorem square0 {D : ℕ} (x : Data0 D W) : 1 ≤ sizeK x := by simp [sizeK] <;> positivity
include d
omit [DecidableEq J] in
theorem large0 (x : Za J W) : 1 ≤ elbow x :=
  one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast d.large.trans' (by decide : 1≤3)) Motif.sigma_range.1.le)
noncomputable abbrev regime (d : Guild J W U θ) := map_ (W:=W) (dim J) (d.large.trans' (by decide))
noncomputable abbrev tagN {D : ℕ} (x : Data0 D W) := x.2.plot.terrain.count
noncomputable abbrev size0 (M) := mass (regime d) tagN timeMark M
omit [DecidableEq J] in
theorem commercial (x : Za J W) (a) :
    size0 d a x ≤ pullout a x := by
  unfold size0 mass pullout
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add_right
    (le_mul_of_one_le_right (by change 0≤ ((x.2.plot.metres:ℝ)+1)^a; positivity)
      (one_le_pow₀ (show (1:ℝ) ≤ dim W by exact_mod_cast d.rank))) _
omit [DecidableEq J] in
theorem tariffM (x : Za J W) (a) : size0 d a x ≤ tariff a x :=
  (commercial d x a).trans (le_mul_of_one_le_right (by unfold pullout; positivity)
    (one_le_mul_of_one_le_of_one_le (square0 x) (large0 d x)))

open Circuit

end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Haze_Column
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

noncomputable abbrev rate i := (e i).terrain.count
noncomputable abbrev pkey i := (e i).keys
noncomputable abbrev o i := Dusk.Grain (e i).shade
noncomputable abbrev condition i := (e i).terrain
noncomputable section
noncomputable abbrev hue i :=
  ((width (e i).tops (e i).foot:ℕ)+(1:ℝ))*((dim J:ℝ)^θ)^k i

include d
omit [DecidableEq J] in
theorem hue0 i : 1 ≤ hue k e i := by
  refine one_le_mul_of_one_le_of_one_le ?_ ?_
  · unfold width; push_cast <;> linarith [Nat.cast_nonneg (α:=ℝ) (e i).foot,Nat.cast_nonneg (α:=ℝ) (e i).tops]
  exact one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast d.large.trans' (by decide : 1≤3)) Motif.sigma_range.1.le)

variable (b : I→ℕ)
variable (x : (i:I)→pkey k e i→Frame W (b i) (k i)→ o k e i)
variable {L : I→ℕ}
noncomputable abbrev group i := skein W R (b i) (k i)
noncomputable abbrev steam := orchid (condition k e) (group R k b) (fun i=> (e i).shade) x
noncomputable abbrev fir (x : (i:I)→pkey k e i→Frame W (b i) (k i)→ o k e i) :=
  steam R k e b fun i=>runOn (pointed false) (x i)
include d a u
noncomputable abbrev yoke (x y : I→Tree) :=
  Breeze (hue k e) r (rate k e) L x y

omit [DecidableEq J] [Fintype W] d a in
theorem cw0 :
    Dom r.scale fun i=>dim J^k i := by
  apply u.mono
  intro i
  have t := (e i).range
  have h : 1≤width (e i).tops (e i).foot := by unfold width; omega
  exact (Nat.le_mul_of_pos_right _ h).trans (by omega)

omit [DecidableEq J] [Fintype W] d a in
theorem aw0 : Dom r.scale fun i=> (e i).shade+1 := by apply u.mono; intro i; have := (e i).range; omega
end
end Haze

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Haze_Padding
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
noncomputable def blackout (k : Tally) : Dusk.Pair :=
  let g : List Bool := fill false (()::k)
  (g,g)
theorem solid0 : Easy blackout := by unfold blackout; fun_prop
noncomputable def heat (x : Tally × Tally) :=
  ((x.2.map fun _ => blackout x.1),x.2.tail)
theorem air0 : Poly heat := by
  have u : Easy (fun x:Tally×Tally=> (x.2,blackout x.1)) :=
    Easy.snd.pair (Easy.fst.compose solid0)
  let y := u.poly.compose Packed.chamber
  apply Poly.pair y
  refine (Easy.snd.compose ?_).poly
  have h := (Code.easy_cut ((Easy.const [()]).pair (easy_id (X:=Tally)))).sndCompose
  suffices w : (fun i:Tally => i.tail) = fun i=> (Code.cutLists ([()],i)).2 from by simpa only [← w] using h
  funext v; cases v <;> rfl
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
-- define layer apply function product, using direct sums; conj with auth
noncomputable def cell (M : Mat Walsh.B R) : Mat (Chunk h g) R := Phase.grid Phase.pulse M -- requires DecidableEq Glow incl
-- operate over full Screen coordinates via grid_batch
noncomputable abbrev screens := Screen h g (Fin n)

-- our full-layer support leaves outer keys unchanged; rewrite as operate by tensor on screens.
noncomputable def walls (P V : Tape) (I : Type) : Lens (Base P V I) I (Pin P × Pin V) where
  toFun a := (a.2.1,a.1,a.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
theorem sameMat (M : Fin n → Mat Walsh.B R) :
    Strip.Optic.operate (target P T h g (Fin n)) (mat M) =
    Strip.Optic.operate (walls P T (screens (h:=h) (g:=g) (n:=n))) (mat (fun i : Fin n => cell (M i))) := by
  unfold cell
  rw [grid_batch,Phase.beneath]
  apply same_on
  · exact fun _=>rfl
  · intro x y e
    have et : (x.1,(fun i : Fin n => (pulse (x.2.1 i)).2), x.2.2) = (y.1,(fun i : Fin n => (pulse (y.2.1 i)).2), y.2.2) := e
    change ((fun i=> (pulse _).2),x.1,x.2.2)=((fun i=> (pulse _).2),y.1,y.2.2)
    have ⟨u,v,z⟩ := (show _ ∧ _ ∧ _ from ⟨(Prod.ext_iff.mp et).1,Prod.ext_iff.mp (Prod.ext_iff.mp et).2⟩)
    dsimp only at v z u; rw [u,v,z]
-- splice screens, turn the combined width to independent per half
omit [Fintype A] in
theorem spireMat (M : Mat A R)
    (x y : (Fin m→A) × (Fin n→A)) :
    let a := Loom.spire s n m
    mat (fun _=>M) (a.cast x) (a.cast y) =
      mat (fun _=>M) x.1 y.1 * mat (fun _=>M) x.2 y.2 := by
  obtain ⟨x,v⟩ := x; obtain ⟨y,w⟩ := y
  simp only [Tensor.app]
  let a := Loom.spire s n m
  let f i := M (a.cast (x,v) i) (a.cast (y,w) i)
  let e : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv
  change ∏ i,f i=_
  rw [← e.prod_comp f, Fintype.prod_sum_type]
  have p i : f (e (Sum.inl i))=M (x i) (y i) := by
    change M (a.cast (x,v) (Fin.castAdd n i)) (a.cast (y,w) (Fin.castAdd n i)) = _
    unfold a; rw [(spire_n s x v).1,(spire_n s y w).1]
  have q i : f (e (Sum.inr i))=M (v i) (w i) := by
    change M (a.cast (x,v) (Fin.natAdd m i)) (a.cast (y,w) (Fin.natAdd m i)) = _
    unfold a; rw [(spire_n s x v).2,(spire_n s y w).2]
  simp only [p,q]
noncomputable abbrev screen h g n := Screen h g (Fin n)
noncomputable abbrev levels h g n := Track (chunks h g) n
noncomputable def hatch (p t : Tape) (h g m n : ℕ) :
    Adopt (Loom.Board p ((levels h g m).cart (levels h g n)) t) (plain p t h g (m+n)) :=
  (Adopt.same _).split ((Loom.spire (chunks h g) n m).split (Adopt.same _))
noncomputable abbrev focusA (h g m n : ℕ) := screen h g m × screen h g n
noncomputable abbrev hall p t h g m n := Base p t (focusA h g m n)
noncomputable abbrev look h g n (M : Mat Walsh.B R) := mat (fun _ : Fin n=> cell (h:=h) (g:=g) M)

-- split desired addresses against unmodified tail
noncomputable def liftA (M : Mat Walsh.B R)
    (x : hall P T h g m n→R) : hall P T h g m n→R :=
  fun i=> ((look h g m M) *ᵥ fun a:screen h g m=> x (i.1,(a,i.2.1.2),i.2.2)) i.2.1.1
noncomputable def liftB (M : Mat Walsh.B R)
    (x : hall P T h g m n→R) : hall P T h g m n→R :=
  fun i=> ((look h g n M) *ᵥ fun a:screen h g n=> x (i.1,(i.2.1.1,a),i.2.2)) i.2.1.2

noncomputable def spectrum h g k (x : Matrix Walsh.B Walsh.B R) (P T : Tape) :=
  Strip.Optic.operate (target P T h g (Fin k)) (mat (fun (_:Fin k)=> x))
-- dense separated tensor (over full chunks!), cycle C occupancy
theorem mosaic (M : Mat Walsh.B R)
    (x : Base P T (screen h g (m+n))→R) (i) :
    let q := hatch P T h g m n
    spectrum h g (m+n) M P T x (q.cast i) =
      liftB M (liftA M (x ∘ q.cast)) i := by
  unfold spectrum
  rw [sameMat]
  dsimp only
  let t := Loom.spire (chunks h g) n m
  let a := hatch P T h g m n
  let u := look h g m M
  let v := look h g n M
  let f z := look h g (m+n) M (t.cast i.2.1) z * x (i.1,z,i.2.2)
  change ∑ w,f w = ∑ j, v i.2.1.2 j * (∑ k, u i.2.1.1 k * x (a.cast (i.1,(k,j),i.2.2)))
  rw [← t.cast.sum_comp f,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (look h g (m+n) M) (t.cast i.2.1) (t.cast (k,j)) * x (a.cast (i.1,(k,j),i.2.2)) = _
  rw [show (look h g (m+n) M) (t.cast i.2.1) (t.cast (k,j)) = u i.2.1.1 k * v i.2.1.2 j from spireMat ..]
  ring

-- first call, tails folded into Spectator
noncomputable abbrev dust (h g n : ℕ) := Adic.field 2 (n*width h g)
noncomputable def haul (h g n : ℕ) : Seal (levels h g n) (dust h g n) :=
  Packed.wound 2 (width h g) (chunks h g) (chord h g) n -- args?
noncomputable def enrol (P T : Tape) (h g m n : ℕ) :
    Adopt (Loom.Board P ((levels h g m).cart (levels h g n)) T)
      (plain P (dust h g n++T) h g m) :=
  let x := levels h g m
  (Adopt.same _).split ((Adopt.rotate x (levels h g n) (layout T)).thenDo
    ((Adopt.same x).split (((haul h g n).split (Adopt.same _)).thenDo (Loom.unite _ _))))
noncomputable def send2 (P T : Tape) (h g m n : ℕ) :
    Adopt (Loom.Board P ((levels h g m).cart (levels h g n)) T)
      (plain (P++dust h g m) T h g n) :=
  let _u := levels h g m
  let a := (levels h g n).cart (layout T)
  (((Adopt.same _).split (Adopt.rotate _ _ _)).thenDo (Adopt.rotate _ _ a).back).thenDo
    ((((Adopt.same _).split (haul h g m)).thenDo (Loom.unite _ _)).split (Adopt.same a))

theorem framed_r (x : hall P T h g m n → R) (M : Mat Walsh.B R) (i) :
    let a := send2 P T h g m n
    (spectrum h g n M _ T (x ∘ a.cast.symm)) (a.cast i) = liftB M x i := by
  dsimp only
  unfold spectrum
  rw [sameMat]
  let a := send2 P T h g m n
  change ((look h g n M) *ᵥ
    fun j=> x (a.cast.symm (a.cast (i.1,(i.2.1.1,j),i.2.2)))) i.2.1.2=_
  simp only [Equiv.symm_apply_apply,liftB]
end
end Haze

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Steps
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code
variable {I J K : Type} {r : Regime I} {L M : I→ℕ} {f g : I→ℝ} {A B Z : I → Tree}

/-- Loop compiled with uniform constant (essential for passing over varying list lengths).
Both sides of cover used to choose actual program by tag; cover needn't be injective. -/
theorem forkTwo
    (tag : I→Bool) (hi : J→I) (low : K→I)
    (covers : ∀ i,(tag i=false → ∃ k,i=low k) ∧ (tag i=true → ∃ j,i=hi j))
    (s : Sized (f ∘ low) (A ∘ low) (B ∘ low))
    (t : Sized (f ∘ hi) (A ∘ hi) (B ∘ hi)) :
    Sized f (together (send ∘ tag) A) B := by
  classical
  have z : ∀ i,1≤f i := by
    intro i
    cases h : tag i
    · obtain ⟨k,rfl⟩ := (covers i).1 h; exact s.1 _
    obtain ⟨j,rfl⟩ := (covers i).2 h; exact t.1 _
  refine ⟨z,(fun i=>⌈f i⌉₊),Task.control tag ?_ ?_,3,?_⟩
  · let X := {i // tag i=false}
    choose k e using fun i:X=> (covers i.1).1 i.2
    simpa only [Function.comp_def,← e] using Task.on s.release k
  · let X := {i // tag i=true}
    choose j e using fun i:X=> (covers i.1).2 i.2
    simpa only [Function.comp_def,← e] using Task.on t.release j
  intro i; specialize z i
  have h := Nat.ceil_lt_add_one (show 0≤f i by linarith)
  push_cast <;> linarith

theorem classify_b
    (tag : I→Bool) (z : Rip r M L A (send ∘ tag)) (hi : J→I) (low : K→I)
    (covers : ∀ i,(tag i=false → ∃ k,i=low k) ∧ (tag i=true → ∃ j,i=hi j))
    (s : Breeze (f ∘ low) (r.pull low) (M ∘ low) (L ∘ low) (A ∘ low) (B ∘ low))
    (t : Breeze (f ∘ hi) (r.pull hi) (M ∘ hi) (L ∘ hi) (A ∘ hi) (B ∘ hi)) :
    Breeze f r M L A B := by
  have q : ∀ i,1 ≤ f i := by
    intro i
    cases h : tag i
    · obtain ⟨k,rfl⟩ := (covers i).1 h; exact s.1 _
    obtain ⟨j,rfl⟩ := (covers i).2 h; exact t.1 _
  obtain ⟨_,k,z₀⟩ := Breeze.launch (z.twice z.again) q
  obtain ⟨_,m,S⟩ := s
  obtain ⟨_,n,T⟩ := t
  let Z := runrate f r M L
  let c := k+m+n
  have P := z₀.larger (fun i=> rate_higher i (q i) (by omega : k ≤ c))
  refine ⟨q,c,P.sequence (forkTwo tag hi low covers ?_ ?_)⟩
  · exact S.runs.mono (fun i=> rate_higher (r:=r) (n:=M) (l:=L) (low i) (q _) (by omega : m ≤ c))
  exact T.runs.mono (fun i=> rate_higher (r:=r) (n:=M) (l:=L) (hi i) (q _) (by omega : n ≤ c))

open _root_.OAI.Computability.IntegerMultiplication.Code.Task
/-- List schedules: move from one layout frame to another with a supplied Tag.
Scale/record costs must not increase after each jump. Goal coefficientwise runtime
upper bounded by cumulative factor charge. -/
theorem spin (tag : I→Bool) (z : Rip r M L A (send ∘ tag))
    (step : I→Option I) (low : K→I)
    (hi : J→I) (covers : ∀ i,(tag i=false→∃k,i=low k)∧(tag i=true→∃ j,i=hi j))
    (finish : ∀ i,step (low i)=Option.none)
    (dest : J→I) (continues : ∀ j,step (hi j)=some (dest j))
    (s : Breeze (f ∘ low) (r.pull low) (M ∘ low) (L ∘ low) (A ∘ low) (B ∘ low))
    (t : Breeze (f ∘ hi) (r.pull hi) (M ∘ hi) (L ∘ hi) (A ∘ hi) (A ∘ dest))
    (eq : ∀ i j, step i=some j → B j=B i)
    (ledger : ∀ i,0 ≤ g i)
    (terminal : ∀ i, step i=Option.none→ f i ≤ g i)
    (charge : ∀ i j, step i=some j→
      g i ≥ f i+g j ∧ M j ≤ M i ∧ L j ≤ L i ∧ r.scale j ≤ r.scale i) :
    Breeze g r M L A B := by
  let e (i:I) := Option.elim (step i) Event.done Event.jump
  let V i := Event.signal A B i (e i)
  have sl : Breeze (f ∘ low) (r.pull low) (M ∘ low) (L ∘ low) (A ∘ low) (V ∘ low) := by
    obtain ⟨a,b,c⟩ := s
    refine ⟨a,b,?_⟩
    suffices h : V ∘ low=together (fun _=>Tree.atom false) (B ∘ low) by
      rw [h]; exact (fixture c.small c.budget _).twice c
    simp [Function.comp_def,V,e,finish,Event.signal]
  have su : Breeze (f ∘ hi) (r.pull hi) (M ∘ hi) (L ∘ hi) (A ∘ hi) (V ∘ hi) := by
    obtain ⟨a,b,c⟩ := t
    refine ⟨a,b,?_⟩
    suffices h : V ∘ hi=together (fun _=>Tree.atom true)
      (together (fun _=>Tree.atom false) (A ∘ dest)) by
      rw [h]; exact (fixture c.small c.budget _).twice ((fixture c.small c.budget _).twice c)
    simp [Function.comp_def,V,e,continues,Event.signal]
  obtain ⟨a,b,c⟩ := (classify_b (B:=V) (f:=f) tag z hi low covers sl su)
  let N := mass r M L b
  let W := runrate g r M L b
  have u (i) : 0 < N i := by
    have z := c.budget i
    by_contra! e
    exact absurd (mul_nonpos_of_nonpos_of_nonneg e (show 0≤f i by linarith [a i]))
      (not_le_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) z))
  have v i : f i ≤ g i := by
    cases y : step i with
    | none => exact terminal i y
    | some j =>
      have q := (charge _ _ y).1
      linarith [ledger j]
  have l i : 1 ≤ g i := (a i).trans (v i)
  have h i : runrate f r M L b i ≤ W i :=
    mul_le_mul_of_nonneg_left (v i) (u i).le
  refine ⟨l,b,⟨Sized.suspend e c.runs ?_ (fun i=> (c.budget i).trans (h i)) ?_, (c.larger h).small⟩⟩
  · intro i
    cases y : step i with
    | none => simp only [e,y]; trivial
    | some j => unfold e; rw [y]; exact eq _ _ y
  intro i
  cases k : step i with
  | none => simpa [k,e] using h i
  | some j =>
    unfold e; rw [k]
    change N i*f i+N j*g j ≤ N i*g i
    obtain ⟨m,P,T,S⟩ := charge _ _ k
    have o : N j ≤ N i := by unfold N mass; gcongr
    calc
     _ ≤ N i*f i+N i*g j := by gcongr; exact ledger j
     _ ≤ N i*g i := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left m (u i).le

end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Haze_Pal
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Haze
open Code Loom Strip Strip.Dims Net Net.Shuttle Net.Walsh Net.Tensor Phase Packed Dusk Spindle
open Finset Matrix
noncomputable section
noncomputable abbrev Plan := List Tally
-- Hull descriptor:
-- Estate already handles safe etc but has range missing tops/foot term for volume zero. add K<=global in plan
variable (D : ℕ)
noncomputable abbrev census := Code.volume D
structure Pal (D : ℕ) (l : Plan) where
  region : Estate D (Code.volume D l)
  reaches : width region.tops region.foot ≤ region.metres
variable {D}
namespace Pal
variable {l : Plan}
noncomputable def reg (e : Pal D l) :=
  let k := e.region
  (l,tally k.tops,tally k.foot,tally k.shade,shape k.sunrise,shape k.sunset)
-- unit tags p
theorem cardsize (v : Plan) (h : 2 ≤ D) :
    size v ≤ 4*Code.volume D v +1 := by
  have q : ∀ i:ℕ,i+1 ≤ D^i := by
    intro i
    induction i with
    | zero => simp
    | succ j ih => rw [pow_succ]; nlinarith

  induction v with
  | nil => simp -- ≤ refl defeq
  | cons a v ih =>
    rw [size_cons,size_tally,Spindle.plus]
    specialize q a.length; omega

theorem permit_s (p : Pal D l) (h : 2 ≤ D) :
    size p.reg ≤ (4*base+30)*(p.region.metres+1) := by
  let z := p.region
  have q := z.range
  unfold reg
  let h0 := z.tops
  let e : 1 ≤ width z.tops z.foot := by unfold width; omega
  have x := z.shade
  have t := Stair.entry_size (p:=base) z.sunrise (fun a h=>((z.rays.1 _ h)).2)
  have u := Stair.entry_size (p:=base) z.sunset (fun a h=>((z.rays.2 _ h)).2)
  have L := cardsize l h
  have f := Nat.le_mul_of_pos_right (census D l) e
  have g := Nat.mul_le_mul_left (2*base+2)
    (show z.sunrise.length+z.sunset.length ≤ z.metres from by omega)
  have hs : width z.tops z.foot≤z.metres := p.reaches
  unfold width at *
  rw [size_prod,size_prod,size_prod,size_prod,size_prod,size_tally,size_tally,size_tally,
    tally_length,tally_length,tally_length]
  -- p.region let
  change size l + (2*z.tops+1 +(2*z.foot+1+(2*z.shade+1+(size _ + size _ + 1)+1)+1)+1)+1 ≤ _
  change census D l ≤ _ at f
  simp only [Nat.mul_add,Nat.add_mul,census] at *
  unfold z at * -- z isn't let?
  simp only [Nat.mul_assoc] at *
  omega

noncomputable abbrev H (p : Pal D l) := p.region.tops
noncomputable abbrev G (p : Pal D l) := p.region.foot
noncomputable abbrev P (p : Pal D l) := p.region.sunrise
noncomputable abbrev V (p : Pal D l) := p.region.sunset
noncomputable abbrev W (p : Pal D l) := width p.H p.G

theorem green_a {a n} (h : a∈Adic.field 2 n) : 2≤a∧a≤base := by
  induction n with
  | zero => cases h
  | succ i ih =>
    rcases List.mem_cons.mp h with r|r
    · subst a; exact ⟨le_rfl,base_large.le⟩
    exact ih r

variable {a:Tally}
noncomputable def runway (p : Pal D (a::l)) : Estate D (D^a.length) :=
  let x := p.region
  let q := dust p.H p.G (census D l)
  { metres := x.metres
    shade := x.shade
    tops := p.H
    foot := p.G
    sunrise := p.P
    sunset := q++p.V
    radix := by intro a h; have g : a∈p.P++p.V ∨ a∈q := by simp at h ⊢; tauto
                exact g.elim (fun h=>p.region.radix _ h) green_a
    range := by
      have m := p.region.range
      simp only [Spindle.plus,Nat.add_mul] at m
      simpa [q,dust, census,Nat.add_left_comm,Nat.add_assoc,Nat.add_comm] using m
    okay := safe_r (f:=Code.volume D (a::l)) (Nat.le_add_right ..) x.okay}
noncomputable def hangar (p : Pal D (a::l)) : Pal D l :=
  let x := p.region
  let q := dust p.H p.G (D^a.length)
  { region := {
      metres := x.metres
      shade := x.shade
      tops := p.H
      foot := p.G
      sunrise := p.P++q
      sunset := p.V
      radix := by intro a h; have g : a∈p.P++p.V ∨ a∈q := by simp at h ⊢; tauto
                  exact g.elim (fun h=>p.region.radix _ h) green_a
      range := by
        have m := p.region.range
        simp only [Spindle.plus,Nat.add_mul] at m
        simpa [q,dust, census,Nat.add_left_comm,Nat.add_assoc,Nat.add_comm] using m
      okay := safe_r (Nat.le_add_left ..) x.okay }
    reaches := p.reaches }

-- Regime reads all attributes
variable {I : Type} {r : Regime I}
variable (h : I→Plan) (t : (i:I)→ Pal D (h i))
noncomputable abbrev route_ i := send (t i).reg
variable (u : r.Small (route_ h t))
include u
theorem receipt :
    r.Has h ∧
      r.Has (tally ∘ (fun i=>(t i).H)) ∧
      r.Has (tally ∘ (fun i=>(t i).G)) ∧
      r.Has (tally ∘ (fun i=>(t i).region.shade)) ∧
      Told r (fun i=>(t i).P) ∧ Told r (fun i=>(t i).V) := by
  have U : r.Has (fun i=> (t i).reg) := u
  have v := U.ez Easy.snd; have w := v.ez Easy.snd
  have z := w.ez Easy.snd; have y := z.ez Easy.snd
  exact ⟨U.ez Easy.fst,v.ez Easy.fst,w.ez Easy.fst,z.ez Easy.fst,
    ⟨fun i a h=>((t i).region.rays.1 a h).1,y.ez Easy.fst⟩,
    ⟨fun i a h=>((t i).region.rays.2 a h).1,y.ez Easy.snd⟩⟩

omit u in
theorem bsize (g : Dom r.scale (fun i=>(t i).region.metres)) :
    Dom r.scale (Code.volume D ∘ h) := by
  refine g.mono fun i=> le_trans (Nat.le_mul_of_pos_right _ (?_ : 0<width (t i).H (t i).G))
    (by have z := (t i).region.range; change Code.volume D (h i)*width (t i).region.tops (t i).region.foot ≤ _; omega)
  unfold width; omega

theorem station (g : Dom r.scale (fun i=>(t i).region.metres)) (d : 2 ≤ D) :
    Station r (fun i=>(t i).region.terrain) := by
  obtain ⟨a,b,c,_,p,v⟩ := receipt h t u
  have f := Bounds.wall d a (bsize h t g)
  let z := census D ∘ h
  have y := (controlFiber (fun i=>(t i).H) (fun i=>(t i).G) z b c f).1
  have S := Adic.terminal (p:=2) (by decide) _ y
  let e i := haul (t i).H (t i).G (z i)
  have s := p.station.product (S.product v.station)
  have t' (i) := ((Adopt.same (layout (t i).P)).split ((e i).split (Adopt.same (layout (t i).V)))).cost
  change Station _ (fun i=> ((layout (t i).P).cart ((levels (t i).H (t i).G (z i)).cart (layout (t i).V))))
  unfold Station
  simp only -- beta
  simp_rw [t']
  exact s

end Pal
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
structure Snow (l : Plan) where
  roof : Pal D l
  lanes : ℕ -- spectrum count
  snow : roof.region.keys → Fin lanes→ Grain roof.region.shade

noncomputable abbrev PathV := Sigma (Snow D)
noncomputable section
variable {D} {l : Plan}
namespace Snow
noncomputable def cap {l : Plan} (x : Snow D l) (z : x.roof.region.keys → Fin x.lanes → Grain x.roof.region.shade) :=
  stripe x.roof.region.terrain (fun a=> strip (Series.natural _) (Dusk.mark ∘ z a))
end Snow

noncomputable def engine (D) : Job (PathV D) where
  issue x := Tree.fork (send x.2.roof.reg) (x.2.cap x.2.snow)
  reply x := x.2.cap (runOn (pointed false) x.2.snow)

noncomputable abbrev Arise (D) := Σ a:Tally, Σ l:Plan,Snow D (a::l)
noncomputable def emboss : Arise D → PathV D := fun ⟨a,l,g⟩=>⟨a::l,g⟩
noncomputable def descend {a l} (x : Snow D (a::l)) : Snow D l :=
  let p := x.roof
  let B := D^a.length
  let T := census D l
  let P := p.P; let V:=p.V; let h:=p.H; let g:=p.G
  let m := hatch P V h g B T
  let n := send2 P V h g B T
  ⟨p.hangar,x.lanes,(runOn (liftA (Walsh.A (gaunt p.region.shade) false)) (x.snow ∘ m.cast)) ∘ n.cast.symm⟩

noncomputable def phaseNext : Arise D → PathV D := fun ⟨_,_,g⟩=>⟨_,descend g⟩

theorem rotate {a l} (x : Snow D (a::l)) : (engine D).reply ⟨l,descend x⟩ = (engine D).reply ⟨_,x⟩ := by
  let p := x.roof
  let Q := p.hangar
  let m := hatch p.P p.V p.H p.G (D^a.length) (census D l)
  let n := send2 p.P p.V p.H p.G (D^a.length) (census D l)
  let z := x.snow
  let s := (descend x).snow
  let R := Series.natural x.lanes
  change Snow.cap (descend x) (runOn (pointed false) s) = Snow.cap x _
  change stripe _ (fun i=> strip R _) = stripe _ (fun i=> strip R _)
  erw [n.packet,m.packet]
  apply congrArg (stripe _)
  funext i
  apply congrArg (strip R)
  funext v
  let A := Walsh.A (gaunt x.roof.region.shade) false
  let y := fun i=> x.snow i v
  suffices e : spectrum p.H p.G (D^a.length + census D l) A p.P p.V y (m.cast i) =
      spectrum p.H p.G (census D l) A _ _ (fun i=> (descend x).snow i v) (n.cast i) by
    exact congrArg Dusk.mark e.symm
  calc
    _ = liftB A (liftA A (y ∘ m.cast)) i := mosaic A y i
    _ = _ := (framed_r (liftA A (y ∘ m.cast)) A i).symm

variable {I : Type} {r : Regime I}
noncomputable abbrev gov (h : 2 ≤ D) : Regime (PathV D) where
  scale x := x.2.roof.region.metres
  header x := send x.2.roof.reg
  gauge := ⟨1,4*base+30,fun i=> by change Code.size _≤_; rw [pow_one]; exact (i.2.roof.permit_s h)⟩
noncomputable abbrev regime_ (Y : I→PathV D) := r.Has fun i=> (Y i).2.roof.reg
variable (Y : I→PathV D) (d : 2 ≤ D)
noncomputable abbrev bank i := (Y i).2.roof.region.terrain
noncomputable abbrev surplus (x : PathV D) := x.2.lanes*(x.2.roof.region.shade+1)
theorem season (d : 2 ≤ D) (f : regime_ Y (r:=r)) (h : Dom r.scale (fun i => (Y i).2.roof.region.metres)) :
    Station r (bank Y) := Pal.station (Sigma.fst ∘ Y) _ f h d

structure landing (x y : PathV D) where
  site : y.2.roof.region.metres=x.2.roof.region.metres
  node : y.2.roof.W=x.2.roof.W
  record : y.2.roof.region.terrain.count=x.2.roof.region.terrain.count
  sector : surplus y=surplus x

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
noncomputable abbrev altitude i := (X i).1.length
noncomputable abbrev S0 i := (X i).2.2
noncomputable abbrev W0 i := (S0 X i).roof.runway
noncomputable abbrev P0 i := (S0 X i).roof
noncomputable abbrev plan (i:I) := (X i).1::(X i).2.1

include d in
theorem chefs (h : regime_ (emboss ∘ X) (r:=r))
    (e : Dom r.scale fun i=> (P0 X i).region.metres) :
    r.Small (fun i=> (W0 X i).cert (altitude X i)) ∧
    r.Has (tally ∘ altitude X) ∧ r.Has (fun i=>tally (W0 X i).shade) ∧
    r.Has (fun i=>((P0 X i).hangar).reg) := by
  obtain ⟨a,b,c,t,u,v⟩ := Pal.receipt (plan X) _ (h:_)
  let alpha i := (X i).1
  let l i := (X i).2.1
  have ha : r.Has alpha := a.ez (Easy.listCase (f:=Prod.fst) ([]:Tally) Easy.fst)
  have p : r.Has l := a.ez (Easy.listCase (f:=Prod.snd) [] Easy.snd)
  have y : r.Has (tally ∘ altitude X) := by simpa only [Function.comp_def,altitude,recover_tally] using ha
  let P i := census D (plan X i)
  have w : Dom r.scale P := Pal.bsize (plan X) _ e
  obtain ⟨w',E⟩ := juge D r _ d y (w.mono (fun x=> Nat.le_add_right ..))
  let Q i := census D (l i)
  have q : Dom r.scale Q := w.mono fun i=> Nat.le_add_left ..
  have n := Bounds.wall d p q
  have u' := (controlFiber _ _ (fun i=>D^altitude X i) b c w').1
  have v' := (controlFiber _ _ Q b c n).1
  have m : Told r (fun i=> dust ((P0 X i).H) ((P0 X i).G) (D^altitude X i)) :=
    Told.carrier (by decide) _ u'
  have V : Told r (fun i=> dust ((P0 X i).H) ((P0 X i).G) (Q i)) :=
    Told.carrier (by decide) _ v'
  exact ⟨E.pair (b.pair (c.pair (u.shape.pair (V.append v).shape))),
    y,t,p.pair (b.pair (c.pair (t.pair ((u.append m).shape.pair v.shape))))⟩

variable {J W U : Type} [Fintype J] [DecidableEq J] [Fintype W]
local notation "θ" => Net.Motif.sigma
variable (F : Guild J W U θ) (R : Series W) (Y : I→Arise (dim J))
noncomputable section
include F R

noncomputable abbrev step (x : Arise D) : ℝ :=
  (((S0 id x).roof.W:ℕ)+(1:ℝ)) * ((D:ℝ)^θ)^((x.1).length)

end
end Haze

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Haze_Sin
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

noncomputable def icon : PathV D→Bool := fun x=> !x.1.isEmpty
noncomputable abbrev ix (i : Snow D []) : PathV D := ⟨[],i⟩
theorem lit_s (x : PathV D) :
    (icon x=false→∃ i,x=ix i) ∧ (icon x=true→∃ i,x=emboss i) := by
  obtain ⟨_|⟨a,l⟩,x⟩ := x
  · exact ⟨fun _=>⟨_,rfl⟩,fun h=> Bool.noConfusion (show false=true from h)⟩
  exact ⟨fun h=> Bool.noConfusion (show true=false from h),fun _=> ⟨⟨_,_,x⟩,rfl⟩⟩
noncomputable def engine_next : PathV D → Option (PathV D)
| ⟨[],_⟩ => Option.none
| ⟨a::l,x⟩=> some (phaseNext (D:=D) ⟨a,l,x⟩)

noncomputable def daytime : PathV D→ℝ
| ⟨[],_⟩=>1
| ⟨a::l,x⟩=> Haze.step (D:=D) ⟨a,l,x⟩
noncomputable def chargeV : PathV D→ℝ :=
  fun x => ((x.2.roof.W:ℝ)+1)*acres Motif.sigma D x.1+1
noncomputable abbrev costK (x : PathV D) := x.2.roof.region.terrain.count

theorem lexer (d : 2 ≤ D) :
    let r := gov d
    Station r (fun i : PathV D=> i.2.roof.region.terrain) :=
  season id d (Regime.self (r:=gov d)) (Dom.base _)
theorem live_t (d : 2 ≤ D) :
    Alive (gov d) costK surplus (engine D).issue := by
  let Y := gov d; let X := PathV D
  have h := lexer d
  have v : Alive Y costK surplus (fun i => i.2.cap i.2.snow) :=
    shelter _ (fun i:X=> Series.natural i.2.lanes) (fun i=> i.2.roof.region.shade) _ h
      (fun i=> by rw [Series.count_natural])
  exact Rip.alivePair (Drive.started h.1) v
theorem budge (d : 2 ≤ D) :
    Rip (gov d) costK surplus (engine D).issue (send ∘ icon) := by
  let t := gov d
  refine Rip.chain (show Rip (gov d) _ _ _ t.header from (Rip.split (live_t d)).1) ?_
  have h0 : t.Has (fun i:PathV D=>i.2.roof.reg) := Regime.self (r:=t)
  have h : t.Has fun i:PathV D=>i.1 := Regime.Has.ez h0 Easy.fst
  have v := h.ez (Easy.listCase (X:=Tally) (Y:=Bool) (f:=fun _=>true) false (Easy.const _))
  have eq : icon (D:=D)=(fun i:PathV D=> List.casesOn (motive:=fun _=>Bool) i.1 false (fun _ _=>true)) := by
    funext i; obtain ⟨_|l,x⟩ := i <;> rfl
  exact Rip.header (lexer d).1 (eq ▸ v)

end
end Haze

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Haze_Paradigm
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

noncomputable abbrev expense (K F : I→ℕ) (i:I) :=
  ((K i:ℝ)+1)*((F i+1:ℕ):ℝ)^Motif.sigma

omit e uX l -- C auto?
variable (p b : I→ Tape) (H G n w U : I→ℕ)
variable (u : r.Has (tally ∘ n)) (m : r.Has (tally ∘ H)) (ν : r.Has (tally ∘ G))
variable (s : r.Has (tally ∘ w))
variable (hp : Told r p) (hb : Told r b) (bound : ∀i a,a∈p i ++ b i→a≤base)
variable (c : ∀i,safe (n i) (width (H i) (G i)))
variable (t : ∀i,U i*(w i+1)≤C i)
noncomputable abbrev objective (i:I) := Base (p i) (b i) (Screen (H i) (G i) (Fin (n i)))
noncomputable abbrev aim (i:I) := plain (p i) (b i) (H i) (G i) (n i)
noncomputable abbrev picture_ (X : (i:I)→ objective p b H G n i→Fin (U i)→Grain (w i)) :=
  orchid (aim p b H G n) (fun i=>Series.natural (U i)) w X

end
end Haze

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earth_Half
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.lift_congr _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Earth
open Code Strip Net Net.Walsh Dusk

theorem serves (l : Tally) (u : Fin 2) :
    let v := machine logic (l,u)
    2*v.1.length+v.2.val = l.length+u.val := by
  dsimp only
  induction l generalizing u with
  | nil => rw [machine_nil]; rfl
  | cons x l ih =>
    obtain ⟨a,b,e⟩ : ∃ (a:Fin 2) (b:Tally),logic x u=(a,b) := ⟨_,_,rfl⟩
    obtain ⟨w,c,q⟩ : ∃ w c,machine logic (l,a)=(w,c) := ⟨_,_,rfl⟩
    rw [machine_cons,e]
    simp [q]
   --
    have h := ih a
    rw [q] at h; dsimp only at h
    have z : 2*b.length+a.val=1+u.val := by
      fin_cases u <;> injection e with A B
      all_goals
        change _=a at A
        change _=b at B
        rw [← A,← B]
        decide -- variables?
    omega

theorem duty (l : Tally) : (orbit l).1.length=l.length/2 ∧
    (orbit l).2.val=l.length%2 := by
  have h := serves l 0
  change 2*(orbit l).1.length+(orbit l).2.val=l.length at h
  have v := (orbit l).2.isLt
  omega

noncomputable section -- Codec Clock
theorem badge_s (l : Tally) : badge l=(((l.length/2:ℕ):Clock),⟨l.length%2,Nat.mod_lt _ (by norm_num)⟩,tally (l.length/2)) := by
  have ⟨a,b⟩ := duty l
  simp only [badge,Phase.timely,a]
  refine Prod.ext rfl (Prod.ext (Fin.ext b) ?_)
  dsimp only
  rw [← a,Code.recover_tally] -- name
variable {R : Type} [CommRing R] (c : Quarter R)
theorem squash : c.streak false * c.streak false = (-c.i)*c.half := by
  simp only [Quarter.streak,Bool.false_eq_true,ite_false, if_false]
  calc
   _ = c.half*(c.half*((1-c.i)*(1-c.i))) := by ring
   _ = c.half*(c.half*((2:R)*(-c.i))) := by
     congr 2
     linear_combination c.ii
   _ = (-c.i)*c.half := by rw [← mul_assoc c.half 2,mul_comm c.half 2,c.twice'',one_mul,mul_comm]
theorem potent (n : ℕ) : c.streak false^n =
    ((c.half^(n/2)) * (c.ph (-((n/2:ℕ):Clock)))) *(if n%2=0 then 1 else c.streak false) := by
  let h := n/2
  conv_lhs => rw [show n=2*h+n%2 by unfold h; omega,pow_add,pow_mul,pow_two,squash,mul_pow]
  have e : -(h:Clock)=(h:Clock)*(-1) := by ring
  change ((-c.i)^h*c.half^h)* _= ((c.half^h) * (c.ph (-↑h))) * _
  rw [e,← Phase.ph_pow,c.back,mul_comm ((-c.i)^h)]
  have t : n%2=0 ∨ n%2=1 := by omega
  rcases t with t|t <;> simp [t]

variable {w : ℕ}
/-- normalize transmitted C layer for variable number of simultaneous bits -/
theorem reed (l : Tally) (h : l.length/2 ≤ w+1)
    (x : Grain w) :
    lift_run (badge l,Dusk.mark x) =
      Dusk.mark ((gaunt w).streak false ^ l.length * x) := by
  rw [potent,badge_s]
  unfold lift_run turnK'
  dsimp only
  by_cases e : l.length%2=0
  · rw [ite_eq_left e,show (⟨l.length%2,_⟩:Fin 2)=0 by ext; exact e]
    simp only [bne_self_eq_false,Bool.false_eq_true,ite_false, if_false,phased]
    rw [moonlit w _ _ (by simpa using h), tally_length]
    congr 1
    ring
  have q : (⟨l.length%2,Nat.mod_lt _ (by norm_num)⟩:Fin 2) ≠ 0 := fun m=>e (congrArg Fin.val m)
  simp only [bne_iff_ne.mpr q,ite_true, if_true,show true=(!false) from rfl,shone,phased]
  rw [moonlit w _ _ (by simpa using h),tally_length,ite_eq_right e]
  congr 1
  ring

end
end Earth

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earth_Fire
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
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

noncomputable section
-- tag including n=0 case separately classified by ghost? need r.Has tag, compile for e=0 by supplying constant, can't choose based on ghost! choose `hash plus template K` or modify Trace scanner to cover n via direct wound instead of badge. Simpler derive e=0 case via case on entire i with header discipline r.Has iszero using forkTwo/Task control; or C theorem require n≥1, callers handle zero both when building schedule only for n>0; unboxed theorem for n>0.
noncomputable abbrev beam i := target (p i) (b i) (h i) (g i) (Fin (e i))
noncomputable def motto (i:I) (a : objective p b h g e i) := pin a.2.1
theorem wisdom (q : ∀ i,1≤e i) :
    wish (r:=r) (aim p b h g e) (motto p b h g e) := by
  obtain ⟨n,f⟩ : ∃ n : I→ℕ,e=fun i=> n i+1 :=
    ⟨fun i=>e i-1,funext fun i=>by specialize q i; dsimp; omega⟩
  subst e
  obtain ⟨A,B⟩ := controlFiber _ _ _ H G E
  exact glow p b h g n hp hb A (by simpa only [Nat.add_sub_cancel] using B)
omit hp hb H G E

include hp hb H G E
variable {T:I→Type} (S : (i:I)→Series (T i)) {U : I→ℕ}
variable (z : ∀ i,(S i).count*(w i+1)≤U i)
variable [Fintype J] [Fintype W] [DecidableEq J] (d : Guild J W L Motif.sigma) (R₀ : Series W)
variable (x : (i:I) → objective p b h g e i → T i → Grain (w i))
variable (m : ∀ i,e i≤w i+1)
variable (u : ∀i a,a∈p i ++ b i→a≤base)
noncomputable abbrev yard i := (aim p b h g e i).count
noncomputable abbrev lake := orchid (aim p b h g e) S w x

end
end Earth

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earth_Charge
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Earth
open Code Strip Strip.Dims Strip.Optic Loom Adic Net Net.Tensor Net.Walsh Packed Phase Haze
open Finset Matrix
variable {H K G N : ℕ} {J O U C R W : Type} [CommRing R]
variable [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U]
variable [Fintype C] [DecidableEq C] [Fintype O]
noncomputable section
theorem let_r (i : Fin K) (x : Chunk (i:ℕ) (K-i.val-1)) :
    most ((letter i).cast x)=most x.1.1 ++ [x.1.2] ++ most x.2 := by
  change most ((castN 2 _ _ _).cast ((tile 2 _ _).cast ((flag _).cast x.1,x.2)))=_
  rw [castN_most,tile_most,flag_word]

theorem step_q (i : Fin K) (x) :
    (layBit K ((letter i).cast x)) i = (pulse x).1 := by
  change (most ((letter i).cast x))[i.val]=_
  simp only [let_r, List.append_assoc]
  rw [List.getElem_append_right (by simp)]
  simp
  rfl

-- unmodified indices
theorem step_right (i j : Fin K) (v : i≠j) (x y)
    (e : (pulse x).2=(pulse y).2) :
    (layBit K ((letter i).cast x)) j = (layBit K ((letter i).cast y)) j := by
  obtain ⟨⟨hx,l⟩,m⟩ := x
  obtain ⟨⟨y,a⟩,b⟩ := y
  change (hx,m)=(y,b) at e
  rcases Prod.ext_iff.mp e with ⟨rfl,rfl⟩
  change (most ((letter i).cast _))[j.val]=(most ((letter i).cast _))[j.val]
  simp only [let_r,List.append_assoc]
  rcases lt_or_gt_of_ne (show i.val≠j.val from fun f=> v (Fin.ext f)) with w|w
  · have e (s : Fin 2) (t : j.val<(most hx ++ ([s]++most m)).length) :
        (most hx ++ ([s]++most m))[j.val]'t=
        (most m)[j.val-i.val-1]'(by have := j.isLt; rw [Adic.length]; omega) := by
      rw [List.getElem_append_right (by simp; exact w.le)]
      rw [List.getElem_append_right (by simp only [List.length_cons,List.length_nil,Adic.length]; omega)]
      simp
    rw [e,e]
  have hB : j.val<(most hx).length := by simpa using w
  rw [List.getElem_append_left hB,List.getElem_append_left hB]
theorem office (i : Fin K) (x y : Chunk i.val (K-i.val-1)) :
    (pulse x).2=(pulse y).2 ↔ ∀ j:Fin K,j≠i →
    (layBit K ((letter i).cast x)) j=(layBit K ((letter i).cast y)) j := by
  refine ⟨fun e j h=> step_right i j (Ne.symm h) x y e, ?_⟩
  intro f
  let z : Chunk i.val (K-i.val-1) := pulse.symm ((pulse x).1,(pulse y).2)
  have zp : pulse z = ((pulse x).1,(pulse y).2) := Equiv.apply_symm_apply _ _
  suffices e : (layBit K ((letter i).cast x)) = (layBit K ((letter i).cast z)) by
    rw [(letter i).cast.injective ((layBit K).injective e),zp]
  funext j
  by_cases h : j=i
  · subst j; rw [step_q,step_q,zp]
  rw [f j h]
  apply step_right i j (Ne.symm h)
  rw [zp]

-- compatibility lemma with range filtering
variable (M : Tensor.Mat B R) (t : U↪J)
omit [DecidableEq U] in
theorem parts (x y : Addr J) :
    patch M (color_r t) x y =
    (if ∀ j, j∉ Finset.univ.map t → x j=y j then mat (fun _ => M) (x ∘ t) (y ∘ t) else (0:R)) := by
  unfold patch; simp only [Tensor.app]
  classical
  let s := Finset.univ.map t
  calc
    _ = (∏ i∈ sᶜ,(if color_r t i then M else 1) (x i) (y i))*
        ∏ i∈ s,(if color_r t i then M else 1) (x i) (y i) :=
          (Finset.prod_compl_mul_prod s _).symm
    _ = _ := by
      have g (a) (v:a∈sᶜ) : (if color_r t a=true then M else 1) (x a) (y a) =
          (if x a=y a then 1 else 0) := by
        have e : color_r t a=false := by simp [color_r,show a∉ Finset.univ.map t from Finset.mem_compl.mp v]
        simp [e,Matrix.one_apply]
      rw [Finset.prod_congr rfl g, Finset.prod_map]
      have d' (u : U) :
          (fun i j=> (if color_r t (t u)=true then M else 1) i j) (x (t u)) (y (t u)) =
          M (x (t u)) (y (t u)) := by simp [color_r]
      have e : (fun i : U=> (if color_r t (t i)=true then M else 1) (x (t i)) (y (t i))) =
          (fun i : U=> M (x (t i)) (y (t i))) := funext d'
      rw [e]
      split
      next h =>
        rw [show (∏ j∈ sᶜ, if x j=y j then (1:R) else 0)=1 by
          apply Finset.prod_eq_one; intro j h'
          exact ite_eq_left (h _ (Finset.mem_compl.mp h'))]
        rw [one_mul]; rfl
      next h =>
        obtain ⟨j,e⟩ := not_forall.mp h
        rw [Classical.not_imp] at e
        rw [Finset.prod_eq_zero (Finset.mem_compl.mpr e.1) (ite_eq_right e.2),zero_mul]

-- relationship between parent and sub
variable {M} {U0 C0 : Type} [Fintype C0] [DecidableEq C0] -- parent lens with addresses Addr J
variable (A : Lens O (Addr J) C0) (D : Lens O (Addr U) C)
structure Expose (A : Lens O (Addr J) C0) (D : Lens O (Addr U) C) (t : U↪J) : Prop where
  land i : (D i).1=(A i).1 ∘ t
  keep x y : (D x).2=(D y).2 ↔ (A x).2=(A y).2 ∧ ∀ j,j∉Finset.univ.map t → (A x).1 j=(A y).1 j

theorem stretch (e : Expose A D t) (M : Tensor.Mat B R) :
    operate D (mat (fun _=>M)) = operate A (patch M (color_r t)) := by
  classical
  unfold operate
  rw [← Phase.align,← Phase.align]
  suffices v : (Phase.grid D (mat (fun _=>M))) = Phase.grid A (patch M (color_r t)) by rw [v]
  ext i j
  simp only [Phase.grid,Matrix.of_apply,parts,e.land]
  by_cases h : (A i).2=(A j).2 <;> simp [h,e.keep]

end
end Earth

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earth_Stamp
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Earth
open Code Loom Strip Strip.Dims Net Net.Tensor Net.Walsh Phase Packed Haze Dusk Adic
open Matrix Finset
noncomputable section

variable {P V:Tape} {K N:ℕ}
noncomputable def spray (j : Fin K) (n : ℕ) := (connector P V n j).cast.symm.trans (target ..)
noncomputable def route (j : Fin K) (N) : Fin N ↪ Duo N K := ⟨fun i=>(i,j), fun _ _ h=>Prod.ext_iff.mp h |>.1⟩
theorem exposed (j : Fin K) :
    Expose (file P V K N) (spray (P:=P) (V:=V) j N) (route j N) := by
  let u := connector P V N j
  let n := K-j.val-1
  let f := file P V K N
  let a := spray (P:=P) (V:=V) j N
  let q := route j N
  have e x : a (u.cast x) = target P V _ _ (Fin N) x := by
    change target _ _ _ _ _ (u.cast.symm (u.cast x)) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨fun i=>?_,fun i l=>?_⟩
  · obtain ⟨i,rfl⟩ := u.cast.surjective i
    change (a _).1=_
    rw [e,contract]
    funext k
    exact (step_q j _).symm
  have sw (u v) : (u,v)∉ Finset.univ.map q ↔ v≠j := by
    simp [q,route,Prod.ext_iff,eq_comm]; aesop
  obtain ⟨i,rfl⟩ := u.cast.surjective i
  obtain ⟨l,rfl⟩ := u.cast.surjective l
  change (a _).2=(a _).2 ↔ _ ∧ _
  rw [e,e,contract,contract]
  obtain ⟨i,x,l_i⟩ := i
  obtain ⟨p,y,l_j⟩ := l
  change (i,(fun i=> (pulse (x i)).2),l_i)=(p,(fun i=>(pulse (y i)).2),l_j) ↔
    (i,l_i)=(p,l_j) ∧ ∀ t,t∉Finset.univ.map q→_
  simp only [Prod.ext_iff]
  constructor
  · rintro ⟨f,g,h⟩
    refine ⟨⟨f,h⟩,?_⟩
    rintro ⟨z,w⟩ q
    exact (office j (x z) (y z)).1 (congrFun g z) w ((sw _ _).1 q)
  rintro ⟨⟨f,h⟩,g⟩
  refine ⟨f,funext fun z=> (office j (x z) (y z)).2 fun q m=>g (z,q) ((sw _ _).2 m), h⟩

variable {R : Type} [CommRing R] (M : Tensor.Mat B R)

theorem occupied (i : Fin K) (v : Duo N K) :
    color_r (route i N) v=true ↔ v.2=i := by
  cases v
  simp [color_r,route,Prod.ext_iff,eq_comm]; aesop

noncomputable abbrev playK (j : Fin K) :=
  Strip.Optic.operate (spray (P:=P) (V:=V) j N) (mat (fun (_:Fin N)=>M))

theorem patch_t (X : Finset (Fin K)) (i : Fin K) (h : i∉X)
    (x : fieldK P V K N→R) :
    combos (P:=P) (V:=V) (N:=N) M (Insert.insert i X) x = combos M X (playK M i x) := by
  rw [playK,stretch (route i N) _ _ (exposed i) M,combos,combos,Strip.Optic.dot]
  congr 2
  unfold patch
  rw [Tensor.multiply]
  apply congrArg Tensor.mat
  funext j
  simp only [occupied i j,decide_eq_true_eq,Finset.mem_insert]
  by_cases e : j.2=i <;> simp [e,h]

end
end Earth

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Pacing
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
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
structure Scope (n : I→ℕ) (B : I→Type) where
  whereNow : I
  tick : ℕ
  limit : tick ≤ n whereNow
  value : B whereNow
noncomputable abbrev where_ : Scope n B→ I := Scope.whereNow
noncomputable def permit : Scope n B→Tree :=
  fun x=>Tree.fork (r.header x.whereNow) (send (tally x.tick))

include h
noncomputable def rev (h : r.Has (tally ∘ n)) : Regime (Scope n B) where
  scale := r.scale ∘ where_ n
  header := permit n (r:=r)
  gauge := by
    let W := Scope n B
    let A (i:W) := (send (tally (n i.whereNow))).count
    have z : Dom (r.scale ∘ where_ n) A := (Regime.Small.extent (r:=r) (k:= send ∘ tally ∘ n) h).map (where_ n)
    dsimp only [permit, Tree.count]
    refine (((r.gauge.map (where_ n)).add (z.mono (b:=fun i:W=> (send (tally i.tick)).count) ?_)).add (Dom.const _ 1))
    intro i
    change size (tally _)≤ size (tally _)
    rw [size_tally,size_tally,tally_length,tally_length]; have := i.limit; omega
-- `include h` affects def? def doesn't see proof param => add explicit h to def since uses inside proof
omit h

noncomputable abbrev Hi (n : I→ℕ) (B : I→Type) := {x : Scope n B // 0<x.tick}
noncomputable abbrev hot (t : Hi n B) := t.val
noncomputable abbrev stepR (h : r.Has (tally ∘ n)) :=
  ((rev n (B:=B) h).pull (@Subtype.val _ (fun x : Scope n B=>0<x.tick)))

noncomputable def focus (t : Hi n B) : Fin (n t.val.whereNow) :=
  ⟨t.val.tick-1,by have := t.val.limit; have := t.property; omega⟩
noncomputable def advance (t : Hi n B) : Scope n B :=
  ⟨t.val.whereNow, t.val.tick-1,(Nat.sub_le ..).trans t.val.limit,g _ (focus n t) t.val.value⟩
noncomputable def land : Scope n B → Option (Scope n B) :=
  fun x=> if h : 0<x.tick then some (advance n g ⟨x,h⟩) else Option.none
noncomputable def iter : (x:Scope n B) → B x.whereNow
| x =>
  if h : 0<x.tick then iter (advance n g ⟨x,h⟩) else x.value
termination_by x=> x.tick
decreasing_by change x.tick-1<x.tick; omega

include h

theorem tick_ :
    (rev n (B:=B) h).Has fun i=> tally i.tick := by
  refine ⟨fun i=>(r.header i.whereNow).count,r.gauge.map (where_ n),Task.dropLeft _ _⟩

noncomputable abbrev scLeaf := fun x:Scope n B=> e x.whereNow x.value
noncomputable abbrev HiLib (h : r.Has (tally ∘ n)) :=
  let R := stepR (B:=B) n h
  let K (t : Hi n B) := t.val.whereNow
  Breeze (f ∘ K) R (M ∘ K) (L ∘ K)
    (together R.header (scLeaf n e ∘ hot n))
    (fun i=> scLeaf n e (advance n g i))

variable (a : ∀i,1 ≤ M i) (d : ∀ i,1≤f i)

noncomputable abbrev States (B:I→Type) := Sigma B
noncomputable abbrev start (x:States B) : Scope n B := ⟨x.1,n x.1,le_rfl,x.2⟩

variable (z : Alive (r.pull (Sigma.fst (β:=B))) (M ∘ Sigma.fst) (L ∘ Sigma.fst)
      (fun i:States B=> e i.1 i.2))
include a d z
theorem cyclone (c : HiLib n f e g h (M:=M) (L:=L)) :
    let E i := f i*((n i:ℝ)+1)
    Breeze (E ∘ Sigma.fst)
      (r.pull (Sigma.fst (β:=B))) (M ∘ Sigma.fst) (L ∘ Sigma.fst)
      (together (r.header ∘ Sigma.fst) (fun i:States B=> e i.1 i.2))
      (fun i:States B=> e i.1 (iter n g (start n i))) := by
  let D := Scope n B
  let R := rev n (B:=B) h
  let A := scLeaf n e
  let W (x:D) := together R.header A x
  let Z := fun i:D=> e i.whereNow (iter n g i)
  let M₀ := M ∘ where_ (B:=B) n; let L₀ := L ∘ where_ (B:=B) n
  let f₀ := f ∘ where_ (B:=B) n
  let f₁ i := f₀ i*((i.tick:ℝ)+1)
  have v : Alive R M₀ L₀ A := z.pull (fun i:D=> (show States B from ⟨i.whereNow,i.value⟩))
  have nz := fun i:D=> a i.whereNow
  have κ := Drive.started (l:=L₀) (r:=R) nz
  have Y : Alive R M₀ L₀ W := Rip.alivePair κ v
  have ts := tick_ n (B:=B) h
  let bb (x:D) : Bool := !(tally x.tick).isEmpty
  have eB : ∀ x:D, bb x=true ↔ 0<x.tick := by
    intro x; unfold bb tally; cases x.tick <;> simp [List.replicate_succ]
  have p : Rip R M₀ L₀ W (send ∘ bb) :=
    (Rip.split Y).1.chain (Rip.header nz
      (show R.Has bb from ts.ez (show Easy (fun x:Tally=> !x.isEmpty) from ?_)))
  · let Stop := {x : D // bb x=false}
    let step := hot (n:=n) (B:=B)
    let stop := (fun i:Stop=>i.val)
    have goals (x:D) : (bb x=false→∃ y:Stop,x=stop y) ∧ (bb x=true→∃ y:Hi n B,x=step y) :=
      ⟨fun h=>⟨⟨x,h⟩,rfl⟩,fun h=>⟨⟨x,(eB _).mp h⟩,rfl⟩⟩
    have Lo (i:Stop) : ¬ (0 < i.val.tick) := fun u=> (Bool.noConfusion ((i.property.symm.trans ((eB _).mpr u)):false=true))
    have lo : Breeze (f₀ ∘ stop) (R.pull stop) (M₀ ∘ stop) (L₀ ∘ stop) (W ∘ stop)
        (Z ∘ stop) := by
      refine Breeze.launch ?_ ?_; swap; exact fun i=> d (where_ n i.val)
      suffices m : Z ∘ stop=A ∘ stop by rw [m]; exact (Rip.split Y).2.pull stop
      funext i
      change e _ (iter _ _ _)=_
      rw [iter]
      dsimp only [advance]
      rw [dite_eq_right (Lo i)]
      rfl
    have hi : Breeze (f₀ ∘ step) (R.pull step) (M₀ ∘ step) (L₀ ∘ step) (W ∘ step)
        (W ∘ advance n g) := by
      let R₀ := R.pull step
      let M₁ := M₀ ∘ step; let L₁ := L₀ ∘ step
      have q := (Rip.split (Y.pull step)).1
      let H := tally ∘ Scope.tick (n:=n) (B:=B) ∘ step
      let Q (x:Hi n B) := r.header (step x).whereNow
      change Rip R₀ M₁ L₁ (W ∘ step) (together Q (send ∘ H)) at q
      have a := (Rip.split q.idle).2
      have u : Easy (fun i : Tally=> i.tail) :=
        show Easy List.tail from (by
          have r := (easy_cut ((Easy.const [()]).pair (easy_id (X:=Tally)))).sndCompose
          have eq : (fun x:Tally => (cutLists ([()],x)).2)=List.tail := by funext x; cases x <;> rfl
          simpa only [eq] using r)
      have j := q.chain ((Rip.split q.idle).1.twice (Loom.Fatigue.act (x:=H) a _ u))
      have w (x:ℕ) : (tally x).tail=tally (x-1) := by cases x <;> simp [tally,List.replicate_succ]
      unfold H at j
      simp only [Function.comp_def,w] at j
      exact (Breeze.launch j (fun i=>d (step i).whereNow)).pair c
    have q : Breeze f₁ R M₀ L₀ W Z :=
      spin bb p (land n g) stop step goals (fun x=> by unfold land stop; rw [dite_eq_right (Lo x)])
        (advance n g) (fun i=> by unfold land step hot; rw [dite_eq_left i.2]) lo hi
        (fun i x h=> by
          unfold land at h
          split at h
          · rename_i hi; injection h with h; subst x
            unfold Z
            conv_rhs => arg 2; rw [iter]
            dsimp only [advance]
            rw [dite_eq_left hi]
          contradiction)
        (fun i=> by unfold f₁ f₀; dsimp; have := d (where_ n (B:=B) i); positivity)
        (fun i _=> le_mul_of_one_le_right (le_trans (by norm_num) (d _)) (by simp))
        (fun i j he=> by
          unfold land at he; split at he
          next u =>
            injection he with e; subst j
            refine ⟨?_,le_rfl,le_rfl,le_rfl⟩
            change f₀ i*((i.tick:ℝ)+1)≥ f₀ i+ f₀ i*((↑(i.tick-1):ℝ)+1)
            push_cast [Nat.cast_sub u]; ring_nf; exact le_rfl --
          contradiction)
    have a' := q.along_cast (start n)
    let f (i:States B) := f₁ (start n i)
    let K := r.pull (Sigma.fst : States B→I)
    have t : K.Has (fun i=> tally (n i.1)) := Task.BT.map h (Sigma.fst : States B → I)
    let V : Alive K (M ∘ Sigma.fst) (L ∘ Sigma.fst) _ := Drive.started (fun i=> a i.1)
    let n := V.twice (Rip.header (fun i : States B=>a i.1 : ∀ (i:States B),1≤(M ∘ Sigma.fst) i) t)
    exact (Breeze.launch (n.left z) a'.1).next (show Breeze _ K _ _ _ _ from ⟨a'.1,a'.2⟩)
  have v := Easy.listCase (X:=Unit) (f:=fun _=>true) false (Easy.const _)
  have y : (fun l : Tally=> !l.isEmpty) = fun x=> List.casesOn (motive:=fun _=>Bool) x false (fun _ _=>true) := by
    funext l; cases l <;> rfl
  rw [y]; exact v
end Strip.Dial

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earth_Sea
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.lift_congr _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ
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

noncomputable abbrev F i := fieldK (p i) (v i) (K i) (n i)
noncomputable abbrev F₀ i := rangeK (p i) (v i) (K i) (n i)

noncomputable abbrev V i := F p v K n i→T i→Grain (w i)
noncomputable abbrev loc i := (F₀ p v K n i).count

noncomputable section
noncomputable abbrev request (i:I) (x : V (T:=T) p v K n w i) := stripe (F₀ p v K n i)
  (fun a=> Loom.strip (s i) (Dusk.mark ∘ x a))

noncomputable def specM (normal : Bool) (w : ℕ) : Net.Tensor.Mat B (Grain w) :=
  if normal then Fb (gaunt w) else Net.Walsh.F
noncomputable def instruction (normal : Bool) (i:I) (j : Fin (K i)) (x : V (T:=T) p v K n w i) : V (T:=T) p v K n w i :=
  runOn (playK (specM normal _) j) x

noncomputable abbrev VHi := Dial.Hi K (V p v K n w (T:=T))

variable (normal : Bool)
include hp hv bound H e y q f m d R a

omit hp hv bound H e y q f m d R a
variable {K n w}
noncomputable def spent {k : ℕ} (q : ℕ) : Finset (Fin k) := Finset.univ.filter (fun i=> i.val<q)
theorem spent_r {k : ℕ} (i : Fin k) (q) : i∈ spent q ↔ i.val<q := by simp [spent]
theorem under {k q : ℕ} (c : 0<q) (a : q≤k) :
    let i : Fin k := ⟨q-1,by omega⟩
    spent q=Insert.insert i (spent (q-1)) ∧ i∉spent (q-1) := by
  constructor
  · ext j
    simp only [Finset.mem_insert,spent_r,Fin.ext_iff]
    omega
  simp only [spent_r]; exact lt_irrefl _

theorem water (x : Strip.Dial.Scope K (V (T:=T) p v K n w)) :
    let i := x.whereNow
    let C := specM normal (w i)
    let t := Strip.Dial.iter K (instruction p v K n w (T:=T) normal) x
    t = runOn (combos (N:=n i) C (spent (k:=K i) x.tick)) x.value := by
  erw [Strip.Dial.iter.eq_def]
  dsimp only [Dial.advance]
  split
  · next a =>
    let y : Dial.Hi K _ := ⟨x,a⟩
    have b := water (Dial.advance K (instruction p v K n w (T:=T) normal) y)
    dsimp only [Dial.advance] at b
    rw [b]
    let i := x.whereNow
    let c := K i
    let Z : Fin c := focus K y
    obtain ⟨t,f⟩ := under (q:=x.tick) a x.limit
    rw [t]
    funext j w'
    change combos _ (spent (x.tick-1)) (playK _ Z (fun j=> x.value j w')) j = _
    unfold runOn
    exact congrFun (patch_t (specM normal (w i)) _ Z f (fun i=> x.value i w')).symm j
  · next a =>
    have t : x.tick=0 := by omega
    rw [t, show spent (k:=K x.whereNow) 0 = ∅ by ext i; simp [spent_r]]
    rw [combos_nil]
    rfl
termination_by x.tick
decreasing_by change x.tick-1<x.tick; omega

variable (K n w)
include hp hv bound H e y q f m d R a
noncomputable abbrev feeK i := expense K n i*((K i:ℝ)+1)

end
end Earth

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earth_Bolt
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Earth
open Code Loom Strip Strip.Dims Strip.Optic Adic Net Net.Tensor Net.Walsh Phase Packed Haze
open Matrix Finset
noncomputable section

variable {K n m : ℕ} {P T : Tape}
theorem installs {A B:Type} {a : Series A} {b : Series B} (e:Adopt a b) (x:Fin n→A) :
    (equate e n).cast x=e.cast ∘ x := by
  induction n with
  | zero=> ext i; exact i.elim0
  | succ n ih =>
    change Loom.join (_, (equate e n).cast _)=_
    rw [ih]
    funext i; refine Fin.cases ?_ (fun i=>?_) i
    · rfl
    exact tail_j ..
theorem after (x : Fin n → Block 2 K) (i : Fin n) (j : Fin K) :
    (layBit _ ((atoms n K).cast x)) (finProdFinEquiv (i,j))=(layBit _ (x i)) j := by
  change layBit _ ((bolt (n*K)).cast ((sheet (Series.natural 2) K n).cast ((equate _ _).cast _))) _ = _
  have h1 : (layBit (n*K) ((bolt (n*K)).cast ((sheet (Series.natural 2) K n).cast
      ((equate (bolt K).back n).cast x)))) (finProdFinEquiv (i,j)) =
      ((sheet (Series.natural 2) K n).cast ((equate (bolt K).back n).cast x)) (finProdFinEquiv (i,j)) :=
    congrFun (lightning _) _
  have h2 : ((sheet (Series.natural 2) K n).cast ((equate (bolt K).back n).cast x))
      (finProdFinEquiv (i,j)) = ((equate (bolt K).back n).cast x) i j :=
    sheet_no (Series.natural 2) _ i j
  have h3 : ((equate (bolt K).back n).cast x) i j = (layBit K (x i)) j := by
    rw [installs]
    obtain ⟨t,g⟩ := (bolt K).cast.surjective (x i)
    change ((bolt K).cast.symm (x i) j : Fin 2) = _
    rw [← g, Equiv.symm_apply_apply]
    exact (congrFun (lightning t) j).symm
  exact h1.trans (h2.trans h3)

-- correspondence of Mat opera
variable {O J C R Z : Type} [CommRing R] [Fintype O] [Fintype C]
variable [DecidableEq O] [DecidableEq C]
variable (M : Tensor.Mat B R)

noncomputable def locker (P T:Tape) (N : ℕ) : Lens (Base P T (Block 2 N)) (Addr (Fin N)) (Pin P × Pin T) where
  toFun x := (layBit _ x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,(layBit _).symm x.1,x.2.2)
  left_inv x := by simp
  right_inv x := by simp
noncomputable def bulk (P T:Tape) (K n : ℕ) :
    Adopt (rangeK P T K n) (comfort P T (n*K)) :=
  (Adopt.same _).split ((atoms n K).split (Adopt.same _))
theorem handover (x : Base P T (Block 2 (n*K)) → R) :
    let q := bulk P T K n
    operate (locker P T _) (mat (fun _=>M)) x ∘ q.cast =
      operate (file P T K n) (mat (fun _=>M)) (x ∘ q.cast) := by
  dsimp only
  let b := bulk P T K n
  let f := file P T K n
  let l := locker P T (n*K)
  let z : Duo n K≃Fin (n*K) := finProdFinEquiv
  let e : Addr (Fin (n*K)) ≃ Addr (Duo n K) := fromOrder z B
  have g i j : (l (b.cast i)).1 (z j) = (f i).1 j := after i.2.1 j.1 j.2
  have u i : l (b.cast i)=(e.symm (f i).1,(f i).2) := by
    refine Prod.ext (funext fun j=>?_) rfl
    obtain ⟨j,rfl⟩ := z.surjective j
    rw [g]
    change _=(f i).1 (z.symm (z _))
    rw [Equiv.symm_apply_apply]
  have d (i w : Addr (Duo n K)) : mat (fun (_:Fin (n*K))=>M) (e.symm i) (e.symm w)= mat (fun (_:Duo n K)=>M) i w := by
    simp only [Tensor.app]
    let h t := M (e.symm i t) (e.symm w t)
    change ∏ i,h i=_
    rw [← z.prod_comp h]
    unfold h e
    change (∏ t,M (i (z.symm (z t))) (w (z.symm (z t))))=_
    simp
  funext y
  let p := fun i: Addr (Fin (n*K)) => mat (fun _=>M) (l (b.cast y)).1 i*x (l.symm (i,(l (b.cast y)).2))
  change ∑ i,p i=∑ i, (mat (fun _=>M) (f y).1 i)*x (b.cast (f.symm (i,(f y).2)))
  rw [← e.symm.sum_comp p]
  apply Finset.sum_congr rfl
  intro a _
  unfold p
  rw [u]; dsimp only; rw [d] -- rw d
  congr 2
  apply l.injective
  rw [Equiv.apply_symm_apply,u,Equiv.apply_symm_apply]

end
end Earth

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Choice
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
noncomputable abbrev paint (f : Fin L→Fin L) := List.ofFn fun i=> tally (f i).val -- parser??

-- selected distance
noncomputable def countK (x : Fin L) : ℕ := (scene (paint p,tally x.val)).2.length

noncomputable abbrev flood (c : Bool) :=
  bif c then iron p (countK p) else ice p (countK p)
end Curtain

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earth_Splint
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Earth
open Code Loom Strip Strip.Optic Strip.Dims Adic Net Net.Tensor Net.Walsh Phase Packed Haze
open Finset Matrix
noncomputable section
variable {p t : Tape} {m n : ℕ}
theorem lightning_b (x : Block 2 m) (y : Block 2 n) :
    let f := layBit _ ((splint m n).cast (x,y)) ∘ rod m n
    f = Sum.elim (layBit _ x) (layBit _ y) := by
  obtain ⟨a,rfl⟩ := (bolt m).cast.surjective x
  obtain ⟨b,rfl⟩ := (bolt n).cast.surjective y
  dsimp only
  change layBit _ ((bolt _).cast ((Loom.spire (Series.natural 2) n m).cast
    ((bolt m).cast.symm ((bolt m).cast a),(bolt n).cast.symm ((bolt n).cast b)))) ∘ _ = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  funext i
  rcases i with i|i
  · have h1 : (layBit (m+n) ((bolt (m+n)).cast
        ((Loom.spire (Series.natural 2) n m).cast (a,b)))) (Fin.castAdd n i) =
        ((Loom.spire (Series.natural 2) n m).cast (a,b)) (Fin.castAdd n i) :=
      congrFun (lightning _) _
    have h2 : ((Loom.spire (Series.natural 2) n m).cast (a,b)) (Fin.castAdd n i) = a i :=
      (spire_n (Series.natural 2) a b).1 i
    have h3 : a i = (layBit m ((bolt m).cast a)) i := (congrFun (lightning a) i).symm
    exact h1.trans (h2.trans h3)
  · have h1 : (layBit (m+n) ((bolt (m+n)).cast
        ((Loom.spire (Series.natural 2) n m).cast (a,b)))) (Fin.natAdd m i) =
        ((Loom.spire (Series.natural 2) n m).cast (a,b)) (Fin.natAdd m i) :=
      congrFun (lightning _) _
    have h2 : ((Loom.spire (Series.natural 2) n m).cast (a,b)) (Fin.natAdd m i) = b i :=
      (spire_n (Series.natural 2) a b).2 i
    have h3 : b i = (layBit n ((bolt n).cast b)) i := (congrFun (lightning b) i).symm
    exact h1.trans (h2.trans h3)

noncomputable abbrev medicine p t n m := Base p t (Block 2 n × Block 2 m)
noncomputable abbrev forms p t n m := Phase.order p t ((line 2 n).cart (line 2 m))
noncomputable def heal (p t n m) : Adopt (forms p t n m) (comfort p t (n+m)) :=
  ((Adopt.same _).split ((splint _ _).split (Adopt.same _)))
noncomputable def fixA (p t n m) :
    Adopt (forms p t n m) (comfort p (Adic.field 2 m++t) n) :=
  (Adopt.same _).split ((Adopt.rotate (line 2 n) (line 2 m) (layout t)).thenDo
    ((Adopt.same _).split (Loom.unite _ _)))
noncomputable def fixB (p t n m) :
    Adopt (forms p t n m) (comfort (p++Adic.field 2 n) t m) :=
  let s := line 2 m; let v := layout t
  (((Adopt.same _).split (Adopt.rotate (line 2 n) s v)).thenDo (Adopt.rotate (layout p) _ (s.cart v)).back).thenDo ((Loom.unite _ _).split (Adopt.same _))

noncomputable def pairing (x : Addr (Fin n) × Addr (Fin m)) : Addr (Fin (n+m)) :=
  Sum.elim x.1 x.2 ∘ (rod n m).symm
theorem pair_l (x : Addr (Fin n)×Addr (Fin m)) (i : Fin n) :
    pairing x (rod n m (.inl i)) = x.1 i := by simp [pairing]
theorem pair_r (x : Addr (Fin n)×Addr (Fin m)) (i : Fin m) :
    pairing x (rod n m (.inr i)) = x.2 i := by simp [pairing]
noncomputable def dualKey : Addr (Fin n) × Addr (Fin m) ≃ Addr (Fin (n+m)) where
  toFun := pairing
  invFun x := (fun i=> x (rod n m (.inl i)),fun i=>x (rod n m (.inr i)))
  left_inv x := by exact Prod.ext (funext (pair_l x)) (funext (pair_r x))
  right_inv x := by
    funext i; obtain ⟨i,rfl⟩ := (rod n m).surjective i
    rcases i with i|i
    · exact pair_l ..
    exact pair_r ..
theorem choice1 (a : Addr (Fin n)) (b : Addr (Fin m)) :
    (layBit _).symm (pairing (a,b)) = (splint _ _).cast ((layBit _).symm a,(layBit _).symm b) := by
  apply (layBit _).injective
  rw [Equiv.apply_symm_apply]
  let x := (layBit _).symm a; let y := (layBit _).symm b
  have z := lightning_b x y
  change _ ∘ _ = Sum.elim ((layBit _) ((layBit _).symm a)) ((layBit _) ((layBit _).symm b)) at z
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at z
  funext i
  obtain ⟨j,rfl⟩ := (rod n m).surjective i
  cases j with
  | inl i => rw [pair_l]; exact (congrFun z (.inl i)).symm
  | inr i => rw [pair_r]; exact (congrFun z (.inr i)).symm

variable {R:Type} [CommRing R] (M : Tensor.Mat B R)
theorem pairMat (x y : Addr (Fin n) × Addr (Fin m)) :
    mat (fun _ => M) (pairing x) (pairing y) =
    mat (fun _=> M) x.1 y.1 * mat (fun _=> M) x.2 y.2 := by
  simp only [Tensor.app]
  rw [← (rod n m).prod_comp (fun i=> M (pairing x i) (pairing y i)),
    Fintype.prod_sum_type]
  simp only [pair_l,pair_r]

noncomputable abbrev allMat (n:ℕ) := mat (fun (_:Fin n)=> M)
noncomputable def doseA (x : medicine p t n m → R) : medicine p t n m → R :=
  fun i=> (Strip.Optic.operate (locker p (Adic.field 2 m++t) n) (allMat M n)
    (x ∘ (fixA ..).cast.symm)) ((fixA ..).cast i)
noncomputable def doseB (x : medicine p t n m → R) : medicine p t n m → R :=
  fun i=> (Strip.Optic.operate (locker (p++Adic.field 2 n) t m) (allMat M m)
    (x ∘ (fixB ..).cast.symm)) ((fixB ..).cast i)
noncomputable abbrev tablet {p t n m} (x : medicine p t n m) : Addr (Fin n) × Addr (Fin m) :=
  (layBit _ x.2.1.1,layBit _ x.2.1.2)

theorem medication (x : Base p t (Block 2 (n+m)) → R) (i : medicine p t n m) :
    operate (locker p t _) (allMat M _) x ((heal ..).cast i) =
      doseB M (doseA M (x ∘ (heal ..).cast)) i := by
  let u : Addr (Fin n) × Addr (Fin m) := tablet i
  let a : Fin (n+m)→ B := pairing u
  have eq₀ : let v := locker p t (n+m) ((heal ..).cast i)
             v.1=a := by
    change layBit _ ((splint ..).cast _) = _
    apply (layBit _).symm.injective
    rw [Equiv.symm_apply_apply]
    erw [choice1 (u.1) (u.2)]
    unfold u tablet; rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  let h := heal p t n m
  let f j := allMat M _ a j * x ((locker p t _).symm (j,(i.1,i.2.2)))
  let T (j : Addr (Fin n)) (k : Addr (Fin m)) := x (h.cast (i.1,((layBit _).symm j,(layBit _).symm k),i.2.2))
  have s (x : medicine p t n m → R) (i) : doseA M x i =
      ∑ j,allMat M n (tablet i).1 j * x (i.1,((layBit _).symm j,i.2.1.2),i.2.2) := by
    change ∑ j, allMat M _ _ j*x ((fixA ..).cast.symm ((fixA ..).cast (i.1,((layBit _).symm j,i.2.1.2),i.2.2)))=_
    simp only [Equiv.symm_apply_apply]
    rfl
  have r (x : medicine p t n m → R) (i) : doseB M x i =
      ∑ j,allMat M m (tablet i).2 j * x (i.1,(i.2.1.1,(layBit _).symm j),i.2.2) := by
    change ∑ j, allMat M _ _ j*x ((fixB ..).cast.symm ((fixB ..).cast (i.1,(i.2.1.1,(layBit _).symm j),i.2.2)))=_
    simp only [Equiv.symm_apply_apply]; rfl
  rw [r]; simp_rw [s]
  let v := (locker p t _) ((heal p t n m).cast i)
  change ∑ j,allMat M _ v.1 j * x ((locker p t _).symm (j,(i.1,i.2.2))) =
    ∑ j, allMat M _ u.2 j * (∑ k, allMat M _ u.1 k*T k j)
  erw [eq₀]
  rw [← (dualKey (m:=m) (n:=n)).sum_comp f,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change allMat M _ (pairing u) (pairing (k,j)) *
    x (i.1,(layBit _).symm (pairing (k,j)),i.2.2) = _
  rw [show allMat M _ _ (pairing (k,j)) = _ from pairMat M u (k,j), choice1,
    show T k j = x (i.1,(splint _ _).cast ((layBit _).symm k,(layBit _).symm j),i.2.2) from rfl]
  simp <;> ring

end
end Earth

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earth_Climate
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
noncomputable abbrev block_s (i:I) := Base (p i) (v i) (Block 2 (m i))
noncomputable abbrev smooth (x : (i:I)→block_s p v m i → T i→Grain (w i)) :=
  orchid (spec p v m) s w x
noncomputable abbrev spring (normal : Bool) (x : (i:I)→block_s p v m i → T i→Grain (w i)) :=
  fun i=> runOn (operate (locker (p i) (v i) (m i)) (allMat (specM normal (w i)) (m i))) (x i)
noncomputable abbrev temp (i:I) := e i*K i
variable (normal : Bool)
include d R hp hv guard H n y l t f h

omit h d R hp hv guard H n y l t f
theorem kick (k : ℕ) : safe 1 k := by simp [Phase.safe]
end
end Earth

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Scanner
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Curtain
open Strip Code Packed Loom Adic Earth Phase Net Net.Walsh Strip.Dims
variable {L S U : ℕ}
noncomputable abbrev Attach (L S U : ℕ) := Pin (Fin L) (Fin S) (Fin U)
noncomputable def report (a : Attach L S U) : Report :=
  (List.ofFn (fun i=> tally (a (Sum.inl i)).val),
   List.ofFn (fun i => (tally (a (Sum.inr (i,0))).val,tally (a (Sum.inr (i,1))).val)))

noncomputable section

-- correctness
theorem peek0 (x : Block 2 L) (i : Fin L) :
    skim (most x,tally i.val)=(layBit L x) i := by
  unfold skim
  -- lemma list
  have q : ∀ (l:Raw 2) (n:ℕ) (h:n < l.length), (l.drop n).headD 0 = l[n] := by
    intro l; induction l with
    | nil=> simp
    | cons a l ih=> intro n h; cases n with
      | zero=> rfl
      | succ n=> exact ih n (by simpa using h)
  change ((most x).drop (tally i.val).length).headD 0=(most x)[i.val]'_
  rw [tally_length,q (most x) i (by simp)]
theorem sent (a : Attach L S U) (x : Block 2 L) :
    space (most x,report a)=Pin.q a (layBit L x) := by
  simp only [space,count4,stripes,report,List.map_ofFn,Function.comp_def,List.sum_append,Pin.q,
    Pin.dx,Pin.lo,Pin.hi,Pin.mate,Pin.alone,take1,take2,hitch,peek0]
  rw [List.sum_ofFn,List.sum_ofFn]
  rfl
end

noncomputable section
-- exported Trace exposing the most bits of any middle field at Regime cost
variable {I X Y : Type} [Codec X] [Codec Y] {r : Regime I} {A:I→Type} {s:(i:I)→Series (A i)}
theorem aims (v : (i:I)→A i→X) (h : Strip.Trace r s (fun _i a => send (v _i a)))
    (f : X→Y) (g : Poly f) : Strip.Trace r s (fun i a=>send (f (v i a))) :=
  h.tune (Regime.Has.thenDo (r:=onboard r (fun i a => send (v i a)) h.meter)
    (onboard_hat (r:=r) (fun i a => send (v i a)) h.meter : Regime.Has _ (fun i : Sigma A=> v i.1 i.2)) g)
variable (L f u : I→ℕ) (Q : (i:I)→Attach (L i) (f i) (u i))
variable (H : r.Has (tally ∘ L))
include H

theorem issues :
    Strip.Trace r (fun i=> line 2 (L i)) (fun _ a=> send (least a)) := by
  obtain ⟨C,E⟩ : ∃ C:ℕ,∀ a:Fin 2,size a+1 ≤ C :=
      ⟨∑ a:Fin 2,(size a+1),fun a => Finset.single_le_sum (f:=fun a:Fin 2 => size a+1) (fun _ _=>Nat.zero_le _) (Finset.mem_univ a)⟩
  have hd : Dom r.scale L := (Regime.Small.extent (k:=fun x => send (tally (L x))) (r:=r) H).mono
    (fun x => by change _ ≤ size (tally _); rw [size_tally,tally_length]; omega)
  let T := fun x:I=>Block 2 (L x)
  refine ⟨Adic.terminal (p:=2) (by decide) _ H, ((Dom.const _ C).mul (hd.map (Sigma.fst:Sigma T→I)) |>.add (Dom.const _ 1)).mono ?_,
    Adic.marked (p:=2) (by decide) L H (fun x => (lineSize ..).ge)⟩
  intro x; change size _ ≤ C*_+1; simpa only [length'] using raw_size 2 C E (least x.2)

variable (D : r.Has (fun i=> report (Q i)))
include D
theorem signals :
    wish (r:=r) (fun i=>line 2 (L i)) (fun i a=> Pin.q (Q i) (layBit _ a)) := by
  let T := fun x:I=> Block 2 (L x)
  have v : Strip.Trace r (fun i=>line 2 (L i)) (fun i v=>send (most v)) := by
    have u := issues L H
    have t := aims (fun i (v:T i)=> least v) u List.reverse Easy.reverse.poly
    simpa [least] using t
  apply v.tune
  let Z := Sigma T
  let s (i:I) (t:T i) := send (most t)
  let V := onboard r s v.meter
  have h : V.Has fun i:Z=> most i.2 := onboard_hat s v.meter
  have z : V.Has fun i:Z=> report (Q i.1) := onboard_small _ v.meter _ D
  have d := (h.pair z).thenDo measure
  simp_rw [sent] at d; exact d
theorem jig (P T : I→Tape) (W : Told r P) (Y : Told r T) :
    wish (r:=r) (fun i=> comfort (P i) (T i) (L i))
      (fun i a=> Pin.q (Q i) ((locker (P i) (T i) (L i) a).1)) :=
  w_left _ _ W.station _ (w_right _ _ _ (signals L f u Q H D) Y.station)
end
end Curtain

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Produce
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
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
noncomputable abbrev Rol := Fin (run g true) ⊕ Fin (run g false) × B
noncomputable def rolled (t : Rol g) : Fin L :=
  Sum.elim (here g true) (fun u=> if u.2=0 then here g false u.1 else g (here g false u.1)) t

theorem rs (i) : rolled g (.inr (i,0))=here g false i := by change (if (0:B)=0 then here g false i else g (here g false i)) = _; exact ite_eq_left (show (0:B)=0 from rfl)
theorem rb (i) : rolled g (.inr (i,1))=g (here g false i) := by change (if (1:B)=0 then here g false i else g (here g false i)) = _; exact ite_eq_right (show (1:B)≠0 by decide)
include e
theorem covered (x : Fin L) : ∃ i,rolled g i=x := by
  rcases lt_trichotomy x (g x) with h|h|h
  · obtain ⟨i,c⟩ := temps (rest_n g false) ((rest_m g false x).2 h)
    exact ⟨.inr (i,0),(rs g _).trans c⟩
  · obtain ⟨i,c⟩ := temps (rest_n g true) ((rest_m g true x).2 h)
    exact ⟨.inl i,c⟩
  obtain ⟨i,c⟩ := temps (rest_n g false) ((rest_m g false (g x)).2 (show g x < g (g x) by rw [e]; exact h))
  exact ⟨.inr (i,1),(rb g i).trans ((congrArg g c).trans (e _))⟩

theorem biface (i j) : rolled g (.inl i) ≠ rolled g (.inr j) := by
  have q := here_f g i
  rcases j with ⟨j,b⟩
  have f := here_l g j
  intro h
  rcases bit_value b with d|d
  · subst b
    rw [rs,show rolled g (.inl i)=here g true i from rfl] at h
    rw [h] at q
    exact f.ne q
  subst b
  rw [rb,show rolled g (.inl i)=here g true i from rfl] at h
  rw [h,e] at q; exact f.ne' q

theorem bridge (i j) : rolled g (.inr (i,0))≠ rolled g (.inr (j,1)) := by
  intro h
  rw [rb,rs] at h
  have u := here_l g i
  rw [h,e] at u
  exact (not_lt_of_gt (here_l g j)) u

theorem directR : Function.Injective (rolled g) := by
  rintro (i|⟨i,s⟩) (j|⟨j,t⟩) u
  · exact congrArg _ ((here g true).injective u)
  · exact (biface g e i _ u).elim
  · exact (biface g e j _ u.symm).elim
  rcases bit_value s with s'|s' <;> rcases bit_value t with t'|t' <;> subst s <;> subst t
  · exact congrArg (fun i=> Sum.inr (i,0)) ((here g false).injective u)
  · exact (bridge g e i j u).elim
  · exact (bridge g e j i u.symm).elim
  have h := congrArg g u
  rw [rb,rb,e,e] at h
  exact congrArg (fun i=> Sum.inr (i,1)) ((here g false).injective h)

noncomputable def coal : Attach L (run g true) (run g false) := Equiv.ofBijective (rolled g) ⟨directR g e,covered g e⟩

omit e

open Code Code.Iter
theorem printed (d) :
    playbill (paint g,d) = (rest g d).map (fun x=> tally x.val) := by
  unfold playbill polyPush
  change (((lineup (ruler (paint g))).map _).flatten)=_
  rw [show lineup (ruler (paint g))=List.ofFn (fun i:Fin L=> tally i.val) from by
    simp [lineup,paint,ruler]
    funext i
    rfl]
  -- direct identity
  unfold rest
  suffices e : ∀ l : List (Fin L),
      ((l.map (fun i:Fin L=> tally i.val)).map (fun y=> bif title d (paint g,y) then [y] else [])).flatten =
      ((l.filter (fun x=> bif d then decide (x=g x) else decide (x<g x))).map (fun i=>tally i.val)) by
    have r := e (List.ofFn (id (α:=Fin L)))
    simp only [List.map_ofFn,Function.comp_id] at r
    simpa using r
  intro l; induction l with
  | nil=>rfl
  | cons i l ih=>
    have T : title d (paint g,tally i.val) = (bif d then decide (i=g i) else decide (i<g i)) := by
      simp [title,star,entry,paint,tally_length]
      cases d <;> simp [Fin.ext_iff]
    rw [List.map_cons,List.map_cons,T]
    cases v : bif d then decide (i=g i) else decide (i<g i)
    · change ((l.map (fun i:Fin L=> tally i.val)).map
        (fun y=> bif title d (paint g,y) then [y] else [])).flatten = _
      cases d <;> simp_all
    · change tally i.val :: ((l.map (fun i:Fin L=> tally i.val)).map
        (fun y=> bif title d (paint g,y) then [y] else [])).flatten = _
      cases d
      · have hv : i < g i := by simpa using v
        simpa [List.filter_cons, hv] using congrArg (List.cons (tally i.val)) ih
      · simpa only [List.filter_cons, ite_eq_left v, List.map_cons] using
          congrArg (List.cons (tally i.val)) ih

include e
theorem bill_s :
    billrun (paint g)= report (coal g e) := by
  unfold billrun report polyPush
  simp only [printed,List.map_map,Function.comp_def]
  simp_rw [star,entry]
  change (_,List.map _ _)=
    (List.ofFn (fun i=>tally (here g true i).val),List.ofFn (fun i=> (tally (rolled g (.inr (i,0))).val,tally (rolled g (.inr (i,1))).val)))
  simp_rw [rb,rs]
  have r {A} (d:Bool) (f : Fin L→A) : (rest g d).map f=List.ofFn (fun i=> f (here g d i)) := by
    change _=List.ofFn (f ∘ (here g d))
    rw [← List.map_ofFn]
    rw [mkL]
  rw [r,r]
end Curtain

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Flux
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable def gloss : R := c.streak false^Fintype.card F * c.half^Fintype.card U

end Curtain.Pin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Reflection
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
noncomputable abbrev rebound {L f u : ℕ} (j : Attach L f u) {P T:Tape} (x : Base P T (Block 2 L)) :
    Base P T (Block 2 L) :=
  let q := locker P T L
  q.symm (Pin.ret j (q x).1,(q x).2)

-- compute diagonal and Walsh
noncomputable abbrev sentry {f u L} (j : Attach L f u) {P T} (a : Base P T (Block 2 L)) :=
  Pin.q j (layBit L a.2.1)
section math
variable {L w f u : ℕ} (q : Attach L f u) {p b:Tape}

noncomputable def face (x : Base p b (Block 2 L)→Grain w) := fun a=> (gaunt w).ph (sentry q a)*x a
end math
theorem unwon {L f u w} (a : Attach L f u) (x : Grain w)
    (h : f/2≤w+1) (q : u≤w+1) :
    unsung (report a,Dusk.mark x) =
    Dusk.mark (Pin.gloss (F:=Fin f) (U:=Fin u) (gaunt w) * x) := by
  unfold unsung report; dsimp only
  rw [moonlit w x,reed]
  · congr 1
    rw [gloss,ruler_length,ruler_length,List.length_ofFn,List.length_ofFn,Fintype.card_fin,Fintype.card_fin]
    ring
  · simpa only [ruler_length,List.length_ofFn]
  simpa only [ruler_length,List.length_ofFn]
theorem delivered {L f u w} (a : Attach L f u) (x : Grain w)
    (h : f/2≤w+1) (q : u≤w+1) :
    freed ((ruler (report a).1,ruler (report a).2),Dusk.mark x) =
    Dusk.mark (Pin.gloss (F:=Fin f) (U:=Fin u) (gaunt w) * x) :=
  unwon a x h q

end
end Curtain

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Freedom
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
-- lens value precomposition
noncomputable def induce {k} {P T : Tape} (π : Equiv.Perm (Fin k)) :
    Base P T (Block 2 k) → Base P T (Block 2 k) :=
  fun x => (x.1,(layBit k).symm ((layBit k x.2.1) ∘ π),x.2.2)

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

noncomputable abbrev rowT := Track (line 2 (Ht g k m)) f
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
structure ArrayCards (r : Regime I) (p t : I→Tape) (w:I→ℕ) : Prop where
  prefix_ : Told r p
  trail : Told r t
  below : ∀i a,a∈p i++t i→a≤Net.Shuttle.base
  digits : Realizes r w
variable (h : ArrayCards r p t w) (s : Slice r N K e m w)
variable {A : I→Type} (z : (i:I)→ Series (A i))
variable (U : I→ℕ) (u : ∀ i,(z i).count*(w i+1)≤U i)
include d R₁ h s u
-- orientation generic fast lifts any sparse permutation for which width & spectral meet.
omit s
variable (f g j y : I→ℕ) (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
variable (data_ : Slice r (norm f g j y) K e m w)
noncomputable abbrev feild (i:I) := Phase.order (p i) (t i) (rowT (f i) (g i) (j i) (y i))
omit h d R₁ u

include h d R₁ u F G J₁ Y data_
noncomputable abbrev Globe i := (feild p t f g j y i).count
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

noncomputable section
noncomputable abbrev altitude (i:I) := Ht (g i) (j i) (y i)
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Base
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Eventually in the task input length = n.
All top arithmetic setup will use natural numbers as below. -/
namespace Param
open Filter Set Real Topology

theorem beta_grows : Tendsto beta atTop atTop :=
  limitAbove (f:=Nat.clog 2) (fun _=>Nat.le_max_right ..) clog_flees

theorem twolog : Tendsto (fun n=> Nat.clog 2 (4*beta n)) atTop atTop :=
  clog_flees.comp (limitAbove (g:=fun n=>4*beta n) (fun n=> by omega) beta_grows)

theorem height_grows : Tendsto height atTop atTop := by
  refine tendsto_atTop.2 fun m=>?_
  filter_upwards [twolog.eventually (eventually_ge_atTop (m*32))] with n hn
  unfold height
  calc
    _ ≤ Nat.clog 2 (4*beta n)/32 := (Nat.le_div_iff_mul_le (by decide)).2 hn
    _ ≤ _ := by omega

theorem dim_grows : Tendsto lanes atTop atTop :=
  limitAbove (g:=lanes) (f:=height) (fun n=> (Nat.lt_pow_self (a:=2) (n:=height n) (by decide)).le) height_grows

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Shape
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

theorem rise_upper {a n} (h : 1≤a) : n ≤ a*rise n a := by
  let b := n+a-1
  have u : b%a + a*rise n a = b := Nat.mod_add_div b a
  have v : b%a<a := Nat.mod_lt _ (by omega)
  unfold b at *; omega
-- load ≥ 4 digits. etc
theorem load_above (n) :
    4*amount n ≤ load n := Nat.le_pow_clog (by decide) _
theorem budget_times (n) :
    n ≤ budget n*amount n := rise_upper (budget_p n)

theorem total_above (n) : beta n ≤ 32*height n+total n := by
  refine max_le (by have : 1≤height n := by unfold height; omega
                    omega) ((Nat.clog_le_iff_le_pow (by decide)).2 ?_)
  rw [pow_add,mul_comm (32:ℕ),← budget_shape]
  exact (budget_times n).trans (Nat.mul_le_mul_left (budget n) (le_trans
    (by omega : amount n ≤ 4*amount n) (load_above n)))

theorem split_hi (n) : total n ≤ lanes n*span_ n :=
  rise_upper (lanes_pos n)
theorem slack_part (n) : total n + slack n = lanes n*span_ n :=
  Nat.add_sub_of_le (split_hi n)
theorem slack_lt (n) : slack n < lanes n := by
  have := slack_part n; have := split_lo n; omega
theorem log_lanes (n) : height n ≤ lanes n :=
  (Nat.lt_pow_self (a:=2) (n:=height n) (by decide)).le
theorem budget_le (n) : budget n ≤ 2^36 * (32*lanes n + lanes n*span_ n) :=
  (beyond n).trans (Nat.mul_le_mul_left _ ((total_above n).trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ (log_lanes n)) (split_hi n))))

theorem span_large :
    Large fun n=> lanes n^30 ≤ span_ n := by
  filter_upwards [dim_grows.eventually (eventually_ge_atTop (2^43:ℕ))] with n hn
  let d:=lanes n
  have v : 2^43 ≤ d := hn
  have v₁ : 0<d := lanes_pos n
  have p₁ : 1≤d^30 := Nat.one_le_pow _ _ v₁
  have h : d^31 ≤ 2^36 * (32+span_ n) := by
    refine Nat.le_of_mul_le_mul_left (show d*d^31≤d*(2^36*(32+span_ n)) from ?_) ?_
    · calc
       d*d^31 = budget n := by change d*d^31=d^32; ring
       _ ≤ _ := (budget_le n).trans (by unfold d; ring_nf; exact le_rfl)
    · exact v₁
  rw [show d^31=d^30*d by ring] at h
  change d^30≤_
  have e := Nat.mul_le_mul_left (d^30) v
  norm_num1 at *
  omega

theorem cut_large :
    Large fun n=> lanes n^29 ≤ reach n ∧ reach n+slack n=span_ n := by
  filter_upwards [dim_grows.eventually (eventually_ge_atTop 2),span_large] with n hn v
  let d:=lanes n
  have w : d ≤ d^29 := Nat.le_self_pow (by decide) _
  have z : 2*d^29 ≤ lanes n^30 := by
    change 2*d^29 ≤ d^30
    rw [show d^30=d*d^29 by ring]
    gcongr
  have t : slack n < d := slack_lt _
  unfold reach
  change d^29 ≤ _ ∧ _
  omega

theorem room_le (n) : room n ≤ wall n :=
   Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)

-- budget powers <=2^reach eventually via expose.
theorem room_hold (c : ℕ) :
    Large fun n=> budget n^c ≤ room n := by
  filter_upwards [cut_large,dim_grows.eventually (eventually_ge_atTop (max 2 (32*c))),
    dim_grows.eventually (beats 1 (32*c))] with n h d v
  simp only [one_mul] at v
  unfold budget
  rw [← pow_mul]
  exact v.trans (Nat.pow_le_pow_right (by decide) ((Nat.le_self_pow (by decide) _).trans h.1))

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

theorem budget_grows : Tendsto budget atTop atTop :=
  limitAbove (f:=lanes) (g:=budget) (fun _=> Nat.le_self_pow (by decide) _) dim_grows

theorem rooms (c k : ℕ) :
    Large fun n=> c*(budget n+1)^k ≤ room n := by
  filter_upwards [budget_grows.eventually (eventually_ge_atTop (c*2^k)),room_hold (k+1)]
    with n h z
  have w := budget_p n
  refine le_trans ?_ z
  rw [pow_succ]
  have v := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (show budget n+1≤2*budget n by omega) k)
  rw [mul_pow] at v
  nlinarith [Nat.mul_le_mul_left (budget n^k) h]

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

theorem giantp : 0<giant := pow_pos (by decide) _

noncomputable def tiny:ℝ := 1/(giant:ℕ)

theorem chunkCost (n):
    (chunk n:ℝ) ≤ (lanes n:ℝ) ^ tiny := by
  have h : (level n:ℝ)*giant ≤ height n := by
    exact_mod_cast (Nat.div_mul_le_self (height n) giant)
  have r : 0 < (giant:ℝ) := by exact_mod_cast giantp
  unfold lanes chunk tiny
  push_cast
  rw [← Real.rpow_natCast,← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [← div_eq_mul_one_div]
  exact (le_div_iff₀ r).mpr h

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
noncomputable def fund (n:ℕ):ℝ := (lanes n:ℝ)^(32*alpha)
theorem allow :
    2*tiny + 32*Motif.sigma ≤ 32*alpha ∧
    tiny + Motif.sigma + 31 ≤ 32*alpha ∧
    1+31*Motif.sigma ≤32*alpha ∧ 31+9/10≤32*alpha :=
  by norm_num [Motif.sigma,alpha,tiny,giant]
theorem man n : 1≤(lanes n:ℝ) := by exact_mod_cast (lanes_pos n)

theorem fund1 n : 1 ≤ fund n := Real.one_le_rpow (man n) (mul_nonneg (by norm_num) apos.le)

-- estimates
theorem under n (a:ℝ) (v:a≤32*alpha) :
    (lanes n:ℝ)^a ≤ fund n :=
  Real.rpow_le_rpow_of_exponent_le (man n) v

theorem permutationFare {n a K} (v : a≤budget n) (w : K ≤ chunk n) :
    ((K:ℝ)+1)*((a+1:ℕ):ℝ)^Motif.sigma*((K:ℝ)+1) ≤ 8*fund n := by
  let d:ℝ:=lanes n
  have h : 1≤d := man n
  have w' : (K:ℝ)+1 ≤ 2*d^tiny := by
    have q : (K:ℝ) ≤ chunk n := by exact_mod_cast w
    have p : 1 ≤ (chunk n:ℝ) := by exact_mod_cast chunk_pos n
    linarith [show (chunk n:ℝ)≤d^tiny from chunkCost _]
  have t : ((a+1:ℕ):ℝ) ≤ 2*d^(32:ℕ) := by
    have p : d^(32:ℕ)=(budget n:ℕ) := by unfold d budget; push_cast; rfl
    have q : (a:ℝ) ≤ budget n := by exact_mod_cast v
    rw [p]; push_cast; have e : 1≤(budget n:ℝ) := by exact_mod_cast budget_p n
    linarith [show 1≤(budget n:ℝ) from by exact_mod_cast budget_p n]
  calc
    _ ≤ 2*d^tiny*(2*(d^(32:ℕ))^Motif.sigma)*(2*d^tiny) := by
      have v := sigma_step (one_le_pow₀ h (n:=32)) (Nat.cast_nonneg _) t
      gcongr
    _ = 8*d^(2*tiny+32*Motif.sigma) := by
      have e : d^(32:ℝ)=d^(32:ℕ) := by simpa only [Nat.cast_ofNat] using (Real.rpow_natCast d 32)
      rw [two_mul tiny,Real.rpow_add (by linarith : 0<d),Real.rpow_add (by linarith : 0<d),
        Real.rpow_mul (by linarith : 0≤d),e]
      ring
    _ ≤ _ := by gcongr; exact under _ _ allow.1

end
end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cap_Mix
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.box _root_.OAI.Computability.IntegerMultiplication.Echo.cast_eq _root_.OAI.Computability.IntegerMultiplication.Echo.erased _root_.OAI.Computability.IntegerMultiplication.Echo.unpack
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
theorem card (s:Bounds d):
    Fintype.card (Vector_ s)=space s := by unfold Vector_ space; simp

end Cap

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Order
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Strip Loom Cap
variable {A B C D:Type}

theorem prodRuns (s:Series A) (t:Series B) (la:A→A→Prop) (lb:B→B→Prop)
    (h:Runs s la)(f:Runs t lb):
    Runs (s.cart t) (Lex la lb) := by
  rw [Runs,←Series.tab_id,Series.grouped]
  change ((s.explore.map (fun a=> t.explore.map (fun b=>(a,b)))).flatten).Pairwise _
  rw [List.pairwise_flatten]
  simp only [List.mem_map,List.pairwise_map]
  constructor
  · rintro _ ⟨x,_,rfl⟩
    apply List.pairwise_map.mpr
    exact f.imp (fun h=> Or.inr ⟨rfl,h⟩)
  refine h.imp (fun {a b} h x z y u=>?_ )
  obtain ⟨x,_,rfl⟩:=z
  obtain ⟨y,_,rfl⟩:=u
  exact Or.inl h

variable (s:Series A) (e:A≃B)
theorem transfer {la:A→A→Prop}{lb:B→B→Prop}(g:Runs s la)
    (p:∀ a b,la a b→lb (e a) (e b)):
    Runs (s.via e) lb :=
  List.pairwise_map.mpr (g.imp (fun h=> p _ _ h)) -- implicit binders?
theorem sameness {u:Series A}{l:A→A→Prop} [Std.Antisymm l] [Std.Irrefl l]
    (q:Runs s l)(h:Runs u l):s=u := by
  have p:s.explore=u.explore:= q.eq_of_mem_iff h (fun i=> ⟨fun _=>u.complete i,fun _=>s.complete i⟩)
  cases s; cases u; congr -- simp?

theorem clock (n:ℕ):Runs (Series.natural n) (Digit n):= by
  apply List.pairwise_iff_getElem.mpr
  change ∀ i j (_:i<(List.finRange _).length)(_:j<(List.finRange _).length)(_:i<j),Digit _ _ _
  simp [Digit,Series.natural,Series.fixed]
variable {d:ℕ} {r : Bounds d}
theorem rising (a b:Vector_ r) (h:Rise a b)(e:Rise b a):False:=by
  obtain ⟨i,t,f⟩:=h; obtain ⟨j,v,g⟩:=e
  rcases lt_trichotomy i j with p|p|p
  · unfold Digit at t; rw [g i p] at t; exact lt_irrefl _ t
  · subst j; exact Nat.not_lt_of_ge t.le v
  unfold Digit at v; rw [f j p] at v; exact lt_irrefl _ v
theorem falling (a b:Vector_ r) (h:Fall a b)(e:Fall b a):False:=by
  obtain ⟨i,t,f⟩:=h; obtain ⟨j,v,g⟩:=e
  rcases lt_trichotomy j i with p|p|p
  · unfold Digit at t; rw [g i p] at t; exact lt_irrefl _ t
  · subst i; exact Nat.not_lt_of_ge t.le v
  unfold Digit at v; rw [f j p] at v; exact lt_irrefl _ v
noncomputable instance instAntisymmVector_Rise : Std.Antisymm (Rise (r:=r)):= ⟨fun a b p v=>False.elim (rising a b p v)⟩
noncomputable instance instIrreflVector_Rise : Std.Irrefl (Rise (r:=r)):=⟨fun a p=>rising a a p p⟩
noncomputable instance instAntisymmVector_Fall : Std.Antisymm (Fall (r:=r)):= ⟨fun a b p v=>False.elim (falling a b p v)⟩
noncomputable instance instIrreflVector_Fall : Std.Irrefl (Fall (r:=r)):=⟨fun a p=>falling a a p p⟩

variable (r)
theorem best : Runs (top r) Rise := by
  induction d with
  | zero=>exact List.pairwise_singleton _ _
  | succ d ih=>
    change Runs (((Series.natural (r 0)).cart (top (body r))).via _) _
    apply transfer _ _ (prodRuns _ _ (Digit _) Rise (clock _) (ih _))
    rintro ⟨a,x⟩ ⟨b,y⟩ (e|⟨t,h⟩)
    · exact ⟨0,e,fun j e=>False.elim (Nat.not_lt_zero _ e)⟩
    obtain ⟨i,f,u⟩:=h
    refine ⟨i.succ,f, ?_⟩
    intro j
    refine Fin.cases (fun _=>t) (fun k h=> ?_) j
    simp only [Expand]
    exact u _ (Fin.succ_lt_succ_iff.mp h)
theorem worst : Runs (bot r) Fall := by
  induction d with
  | zero=>exact List.pairwise_singleton _ _
  | succ d ih=>
    change Runs (((bot (body r)).cart _).via _) _
    apply transfer _ _ (prodRuns _ _ Fall (Digit _) (ih _) (clock _))
    rintro ⟨x,a⟩ ⟨y,b⟩ (h|⟨t,e⟩)
    · obtain ⟨i,f,u⟩:=h
      refine ⟨i.succ,f, ?_⟩
      intro j
      refine Fin.cases (fun e=>False.elim (Nat.not_lt_zero _ e)) (fun k h=>?_) j
      change (Expand r) (a,x) k.succ=(Expand r) (b,y) k.succ
      simp only [Expand,Fin.consEquiv_apply]
      exact u _ (Fin.succ_lt_succ_iff.mp h)
    refine ⟨0,e,?_⟩
    intro j
    refine Fin.cases (fun h=>False.elim (lt_irrefl _ h)) (fun k _=> ?_) j
    change (Expand r) (a,x) k.succ=(Expand r) (b,y) k.succ
    simp only [Expand,Fin.consEquiv_apply]
    exact congrFun t k

end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Carry_Small
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Poly trim and logarithm. -/
namespace Carry
open Code Bits

theorem depth (n) :
    (born n).length ≤ Nat.clog 2 n+1 := by
  have v : ∀ n,born n=[] ∨ ∃ s,born n=s++[true] := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih=>
      rcases Nat.eq_zero_or_pos n with u | u
      · simp [u]
      obtain h|⟨s,h⟩ := ih _ (Nat.div_lt_self u (by decide:1<2))
      · have e := birthValue (n/2)
        rw [h,value_nil] at e
        have : n=1 := by omega
        simp [this,birth (by decide : 0<1)]
        exact ⟨[],rfl⟩
      rw [birth u,h]; exact Or.inr ⟨_::s,rfl⟩
  obtain h|⟨s,h⟩ := v n
  · simp [h]
  have j : 2^s.length≤n := by rw [← birthValue n,h]; exact crown s
  have t : 2^s.length≤2^Nat.clog 2 n := j.trans (Nat.le_pow_clog (by decide) _)
  simp [h,(Nat.pow_le_pow_iff_right (by decide :1<2)).mp t]

end Carry

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Brief_News
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.numeralS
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
noncomputable def messenger i:=send (born (n i))
theorem post :
    Dom (budget ∘ n) (fun i=>(messenger n i).count) := by
  refine ⟨1,4,fun i=>?_⟩
  have e:= Carry.depth (n i)
  have Q:= four_beta (n i)
  unfold beta at Q
  change size _ ≤ _
  rw [size_word,pow_one,Function.comp_apply]
  omega
noncomputable def journals : Regime I := {
  scale:=budget ∘ n
  header:=messenger n
  gauge:=post n }
theorem guide_journals : Guide (journals n) n :=
  ⟨born ∘ n,Regime.self,fun _i=>birthValue _⟩

-- Resize to memory scale for table assembly
variable {n}

section Regime
variable (n)

theorem columnRoof :
    Regime.ripe (r:=journals n) (fun i=>(room (n i):ℝ)) := by
  refine ⟨(fun i=> by change (1:ℝ)≤(room (n i):ℝ); exact_mod_cast (Nat.pow_pos (by decide : 0<(2:ℕ)) : 1≤ room (n i))),fun k=>?_⟩
  obtain ⟨C,v⟩:= constant (fun i=>(budget i+1)^k) room ((rooms 1 k).mono (by simp)) (fun _=>Nat.pow_pos (by decide))
  exact ⟨C,fun i=> by change (((budget (n i)+1)^k:ℕ):ℝ)≤ (C:ℝ)* (room (n i):ℝ); exact_mod_cast v (n i)⟩
-- Often require RIP station where budget overhead measured per fat-record, multiply powers by width to absorb.
end Regime

end Brief

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Diagram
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
variable (k:ℕ)
noncomputable section

-- align amongst logical positions
set_option maxHeartbeats 45000
variable (n:ℕ)
noncomputable abbrev padN := Adic.field 2 (reach n)
noncomputable abbrev nilN (_:ℕ) := ([]:Tape)
noncomputable abbrev altN := Hook.altitude Param.batches chunk border n
variable {n} (h:Season n)
-- batch gives equality
include h
theorem breadth : altN n=ell n := h.batch.2

noncomputable def reels {a b:ℕ} (q:a=b): Adopt (Series.natural a) (Series.natural b) where
  cast:=finCongr q
  route _:=by subst b; rfl
noncomputable abbrev Aeye := (noir (altN n)).thenDo (reels (congrArg (2^·:ℕ→ℕ) (breadth h)))
noncomputable abbrev Ceye (n:ℕ) := noir (reach n)
noncomputable abbrev Xeye := Earth.equate (Aeye h) (Focn n)
noncomputable abbrev outline (n:ℕ) := feild nilN padN Focn Param.batches chunk border n
noncomputable def alignFloor : Adopt (outline n) (Floorplan n) :=
  let D := ((Adopt.omitL _ : Adopt (outline n) _))
  D.thenDo ((Xeye h).split (Ceye n))

end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Rafter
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
-- front↔back on constant radices
theorem monday :
    House d s=top (Uni d s):= by
  induction d with
  | zero=>
    apply sameness _ (l:=Rise (r:=Uni 0 s)) _ (best _)
    exact List.pairwise_singleton _ _
  | succ d ih=>
    change (((Series.natural s).cart _).via _) = (((Series.natural _).cart _).via _)
    change (((Series.natural s).cart (House d s)).via _) = _
    rw [ih]
    rfl
theorem tracksRuns : Runs (House d s) (Rise (r:=Uni d s)):=monday ▸ best _ -- direction
theorem retreat_runs : Runs (Retreat d s) (Fall (r:=Uni d s)) := by
  apply transfer _ _ tracksRuns
  rintro x y ⟨i,v,h⟩
  refine ⟨i.rev,?_ ,?_⟩
  · change Digit s (x i.rev.rev) (y i.rev.rev)
    simpa using v
  intro j h'
  change x j.rev=y j.rev
  exact h j.rev (by simpa using moon i.rev j h')
-- orientation harmony
variable {n:ℕ}(h:Season n)
include h

omit h
include h
theorem rim_ : Rim h = bot (criterion n):= by
  refine sameness (Rim h) (l:=Fall) ?_ (worst _)
  apply transfer _ _ (prodRuns _ _ (Digit _) _ (clock _) (prodRuns _ _ (Digit _)
    (Fall (r:=Uni _ _)) (clock _) retreat_runs))
  rintro ⟨z,y,x⟩ ⟨z',y',x'⟩ q
  let a:Jade n:=(x,y,z)
  let b:Jade n:=(x',y',z')
  change ∃ i:Direction n,numeral h a i < numeral h b i ∧ ∀ j,i<j→ gluer h a j=gluer h b j
  change Digit _ z z' ∨ z=z' ∧ (Digit _ y y' ∨ y=y' ∧ Fall (r:=Uni _ _) x x') at q
  have sR (v:z=z'): gluer h a (rear h)=gluer h b (rear h):= by
    apply Fin.ext; change numeral h a _=numeral h b _
    rw [numeralR,numeralR]; exact congrArg Fin.val v
  have sS (v:y=y'):gluer h a (near h)=gluer h b (near h):=by
    apply Fin.ext; change numeral h a _=numeral h b _
    rw [numeralS,numeralS]; exact congrArg Fin.val v
  have sP (i:Scouts n)(v:x i=x' i):gluer h a (rook i)=gluer h b (rook i):=by
    apply Fin.ext; change numeral h a _=numeral h b _
    rw [numeralP,numeralP];exact congrArg Fin.val v
  rcases q with u|⟨v,c|⟨t,i,j,r⟩⟩
  · refine ⟨rear h,?_,cases_ h (fun i=>rear h< i→_) ?_ ?_ ?_⟩
    · rw [numeralR,numeralR]; exact u
    · intro i v; change Focn n+1< i.val at v; have M:= i.isLt; exact False.elim (by omega)
    · intro v; change Focn n+1<Focn n at v; omega
    intro v; exact (lt_irrefl _ v).elim
  · refine ⟨near h,?_,cases_ h (fun i=> near h< i→_) ?_ ?_ (fun _=>sR v)⟩
    · rw [numeralS,numeralS]; exact c
    · intro i p; change Focn n< i.val at p; exact (Nat.lt_asymm p i.isLt).elim
    intro w; exact (lt_irrefl _ w).elim
  refine ⟨rook i,?_,cases_ h (fun a₀=> rook i < a₀ → _) ?_ (fun _=>sS t) (fun _=>sR v)⟩
  · rw [numeralP,numeralP];exact j
  intro k d; exact sP k (r _ d)

end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Mirror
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
variable (Hk : r.Has (tally ∘ k)) (Hn : r.Has (tally ∘ n))
variable (gain : ∀ i x,(p i x).1 < (p i x).2)
variable (K:ℕ)
include Hk Hn gain
omit Hk Hn gain

-- exchange nth fields via disjoint layout
section
variable {n k : ℕ} (u v:Fin n→Fin k) (g:Function.Injective u) (f:Function.Injective v) (q:∀ a b,u a≠ v b)
include g f q

open Iter
section
-- notation block swap high/low with gap. contact with Packed.tile
variable (c L d b : ℕ)
noncomputable abbrev hub := (c+L+d)
end
end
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
noncomputable abbrev addTail (m:ℕ):
    ((UX d m) × Fin (2^m))≃UX (d+1) m := (Equiv.prodComm ..).trans join
noncomputable def lastRoll (m:ℕ): Adopt
    ((Retreat d (2^m)).cart (Series.natural (2^m))) (Retreat (d+1) (2^m)):=
  by
  let q:= (Retreat d (2^m)).cart (Series.natural (2^m))
  let p:=q.via (addTail m)
  have h: Runs p (Fall (r:=Uni _ _)) :=
    transfer q _ (prodRuns _ _ _ (Digit _) retreat_runs (clock _)) (by
      rintro ⟨x,v⟩ ⟨y,u⟩ (h|⟨t,e⟩)
      · obtain ⟨i,b,p⟩:=h
        refine ⟨i.succ,?_,?_⟩
        · change Digit _ (join (v,x) i.succ) (join (u,y) i.succ)
          rw [tail_j,tail_j]; exact b
        intro j
        refine Fin.cases (fun e=>False.elim (Nat.not_lt_zero _ e)) (fun k w=> ?_) j
        change join (v,x) k.succ=join (u,y) k.succ; rw [tail_j,tail_j]
        exact p _ (Fin.succ_lt_succ_iff.mp w)
      refine ⟨0,e,?_⟩
      intro j
      refine Fin.cases (fun w=>False.elim (lt_irrefl _ w)) (fun k _=> ?_) j
      change join (v,x) k.succ=join (u,y) k.succ; rw [tail_j,tail_j]
      exact congrFun t _)
  let g := sameness _ h (retreat_runs (d:=d+1) (s:=2^m))
  refine ⟨addTail m,fun {O} x=>?_⟩
  rw [← g]; exact Strip.Series.tab_via q _ _

-- casting
noncomputable def cutX {m f k:ℕ} (H:f=k) : UX f m≃UX k m where
  toFun x i:=x (Fin.cast H.symm i)
  invFun x i:=x (Fin.cast H i)
  left_inv _:=rfl; right_inv _:=rfl
noncomputable def cutH {m f k:ℕ}(H:f=k): Adopt (House f (2^m)) (House k (2^m)):=
  ⟨cutX H,fun {_}=>by subst k; intro; rfl⟩
noncomputable def cutR {m f k:ℕ}(H:f=k): Adopt (Retreat f (2^m)) (Retreat k (2^m)):=
  ⟨cutX H,fun {_}=>by subst k; intro;rfl⟩

variable {n:ℕ}(h:Season n)
include h
omit h
-- align z, Mrev,a.
noncomputable def topline (h:Season n):
    Adopt (laid (rest n) (ell n) (reach n)) (Rim h) :=
  let P := (Adopt.same (Csys n)).split ((lastRoll (ell n)).thenDo (cutR (coverP h)))
  let Q:= (Adopt.rotate (Csys n) (Retreat (rest n) (wall n)) (Peace n)).thenDo P
  (((Adopt.same (Peace n)).split Q).thenDo (Adopt.turn _ (gold h)))
-- align a,Mnew,z. winds representation Mid as (short,b).
noncomputable def midline (h:Season n):
    Adopt (bent_ (rest n) (ell n) (reach n)) (Halo.walk h) :=
  let E:= Peace n
  let H:= House (rest n) (wall n)
  let V:= Csys n
  let S : Adopt (E.cart H) (Track E (rest n+1)) := Adopt.turn _ join
  let Q:= S.thenDo (cutH (coverP h))
  let M:= ((Adopt.turn _ (Equiv.prodComm ..)).back : Adopt (winds (rest n) (ell n) (reach n)) (H.cart V))
  let G:= (((M.split (Adopt.same E)).thenDo (Adopt.rotate H V E)))
  let D:=((((Adopt.same E).split G).thenDo (Adopt.rotate E H (V.cart E)).back).thenDo (Q.split (Adopt.same _)))
  -- layout Psys cart Csys cart E association. rotate -> (P×short)× E
  (D.thenDo (Adopt.rotate (Psys n) V E).back).thenDo (Adopt.turn _ ((Equiv.prodAssoc ..).trans (prism h).symm))
open Dusk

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
-- carrier volume unit
noncomputable def ton (i:I):ℕ := Param.load (n i)* Scale.P (n i)
noncomputable def token (i:I):ℝ := ton n i
noncomputable def grant (f:I→ℝ) (i:I):ℝ:=token n i*f i
theorem tonp (i):1≤ton n i:=Nat.mul_pos (Nat.pow_pos (by decide)) (budget_p _)
theorem chargep (i):1≤token n i:=by unfold token; exact_mod_cast tonp n i
theorem mint_ {f:I→ℝ} (h:∀ i,1≤f i) (i):1≤grant n f i:=one_le_mul_of_one_le_of_one_le (chargep ..) (h _)
noncomputable abbrev cell := (Brief.journals n).header
noncomputable abbrev Spun (f:I→ℝ) (p q:I→Tree):=
  Carries (grant n f) (Strip.together (cell n) p) q

end Bureau

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Bureau_Radar
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise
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
theorem census : (walk h).count=load n := by
  rw [Series.total,Cap.card]; exact h.volume
theorem flow_s :
    (Floorplan n).count * (Peace n).count=load n := by
  have e := census h
  change (Series.via _ _).count=_ at e
  rwa [Series.count_via,Series.count_cart] at e
omit h in
theorem tallZ (n): (Peace n).count=wall n := Series.count_natural _
theorem tallH : (outline n).count=(Floorplan n).count:= (alignFloor h).cost
theorem metric :(Floorplan n).count*wall n=load n := by rw [← tallZ]; exact flow_s h
omit h in
theorem near_ (n:ℕ): Scale.W n+1≤8193*P n := by
  unfold Scale.W; have p:1≤P n:= budget_p n; omega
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
noncomputable abbrev Hf := Focn ∘ n
noncomputable abbrev Hg := Param.batches ∘ n
noncomputable abbrev Hj := chunk ∘ n
noncomputable abbrev Hy := border ∘ n
end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Bureau_Valor
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r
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
noncomputable abbrev logs := journals n
noncomputable abbrev sU (n:ℕ):= (Param.wall n+1)*(Scale.W n+1)
noncomputable abbrev fU := sU ∘ n
noncomputable abbrev dim := Hook.Globe (fun (_:I)=>[]) (padN ∘ n) (Hf n) (Hg n) (Hj n) (Hy n)
noncomputable section
noncomputable def hue (i:I):ℝ:= fund (n i)
theorem color_p (i:I):1≤hue n i:=fund1 _

include h
theorem massCap (k:ℕ):
    ∃ D:ℕ,∀ i,mass (logs n) (dim n) (fU n) k i≤ D*token n i := by
  obtain ⟨C,Q⟩ := (Brief.columnRoof n).2 k
  refine ⟨8193*2+C,fun i=>?_⟩
  specialize Q i
  unfold mass token ton
  push_cast
  let y:=n i
  change ((outline y).count:ℝ)* ((sU y : ℝ)+(_)^k) ≤_
  rw [tallH (h i)]
  change (((journals n).scale i+1)^k:ℕ) ≤(C:ℝ)*(Param.room y:ℝ) at Q
  have ew : (1:ℝ)≤ (wall y:ℝ) := by exact_mod_cast (Nat.pow_pos (by decide) : 0<wall y)
  have ep : (1:ℝ)≤ (P y:ℝ) := by exact_mod_cast budget_p y
  have p : (sU y:ℝ) ≤ 2*(wall y:ℝ)*(8193*(P y :ℝ)) := by
    unfold sU; push_cast
    apply mul_le_mul (by linarith) (by exact_mod_cast near_ y) (by positivity) (by positivity)
  push_cast at Q
  have L : (Param.room y : ℝ) ≤ wall y := by exact_mod_cast room_le y
  have u : (sU y:ℝ) +((logs n).scale i+1:ℝ)^k ≤ (wall y:ℝ)* P y*(8193*2+C:ℕ) := by
    push_cast [logs]
    unfold sU at p; push_cast at p
    nlinarith [mul_le_mul_of_nonneg_left L (Nat.cast_nonneg (α:=ℝ) C),
      mul_le_mul_of_nonneg_left ep (show 0≤ (wall y:ℝ)*(C:ℝ) by positivity),
      show (logs n).scale i=(journals n).scale i from rfl] -- invalid Nat equality in nlinarith
  have g : (((Floorplan y).count:ℝ) * wall y)=load y := by
    exact_mod_cast metric (h i)
  calc
    _ ≤ ((Floorplan y).count:ℝ)* ((wall y:ℝ)* P y*(8193*2+C:ℕ)) := by gcongr
    _ = ((8193:ℝ)*2+(C:ℝ))* (load (n i)*(P (n i):ℝ)) := by push_cast; rw [← g]; ring
    _ ≤ _ := by norm_num

variable {p q:I→Tree}

-- topology
noncomputable abbrev edge0 : ∀ k:ℕ,∀ j∈ Adic.field 2 k,j≤Net.Shuttle.base
| 0=> by simp [Adic.field]
| k+1=> by
  intro j h
  rcases List.mem_cons.mp h with h|h
  · subst j; exact Net.Shuttle.base_large.le
  exact edge0 k j h
end
end Bureau

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Tariff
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
theorem price_s (i):(S0 n i).count=Bureau.dim n i ∧ (S1 n i).count=Bureau.dim n i ∧ Ju n i=Bureau.dim n i:= by
  let t:=n i
  let s:= wall t
  let k:=ell t
  let r:=reach t
  let f:=rest t
  have D:(bot (Echo.criterion t)).count=load t := by rw [Series.total,Cap.card]; exact (h i).volume
  have p:= (Acover f k r).thenDo (topline (h i))
  have w:= (Bcover f k r).thenDo (midline (h i))
  have v:(S0 n i).count * s=load t := by
    change (dark_ f k r).count*s=_
    have e:=p.cost
    rw [rim_] at e -- err unfold
    rw [Series.count_cart,Series.count_natural,D] at e
    exact e
  have q:(S1 n i).count*s=load t:=by
    have e:=w.cost
    rw [census (h i),Series.count_cart,Series.count_natural] at e; exact e
  have y : Bureau.dim n i*s=load t := by
    change (outline (n i)).count*s=_
    rw [tallH (h i)]
    exact metric (h i)
  have pos : 0 < s:=Nat.pow_pos (by decide)
  refine ⟨Nat.eq_of_mul_eq_mul_right pos (v.trans y.symm), Nat.eq_of_mul_eq_mul_right pos (q.trans y.symm),
    ((CvA f k r).cost.symm).trans (Nat.eq_of_mul_eq_mul_right pos (v.trans y.symm))⟩

omit h
variable {r:Regime I}(g:Guide r n)
include g
include h
omit h in
theorem paperB : Hook.ArrayCards r (Pu n) (fun _=>[]) (Wa n):=
  ⟨Told.carrier (by decide) _ (g.tensorSize n),Told.nil,
   fun i a q=> Bureau.edge0 _ _ (by simpa [Pu] using q), (Realizes.fix 8192).times (g.fund n)⟩

omit g
noncomputable section
noncomputable abbrev fee:= Earth.feeK (Cu n) (Eu n)
variable {p q:I→IntegerMultiplication.Code.Tree}
include h
theorem tariffB (v:Breeze (fee n) (logs n) (Ju n) (fU n) p q):
    IntegerMultiplication.Code.Carries (grant n (hue n)) p q := by
  obtain ⟨R,k,t⟩:= v
  obtain ⟨j,H⟩:= massCap n h k
  have M: Ju n=Bureau.dim n:= funext fun i=> (price_s n h i).2.2
  rw [M] at t
  apply t.times (mint_ n (color_p n)) (j*8)
  intro i
  have v : fee n i ≤ 8*hue n i:= permutationFare (n:=n i)
    ((Nat.div_le_self (Nu n i) (Cu n i)).trans ((boundedN n h i).1.trans (face_margin _).2)) (Nat.le_refl _)
  refine (mul_le_mul (H i) v (by linarith [R i]) (by unfold token; positivity)).trans_eq ?_
  unfold Bureau.grant
  push_cast <;> ring

end
end Atoll

end IntegerMultiplication
end Computability
end OAI
end


