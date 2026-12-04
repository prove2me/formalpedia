-- Prove2me | Definitions.hex_cb.hex_08.Def_OAIQ684N000
-- name    : OAIQ684N000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:20:27.92542+00:00
-- url     : https://prove2.me/theorems/cb080e09-b80d-51ac-93da-db3b5a6172ab
-- title:
--   Definitions bundle OAIQ684N000 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1566 declarations of OpenAI's Lean: 742 definitions, 34 inductive types or structures, 6 instances, 783 theorems and 1 other declaration. The definitions and types are `OAI.Computability.IntegerMultiplication.Adic.Block`, `OAI.Computability.IntegerMultiplication.Adic.Holds`, `OAI.Computability.IntegerMultiplication.Adic.Ins`, `OAI.Computability.IntegerMultiplication.Adic.Raw`, `OAI.Computability.IntegerMultiplication.Adic.Seal`, `OAI.Computability.IntegerMultiplication.Adic.ace`, `OAI.Computability.IntegerMultiplication.Adic.add`, `OAI.Computability.IntegerMultiplication.Adic.admiral`, `OAI.Computability.IntegerMultiplication.Adic.ahead`, `OAI.Computability.IntegerMultiplication.Adic.applyScale`, `OAI.Computability.IntegerMultiplication.Adic.binary`, `OAI.Computability.IntegerMultiplication.Adic.byword`, `OAI.Computability.IntegerMultiplication.Adic.code`, `OAI.Computability.IntegerMultiplication.Adic.combination`, `OAI.Computability.IntegerMultiplication.Adic.eqzip`, `OAI.Computability.IntegerMultiplication.Adic.fetch`, `OAI.Computability.IntegerMultiplication.Adic.field`, `OAI.Computability.IntegerMultiplication.Adic.flag`, `OAI.Computability.IntegerMultiplication.Adic.glide`, `OAI.Computability.IntegerMultiplication.Adic.head`, `OAI.Computability.IntegerMultiplication.Adic.index`, `OAI.Computability.IntegerMultiplication.Adic.least`, `OAI.Computability.IntegerMultiplication.Adic.line`, `OAI.Computability.IntegerMultiplication.Adic.linear`, `OAI.Computability.IntegerMultiplication.Adic.luggage`, `OAI.Computability.IntegerMultiplication.Adic.mark`, `OAI.Computability.IntegerMultiplication.Adic.merge`, `OAI.Computability.IntegerMultiplication.Adic.mirror`, `OAI.Computability.IntegerMultiplication.Adic.most`, `OAI.Computability.IntegerMultiplication.Adic.negative`, `OAI.Computability.IntegerMultiplication.Adic.no`, `OAI.Computability.IntegerMultiplication.Adic.number`, `OAI.Computability.IntegerMultiplication.Adic.oppose`, `OAI.Computability.IntegerMultiplication.Adic.part`, `OAI.Computability.IntegerMultiplication.Adic.post`, `OAI.Computability.IntegerMultiplication.Adic.ret`, `OAI.Computability.IntegerMultiplication.Adic.roll`, `OAI.Computability.IntegerMultiplication.Adic.shade`, `OAI.Computability.IntegerMultiplication.Adic.shoots`, `OAI.Computability.IntegerMultiplication.Adic.slide` and 736 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `IntegerMultiplication_Adic_Affine`, `IntegerMultiplication_Adic_Arrange`, `IntegerMultiplication_Adic_Divide`, `IntegerMultiplication_Adic_Drive`, `IntegerMultiplication_Adic_Fibre`, `IntegerMultiplication_Adic_Finite`, `IntegerMultiplication_Adic_Grant`, `IntegerMultiplication_Adic_Grow`, `IntegerMultiplication_Adic_Mirror`, `IntegerMultiplication_Adic_Packet`, `IntegerMultiplication_Adic_Roll`, `IntegerMultiplication_Adic_Suffix`, `IntegerMultiplication_Adic_Words`, `IntegerMultiplication_Ask_Broadcast`, `IntegerMultiplication_Ask_Deal`, `IntegerMultiplication_Ask_Search`, `IntegerMultiplication_Atoll_Braid`, `IntegerMultiplication_Atoll_Cord`, `IntegerMultiplication_Atoll_Gramme`, `IntegerMultiplication_Atoll_Order`, `IntegerMultiplication_Atoll_Rafter`, `IntegerMultiplication_Atoll_Shuffle`, `IntegerMultiplication_Atoll_Squall`, `IntegerMultiplication_Atoll_Tariff`, `IntegerMultiplication_Axon_Count`, `IntegerMultiplication_Bits_Multiply`, `IntegerMultiplication_Bits_Small`, `IntegerMultiplication_Brief_Fraction`, `IntegerMultiplication_Brief_Mantissa`, `IntegerMultiplication_Brief_Plan`, `IntegerMultiplication_Cap_Harmony`, `IntegerMultiplication_Cap_Mix`, `IntegerMultiplication_Carry_Many`, `IntegerMultiplication_Code_Bound`, `IntegerMultiplication_Code_Carry`, `IntegerMultiplication_Code_Chunk`, `IntegerMultiplication_Code_Filter`, `IntegerMultiplication_Code_Fold`, `IntegerMultiplication_Code_Iter`, `IntegerMultiplication_Code_List`, `IntegerMultiplication_Code_Static`, `IntegerMultiplication_Code_Task`, `IntegerMultiplication_Code_Train`, `IntegerMultiplication_Cone_Stroke`, `IntegerMultiplication_Curtain_Choice`, `IntegerMultiplication_Curtain_Flux`, `IntegerMultiplication_Curtain_Lace`, `IntegerMultiplication_Curtain_Produce`, `IntegerMultiplication_Curtain_Reflection`, `IntegerMultiplication_Curtain_Scanner`, `IntegerMultiplication_Dusk_Moat`, `IntegerMultiplication_Dusk_Nerve`, `IntegerMultiplication_Dusk_Trail`, `IntegerMultiplication_Earlier`, `IntegerMultiplication_Earth_Bolt`, `IntegerMultiplication_Earth_Charge`, `IntegerMultiplication_Earth_Climate`, `IntegerMultiplication_Earth_Half`, `IntegerMultiplication_Earth_Splint`, `IntegerMultiplication_Earth_Stamp`, `IntegerMultiplication_Echo_Field`, `IntegerMultiplication_Echo_Global`, `IntegerMultiplication_Echo_Pad`, `IntegerMultiplication_Echo_Sample`, `IntegerMultiplication_Echo_Shade`, `IntegerMultiplication_Fix_Recover`, `IntegerMultiplication_Fix_Roster`, `IntegerMultiplication_Fourier_Coefficient`, `IntegerMultiplication_Fourier_Index`, `IntegerMultiplication_Fourier_Mixer`, `IntegerMultiplication_Fourier_Nearest`, `IntegerMultiplication_Fourier_Phase`, `IntegerMultiplication_Fourier_Residual`, `IntegerMultiplication_Fourier_Truncate`, `IntegerMultiplication_Fourier_Window`, `IntegerMultiplication_Garden_Ground`, `IntegerMultiplication_Grid_Bond`, `IntegerMultiplication_Grid_Moon`, `IntegerMultiplication_Grid_Signs`, `IntegerMultiplication_Grid_Tax`, `IntegerMultiplication_Grid_Value`, `IntegerMultiplication_Halo_Diagram`, `IntegerMultiplication_Halo_Group`, `IntegerMultiplication_Halo_Minor`, `IntegerMultiplication_Halo_Prism`, `IntegerMultiplication_Halo_Strand`, `IntegerMultiplication_Hook_Gloss`, `IntegerMultiplication_Hook_Swap`, `IntegerMultiplication_Larch_Split`, `IntegerMultiplication_Loom_Arrivals`, `IntegerMultiplication_Loom_Pleat`, `IntegerMultiplication_Loom_Priority`, `IntegerMultiplication_Loom_Rotor`, `IntegerMultiplication_Loom_Shuttling`, `IntegerMultiplication_Loom_Skein`, `IntegerMultiplication_Loom_Slot`, `IntegerMultiplication_Loom_Tracks`, `IntegerMultiplication_Match`, `IntegerMultiplication_Net_Bank`, `IntegerMultiplication_Net_Beat`, `IntegerMultiplication_Net_Boxes`, `IntegerMultiplication_Net_Butter`, `IntegerMultiplication_Net_Complete`, `IntegerMultiplication_Net_Contract`, `IntegerMultiplication_Net_Count`, `IntegerMultiplication_Net_First`, `IntegerMultiplication_Net_Labels`, `IntegerMultiplication_Net_Launch`, `IntegerMultiplication_Net_Local`, `IntegerMultiplication_Net_NetworkBasic`, `IntegerMultiplication_Net_Parallel`, `IntegerMultiplication_Net_Picture`, `IntegerMultiplication_Net_Pins`, `IntegerMultiplication_Net_Pulse`, `IntegerMultiplication_Net_Rational`, `IntegerMultiplication_Net_Reward`, `IntegerMultiplication_Net_Scalar`, `IntegerMultiplication_Net_Scene`, `IntegerMultiplication_Net_Schedule`, `IntegerMultiplication_Net_Spectrum`, `IntegerMultiplication_Net_Tensor`, `IntegerMultiplication_Net_Triple`, `IntegerMultiplication_Net_Visitor`, `IntegerMultiplication_Net_Weight`, `IntegerMultiplication_Net_Wiring`, `IntegerMultiplication_Packed_Badger`, `IntegerMultiplication_Packed_Column`, `IntegerMultiplication_Packed_Fore`, `IntegerMultiplication_Packed_Inter`, `IntegerMultiplication_Packed_Light`, `IntegerMultiplication_Packed_Mixture`, `IntegerMultiplication_Packed_Off`, `IntegerMultiplication_Packed_Offset`, `IntegerMultiplication_Packed_Rank`, `IntegerMultiplication_Packed_Rep`, `IntegerMultiplication_Packed_Sequence`, `IntegerMultiplication_Param_Axis`, `IntegerMultiplication_Param_Base`, `IntegerMultiplication_Param_Cut`, `IntegerMultiplication_Param_Progression`, `IntegerMultiplication_Param_Shape`, `IntegerMultiplication_Param_Space`, `IntegerMultiplication_Param_Spacing`, `IntegerMultiplication_Peel`, `IntegerMultiplication_Phase_Contact`, `IntegerMultiplication_Phase_Dawn`, `IntegerMultiplication_Phase_Layout`, `IntegerMultiplication_Phase_Rig`, `IntegerMultiplication_Port_Lag`, `IntegerMultiplication_Port_Span`, `IntegerMultiplication_Port_Specialize`, `IntegerMultiplication_Scale_Season`, `IntegerMultiplication_Spindle_Parcel`, `IntegerMultiplication_Spindle_Rate`, `IntegerMultiplication_Staff_Nat`, `IntegerMultiplication_Strip_Across`, `IntegerMultiplication_Strip_Adopt`, `IntegerMultiplication_Strip_Aero`, `IntegerMultiplication_Strip_Bearing`, `IntegerMultiplication_Strip_Breeze`, `IntegerMultiplication_Strip_Buses`, `IntegerMultiplication_Strip_Cars`, `IntegerMultiplication_Strip_Dims`, `IntegerMultiplication_Strip_Encode`, `IntegerMultiplication_Strip_Fat`, `IntegerMultiplication_Strip_Fleet`, `IntegerMultiplication_Strip_Index`, `IntegerMultiplication_Strip_Kernel`, `IntegerMultiplication_Strip_Lens`, `IntegerMultiplication_Strip_Mask`, `IntegerMultiplication_Strip_Order`, `IntegerMultiplication_Strip_Relay`, `IntegerMultiplication_Strip_Room`, `IntegerMultiplication_Strip_Route`, `IntegerMultiplication_Strip_Tag`, `IntegerMultiplication_Thin_Edge`, `IntegerMultiplication_Thin_Flight`, `IntegerMultiplication_Toom_Evaluate`, `IntegerMultiplication_Toom_Model`, `IntegerMultiplication_Toom_Recursive`, `IntegerMultiplication_Toom_Use`.
--
--   **Imports.** It imports the published bundles `Def_OAIQ684E000`, `Def_OAIQ684E001`, `Def_OAIQ684E002` and `Def_OAIQ684E003`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N005`, `OAIQ684N006`, `OAIQ684N007`, `OAIQ684N008`, `OAIQ684N009` and `OAIQ684N010`; the statement `OAI_Erdos970_Erdos970Final_erdos_970_quadratic`.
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

section
-- module Solutions.OAIQ684N.Compat
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
/-- Mathlib d13f23b's `MvPolynomial.monomial_mul_monomial`; ours is `MvPolynomial.monomial_mul`. -/
theorem _root_.MvPolynomial.monomial_mul_monomial {σ R : Type*} [CommSemiring R] {s s' : σ →₀ ℕ}
    {a b : R} : MvPolynomial.monomial s a * MvPolynomial.monomial s' b =
      MvPolynomial.monomial (s + s') (a * b) := MvPolynomial.monomial_mul
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Port_Specialize
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
noncomputable abbrev Tower (p j : ℕ) := ZMod (p^j)
end
end Port

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Port_Span
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Port
noncomputable section
structure Nug (p : ℕ) where
  count : ℕ
  pos : count≠0
  side : Nat.Coprime count p
namespace Nug
variable {p}
noncomputable def own (z : Nug p) (j : ℕ) : (Tower p j)ˣ := ZMod.unitOfCoprime z.count (z.side.pow_right j)
@[simp] theorem identifies (z : Nug p) (j : ℕ) : (z.own j : Tower p j)=z.count := rfl
noncomputable def one : Nug p := ⟨1,by decide,by simp⟩
noncomputable def mul (a b : Nug p) : Nug p := ⟨a.count*b.count,Nat.mul_ne_zero a.pos b.pos,a.side.mul_left b.side⟩
@[simp] theorem own_one (j p : ℕ) : (one (p:=p)).own j = 1 := Units.ext (by simp [one])
@[simp] theorem own_mul (j) (a b : Nug p) :
    (a.mul b).own j = a.own j * b.own j := Units.ext (by simp [mul])
end Nug
structure Span (p : ℕ) where
  neg : Bool
  top : Nug p
  down : Nug p

namespace Span
variable {p j}
noncomputable def polarity (p j : ℕ) (a : Bool) : (Tower p j)ˣ := if a then -1 else 1
@[simp] theorem xority (p j : ℕ) (a b : Bool) : polarity p j (xor a b) =
    polarity p j a * polarity p j b := by cases a <;> cases b <;> simp [polarity]
@[simp] theorem reflex (p j : ℕ) (a : Bool) : (polarity p j a)⁻¹ = polarity p j a := by
  cases a <;> simp [polarity]
@[simp] theorem declines (p j : ℕ) (a : Bool) : polarity p j (!a) = -polarity p j a := by
  cases a <;> simp [polarity]

noncomputable def fold (j) (z : Span p) : (Tower p j)ˣ := polarity p j z.neg * z.top.own j * (z.down.own j)⁻¹
noncomputable def land (j) (z : Span p) : Tower p j := z.fold j

noncomputable def compose (a b : Span p) : Span p := ⟨xor a.neg b.neg, a.top.mul b.top, a.down.mul b.down⟩
noncomputable def opposite (a : Span p) : Span p := ⟨!a.neg,a.top,a.down⟩
noncomputable def reciprocal (a : Span p) : Span p := ⟨a.neg,a.down,a.top⟩
noncomputable def one : Span p := ⟨false,Nug.one,Nug.one⟩

@[simp] theorem fold_com (a b : Span p) : (compose a b).fold j = a.fold j * b.fold j := by
  simp [compose, fold, mul_inv_rev]
  ac_rfl
@[simp] theorem fold_opp (a : Span p) : (opposite a).fold j = -a.fold j := by simp [opposite,fold]
@[simp] theorem fold_rec (a : Span p) : (reciprocal a).fold j = (a.fold j)⁻¹ := by
  simp [reciprocal,fold,mul_inv_rev]; ac_rfl
@[simp] theorem fold_one (p j : ℕ) : (one (p:=p)).fold j = 1 := by simp [one,fold,polarity]
@[simp] theorem land_opp (a : Span p) : (opposite a).land j = -a.land j := by simp [land]
@[simp] theorem land_com (a b : Span p) : (compose a b).land j = a.land j*b.land j := by simp [land]
@[simp] theorem land_rec (a : Span p) : a.land j*a.reciprocal.land j=1 := by
  simp only [land,fold_rec,Units.mul_inv]
@[simp] theorem land_one (p j) : (one (p:=p)).land j = 1 := by simp [land]
end Span

noncomputable abbrev Pinpoint (p : ℕ) := Option (Span p)
namespace Pinpoint
variable {p j : ℕ}
noncomputable def stamp (j) (s : Pinpoint p) : Tower p j := s.elim 0 (Span.land j)
noncomputable def opposite (s : Pinpoint p) := s.map (·.opposite)
noncomputable def right (s : Pinpoint p) (a : Span p) := s.map (·.compose a)
noncomputable def unit : Pinpoint p := some Span.one

@[simp] theorem rev (s : Pinpoint p) : (stamp j s.opposite) = -s.stamp j := by cases s <;> simp [stamp,opposite]
@[simp] theorem rscale (s : Pinpoint p) (a : Span p) :
    (stamp j (right s a))=stamp j s*a.land j := by cases s <;> simp [stamp,right]
@[simp] theorem none : stamp j (.none:Pinpoint p) = 0 := rfl
@[simp] theorem one : stamp j (unit:Pinpoint p) = 1 := by simp [unit,stamp]

end Pinpoint
end
end Port

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Order
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Finset

/-- Explicit enumeration for a tape layout. -/
structure Series (A : Type) where
  explore : List A
  nodup : explore.Nodup
  complete (a:A) : a ∈ explore

namespace Series
variable {A B C : Type}
noncomputable def count (s : Series A) := s.explore.length
noncomputable def tab (s : Series A) (f : A→B) : List B := s.explore.map f
@[simp] theorem elements (s : Series A) (f : A→B) (b : B) :
    b∈s.tab f ↔ ∃ a, f a=b := by simp [tab, s.complete]
@[simp] theorem card (s : Series A) (f : A→B) : (s.tab f).length=s.count := by simp [tab,count]
@[simp] theorem tab_id (s : Series A) : s.tab id=s.explore := by simp [tab]

theorem faithful (s : Series A) : Function.Injective (s.tab (B:=B)) := by
  intro f g e
  funext a
  exact List.map_inj_left.mp e _ (s.complete a)

theorem map_tab (s : Series A) (f : A→B) (g : B→C) :
    List.map g (s.tab f) = s.tab (g ∘ f) := by simp [tab]

/-- view lists of the same length as functions. -/
noncomputable def follow (s : Series A) (i : Fin s.count) := s.explore[i.val]'i.isLt
theorem unique (s : Series A) : Function.Bijective s.follow := by
  constructor
  · intro ⟨i,hi⟩ ⟨j,hj⟩ h
    apply Fin.ext
    exact (s.nodup.getElem_inj_iff).mp h
  intro y
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (s.complete y)
  exact ⟨⟨i,hi⟩,e⟩

noncomputable def index (s : Series A) : A ≃ Fin s.count :=
  (Equiv.ofBijective _ s.unique).symm
@[simp] theorem index_symm (s : Series A) (i : Fin s.count) :
    s.index.symm i = s.follow i := rfl
@[simp] theorem index_follow (s : Series A) (i) :
    s.index (s.follow i)=i := Equiv.apply_symm_apply s.index i
@[simp] theorem follow_index (s : Series A) (a) :
    s.follow (s.index a)=a := Equiv.symm_apply_apply s.index a

theorem get (s : Series A) (f : A→B) (i : Fin s.count) (h : i.val<(s.tab f).length) :
    (s.tab f)[i.val]'h = f (s.index.symm i) := by
  simp only [tab, index_symm, follow, List.getElem_map]
  rfl

noncomputable def untab (s : Series A) (l : List B) (h : l.length=s.count) :=
  fun a : A => l[(s.index a).val]'(by have z := (s.index a).isLt; omega)

theorem recover (s : Series A) (l : List B) (h : l.length=s.count) :
    s.tab (s.untab l h) = l := by
  apply List.ext_getElem (by simp [h])
  intro i hi hi'
  let j : Fin s.count := ⟨i,h ▸ hi'⟩
  rw [s.get (s.untab l h) j]
  simp only [untab, Equiv.apply_symm_apply]
  rfl

@[simp] theorem total (s : Series A) [Fintype A] : s.count=Fintype.card A := by
  simpa using (Fintype.card_congr s.index).symm

noncomputable def fixed (l : List A) (h : l.Nodup) (hf : ∀ a, a ∈ l) : Series A := ⟨l,h,hf⟩

noncomputable def via (s : Series A) (e : A ≃ B) : Series B :=
  fixed (s.explore.map e) (s.nodup.map e.injective) (by
    intro b
    exact List.mem_map.mpr ⟨e.symm b,s.complete _,by simp⟩)

@[simp] theorem tab_via (s : Series A) (e : A≃B) (f : B→C) :
    (s.via e).tab f = s.tab (f ∘ e) := by simp [via,fixed,tab]
@[simp] theorem count_via (s : Series A) (e : A≃B) : (s.via e).count=s.count := by
  simp [count,via,fixed]

noncomputable def cart (s : Series A) (t : Series B) : Series (A × B) :=
  fixed (s.explore.product t.explore) (s.nodup.product t.nodup) (by rintro ⟨a,b⟩; exact List.mem_product.mpr ⟨s.complete _, t.complete _⟩)

@[simp] theorem count_cart (s : Series A) (t : Series B) :
    (s.cart t).count=s.count*t.count := List.length_product _ _

theorem grouped (s : Series A) (t : Series B) (w : A×B→C) :
    (s.cart t).tab w = (s.tab (fun a => t.tab (fun b => w (a,b)))).flatten := by
  simp only [tab, cart, fixed]
  induction s.explore with
  | nil => rfl
  | cons x l ih =>
    change ((t.explore.map _ ++ (l.product _)).map w) = _
    simp only [List.map_append, List.map_cons,List.flatten_cons,ih,List.map_map]
    rfl

noncomputable def natural (n : ℕ) : Series (Fin n) := fixed (List.finRange n)
  (List.nodup_finRange n) (by simp)

@[simp] theorem count_natural (n : ℕ) : (natural n).count=n := by simp

@[simp] theorem get_natural (n : ℕ) (i : Fin n) (h) :
    (natural n).follow ⟨i.val,h⟩=i := by
  simp [natural, follow, fixed]

noncomputable def one : Series Unit := fixed [()] (by simp) (by simp)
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
noncomputable abbrev Lens (O I K : Type) := O ≃ I × K

namespace Optic
variable {A B O I K J L M R : Type}
noncomputable def fiber (o : Lens O I K) (x : O→A) (k : K) : I → A :=
  fun i => x (o.symm (i,k))
noncomputable def attach (o : Lens O I K) (x : K→I→A) : O → A :=
  fun w => x (o w).2 (o w).1
@[simp] theorem beam (o : Lens O I K) (x : K→I→A) :
    fiber o (attach o x) = x := by ext; simp [fiber, attach]
@[simp] theorem same (o : Lens O I K) (x : O→A) :
    attach o (fiber o x) = x := by ext; simp [fiber, attach]

noncomputable def beamAll (o : Lens O I K) (m : K → (I → A) → (I → B)) (x : O→A) : O→B :=
  attach o (fun k => m k (fiber o x k))

theorem beam_after {C} (o : Lens O I K) (n : K → (I → B) → (I → C)) (m : K → (I → A) → (I → B))
    (x : O→A) :
    beamAll o n (beamAll o m x) = beamAll o (fun k => n k ∘ m k) x := by
  unfold beamAll; rw [beam]; rfl

noncomputable abbrev everywhere (o : Lens O I K) (f : (I→A)→(I→B)) :=
  beamAll o (fun _ => f)
@[simp] theorem none (o : Lens O I K) :
    everywhere o (@id (I→A)) = id := by ext; simp [everywhere, beamAll, attach, fiber]

noncomputable def field (o : Lens O I K) (e : I ≃ I) : O ≃ O :=
  (o.trans (e.prodCongr (.refl K))).trans o.symm

@[simp] theorem field_go (o : Lens O I K) (e : I ≃ I) (i : I) (k : K) :
    field o e (o.symm (i,k)) = o.symm (e i,k) := by simp [field, Equiv.prodCongr]

@[simp] theorem field_land (o : Lens O I K) (e : I ≃ I) (i : I) (k : K) :
    (field o e).symm (o.symm (i,k)) = o.symm (e.symm i,k) := by
  simp [field, Equiv.prodCongr]

variable [Fintype I] [CommRing R]
noncomputable def operate (o : Lens O I K) (T : Matrix I I R) := everywhere o (T *ᵥ ·)
theorem dot (o : Lens O I K) (T S : Matrix I I R) (x : O→R) :
    operate o T (operate o S x) = operate o (T*S) x := by
  rw [operate,operate,everywhere,everywhere,beam_after]
  congr
  funext k y
  exact Matrix.mulVec_mulVec y _ _

@[simp] theorem one [DecidableEq I] (o : Lens O I K) :
    operate o (1 : Matrix I I R) = id := by
  rw [operate,show ((1: Matrix I I R) *ᵥ ·) = id by funext (v : I → R); exact Matrix.one_mulVec v,none]
end Optic
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Dims
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
namespace Dims
noncomputable abbrev look {n l} : Pin (n::l) → Fin n × Pin l := id

noncomputable def layout : (s:Tape) → Series (Pin s)
| [] => Series.one
| a::t => ((Series.natural a).cart (layout t)).via (hinge a t)

@[simp] theorem space (s:Tape) : (layout s).count = room s := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [layout,Series.count_via,Series.count_cart, Series.count_natural, room_cons,ih]

noncomputable def solid (s : Tape) := ∀ n∈s, 2≤n
@[simp] theorem solid_cat (s t : Tape) : solid (s++t) ↔ solid s ∧ solid t := List.forall_mem_append
@[simp] theorem solid_cons (a : ℕ) (s : Tape) : solid (a::s) ↔ 2≤a ∧ solid s := List.forall_mem_cons
theorem wide (s : Tape) (h : solid s) : 0 < room s := by
  induction s with
  | nil => decide
  | cons a s ih => rw [room_cons, solid_cons] at *; exact Nat.mul_pos (by omega) (ih h.2)

@[simp] theorem population (s : Tape) : Fintype.card (Pin s)=room s := by simpa using space s

variable {X : Type}
theorem tab_cons {a s} (f : Pin (a::s) → X) :
    (layout (a::s)).tab f = ((Series.natural a).tab
      (fun b : Fin a => (layout s).tab (fun i => f (node (b,i))))).flatten := by
  rw [layout,Series.tab_via,Series.grouped]
  rfl

theorem tab_cat (s t : Tape) (f : Pin (s++t) → X) :
    (layout (s++t)).tab f = ((layout s).cart (layout t)).tab (f ∘ Union s t) := by
  rw [Series.grouped]
  induction s with
  | nil =>
    change (layout t).tab f = ((layout t).tab (fun b => _) ++ [].flatten)
    simp only [List.flatten_nil,List.append_nil]
    rfl
  | cons a s ih =>
    change (layout (a::(s++t))).tab f = _
    rw [tab_cons,tab_cons]
    -- RHS List.flatten of List (List (List X)) flattened. induction over Fin walk easier.
    unfold Series.tab
    induction (Series.natural a).explore with
    | nil => rfl
    | cons c l jh =>
      simp only [List.map_cons,List.flatten_cons,List.flatten_append]
      rw [jh]
      congr 1
      exact ih _ -- defeq Union invokes app_cons
end Dims
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Adic_Words
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Adic
open Strip.Dims IntegerMultiplication.Port
noncomputable abbrev Raw (p : ℕ) := List (Fin p)

variable {p l : ℕ}
-- tape orientation LSD first for algorithms
noncomputable def code : Raw p → ℕ
| [] => 0
| a::c => a.val+p*code c
theorem cat (a b : Raw p) : code (a++b) = code a + p^a.length*code b := by
  induction a with
  | nil => simp [code]
  | cons f a ih =>
    simp [code,ih,pow_succ] <;> ring
theorem limit (c : Raw p) : code c < p^c.length := by
  induction c with
  | nil => simp [code]
  | cons a c ih =>
    simp only [code,List.length_cons,pow_succ, Nat.mul_comm (p^_)]
    have : p*(code c + 1) ≤ p*p^c.length := Nat.mul_le_mul_left _ ih
    rw [Nat.mul_add,Nat.mul_one] at this
    have := a.isLt
    omega
theorem uniq {x y : Raw p} (h : code x = code y) (e : x.length=y.length) :
    x=y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons d x ih =>
    cases y with
    | nil => simp at e
    | cons b y =>
      simp only [List.length_cons,Nat.add_left_inj] at e
      have a := d.isLt; have f := b.isLt
      rw [code,code] at h
      have t := congrArg (· % p) h
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt f] at t
      have hz : d=b := Fin.ext t
      subst b
      congr 1
      apply ih _ e
      exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)

/-- Tape shape of one contiguous chunk of p-adic digits -/
noncomputable def field (p : ℕ) : ℕ→Tape
| 0 => []
| l+1 => p::field p l
noncomputable abbrev Block (p l : ℕ) := Pin (field p l)
noncomputable def head {p l} (x : Fin p) (r : Block p l) : Block p (l+1) := node (x,r)

@[simp] theorem count : Fintype.card (Block p l) = p^l := by
  rw [population]
  induction l with
  | zero => rfl
  | succ l ih => rw [field, room_cons, ih, pow_succ']

noncomputable def most {p} : {l : ℕ} → Block p l → Raw p
| 0,_ => []
| _+1,x => (look (n:=p) x).1::most (look (n:=p) x).2
noncomputable def least (x : Block p l) := (most x).reverse
noncomputable def number (x : Block p l) : ℕ := code (least x)

@[simp] theorem length (x : Block p l) : (most x).length=l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [most,List.length_cons, ih]
@[simp] theorem length' (x : Block p l) : (least x).length=l := by simp [least]

theorem distinct (p l) : Function.Injective (most (p:=p) (l:=l)) := by
  induction l with
  | zero => intro x y _; exact @Subsingleton.elim Unit _ x y
  | succ l ih =>
    rintro ⟨b,t⟩ ⟨a,k⟩ h -- dependent induction? defeq and recursor
    change b::most t = a::most k at h
    simp only [List.cons.injEq] at h
    exact Prod.ext h.1 (ih h.2)

theorem number_cons (a : Fin p) (x : Block p l) :
    number (head a x) = number x + p^l*a.val := by
  unfold number least
  simp only [most,head,node,look,id_eq,List.reverse_cons]
  rw [cat,List.length_reverse,length,code,code]
  simp [id]

theorem number_lt [NeZero p] (x : Block p l) : number x<p^l := by
  simpa [number] using limit (least x)
theorem number_inj (p l) : Function.Injective (number (p:=p) (l:=l)) := by
  intro x y e
  apply distinct _ _
  apply List.reverse_injective
  exact uniq e (by simp)

noncomputable section
noncomputable def index (p l) [NeZero p] : Block p l ≃ Tower p l := Equiv.ofBijective
  (fun x => (number x : Tower p l)) (Fintype.bijective_iff_injective_and_card _ |>.mpr
    ⟨fun x y e => number_inj _ _ (by
      have hx := congrArg ZMod.val e
      simpa [ZMod.val_natCast_of_lt (number_lt _)] using hx),
      by rw [ZMod.card,count]⟩)
@[simp] theorem idx_nat (x : Block p l) [NeZero p] : index p l x = (number x:Tower p l) := rfl
@[simp] theorem decode (x : Tower p l) [NeZero p] :
    number ((index p l).symm x) = ZMod.val x := by
  rw [← ZMod.val_natCast_of_lt (number_lt _), ← idx_nat, Equiv.apply_symm_apply]
end
end Adic

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Adic_Arrange
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Adic
open Strip Strip.Dims
variable {p l : ℕ}

theorem clean (p l : ℕ) [NeZero p] :
    (layout (field p l)).explore.Pairwise (fun i j => number i < number j) := by
  induction l with
  | zero => change List.Pairwise (fun (i j : Unit) => number (l:=0) (p:=p) i < number (l:=0) (p:=p) j) [()]; simp
  | succ l ih =>
    change (layout (p::field p l)).explore.Pairwise _
    rw [← Series.tab_id, tab_cons]
    change List.Pairwise (fun i j : Block p (l+1) => number i < number j)
      (((Series.natural p).tab fun b => (layout (field p l)).tab fun i => id (node (b, i))).flatten)
    apply List.pairwise_flatten.mpr
    have he (j : Fin p) := ((layout (field p l)).elements (fun i => head j i))
    constructor
    · intro c e
      rcases (Series.elements ..).mp e with ⟨f,h⟩
      rw [← h]
      change List.Pairwise (fun i j : Pin (p :: field p l) =>
        number (p:=p) (l:=l+1) i < number (p:=p) (l:=l+1) j)
        ((layout (field p l)).tab (fun i => head f i))
      exact ih.map (fun i => head f i)
        (by intro i j e; simpa only [number_cons, Function.onFun_apply,
          Nat.add_lt_add_iff_right] using e)
    have ascend : (Series.natural p).explore.Pairwise ((· < ·)) := by
      change (List.finRange p).Pairwise _
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj h
      simp; exact h
    apply ascend.map (fun b => (layout (field p l)).tab (fun i => head b i))
    intro i j e x hx y hy
    rcases (he i _).mp hx with ⟨ix,rfl⟩
    rcases (he j _).mp hy with ⟨iy,rfl⟩
    rw [number_cons,number_cons]
    have hp := number_lt ix
    have hb : p^l*(i.val+1) ≤ p^l*j.val :=
      Nat.mul_le_mul_left _ (by exact e)
    rw [Nat.mul_add,Nat.mul_one] at hb
    omega

theorem field_add (p i k : ℕ) : field p (i+k) = field p i ++ field p k := by
  induction i with
  | zero => simp [field]
  | succ i ih => rw [Nat.add_right_comm,field,field,List.cons_append,ih]
-- direct Equiv splitting blocks, arithmetic correspondence
noncomputable def binary (p : ℕ) (i k : ℕ) : Block p i × Block p k ≃ Block p (i+k) :=
  (Dims.Union ..).trans (Equiv.cast (congrArg Pin (field_add p i k).symm))

theorem schedule {i k : ℕ} {X : Type} (f : Block p (i+k) → X) :
    (layout (field p (i+k))).tab f =
      ((layout (field p i)).cart (layout (field p k))).tab (f ∘ binary p i k) := by
  -- cast of f input
  suffices z : ∀ (g : Tape) (e : field p i++field p k=g) (f : Pin g→X),
    (layout g).tab f = ((layout (field p i)).cart (layout (field p k))).tab
      (f ∘ ((Dims.Union _ _).trans (Equiv.cast (congrArg Pin e)))) by apply z; exact (field_add p i k).symm
  rintro _ rfl f
  exact tab_cat ..
end Adic

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Task
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Algorithms on prefix tree encodings

A Task quantifies over a ghost parameter; e.g. at all x in a mathematical specification
domain the program must run taking the tree query(x) to reply(x) with budget ∝ budget(x)+1.
Thus it specifies the procedure directly on encoded inputs; no computable promise
recognition is required. It must work on top of parked data on *all* stacks, and clean
up all auxiliary work. Different algorithms can compose without assumptions about the
number of stacks they privately use. The compile theorem automatically takes care of
finiteness.

A common example (`Easy` below) is when the parameter is the input itself and time is
allowed linear in its encoded size. We use the typeclass `Codec` for most examples;
for example, a pair always costs one more constructor than the concatenation of the
two top-level encodings. We don't need to require that a Codec is injective; we reason
directly about particular encodings and the final theorem will ask for exactly the
output letters. No decoding step is implicit between composing procedures.
-/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
variable {X Y Z : Type*}

export Codec (send)

end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Fold
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code

section Sums
variable {X Y : Type*}

theorem costSum_le {t u : X → ℕ} {s : List X} (h : ∀ i ∈ s, t i ≤ u i) :
    costSum t s ≤ costSum u s := by
  induction s with
  | nil => exact le_rfl
  | cons x s ih =>
    simp only [List.mem_cons] at h
    exact Nat.add_le_add (h _ (Or.inl rfl)) (ih (fun i hi => h _ (Or.inr hi)))

end Sums

end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_List
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code

namespace Task
variable {X : Type*}

theorem lenConst {b : ℕ} {e : X → Tree} (h : ∀ x, (e x).count ≤ b) :
    ∀ l : List X, (forest e l).count ≤ (b+1)*l.length+1 := by
  intro l; induction l with
  | nil => simp [Tree.count]
  | cons x l ih =>
    simp only [forest_cons, Tree.count, List.length_cons, Nat.mul_add, Nat.mul_one]
    specialize h x
    omega

end Task

end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Bits_Small
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Bits

open Code

noncomputable def shift (i : Tally × Word) := fill false i.1 ++ i.2

@[fun_prop]
theorem easy_shift {X : Type*} [Codec X] {f : X → Tally × Word} (h : Easy f) :
    Easy (fun x => shift (f x)) := by unfold shift; fun_prop

@[simp]
theorem shift_value (i z) :
    value (shift (i,z)) = 2^i.length*value z := by simp [shift, fill_eq,value_append]

/-- multiplication by a fixed natural. large constant acceptable. -/
noncomputable def scale (n : ℕ) (w : Word) : Word :=
  match n with
  | 0 => []
  | k+1 => add (w,scale k w)

theorem scale_exact (k w) : value (scale k w)=k*value w := by
  induction k with
  | zero => simp [scale]
  | succ k ih => rw [scale,add_val,ih,Nat.add_mul]; simp [add_comm]

-- don't add to fun_prop? has param n treated main? define with n fixed by comp
@[fun_prop]
theorem easy_scale {X : Type*} (k : ℕ) [Codec X] {f : X→Word} (h : Easy f) :
    Easy (fun x => scale k (f x)) := by
  induction k <;> unfold scale
  · exact Easy.const _
  fun_prop

variable {p : ℕ}

noncomputable def nextnum (k : Fin p) (b : Bool) : ℕ := 2*k.val+digit b

theorem next_bound (k : Fin p) (b : Bool) :
    nextnum k b < p+p := by unfold nextnum; have := k.isLt; have := digit_le b; omega

/-- One step of MSB-first quotient by fixed positive p. -/
noncomputable def divide (b : Bool) (k : Fin p) : Fin p × List Bool :=
  (⟨if p ≤ nextnum k b then nextnum k b-p else nextnum k b, by
    split
    · have := next_bound k b; omega
    · omega⟩,
   [decide (p ≤ nextnum k b)])

theorem divide_one (b : Bool) (k : Fin p) :
    ∃ x d, divide b k = (x,[d]) ∧ 2*k.val+digit b=p*digit d+x.val := by
  refine ⟨_,_,rfl,?_⟩
  by_cases h : p≤nextnum k b
  · simp only [h, decide_true,↓reduceIte,d1,mul_one]
    change 2*k.val+digit b = p+(2*k.val+digit b-p)
    exact (Nat.add_sub_of_le h).symm
  · simp only [ite_eq_right h, decide_eq_false h,d0, Nat.mul_zero,Nat.zero_add]
    rfl

-- number of a big-endian word
noncomputable def backvalue (l : Word) : ℕ := value l.reverse

theorem back_cons (b : Bool) (l : Word) :
    backvalue (b::l)=backvalue l+2^l.length*digit b := by
  simp [backvalue,value_append]

theorem divide_list (l : Word) (k : Fin p) :
    let i := machine divide (l,k)
    i.1.length=l.length ∧
    2^l.length*k.val+backvalue l=p*backvalue i.1+i.2.val := by
  dsimp only
  induction l generalizing k with
  | nil => simp [machine_nil,backvalue]
  | cons b l ih =>
    obtain ⟨a,d,h,e⟩ := divide_one b k
    obtain ⟨o,k',hh⟩ : ∃ o k', machine divide (l,a)=(o,k') := ⟨_,_,rfl⟩
    specialize ih a
    simp only [machine_cons,h,hh,List.cons_append,List.nil_append,List.length_cons,back_cons,pow_succ]
    rw [hh] at ih
    dsimp only at ih
    rw [ih.1,Nat.mul_add,Nat.mul_assoc]
    have heq := congrArg (fun x => 2^l.length*x) e
    simp only [Nat.mul_add] at heq
    rw [Nat.mul_left_comm p] -- try
    constructor
    · rfl
    omega

/-- only for fixed p (the finite control compiles its table); expose quotient with
exactly the length of l. -/
noncomputable def qword [NeZero p] (l : Word) : Word :=
  (machine divide (l.reverse,(0 : Fin p))).1.reverse

-- need p explicit, Lean def p implicit doesn't occur? qword (p:=p).
@[fun_prop]
theorem easy_qword {X : Type*} [NeZero p] [Codec X] {f : X → Word} (h : Easy f) :
    Easy (fun x => qword (p:=p) (f x)) := by
  let g := fun x => machine divide ((f x).reverse,(0 : Fin p))
  have hg : Easy g := by
    apply Easy.machine
    fun_prop
  change Easy (fun x => (g x).1.reverse)
  fun_prop

theorem qword_value [NeZero p] (l : Word) : value (qword (p:=p) l)=value l/p := by
  unfold qword
  change backvalue _=_
  have he := (divide_list l.reverse (0 : Fin p)).2
  rw [Fin.val_zero,Nat.mul_zero,Nat.zero_add,show backvalue l.reverse=value l by simp [backvalue]] at he
  rw [he,Nat.add_comm (p*_),Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (NeZero.ne p)),
    Nat.div_eq_of_lt _]
  · simp
  · exact Fin.isLt _

end Bits

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Adic_Finite
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Adic
open Code IntegerMultiplication.Port
variable {p : ℕ} [NeZero p]
theorem positive_p (p : ℕ) [NeZero p] : 0<p := Nat.pos_of_ne_zero (NeZero.ne _)

noncomputable def eqzip (x y : Raw p) :=
  (cutLists (ruler x,zipSafe (0:Fin p) (0:Fin p) (x,y))).1

theorem eqZipped (x y : Raw p) (h : x.length=y.length) :
    eqzip x y=x.zip y := by
  apply List.ext_getElem
  · simp [eqzip,cutLists,ruler_length,zipSafe,h]
  intro i e s
  have u : i<x.length := by simpa [h.symm] using s
  simp [eqzip,cutLists,ruler_length,zipSafe,u,List.getElem_append_left, show i<y.length by rwa [← h]]

@[fun_prop] theorem easy_eqzip {X : Type*} [Codec X] {x y : X → Raw p} (a : Easy x) (b : Easy y) :
    Easy (fun i => eqzip (x i) (y i)) := by
  apply (easy_cut (g:=fun i => (ruler (x i),zipSafe (0:Fin p) 0 (x i,y i))) ?_).fstCompose
  fun_prop

noncomputable def linear (m n : ℕ) (s : Fin (m+n+1)) (d : Fin p × Fin p) :=
  m*d.1.val + n*d.2.val + s.val
omit [NeZero p] in
theorem closed (m n) (s : Fin (m+n+1)) (d : Fin p × Fin p) :
    linear m n s d < p*(m+n+1) := by
  have k := d.1.isLt
  have l := d.2.isLt
  have q := s.isLt
  have h1 : m*(d.1.val+1) ≤ m*p := Nat.mul_le_mul_left _ k
  have h2 : n*(d.2.val+1) ≤ n*p := Nat.mul_le_mul_left _ l
  unfold linear
  rw [Nat.mul_add, Nat.mul_one] at h1 h2
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm p m,Nat.mul_comm p n, Nat.mul_one p]
  omega

noncomputable def combination (m n : ℕ) (d : Fin p × Fin p) (s : Fin (m+n+1)) :
    Fin (m+n+1) × List (Fin p) :=
  (⟨linear m n s d / p, by
      rw [Nat.div_lt_iff_lt_mul (positive_p p)]
      rw [mul_comm]; apply closed⟩,
    [⟨linear m n s d%p, Nat.mod_lt _ (positive_p _)⟩])

theorem hit (m n : ℕ) (d : Fin p × Fin p) (s : Fin (m+n+1)) :
    ∃ k t, combination m n d s=(k,[t]) ∧
      linear m n s d=t.val + p*k.val := by
  refine ⟨_,_,rfl,?_⟩
  exact (Nat.mod_add_div ..).symm

theorem run_lin (m n : ℕ) (x y : Raw p) (h : x.length=y.length) (s : Fin (m+n+1)) :
    let z := machine (combination m n) (x.zip y,s)
    z.1.length=x.length ∧
    m*code x+n*code y+s.val=code z.1+p^x.length*z.2.val := by
  induction x generalizing y s with
  | nil =>
    cases y <;> simp [code,machine_nil] at *
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      simp only [List.length_cons,Nat.add_left_inj] at h
      obtain ⟨k,t,e,d⟩ := hit m n (a,b) s
      obtain ⟨u,v,j⟩ : ∃ u v, machine (combination m n) (x.zip y,k)=(u,v) := ⟨_,_,rfl⟩
      specialize ih y h k
      rw [j] at ih
      simp only [List.zip_cons_cons,machine_cons,e,j,List.singleton_append,List.length_cons,code,ih.1,true_and,pow_succ, Nat.mul_comm _ p]
      dsimp only [linear] at d
      calc
       _ = m*a.val + n*b.val + s.val + p*(m*code x+n*code y) := by ring
       _ = _ := by
        rw [d]
        rw [show t.val+p*k.val + p*(m*code x+n*code y)=
          t.val+p*(m*code x+n*code y+k.val) by ring,ih.2]; ring -- ih let
noncomputable def merge (m n) (a : Fin (m+n+1)) (i : Raw p × Raw p) :=
  machine (combination m n) (eqzip i.1 i.2,a)
@[fun_prop] theorem easy_merge {X : Type*} (m n) (u : Fin (m+n+1)) [Codec X] {k : X→Raw p × Raw p} (e : Easy k) :
    Easy (fun i => merge m n u (k i)) := by unfold merge; fun_prop

theorem merged (m n) (a : Fin (m+n+1)) (x y : Raw p) (h : x.length=y.length) :
    (merge m n a (x,y)).1.length=x.length ∧
    m*code x+n*code y+a.val=code (merge m n a (x,y)).1 + p^x.length*(merge m n a (x,y)).2.val := by
  simpa only [merge,eqZipped x y h] using run_lin m n x y h a
end Adic

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Adic_Divide
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Adic
open IntegerMultiplication.Port Code
variable {p : ℕ} [NeZero p]
noncomputable section
-- reverse call multiplication-one transfer states
theorem quotient_hit (a : Nug p) (d : Fin p) (s : Fin a.count) :
    ∃ i : Fin a.count, ∃ u : Fin p,
      a.count*u.val+s.val = d.val+p*i.val := by
  let f := a.own 1
  have hu : IsUnit (a.count:ZMod p) :=
    (ZMod.isUnit_iff_coprime ..).mpr a.side
  let q := hu.unit
  let u : ZMod p := (↑q⁻¹ : ZMod p)*((d.val:ZMod p) - s.val)
  have e : (↑(a.count*u.val+s.val):ZMod p) = ↑d.val := by
    push_cast; rw [ZMod.natCast_zmod_val,show u= _ * _ from rfl, ← mul_assoc,
      ← hu.unit_spec, Units.mul_inv, one_mul,sub_add_cancel]
  have m := congrArg ZMod.val e
  rw [ZMod.val_natCast,ZMod.val_natCast_of_lt d.isLt] at m
  have up := u.val_lt
  have k : a.count*u.val+s.val < p*a.count := by
    have hh : a.count*(u.val+1)≤a.count*p := Nat.mul_le_mul_left _ up
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm _ p] at hh
    have z := s.isLt; omega
  let i := (a.count*u.val+s.val)/p
  have w : 0<p := Nat.pos_of_ne_zero (NeZero.ne _)
  refine ⟨⟨i,(Nat.div_lt_iff_lt_mul w).mpr (by simpa [mul_comm] using k)⟩,
    ⟨u.val,up⟩,?_⟩
  dsimp only [i]
  rw [← m, Nat.mod_add_div]

noncomputable def splitter (a : Nug p) (d : Fin p) (s : Fin a.count) :
    Fin a.count × List (Fin p) :=
  ((quotient_hit a d s).choose,[(quotient_hit a d s).choose_spec.choose])

theorem hit_back (a : Nug p) (d : Fin p) (s : Fin a.count) :
    ∃ i u, splitter a d s = (i,[u]) ∧
      a.count*u.val+s.val=d.val+p*i.val :=
  ⟨_,_,rfl, (quotient_hit a d s).choose_spec.choose_spec⟩

theorem run_back (a : Nug p) (x : Raw p) (s : Fin a.count) :
    let z := machine (splitter a) (x,s)
    z.1.length=x.length ∧
    a.count*code z.1+s.val=code x+p^x.length*z.2.val := by
  induction x generalizing s with
  | nil => simp [machine_nil,code]
  | cons d x ih =>
    obtain ⟨i,u,e,d0⟩ := hit_back a d s
    obtain ⟨g,v,m⟩ : ∃ g v,machine (splitter a) (x,i)=(g,v) := ⟨_,_,rfl⟩
    specialize ih i
    rw [m] at ih
    simp [machine_cons,e,m,code,ih.1,pow_succ]
    calc
     _ = a.count*u.val+s.val+p*(a.count*code g) := by ring
     _ = d.val+p*(a.count*code g+i.val) := by rw [d0]; ring
     _ = _ := by rw [ih.2]; ring

noncomputable def part (a : Nug p) (x : Raw p) : Raw p :=
  (machine (splitter a) (x,⟨0,Nat.pos_of_ne_zero a.pos⟩)).1
@[fun_prop] theorem easy_part {X : Type*} (a : Nug p) [Codec X] {v : X→Raw p} (m : Easy v) :
    Easy (fun x => part a (v x)) := by unfold part; fun_prop
@[simp] theorem part_len (a : Nug p) (v : Raw p) : (part a v).length=v.length :=
  (run_back a v _).1
theorem part_apply (a : Nug p) (v : Raw p) :
    (code (part a v) : Tower p v.length) = (↑(a.own v.length)⁻¹ : Tower p v.length)*code v := by
  -- choose k
  have h := (run_back a v (⟨0,Nat.pos_of_ne_zero a.pos⟩)).2
  simp only [Nat.add_zero] at h
  change a.count*code (part a v)=code v+p^v.length*_ at h
  let Z := Tower p v.length
  have e := congrArg (fun x : ℕ => (x:Z)) h
  unfold Z Tower at e
  push_cast at e
  have m : (p:Z)^v.length=0 := by exact_mod_cast ZMod.natCast_self (p^v.length)
  rw [m,zero_mul,add_zero, ← Nug.identifies a] at e
  rw [← e]
  rw [← mul_assoc,Units.inv_mul,one_mul]

noncomputable def shade (d : Fin p) : Fin p := ⟨p-1-d.val,by have := d.isLt; omega⟩
noncomputable def veil (x : Raw p) := x.map shade

omit [NeZero p] in
theorem covered (x : Raw p) :
    code (veil x)+code x+1=p^x.length := by
  induction x with
  | nil => rfl
  | cons d x ih =>
    rw [veil,List.map_cons,← show veil x = List.map shade x from rfl,code,List.length_cons,code,pow_succ',← ih]
    rw [Nat.mul_add,Nat.mul_add]
    change p-1-d.val+p*_+_+_=_
    have := d.isLt
    omega

omit [NeZero p] in
@[simp] theorem length_veil (x : Raw p) : (veil x).length=x.length := by simp [veil]
omit [NeZero p] in
@[fun_prop] theorem easy_veil {X : Type*} [Codec X] {u : X→Raw p} (e : Easy u) :
    Easy (fun x => veil (u x)) := easy_map e (Easy.finite _)
end
end Adic

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Adic_Packet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Adic
open IntegerMultiplication.Port Code
variable {p : ℕ} [NeZero p]

noncomputable def Holds (j : ℕ) (x : Raw p) (a : Tower p j) := x.length=j ∧ (code x:Tower p j)=a
namespace Holds
variable {j : ℕ} {x y : Raw p} {a b : Tower p j}
omit [NeZero p] in
theorem length (h : Holds j x a) : x.length=j := h.1
omit [NeZero p] in
theorem reads (h : Holds j x a) : (code x:Tower p j)=a := h.2
omit [NeZero p] in
theorem single (h : Holds j x a) (d : Holds j y a) : x=y := by
  have p0 := congrArg (ZMod.val (n:=p^j)) (h.2.trans d.2.symm)
  apply uniq _ (h.1.trans d.1.symm)
  simpa only [ZMod.val_natCast_of_lt (h.1 ▸ limit x), ZMod.val_natCast_of_lt (d.1 ▸ limit y)] using p0
theorem std (x : Block p j) : Holds j (least x) (index p j x) :=
  ⟨length' _, rfl⟩
theorem stdRev (x : Tower p j) : Holds j (least ((index p j).symm x)) x :=
  by simpa only [Equiv.apply_symm_apply] using std ((index p j).symm x)
end Holds

noncomputable section

noncomputable def add (m n) (a : ℕ) (h : a < m+n+1) (s : Raw p × Raw p) := (merge m n ⟨a,h⟩ s).1

@[fun_prop] theorem easy_mix {X : Type*} (m n a) (h : a < m+n+1) [Codec X] {g : X→Raw p × Raw p} (e : Easy g) :
    Easy (fun x => add m n a h (g x)) := (easy_merge _ _ _ e).fstCompose

theorem merge_core (m n) (a : Fin (m+n+1)) (x y : Raw p) {j : ℕ} {v w : Tower p j}
    (h : Holds j x v) (e : Holds j y w) :
    Holds j (merge m n a (x,y)).1 ((m:ℕ)*v+(n:ℕ)*w+(a.val:ℕ)) := by
  obtain ⟨hs,hv⟩ := merged m n a x y (h.length.trans e.length.symm)
  refine ⟨hs.trans h.length,?_⟩
  suffices eq : (m:Tower p j)*↑(code x) + n*↑(code y) + ↑a.val =
      (code (merge m n a (x,y)).1: Tower p j) by rw [← h.reads, ← e.reads,eq]
  rw [h.length] at hv
  have eq := congrArg (fun x : ℕ => (x:Tower p j)) hv
  have z : ((p:Tower p j)^j)=0 := by exact_mod_cast ZMod.natCast_self (p^j)
  unfold Tower at eq
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,z,zero_mul,add_zero] using eq

variable {j : ℕ} {x y : Raw p} {v w : Tower p j}
theorem sum (m n a) (d : a < m+n+1) (h : Holds j x v) (e : Holds j y w) :
    Holds j (add m n a d (x,y)) ((m:ℕ)*v+(n:ℕ)*w+(a:ℕ)) :=
  merge_core m n ⟨a,d⟩ x y h e

theorem divided (a : Nug p) (h : Holds j x v) :
    Holds j (part a x) ((↑(a.own j)⁻¹ : Tower p j)*v) := by
  obtain ⟨r,e⟩ := h; subst j
  exact ⟨part_len ..,by rw [part_apply,e]⟩
omit [NeZero p] in
theorem turned (h : Holds j x v) :
    Holds j (veil x) (-1-v) := by
  obtain ⟨r,e⟩ := h
  refine ⟨by simp [r],?_⟩
  have eq := covered x; rw [r] at eq
  have hu := congrArg (fun x : ℕ => (x:ZMod (p^j))) eq
  simp only [Nat.cast_add,Nat.cast_one,ZMod.natCast_self,e] at hu
  apply eq_sub_of_add_eq
  apply eq_neg_of_add_eq_zero_left hu

noncomputable def negative (x : Raw p) := add 1 0 1 (by decide) (veil x,x)
@[fun_prop] theorem easy_negative {X : Type*} [Codec X] {f : X→Raw p} (h : Easy f) :
    Easy (fun x => negative (f x)) := by unfold negative; fun_prop
theorem neg_correct (h : Holds j x v) : Holds j (negative x) (-v) := by
  simpa only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero, show -1-v+1=-v by abel,negative] using
    sum 1 0 1 (by decide) (turned h) h

noncomputable def applyScale (a : Span p) (x : Raw p) :=
  let g := add a.top.count 0 0 (by omega) (x,x)
  let k := part a.down g
  bif a.neg then negative k else k

@[fun_prop] theorem easy_scale {X : Type*} (a : Span p) [Codec X] {f : X→Raw p} (h : Easy f) :
    Easy (fun i => applyScale a (f i)) := by unfold applyScale; cases a.neg <;> simp <;> fun_prop

theorem scaled (a : Span p) (h : Holds j x v) : Holds j (applyScale a x) (a.land j*v) := by
  have e0 := sum a.top.count 0 0 (by omega) h h
  simp only [Nat.cast_zero,zero_mul,add_zero] at e0
  have e := divided a.down e0
  unfold applyScale
  -- commute
  unfold Span.land Span.fold Span.polarity
  cases a.neg
  · simpa [Nug.identifies,mul_left_comm,mul_assoc] using e
  simpa [Nug.identifies,mul_left_comm,mul_assoc] using neg_correct e
end
end Adic

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Chunk
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open Prog
namespace Piecework
variable {X : Type*}
theorem prescribed (l : List (List X)) :
    segment (l.map (tally ∘ List.length)) l.flatten=(l,[]) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,segment,List.flatten_cons,Function.comp_apply,cut_of_length _ _ _ (tally_length _)]
    simp [ih] -- c replaced

end Piecework
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Filter
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Bits.instFiniteStateFin
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
namespace Ribbon
variable {A B : Type*} [Codec A] [Codec B] [DecidableEq A] [FiniteState A]

/-- get one stream by keys already in left components -/
noncomputable def keep (a : A) (i : A × B) : List B :=
  bif decide (i.1=a) then [i.2] else []
noncomputable def read (a : A) (l : List (A×B)) :=
  (l.map (keep a)).flatten

@[fun_prop] theorem easyKeep (a : A) {I : Type*} [Codec I] {v : I → A × B} (h : Easy v) :
    Easy (fun i => keep a (v i)) := by
  have u := h.fstCompose.compose (Easy.finite (fun k => decide (k=a)))
  exact (u.pair h).compose (Easy.ifst (Easy.const _) (by fun_prop : Easy (fun i : A×B => [i.2])))

@[fun_prop] theorem easyRead (a : A) {I : Type*} [Codec I] {v : I→List (A×B)} (h : Easy v) :
    Easy (fun i => read a (v i)) := by unfold read; fun_prop

noncomputable def width (a : A) (l : List A) := List.map (fun b => if b=a then [()] else []) l
noncomputable def dress (a : A) (i : List A × List B) :=
  (Piecework.segment (width a i.1) i.2).1

theorem easyDress (a : A) : Easy (dress (B:=B) a) := by
  have e : Easy (fun b => if b=a then [()] else []) := Easy.finite _
  unfold dress width
  fun_prop

omit [Codec A] [Codec B] [FiniteState A] in
theorem frame (a : A) (l : List (A×B)) :
    dress a (l.map Prod.fst,read a l) = l.map (keep a) := by
  unfold dress read width
  have K : ((fun b => if b=a then [()] else []) ∘ (Prod.fst : A × B → A)) =
      (tally ∘ List.length ∘ keep a) := by
    funext x; unfold keep; by_cases e : x.1=a <;> simp [Function.comp_def,e,tally,List.replicate_succ]
  rw [List.map_map,K,
      show List.map (tally ∘ List.length ∘ keep a) l =
        (l.map (keep a)).map (tally ∘ List.length) by simp [Function.comp_def],
      Piecework.prescribed]

-- combine partial list columns pointwise
noncomputable def gather (i : List (List B) × List (List B)) :=
  List.map (fun p => p.1 ++ p.2) (zipSafe [] [] i)
-- zipSafe includes extra empty tail; adjust by taking ruler of first list
noncomputable def unite (i : List (List B) × List (List B)) :=
  (cutLists (ruler i.1,gather i)).1

@[fun_prop] theorem easyUnite {I : Type*} [Codec I] {f : I→List (List B) × List (List B)} (u : Easy f) :
    Easy (fun i => unite (f i)) := by
  let x := fun i => (ruler (f i).1,gather (f i))
  have h : Easy x := ((Easy.ruler u.fstCompose).pair (by unfold gather; fun_prop)) -- name
  exact (easy_cut h).fstCompose

omit [Codec B] in
theorem combine {X : Type*} (l : List X) (f g : X→List B) :
    unite (l.map f,l.map g) = l.map (fun a => f a ++ g a) := by
  apply List.ext_getElem
  · simp [unite,gather,cutLists,ruler_length,zipSafe]
  intro i hi he
  have e : i<l.length := by simpa using he
  simp [unite,gather,cutLists,ruler_length,zipSafe,e, List.getElem_append_left]

noncomputable def collect (l : List A) (v : A × B) := if v.1∈l then [v.2] else []

omit [Codec A] [FiniteState A] in
omit [Codec B] in
theorem collecting (q : List (A × B)) (a : A) (l : List A) (h : a∉l) :
    unite (q.map (keep a),q.map (collect l)) = q.map (collect (a::l)) := by
  rw [combine]
  refine List.map_inj_left.mpr ?_
  intro k _
  by_cases e : k.1=a
  · simp [e,keep,collect,h]
  by_cases g : k.1∈l <;> simp [keep,e,collect,g]

end Ribbon
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Bound
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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
/-- Constants-uniform real budget. Includes positivity property ≥1.
Auxiliary measure to avoid ceilings in algorithm algebra; interoperates
with Task natural budgets. -/
noncomputable def Sized (a : X → ℝ) (p q : X → Tree) :=
  (∀ x, 1 ≤ a x) ∧ ∃ b : X → ℕ, Task b p q ∧ ∃ K : ℕ, ∀ x, (b x:ℝ)+1 ≤ (K:ℝ)*a x

namespace Sized
variable {a d : X → ℝ} {b c : X → ℕ} {p q r : X → Tree}

theorem adapts (h : Sized a p q) (hd : ∀ x, 1 ≤ d x)
    (J : ℕ) (e : ∀ x, a x ≤ (J:ℝ)*d x) : Sized d p q := by
  obtain ⟨_,b,h,K,u⟩ := h
  refine ⟨hd,b,h,K*J,fun x => le_trans (u x) ?_⟩
  simp only [Nat.cast_mul, mul_assoc]; gcongr; exact e x

theorem mono (h : Sized a p q) (e : ∀ x, a x ≤ d x) : Sized d p q :=
  h.adapts (fun x => (h.1 x).trans (e x)) 1 (by simpa)

theorem along (h : Sized a p q) (f : Y → X) :
    Sized (fun x => a (f x)) (fun x => p (f x)) (fun x => q (f x)) := by
  obtain ⟨i,b,h,D,v⟩ := h
  exact ⟨fun x => i _,_,h.on f,D,fun x => v _⟩

theorem thenDo (h : Sized a p q) (e : Sized d q r) :
    Sized (fun x => a x+d x) p r := by
  obtain ⟨i,b,h,J,u⟩ := h
  obtain ⟨v,c,e,K,w⟩ := e
  refine ⟨fun x => le_add_of_le_of_nonneg (i x) (by specialize v x; linarith),
    _, h.compose e,J+K,fun x => ?_⟩
  dsimp only; push_cast
  specialize u x; specialize w x
  have H : 0≤(J:ℝ)*d x := by have := v x; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have Z : 0≤(K:ℝ)*a x := by have := i x; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  linarith

theorem chain (h : Sized a p q) (e : Sized a q r) : Sized a p r :=
  (h.thenDo e).adapts h.1 2 (fun x => by norm_num <;> linarith)

theorem size_shield (h : ∃ D : ℕ, ∀ x : X, ((p x).count:ℝ) ≤ (D:ℝ)*a x)
    (ha : ∀ x, 1≤a x) (e : Task (fun x => (p x).count) p q) :
    Sized a p q := by
  obtain ⟨D,d⟩ := h
  refine ⟨ha,_,e,D+1,fun x => ?_⟩
  push_cast; specialize d x; specialize ha x; linarith

theorem impact (h : Sized a p q) (e : ∃ D : ℕ, ∀ x : X, ((p x).count:ℝ) ≤ (D:ℝ)*a x) :
    ∃ D : ℕ, ∀ x : X, ((q x).count:ℝ) ≤ (D:ℝ)*a x := by
  obtain ⟨_,b,ht,D,u⟩ := h; obtain ⟨E,i⟩ := e; obtain ⟨C,f⟩ := ht.sizeBound
  refine ⟨E+C*D,fun x => ?_⟩
  calc
   _ ≤ ((p x).count:ℝ)+(C:ℝ)*((b x:ℝ)+1) := by exact_mod_cast f x
   _ ≤ (E:ℝ)*a x + (C:ℝ)*((D:ℝ)*a x) := by gcongr; exacts [i x,u x]
   _ = _ := by push_cast <;> ring

end Sized
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Carry
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
variable {X Y Z : Type*}
noncomputable def Volume (a : X → ℝ) (p : X → Tree) :=
  ∃ D : ℕ, ∀ x, ((p x).count:ℝ) ≤ (D:ℝ)*a x
variable {a d : X → ℝ} {p q r s t : X → Tree}
namespace Volume
theorem along (h : Volume a p) (f : Y → X) : Volume (a ∘ f) (p ∘ f) := by
  obtain ⟨n,u⟩ := h; exact ⟨n,fun _ => u _⟩
theorem fork (h : Volume a p) (e : Volume a q) (ha : ∀x, 1≤a x) :
    Volume a (fun x => Tree.fork (p x) (q x)) := by
  obtain ⟨B,b⟩ := h; obtain ⟨C,c⟩ := e
  refine ⟨B+C+1,fun x => ?_⟩
  simp only [Tree.count, Nat.cast_add, Nat.cast_one]
  linarith [b x,c x,ha x]
theorem left (h : Volume a (fun x => Tree.fork (p x) (q x))) : Volume a p := by
  obtain ⟨B,b⟩ := h
  refine ⟨B,fun x => le_trans ?_ (b x)⟩
  exact_mod_cast (show (p x).count ≤ (p x).count+(q x).count+1 by omega)
theorem right (h : Volume a (fun x => Tree.fork (p x) (q x))) : Volume a q := by
  obtain ⟨B,b⟩ := h
  refine ⟨B,fun x => le_trans ?_ (b x)⟩
  dsimp only [Tree.count]
  exact_mod_cast Nat.le_add_left _ _ |>.trans (Nat.le_succ ..) -- orient
end Volume

/-- Allowance covers the whole packet as well as the update. -/
structure Carries (a : X → ℝ) (p q : X → Tree) : Prop where
  runs : Sized a p q
  small : Volume a p

namespace Carries
theorem budget (h : Carries a p q) : ∀ x,1 ≤ a x := h.runs.1
theorem out (h : Carries a p q) : Volume a q := h.runs.impact h.small
theorem sequence (h : Carries a p q) (e : Sized a q r) : Carries a p r :=
  ⟨h.runs.chain e,h.small⟩
theorem chain (h : Carries a p q) (e : Carries a q r) : Carries a p r :=
  h.sequence e.runs

theorem cheap (ha : ∀x,1≤a x) (h : Volume a p)
    (q : X → Tree) (d : Task (fun x => (p x).count) p q) : Carries a p q :=
  ⟨Sized.size_shield h ha d,h⟩

theorem idles (ha : ∀x,1≤a x) (h : Volume a p) : Carries a p p :=
  cheap ha h _ Task.self

theorem slide (h : Carries a p q) (g : Y→X) : Carries (a ∘ g) (p ∘ g) (q ∘ g) :=
  ⟨h.runs.along _,h.small.along _⟩

theorem larger (h : Carries a p q) (g : ∀x,a x≤d x) : Carries d p q := by
  refine ⟨h.runs.mono g,?_⟩
  obtain ⟨u,hh⟩ := h.small
  exact ⟨u,fun x => (hh x).trans (by gcongr; exact g _)⟩

theorem times (h : Carries a p q) (hd : ∀x,1≤d x) (n : ℕ)
    (g : ∀x,a x≤ (n:ℝ)*d x) : Carries d p q := by
  refine ⟨h.runs.adapts hd n g,?_⟩
  obtain ⟨u,hh⟩ := h.small
  exact ⟨u*n,fun x => (hh x).trans (by push_cast; rw [mul_assoc]; gcongr; exact g _)⟩

-- constructors and projections
theorem first (h : Carries a p q) (e : Volume a r) :
    Carries a (fun x => Tree.fork (p x) (r x)) (fun x => Tree.fork (q x) (r x)) := by
  obtain ⟨i,u,d,K,D⟩ := h.runs
  exact ⟨⟨i,u,d.left _,K,D⟩, h.small.fork e h.budget⟩

theorem swap (ha : ∀ x,1≤a x) (h : Volume a p) (e : Volume a r) :
    Carries a (fun x => Tree.fork (p x) (r x)) (fun x => Tree.fork (r x) (p x)) := by
  apply cheap ha (h.fork e ha)
  exact (Task.exchange p r).mono (by simp [Tree.count])

theorem second (h : Carries a p q) (e : Volume a r) :
    Carries a (fun x => Tree.fork (r x) (p x)) (fun x => Tree.fork (r x) (q x)) :=
  ((swap h.budget e h.small).chain (h.first e)).chain (swap h.budget h.out e)

theorem twice (h : Carries a p q) (g : Carries a p r) :
    Carries a p (fun x => Tree.fork (q x) (r x)) :=
  (cheap h.budget h.small _ (Task.copy p)).chain
    ((h.first h.small).chain (g.second h.out))

theorem dropLeft (ha : ∀ x,1≤a x) (h : Volume a p) (e : Volume a r) :
    Carries a (fun x => Tree.fork (p x) (r x)) r :=
  cheap ha (h.fork e ha) _ ((Task.dropLeft p r).mono (fun x => by simp [Tree.count]; omega))
theorem dropRight (ha : ∀ x,1≤a x) (h : Volume a p) (e : Volume a r) :
    Carries a (fun x => Tree.fork (p x) (r x)) p :=
  cheap ha (h.fork e ha) _ ((Task.dropRight p r).mono (fun x => by simp [Tree.count]))

theorem func [Codec Y] [Codec Z] {y : X → Y} (ha : ∀ x,1≤a x) (h : Volume a (fun x => send (y x)))
    (f : Y→Z) (hf : Easy f) : Carries a (fun x => send (y x)) (fun x => send (f (y x))) :=
  cheap ha h _ (Task.on hf _)

end Carries
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Train
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
variable {X Y Z : Type*}
-- card budget, reserve 1 even for empty
noncomputable def cars (a : X → ℝ) (l : List X) :=
  (l.map a).sum + 1
@[simp] theorem cars_nil (a : X → ℝ) : cars a []=1 := by simp [cars]
@[simp] theorem cars_cons (a : X → ℝ) (x l) :
    cars a (x::l) = a x + cars a l := by simp [cars, add_assoc]
theorem cars_pos {a : X → ℝ} (e : ∀ x,0≤a x) (l : List X) : 1 ≤ cars a l := by
  induction l with
  | nil => simp
  | cons x l ih => rw [cars_cons]; linarith [e x]
@[simp] theorem cars_map (a : X→ℝ) (f : Y→X) (l : List Y) :
    cars a (l.map f) = cars (fun x => a (f x)) l := by induction l <;> simp_all

@[simp] theorem cars_fixed (c : ℝ) (l : List X) : cars (fun _ => c) l = (l.length:ℝ)*c+1 := by
  induction l with
  | nil => simp
  | cons x l ih => rw [cars_cons,ih,List.length_cons,Nat.cast_add,Nat.cast_one]; ring

open _root_.OAI.Computability.IntegerMultiplication.Code.Task
namespace Volume
variable {p : X→Tree} {a : X→ℝ}
theorem car (h : Volume a p) (e : ∀x, 1≤a x) :
    Volume (cars a) (Task.forest p) := by
  obtain ⟨D,hh⟩ := h
  refine ⟨D+1,fun l => ?_⟩
  induction l with
  | nil => simp [Tree.count]
  | cons x l ih =>
    rw [forest_cons,cars_cons,Tree.count]
    specialize hh x; specialize e x
    push_cast at *
    linarith
end Volume
namespace Carries
variable {a d : X → ℝ} {p q r : X → Tree}
theorem transfer (h : Carries a p q) :
    Carries (cars a) (forest p) (forest q) := by
  have hp := h.small.car h.budget
  refine ⟨?_,hp⟩
  obtain ⟨e,b,hc,D,u⟩ := h.runs
  have v (x) : 0 ≤ a x := le_trans (by norm_num) (e x)
  obtain ⟨H,hh⟩ := hp
  have hu := Task.mapTask (X:=X) Unit (fun _ => p) (fun _ => q) (a := fun _ => b)
    (B := fun _ _ => True) (hc.on fun i : {x : Unit × X // True} => i.val.2)
  refine ⟨cars_pos v,_, hu.on (fun l : List X => ⟨((),l),by simp⟩), D+H+1, fun l => ?_⟩
  have cost : ((costSum b l:ℕ):ℝ) ≤ D * cars a l := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [costSum_cons,Nat.cast_add,cars_cons,mul_add]
      apply add_le_add _ ih; specialize u x; linarith
  dsimp only; push_cast
  specialize hh l; have := cars_pos v l
  linarith

/-- Lift to dependent family with varying X over parameters. -/
theorem nested {I : Type*} {A : I → Type*} {a : (i : I) → A i → ℝ} {p q : (i : I) → A i → Tree}
    (h : Carries (fun s : Sigma A => a s.1 s.2) (fun s => p s.1 s.2) (fun s => q s.1 s.2)) :
    Carries (fun s : Σ i, List (A i) => cars (a s.1) s.2) (fun s => forest (p s.1) s.2)
      (fun s => forest (q s.1) s.2) := by
  let lum (s : Σ i, List (A i)) := s.2.map (Sigma.mk s.1)
  simpa [Function.comp_def,lum] using h.transfer.slide lum

end Carries
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Encode
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.space _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Finset IntegerMultiplication.Code IntegerMultiplication.Code.Task
variable {A B C X I : Type}
noncomputable def stripe (s : Series A) (t : A→Tree) := forest id (s.tab t)
@[simp] theorem stripe_eq (s : Series A) (v : A→Tree) :
    stripe s v = send (s.tab v) := (forest_send _)

theorem stripe_eq' (s : Series A) [Codec B] (v : A→B) :
    stripe s (fun i => send (v i)) = send (s.tab v) := by
  rw [stripe_eq, ← forest_send, ← forest_send,
    show s.tab (fun i => send (v i)) = List.map send (s.tab v) from (s.map_tab ..).symm,
    forest_map]
  rfl

theorem stripe_simple (s : Series A) (v : A→Tree) :
    stripe s v = forest v s.explore := by simp [stripe,Series.tab]

theorem cart_eq (s : Series A) (t : Series B) (v : A×B→Tree) :
    stripe (s.cart t) v =
      send ((s.tab (fun a => t.tab (fun b => v (a,b)))).flatten) := by rw [stripe_eq,Series.grouped]

theorem many (l : List (List X)) (L n : ℕ) (h : l.length=L)
    (hb : ∀ x∈l,x.length=n) :
    (l.map (tally ∘ List.length))=List.replicate L (tally n) := by
  subst L
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨x,y⟩ := List.forall_mem_cons.mp hb
    rw [List.map_cons, List.length_cons, List.replicate_succ,ih y, Function.comp_apply,x]

-- physical grouping via two Tally counts (can have affine included cost)
noncomputable abbrev Hut := List Tree
noncomputable def brick (x : List Tally × Hut) :=
  (Piecework.segment x.1 x.2).1
@[fun_prop]
theorem brick_task {X : Type*} [Codec X] {f : X→List Tally × Hut} (h : Easy f) :
    Easy (fun i => brick (f i)) := by unfold brick; fun_prop

-- Real query family:
theorem rows {P B : I→Type} (s : (i:I)→Series (P i)) (t : (i:I)→Series (B i))
    (v : (i:I)→P i × B i→Tree) {w : I→ℝ} {input : I→Tree}
    (h : Carries w input (fun i => Tree.fork
        (send (List.replicate ((s i).count) (tally (t i).count)))
        (stripe ((s i).cart (t i)) (v i)))) :
    Carries w input (fun i => stripe (s i)
      (fun p => stripe (t i) fun b => v i (p,b))) := by
  have e := Carries.func (Y:=List Tally × Hut) h.budget
    (y:=fun i => (List.replicate (s i).count (tally (t i).count), ((s i).cart (t i)).tab (v i)))
    (by simpa [send_prod, cart_eq,Series.grouped] using h.out) brick (by unfold brick; fun_prop)
  suffices g : (fun i => send (brick (List.replicate (s i).count (tally (t i).count),
      ((s i).cart (t i)).tab (v i)))) =
    fun i => stripe (s i) fun p => stripe (t i) fun b => v i (p,b) by
    rw [g] at e
    apply h.chain
    simpa [stripe_eq] using e
  funext i
  rw [Series.grouped,brick]
  let l := (s i).tab fun p => (t i).tab fun b => v i (p,b)
  have hh := many l (s i).count (t i).count (Series.card ..) (by
    intro x h; rcases ((s i).elements _ _).mp h with ⟨p,rfl⟩
    exact Series.card ..)
  change send (Piecework.segment _ l.flatten).1 = _
  rw [← hh,Piecework.prescribed]
  exact (by
    simp_rw [stripe_eq]
    rw [← forest_send, ← forest_send]
    change forest send l = forest id (List.map _ _)
    rw [forest_map]
    dsimp only [id]
    -- l.map of send nested
    simp only [l, Series.tab, forest_map])

theorem flatten {P B : I→Type} (s : (i:I)→Series (P i)) (t : (i:I)→Series (B i))
    (v : (i:I)→P i × B i→Tree) {w : I→ℝ} {input : I→Tree}
    (h : Carries w input (fun i => stripe (s i)
      (fun p => stripe (t i) fun b => v i (p,b)))) :
    Carries w input (fun i => stripe ((s i).cart (t i)) (v i)) := by
  let l := fun i => (s i).tab (fun p => (t i).tab fun b => v i (p,b))
  have eq : (fun i => stripe (s i) fun p => stripe (t i) fun b => v i (p,b)) =
      fun i => send (l i) := by
    funext i
    simp_rw [stripe_eq]
    simp only [l, Series.tab,← forest_send,forest_map]
    rfl
  rw [eq] at h
  simpa only [cart_eq,l] using h.chain (Carries.func h.budget h.out List.flatten Easy.flatten)
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Cars
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.space _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Code.Task
variable {I : Type}
theorem stripe_size {A} (s : Series A) (x : A→Tree) (c : ℕ) (h : ∀ a,(x a).count ≤ c) :
    (stripe s x).count ≤ (s.count)*(c+1)+1 := by
  rw [stripe_simple,Series.count,Nat.mul_comm]
  exact lenConst h _

theorem stripe_volume {A : I→Type} (s : (i : I)→Series (A i)) (v : (i : I)→A i→Tree)
    (w : I→ℝ) (h : Volume (fun i : Sigma A => w i.1) (fun i => v i.1 i.2))
    (hw : ∀ i, 1 ≤ w i) :
    Volume (fun x => ((s x).count:ℝ)*w x+1) (fun x => stripe (s x) (v x)) := by
  have e := h.car (fun g => hw g.1)
  let g (x : I) := (s x).explore.map (Sigma.mk x)
  have f := e.along g
  simpa only [Function.comp_def,g,cars_map,cars_fixed,Series.count,stripe_simple,forest_map] using f

noncomputable def stackRun {A : I→Type} (s : (i : I)→Series (A i)) (x : (i : I)→A i→Tree) :=
  fun i => stripe (s i) (x i)

theorem demo {A : I→Type} (s : (i : I)→Series (A i)) (v u : (i : I)→A i→Tree)
    (w : (i : I)→A i→ℝ)
    (h : Carries (fun i : Sigma A => w i.1 i.2) (fun i => v i.1 i.2) (fun i => u i.1 i.2)) :
    Carries (fun i => cars (w i) (s i).explore) (stackRun s v) (stackRun s u) := by
  unfold stackRun
  simpa only [Function.comp_def,stackRun,stripe_simple] using
    (Carries.nested (a:=w) (p:=v) (q:=u) h).slide (fun i : I => Sigma.mk i (s i).explore)

theorem liftoff {A : I→Type} (s : (i : I)→Series (A i)) (v u : (i : I)→A i→Tree)
    (w : I→ℝ)
    (h : Carries (fun i : Sigma A => w i.1) (fun i => v i.1 i.2) (fun i => u i.1 i.2)) :
    Carries (fun i => ((s i).count:ℝ)*w i+1) (stackRun s v) (stackRun s u) := by
  simpa only [cars_fixed,Series.count] using demo s v u (fun i _ => w i) h

theorem zipper {A : I→Type} (s : (i:I)→Series (A i)) (v u : (i:I)→A i→Tree)
    {input : I→Tree} {w : I→ℝ}
    (p : Carries w input (together (stackRun s v) (stackRun s u))) :
    Carries w input (stackRun s fun i => together (v i) (u i)) := by
  apply p.chain
  apply Carries.cheap p.budget p.out
  let f : Sigma A → Tree := fun x => v x.1 x.2
  let g : Sigma A → Tree := fun x => u x.1 x.2
  have z := (zipTrees f g).on (fun x : I => (s x).explore.map (Sigma.mk x))
  simp only [forest_map,f,g] at z
  unfold together stackRun
  simp_rw [stripe_simple]
  exact z.mono fun x => by change (forest (v x) _).count+(forest (u x) _).count ≤ (forest (v x) _).count+(forest (u x) _).count+1; omega

theorem coalesce {A : I→Type} (s : (i:I)→Series (A i)) (v u : (i:I)→A i→Tree)
    {input : I→Tree} {w : I→ℝ}
    (p : Carries w input (stackRun s v)) (q : Carries w input (stackRun s u)) :
    Carries w input (stackRun s fun i => together (v i) (u i)) :=
  zipper _ _ _ (p.twice q)

-- arbitrary per-record procedure & communicate descriptor copies first
-- count header argument often built via unary small
theorem spread {A : I→Type} (s : (i:I)→Series (A i)) (l : I→Tree)
    {input : I→Tree} {w : I→ℝ}
    (p : Carries w input (fun i => Tree.fork (send (tally (s i).count)) (l i)))
    (h : ∃ K : ℕ, ∀ i, ((s i).count+1: ℝ)*(l i).count ≤ (K:ℝ)*w i) :
    Carries w input (stackRun s fun i _ => l i) := by
  apply p.sequence
  obtain ⟨K,u⟩ := h
  have e := (IntegerMultiplication.Code.generate (X:=Tree)).on (fun i : I => (tally (s i).count,l i))
  let t := fun i => ((s i).count+1)*(l i).count
  refine ⟨p.budget,t, ?_, K+1,fun i => ?_⟩
  · have eq (i : I) : List.replicate (s i).count (l i)=(s i).tab (fun _ => l i) := by
      unfold Series.tab Series.count; simp -- map_const
    apply e.conform
    · simp [size,t,tally_length, show send (X:=Tree)=id from rfl]
    · simp [show send (X:=Tree)=id from rfl]
    simp [tally_length,stackRun,stripe_eq,eq]
  dsimp only [t]; push_cast; specialize u i; have := p.budget i; linarith
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Bearing
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Linear overhead lemma for lifting arbitrary procedures to sequential streams
with rectangular group boundaries supplied on tape. -/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Code.Task
variable {I : Type} {P B : I→Type}
variable (s : (i:I)→Series (P i)) (t : (i:I)→Series (B i))
variable (v u : (i:I)→P i × B i→Tree)

noncomputable abbrev rulers {A C : Type} (s : Series A) (t : Series C) :=
  Tree.fork (send (tally s.count)) (send (tally t.count))

theorem row_data {w : I→ℝ} {input : I→Tree}
    (h : Carries w input (fun i => rulers (s i) (t i)))
    (g : ∃ E : ℕ, ∀ i,
      ((s i).count+1:ℝ)*((t i).count+1) ≤ (E:ℝ)*w i) :
    Carries w input (fun i => send (List.replicate (s i).count (tally (t i).count))) := by
  have hh := spread s (fun i => send (tally (t i).count)) h (by
    obtain ⟨E,f⟩ := g
    refine ⟨2*E,fun i => ?_⟩
    change _*((size (tally _):ℕ):ℝ) ≤ _
    rw [size_tally,tally_length]; push_cast
    have hc := f i
    have hz : 0≤((s i).count:ℝ) := by positivity
    linarith)
  have eq : stackRun s (fun i _ => send (tally (t i).count)) =
      fun i => send (List.replicate (s i).count (tally (t i).count)) := by
    funext i
    simp only [stackRun, stripe_simple,← forest_send,Series.count]
    induction (s i).explore with
    | nil => rfl
    | cons x v ih => rw [List.length_cons,List.replicate_succ,forest_cons,forest_cons, ih, forest_send] -- type
  rwa [← eq]

/-- supply rulers and payload independently, arbitrary record format. -/
theorem carve {w : I→ℝ} {input : I→Tree}
    (p : Carries w input (stackRun (fun i => (s i).cart (t i)) v))
    (h : Carries w input (fun i => rulers (s i) (t i)))
    (g : ∃ E : ℕ, ∀ i, ((s i).count+1:ℝ)*((t i).count+1) ≤ (E:ℝ)*w i) :
    Carries w input (stackRun s fun i a => stripe (t i) fun b => v i (a,b)) :=
  rows _ _ v ((row_data s t h g).twice p)

end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Tag
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Bits.instFiniteStateFin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Code.Task
variable {I T : Type} {A B : I→Type} {w : I→ℝ} {input : I→Tree}
variable [Codec T] [FiniteState T] [DecidableEq T]
theorem restore {Y : Type} (k : T) (f : I → List (T×Y)) [Codec Y]
    (h : Carries w input (fun i => send (Ribbon.read k (f i))))
    (g : Carries w input (fun i => send ((f i).map Prod.fst))) :
    Carries w input (fun i => send ((f i).map (Ribbon.keep k))) := by
  have l := g.twice h
  simpa [Ribbon.frame] using
    l.chain (Carries.func (y:=fun i => ((f i).map Prod.fst,Ribbon.read k (f i))) g.budget l.out
      (Ribbon.dress k) (Ribbon.easyDress k))

theorem rebuild {Y : Type} (f : I → List (T×Y)) [Codec Y]
    (h : ∀ k, Carries w input (fun i => send (Ribbon.read k (f i))))
    (g : Carries w input (fun i => send ((f i).map Prod.fst))) :
    Carries w input (fun i => send ((f i).map Prod.snd)) := by
  have hh (v : List T) (u : v.Nodup) :
      Carries w input (fun i => send ((f i).map (Ribbon.collect v))) := by
    induction v with
    | nil =>
      have e := g.chain (Carries.func g.budget g.out
        (fun l : List T => l.map fun _ => ([] : List Y))
        (by fun_prop))
      have eq : Ribbon.collect ([]:List T) = fun (_ : T×Y) => [] := by funext; simp [Ribbon.collect]
      simpa [List.map_map,Function.comp_def,eq] using e
    | cons t v ih =>
      rw [List.nodup_cons] at u
      let F i := (f i).map (Ribbon.keep t)
      let Z i := (f i).map (Ribbon.collect v)
      have l := (restore t f (h t) g).twice (ih u.2)
      have e := l.chain (Carries.func (y:=fun i => (F i,Z i))
        g.budget l.out Ribbon.unite (Ribbon.easyUnite easy_id))
      simpa only [F,Z,Ribbon.collecting _ _ _ u.1] using e
  classical
  let : Fintype T := Fintype.ofFinite _
  have hl := hh _ (Finset.nodup_toList (Finset.univ:Finset T))
  have hf := hl.chain (Carries.func g.budget hl.out List.flatten Easy.flatten)
  suffices e : ∀ l : List (T×Y),
      (l.map (Ribbon.collect (Finset.univ:Finset T).toList)).flatten = l.map Prod.snd by
    simpa only [e] using hf
  intro l; induction l <;> simp_all [Ribbon.collect]

variable (s : (i:I)→Series (A i)) (d : (i:I)→Series (B i))
variable (u : (i:I)→A i→Tree) (v : (i:I)→B i→Tree)
variable (key : (i:I)→A i→T) (tag : (i:I)→B i→T)
noncomputable abbrev blob {P V : Type} (s : Series P) (k : P→T) (v : P→V) :=
  s.tab fun a => (k a,v a)

-- transport by tag match
theorem tagged (h : Carries w input (stackRun s u))
    (i : Carries w input (stackRun s fun x a => send (key x a)))
    (j : Carries w input (stackRun d fun x a => send (tag x a)))
    (agree : ∀ x t,
      Ribbon.read t (blob (s x) (key x) (u x)) = Ribbon.read t (blob (d x) (tag x) (v x))) :
    Carries w input (stackRun d v) := by
  have hs := coalesce s (fun x a => send (key x a)) _ i h
  have lsa (x) : stripe (s x) (together (fun a => send (key x a)) (u x)) =
      send (blob (s x) (key x) (u x)) := stripe_eq' (s x) (fun a => (key x a,u x a))
  have lsb (x) : stripe (d x) (v x) =
      send ((blob (d x) (tag x) (v x)).map Prod.snd) := by
    rw [blob,Series.map_tab,stripe_eq]
    rfl
  unfold stackRun at *
  simp only [lsa] at hs
  simp only [lsb]
  apply rebuild (fun x => blob (d x) (tag x) (v x))
  · intro k; simp_rw [← agree]
    exact hs.chain (Carries.func i.budget hs.out (Ribbon.read k) (Ribbon.easyRead k easy_id))
  simp only [blob,Series.map_tab,Function.comp_def,← stripe_eq']
  exact j
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Route
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Bits.instFiniteStateFin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code
variable {T I J A : Type} [Codec T] [FiniteState T] [DecidableEq T]
section Address
/-- Monotone on t fibers. -/
structure Ranger (s : Series I) (d : Series J) (key : I→T) (tag : J→T) where
  run : I ≃ J
  same i : tag (run i) = key i
  spot : I→ℕ
  next : J→ℕ
  ps : s.explore.Pairwise (fun i j => spot i < spot j)
  pt : d.explore.Pairwise (fun i j => next i < next j)
  mono : ∀ i j,key i = key j → spot i < spot j → next (run i) < next (run j)

namespace Ranger
variable {s : Series I} {d : Series J} {key : I→T} {tag : J→T}
omit [Codec T] [FiniteState T] in
theorem done (r : Ranger s d key tag) (k : T) :
    (s.explore.filter (fun i => key i == k)).map r.run = d.explore.filter (fun i => tag i == k) := by
  let rel := fun i j => r.next i < r.next j
  have q : (d.explore.filter fun i => tag i == k).Pairwise rel := r.pt.filter _
  have p : ((s.explore.filter fun i => key i == k).map r.run).Pairwise rel := by
    rw [List.pairwise_map]
    have hv := r.ps.filter (fun i => key i == k)
    apply hv.imp_of_mem
    intro a b ha hb i
    simp only [List.mem_filter, beq_iff_eq] at ha hb
    exact r.mono a b (ha.2.trans hb.2.symm) i
  let : Std.Antisymm rel := ⟨fun _ _ ha hb => by unfold rel at *; omega⟩
  let : Std.Irrefl rel := ⟨fun _ h => Nat.lt_irrefl _ h⟩
  apply p.eq_of_mem_iff q
  intro a
  simp only [List.mem_map,List.mem_filter,s.complete,d.complete,true_and,beq_iff_eq]
  constructor
  · rintro ⟨i,e,rfl⟩; rw [r.same,e]
  intro h
  exact ⟨r.run.symm a,by rw [← r.same,Equiv.apply_symm_apply,h],by simp⟩

omit [Codec T] [FiniteState T] in
theorem decode (v : I→A) (t : T) (l : List I) :
    Ribbon.read t (l.map fun i => (key i,v i)) =
      (l.filter (fun i => key i == t)).map v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    unfold Ribbon.read at *
    by_cases e : key i=t <;> simp [Ribbon.keep,e,-List.map_map,ih]

omit [Codec T] [FiniteState T] in
theorem lane (r : Ranger s d key tag) (f : I→A) (t : T) :
    Ribbon.read t (blob s key f) =
    Ribbon.read t (blob d tag (f ∘ r.run.symm)) := by
  rw [blob,blob,Series.tab,Series.tab,decode,decode, ← r.done]
  simp [Function.comp_def]

end Ranger

variable {X : Type} {k : X→Type} {e : X→Type}
/-- implicit application of an address permutation. Real budget must already pay
for classification at both source and destination, not any movement.
Agreement by monotonicity. -/
theorem classified_perm {s : (x:X)→Series (k x)} {d : (x:X)→Series (e x)}
    {key : (x:X)→k x→T} {tag : (x:X)→e x→T}
    (r : (x:X)→Ranger (s x) (d x) (key x) (tag x)) {w : X→ℝ} {input : X→Tree}
    (v : (x:X)→k x→Tree)
    (p : Carries w input (stackRun s v))
    (h : Carries w input (stackRun s fun x a => send (key x a)))
    (g : Carries w input (stackRun d fun x a => send (tag x a))) :
    Carries w input (stackRun d fun x a => v x ((r x).run.symm a)) :=
  tagged s d v _ key tag p h g fun a t => (r a).lane _ t
end Address
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Adic_Roll
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Adic
open Matrix Strip Strip.Dims IntegerMultiplication.Code IntegerMultiplication.Port
variable {p j : ℕ} [NeZero p]
noncomputable section
variable (a b : Nug p)
noncomputable def slide (o : Tower p j) (x : Tower p j) : Tower p j :=
  ↑(a.own j)*↑((b.own j)⁻¹)*x+o
noncomputable def roll (o : Tower p j) : Tower p j ≃ Tower p j where
  toFun := slide a b o
  invFun := fun y => ↑(b.own j)*↑((a.own j)⁻¹)*(y-o)
  left_inv x := by
    unfold slide
    have hh (y : Tower p j) :
        (↑(b.own j)*↑((a.own j)⁻¹)*(↑(a.own j)*↑((b.own j)⁻¹)*y) : Tower p j) = y := by
      calc
       _ = (↑((a.own j)⁻¹)*↑(a.own j):Tower p j)*
          (↑(b.own j)*↑((b.own j)⁻¹):Tower p j)*y := by ac_rfl
       _ = _ := by rw [Units.inv_mul, Units.mul_inv, one_mul, one_mul]
    change _*(_+o-o)=_
    rw [add_sub_cancel_right, hh]
  right_inv x := by
    unfold slide
    have hh (y : Tower p j) :
        (↑(a.own j)*↑((b.own j)⁻¹)*(↑(b.own j)*↑((a.own j)⁻¹)*y) : Tower p j) = y := by
      calc
       _ = (↑((b.own j)⁻¹)*↑(b.own j):Tower p j)*
          (↑(a.own j)*↑((a.own j)⁻¹):Tower p j)*y := by ac_rfl
       _ = _ := by rw [Units.inv_mul, Units.mul_inv, one_mul, one_mul]
    change _*(_*(x-o))+_= _
    rw [hh, sub_add_cancel]
noncomputable def swift (o : Tower p j) : Block p j ≃ Block p j :=
  ((index p j).trans (roll a b o)).trans (index p j).symm
@[simp] theorem arrive (o : Tower p j) (x) : index p j (swift a b o x) = slide a b o (index p j x) := by
  rw [swift,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl
@[simp] theorem arriveBack (o : Tower p j) (y) : slide a b o (index p j ((swift a b o).symm y)) =
    index p j y := by rw [← arrive,Equiv.apply_symm_apply]
omit [NeZero p] in
@[simp] theorem slide_spec (o x : Tower p j) :
    (b.count:Tower p j)*slide a b o x = a.count*x+b.count*o := by
  have e := Nug.identifies b j
  rw [← e,slide,mul_add,← mul_assoc,mul_left_comm,mul_assoc (↑(a.own j):Tower p j)]
  rw [Units.mul_inv,one_mul,e,Nug.identifies]

/-- Classify a mapping by the pair of high carries from (a*x+b*o) and (b*y). -/
noncomputable abbrev Seal := Fin (a.count+b.count+1) × Fin (b.count+0+1)
noncomputable def mark (x o y : Raw p) : Seal a b :=
  ((merge a.count b.count 0 (x,o)).2, (merge b.count 0 0 (y,y)).2)

theorem earn (x o y : Raw p) {vx vo vy : Tower p j} (hx : Holds j x vx)
    (ho : Holds j o vo) (hy : Holds j y vy) (rel : vy=slide a b vo vx) :
    a.count*code x+b.count*code o+p^j*(mark a b x o y).2.val =
      b.count*code y+p^j*(mark a b x o y).1.val := by
  obtain ⟨m,e⟩ := merged a.count b.count 0 x o (hx.length.trans ho.length.symm)
  obtain ⟨l,k⟩ := merged b.count 0 0 y y rfl
  have equal : (merge a.count b.count 0 (x,o)).1=(merge b.count 0 0 (y,y)).1 := by
    have hv0 : ∀ i, (0:Fin (i+1)).val = 0 := by simp
    apply Holds.single (merge_core _ _ _ x o hx ho)
    have e1 := merge_core b.count 0 (0:Fin (b.count+0+1)) y y hy hy
    rw [hv0] at e1 ⊢
    simpa [rel,slide_spec] using e1
  rw [Fin.val_zero,zero_mul,add_zero,add_zero, hy.length,← equal] at k
  rw [Fin.val_zero,add_zero,hx.length] at e
  rw [k,e,mark]
  simp only ; omega

-- Compute y
noncomputable def ahead (o x : Raw p) :=
  add 1 1 0 (by decide) (applyScale ⟨false,a,b⟩ x,o)
noncomputable def ret (o y : Raw p) :=
  applyScale ⟨false,b,a⟩ (add 1 1 0 (by decide) (y,negative o))

@[simp] theorem ahead_correct (o x : Raw p) {u v : Tower p j} (h : Holds j o u) (e : Holds j x v) :
    Holds j (ahead a b o x) (slide a b u v) := by
  simpa [Span.land,Span.fold,Span.polarity,slide, ahead] using
    (sum 1 1 0 (by decide) (scaled ⟨false,a,b⟩ e) h)

theorem return_correct (o y : Raw p) {u v : Tower p j} (h : Holds j o u) (e : Holds j y v) :
    Holds j (ret a b o y) ((roll a b u).symm v) := by
  have q : (roll a b u).symm v = ↑(b.own j)*↑((a.own j)⁻¹)*(v-u) := rfl
  simpa [ret,q,Span.land,Span.fold,Span.polarity,sub_eq_add_neg] using
    (scaled ⟨false,b,a⟩ (sum 1 1 0 (by decide) e (neg_correct h)))

noncomputable def flag (o : Tower p j) (x : Block p j) :=
  mark a b (least x) (least ((index p j).symm o)) (least (swift a b o x))

noncomputable def admiral (o : Tower p j) :
    Ranger (layout (field p j)) (layout (field p j)) (T:=Seal a b)
      (flag a b o) (flag a b o ∘ (swift a b o).symm) where
  run := swift a b o
  spot := number
  next := number
  ps := clean p j
  pt := clean p j
  same i := by simp
  mono := by
    intro k l e h
    let Q := least ((index p j).symm o)
    have x (k : Block p j) := earn a b (least k) Q (least (swift a b o k))
      (Holds.std _) (Holds.stdRev _) (Holds.std _) (arrive a b o k)
    have x1 := x k; have x2 := x l
    have e0 : mark a b (least k) Q (least (swift a b o k)) =
      mark a b (least l) Q (least (swift a b o l)) := e
    rw [e0] at x1
    have v : a.count > 0 := Nat.pos_of_ne_zero a.pos
    unfold number at *
    by_contra! i
    have n₁ := Nat.mul_lt_mul_of_pos_left h v
    have n₂ := Nat.mul_le_mul_left b.count i
    omega

end
end Adic

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Adic_Fibre
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Adic
open IntegerMultiplication.Port Strip Strip.Dims Code
variable {p : ℕ} [NeZero p] (a b : Nug p)
noncomputable section
-- header pair each record : offset o first, then key x
noncomputable abbrev Ins := Raw p × Raw p
noncomputable def post (i : Ins (p:=p)) :=
  mark a b i.2 i.1 (ahead a b i.1 i.2)
noncomputable def fetch (i : Ins (p:=p)) :=
  mark a b (ret a b i.1 i.2) i.1 i.2

@[fun_prop] theorem easy_post {G : Type} [Codec G] {q : G → Ins (p:=p)} (h : Easy q) :
    Easy (fun x => post a b (q x)) := by unfold post mark ahead; fun_prop
@[fun_prop] theorem easy_fetch {G : Type} [Codec G] {q : G → Ins (p:=p)} (h : Easy q) :
    Easy (fun x => fetch a b (q x)) := by unfold fetch mark ret; fun_prop

noncomputable abbrev byword (j) (o : Raw p) : Block p j → Ins (p:=p) :=
  fun x => (o, least x)
theorem forward_post (j) (o : Raw p) (t : Tower p j) (e : Holds j o t) (x : Block p j) :
    flag a b t x=post a b (byword j o x) := by
  unfold flag post
  congr 2 -- ?
  · exact (Holds.stdRev _).single e
  apply (Holds.std _).single
  rw [arrive]; exact ahead_correct _ _ _ _ e (Holds.std x)

theorem back_post (j) (o : Raw p) (t : Tower p j) (e : Holds j o t) (x : Block p j) :
    flag a b t ((swift a b t).symm x) = fetch a b (byword j o x) := by
  rw [flag,Equiv.apply_symm_apply]
  congr 1 -- ?
  · apply (Holds.std _).single
    have eq : index p j ((swift a b t).symm x)=(roll a b t).symm (index p j x) := by
      simp only [swift,Equiv.symm_trans_apply,Equiv.apply_symm_apply,Equiv.symm_symm]
    rw [eq]; exact return_correct _ _ _ _ e (Holds.std x)
  exact (Holds.stdRev _).single e

/-- Linear-time application of nonnegative affine on completely arbitrary payload,
given offset and each address with LSD-first syntax. (Can alternatively pay for
generating the copy stripe, e.g., under fat allowance.) -/
theorem river {I : Type} (j : I→ℕ) (t : (i:I)→Tower p (j i)) (o : I→Raw p)
    (h : ∀ i,Holds (j i) (o i) (t i)) (v : (i:I)→Block p (j i)→Tree)
    {w : I→ℝ} {q : I→Tree}
    (l : Carries w q (stackRun (fun i => layout (field p (j i))) v))
    (g : Carries w q (stackRun (fun i => layout (field p (j i))) (fun i x => send (byword (j i) (o i) x)))) :
    Carries w q (stackRun (fun i => layout (field p (j i))) fun i x => v i ((swift a b (t i)).symm x)) := by
  apply classified_perm (fun x => admiral a b (t x)) _ l
  · unfold stackRun at *
    simp_rw [stripe_eq'] at *
    have e := g.chain (Carries.func g.budget g.out (List.map (post a b)) (by fun_prop))
    have C (i : I) : (flag a b (t i)) = fun x => post a b (byword (j i) (o i) x) := funext (fun _ => forward_post _ _ _ _ _ (h i) _)
    simpa [Series.map_tab,Function.comp_def,C] using e
  unfold stackRun at *
  simp_rw [Function.comp_def,stripe_eq'] at *
  have e := g.chain (Carries.func g.budget g.out (List.map (fetch a b)) (by fun_prop))
  simpa [Series.map_tab,Function.comp_def,back_post a b _ _ _ (h _)] using e

end
end Adic

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Adic_Mirror
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Adic
open IntegerMultiplication.Port Strip Strip.Dims Code
variable {p j : ℕ} [NeZero p]
noncomputable section

noncomputable def oppose : Tower p j ≃ Tower p j where
  toFun x := -1-x
  invFun x := -1-x
  left_inv x := by exact sub_sub_cancel _ _
  right_inv x := by exact sub_sub_cancel _ _
noncomputable def mirror : Block p j ≃ Block p j :=
  ((index p j).trans oppose).trans (index p j).symm
@[simp] theorem restored (x : Block p j) : mirror.symm x=mirror x := rfl
@[simp] theorem reflects (x : Block p j) : index p j (mirror x) = -1-index p j x := by
  rw [mirror,Equiv.trans_apply,Equiv.apply_symm_apply]; rfl
theorem order (x : Block p j) :
    number (mirror x) + number x + 1 = p^j := by
  have e : least (mirror x)=veil (least x) :=
    (Holds.std _).single (by rw [reflects]; exact turned (Holds.std _))
  unfold number; rw [e,covered,length']

theorem walking : ((layout (field p j)).explore.reverse) = (layout (field p j)).tab mirror := by
  let rel (x y : Block p j) := number y < number x
  have a := clean p j
  have e : ((layout (field p j)).explore.reverse).Pairwise rel :=
    List.pairwise_reverse.mpr a
  have f : ((layout (field p j)).tab mirror).Pairwise rel := by
    rw [Series.tab,List.pairwise_map]
    apply a.imp
    intro x y hy
    change number (mirror y)<number (mirror x)
    have := order x; have := order y; omega
  let : Std.Antisymm rel := ⟨fun _ _ e q => by unfold rel at *; omega⟩
  let : Std.Irrefl rel := ⟨fun i => Nat.lt_irrefl _⟩
  apply e.eq_of_mem_iff f
  intro x
  rw [List.mem_reverse,Series.elements]
  have g := (layout (field p j)).complete x
  exact ⟨fun _ => ⟨mirror.symm x,Equiv.apply_symm_apply _ _⟩,fun _ => g⟩

theorem returning {I} (f : Block p j → I) :
    ((layout (field p j)).tab f).reverse =
    (layout (field p j)).tab (f ∘ mirror) := by
  rw [← Series.map_tab _ _ f, ← walking, Series.tab,List.map_reverse]

theorem toss {I : Type} (j : I→ℕ) (v : (i:I)→Block p (j i)→Tree)
    {w : I→ℝ} {q : I→Tree}
    (l : Carries w q (stackRun (fun i => layout (field p (j i))) v)) :
    Carries w q (stackRun (fun i => layout (field p (j i))) fun i x => v i (mirror x)) := by
  unfold stackRun at *; simp_rw [stripe_eq] at *
  simpa only [returning,Function.comp_def] using l.chain (Carries.func l.budget l.out
    List.reverse Easy.reverse)
end
end Adic

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Adic_Affine
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Adic
open IntegerMultiplication.Port Strip Strip.Dims Code
variable {p j : ℕ} [NeZero p]
noncomputable section
noncomputable def no (x : Raw p) := add 0 0 0 (by decide) (x,x)
noncomputable def ace (x : Raw p) := add 1 0 1 (by decide) (no x,x)
@[fun_prop] theorem easy_no {X : Type*} [Codec X] {k : X→Raw p} (h : Easy k) :
    Easy (fun i => no (k i)) := by unfold no; fun_prop
@[fun_prop] theorem easy_ace {X : Type*} [Codec X] {k : X→Raw p} (h : Easy k) :
    Easy (fun i => ace (k i)) := by unfold ace; fun_prop
theorem hold_no (x : Block p j) : Holds j (no (least x)) 0 := by
  simpa [no] using sum 0 0 0 (by decide) (Holds.std x) (Holds.std x)
theorem hold_ace (x : Block p j) : Holds j (ace (least x)) 1 := by
  simpa [ace] using sum 1 0 1 (by decide) (hold_no x) (Holds.std x)
variable {I : Type} {w : I→ℝ} {q : I→Tree}
-- easier seeds directly stripe (fun x => (f x, digit)).
theorem keyed (j : I→ℕ) (t : (i:I)→Tower p (j i)) (o : (i:I)→Block p (j i)→Raw p)
    (h : ∀ i x,Holds (j i) (o i x) (t i)) (v : (i:I)→Block p (j i)→Tree)
    (a b : Nug p)
    (l : Carries w q (stackRun (fun i => layout (field p (j i))) v))
    (g : Carries w q (stackRun (fun i => layout (field p (j i)))
      fun i x => send (o i x,least x))) :
    Carries w q (stackRun (fun i => layout (field p (j i))) fun i x => v i ((swift a b (t i)).symm x)) := by
  apply river a b j t (fun i => least ((index p (j i)).symm (t i))) (fun _ => Holds.stdRev _) v l
  have z i x := (h i x).single (Holds.stdRev _)
  simpa only [byword,z] using g

theorem keyed_const (j : I→ℕ) (t : (i:I)→Tower p (j i)) (seed : Raw p→Raw p)
    (hs : Easy seed) (h : ∀ i (x : Block p (j i)),Holds (j i) (seed (least x)) (t i))
    (v : (i:I)→Block p (j i)→Tree) (a b : Nug p)
    (l : Carries w q (stackRun (fun i => layout (field p (j i))) v))
    (g : Carries w q (stackRun (fun i => layout (field p (j i))) fun _ x => send (least x))) :
    Carries w q (stackRun (fun i => layout (field p (j i))) fun i x => v i ((swift a b (t i)).symm x)) := by
  apply keyed j t (fun _ x => seed (least x)) h v a b l
  unfold stackRun at g ⊢
  simp_rw [stripe_eq'] at g ⊢
  have hx := g.chain (Carries.func g.budget g.out (List.map (fun (x:Raw p) => (seed x,x)))
    ((hs.pair easy_id).mapping))
  simpa only [Series.map_tab,Function.comp_def] using hx

-- signed coefficient only, move entries at x to α*x
noncomputable def sweep (a : Span p) (j : ℕ) : Block p j ≃ Block p j :=
  let g := swift a.top a.down (0:Tower p j)
  if a.neg then (g.trans mirror).trans
    (swift Nug.one Nug.one (1:Tower p j))
  else g
@[simp] theorem inj (a : Span p) (j : ℕ) (x : Block p j) :
    index p j (sweep a j x) = a.land j * index p j x := by
  unfold sweep
  dsimp only
  cases h : a.neg <;>
    simp only [h,ite_true, if_true,Bool.false_eq_true,ite_false, if_false,Equiv.trans_apply,arrive,reflects,slide,
      Span.land,Span.fold,Span.polarity,Nug.own_one]
  · simp
  simp
  ring

theorem signs (j : I→ℕ) (v : (i:I)→Block p (j i)→Tree)
    (a : Span p)
    (l : Carries w q (stackRun (fun i => layout (field p (j i))) v))
    (g : Carries w q (stackRun (fun i => layout (field p (j i))) fun _ x => send (least x))) :
    Carries w q (stackRun (fun i => layout (field p (j i))) fun i x => v i ((sweep a (j i)).symm x)) := by
  let Z := fun (i:I) => (0:Tower p (j i))
  have u := keyed_const j Z no (by unfold no; fun_prop) (fun _ x => hold_no x) _ a.top a.down l g
  cases h : a.neg
  · simpa only [sweep,h,Bool.false_eq_true,ite_false, if_false] using u
  have t := toss j _ u
  let E := fun (i:I) => (1:Tower p (j i))
  have k := keyed_const j E ace (by unfold ace; fun_prop) (fun _ x => hold_ace x) _ Nug.one Nug.one t g
  simpa only [sweep,h,ite_true, if_true,Equiv.symm_trans_apply, restored] using k
end
end Adic

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Adic_Grow
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Adic
open Strip Strip.Dims IntegerMultiplication.Port Code Code.Task
variable {p : ℕ}
noncomputable def shoots (p : ℕ) (v : Tally) : List (Raw p) :=
  (layout (field p v.length)).tab most

noncomputable def stretch (l : List (Fin p)) (x : List (Raw p)) :=
  (l.map fun d => x.map fun i => d::i).flatten

theorem easy_expand (l : List (Fin p)) :
    Easy (fun (x : List (Raw p)) => stretch l x) := by
  induction l with
  | nil => exact Easy.const _
  | cons i l ih =>
    simp only [stretch,List.map_cons,List.flatten_cons]
    change Easy (fun x : List (Raw p) => x.map (fun j => i::j) ++ stretch l x)
    fun_prop -- may fail stretch folded

@[simp]
theorem boots (p : ℕ) : shoots p []=[[]] := rfl
theorem shoots_cons (p : ℕ) (h : Unit) (v : Tally) :
    shoots p (h::v) = stretch (List.finRange p) (shoots p v) := by
  unfold shoots
  change (layout (p::field p v.length)).tab (@most p (v.length+1)) = _
  refine (tab_cons (a:=p) (s:=field p v.length)
    (f:=fun x : Pin (p :: field p v.length) => most (p:=p) (l:=v.length+1) x)).trans ?_
  unfold stretch Series.tab
  congr 1
  simp [Series.natural,Series.fixed]
  intros; rfl

@[simp] theorem shoots_length (p) (v) : (shoots p v).length=p^v.length := by
  simp only [shoots,Series.card,Series.total]
  exact count

-- crude size
theorem ceiling (p : ℕ) :
    ∃ C : ℕ, ∀ d : Fin p, size d + 1 ≤ C := by
  exact ⟨∑ i : Fin p, (size i+1),fun d => Finset.single_le_sum (f:=fun i : Fin p => size i+1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)⟩
theorem raw_size (p C : ℕ) (i : ∀ d : Fin p, size d + 1 ≤ C) (x : Raw p) :
    size x ≤ C*x.length+1 := by
  induction x with
  | nil => simp
  | cons b x ih =>
    have := i b
    simp only [size_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega
theorem tally_bound (p C : ℕ) (i : ∀ d : Fin p,size d + 1 ≤ C) (v : Tally) :
    size (shoots p v) ≤ (C*v.length+2)*p^v.length+1 := by
  unfold shoots
  rw [← costSum_le_length_size,Series.card, Series.total]
  rw [population, ← space, Series.total]
  rw [show Fintype.card (Pin (field p v.length))=p^v.length from count]
  have h := Code.costSum_le (t:=size) (u:=fun _ => C*v.length+1)
    (s:=shoots p v) (by intro x hx
                        rcases (Series.elements ..).mp hx with ⟨w,rfl⟩
                        simpa using raw_size p C i (most w))
  have e (l : List (Raw p)) : costSum (fun (_:Raw p) => C*v.length+1) l = (C*v.length+1)*l.length := by
    induction l with
    | nil => simp
    | cons y l ih => simp [ih,Nat.mul_add,add_comm]
  rw [e,shoots_length,Nat.add_mul,Nat.one_mul] at h
  change p^v.length+costSum size (shoots p v)+_≤_
  rw [Nat.add_mul]
  omega

/-- Time proportional to #addresses times unary width. -/
theorem generate (p : ℕ) (hp : 2 ≤ p) :
    Computes (fun (v:Tally) => (v.length+1)*p^v.length) (shoots p) := by
  obtain ⟨M,m⟩ := ceiling p
  have hbody := Code.Task.foldRight (X:=Unit) (D:=fun (_:Tally) (_:Unit) => True) (fun _ _ _ _ => trivial)
    (b:=fun _ => 0) (p:= fun _ => send) (f:=fun l _ => send (shoots p l))
    (seed:=fun _ => send (shoots p [])) Code.Task.self
    (a:=fun _ l _ => (M*l.length+2)*p^l.length+1)
    (by
      let X := {s:Unit × Tally × Unit // True}
      have e := Code.Task.on (Easy.snd.compose (easy_expand (List.finRange p)))
        (fun s : X => (s.val.1, shoots p s.val.2.1))
      -- use conform then bound
      simp_rw [shoots_cons]
      refine (e.bound (b':=fun s:X => (M*s.val.2.1.length+2)*p^s.val.2.1.length+1) 4 (fun i => ?_)).conform (by simp) (by simp) (by simp)
      simp only [size_prod, show ∀ x:Unit,size x=1 from fun _ => rfl]
      have := tally_bound p M m i.val.2.1
      omega)
  have u := (Task.supply (send (shoots p [])) (send (X:=Tally))).compose
    (Task.exchange (fun _ => send (shoots p [])) send)
  have v := hbody.on (fun x : Tally => ⟨(x,()),by simp⟩)
  simp_rw [forest_send] at v
  refine (u.compose v).bound (2*M+30) (fun x => ?_)
  have s : (send (shoots p [])).count=3 := rfl
  have z (k : Tally) :
      foldCost (fun (d:Unit) (l:Tally) => ((M*l.length+2)*p^l.length+1)+(send d).count) k ≤
        (2*M+14)*(k.length+1)*p^k.length := by
    induction k with
    | nil => simp
             change 1≤_
             omega
    | cons y g ih =>
      rw [foldCost,List.length_cons,pow_succ]
      have e : (2*M+14)*(g.length+1)*(p^g.length)*2 ≤
          (2*M+14)*(g.length+1+1)*(p^g.length*p) := by
        rw [← mul_assoc] -- on RHS
        gcongr; omega
      have h : (M*g.length+2)*p^g.length+3 ≤
          (2*M+14)*(g.length+1)*(p^g.length) := by
        have hx := Nat.one_le_pow g.length p (by omega)
        have hn := Nat.mul_le_mul_right (p^g.length)
          (by
            rw [Nat.add_mul, Nat.mul_add (2*M), Nat.mul_one]
            have hx : 2*M*g.length=2*(M*g.length) := by ring
            omega : M*g.length+2+3 ≤ (2*M+14)*(g.length+1))
        rw [Nat.add_mul (M*g.length+2)] at hn
        omega
      change ((M*g.length+2)*p^g.length+1)+1+1+_ ≤ _
      omega
  simp only [s,Nat.zero_add, show (send x).count=size x from rfl, size_tally]
  have h := z x
  change 3+(2*x.length+1)+foldCost (fun (d:Unit) (l:Tally) => ((M*l.length+2)*p^l.length+1)+(send d).count) x+1 ≤ _
  -- include x.length additive, multiplied bound slack
  have hp0 := Nat.one_le_pow x.length p (by omega)
  have hh := Nat.le_mul_of_pos_right (x.length+1) (by omega : 0<p^x.length)
  have : (2*M+30)*((x.length+1)*p^x.length+1)=
      (2*M+14)*(x.length+1)*(p^x.length)+16*((x.length+1)*p^x.length)+(2*M+30) := by ring
  omega

end Adic

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Room
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip.Dims
open Code Code.Task

theorem size_rep (n m) :
    size (List.replicate n (tally m))=n*(2*m+2)+1 := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [List.replicate_succ,size_cons,size_tally,tally_length,ih,Nat.add_mul,Nat.one_mul]
    omega

-- accumulator cost: every multiply covered by O(product+ descriptor); all radices ≥2
theorem unary : Code.Task (fun l : {l : Tape // solid l} => room l.val)
    (fun l => Code.send (shape l.val))
    (fun l => Code.send (tally (room l.val))) := by
  let D := fun (l:Tape) (_:Unit) => solid l
  let seed (_:Unit) := send (tally 1)
  let f := fun (l:Tape) (_:Unit) => send (tally (room l))
  let ext := fun (n:ℕ) (l:Tape) (_:Unit) => n*room l
  let I := {s : ℕ × Tape × Unit // D (s.1::s.2.1) s.2.2}
  let p (i : I) := (tally i.val.1,tally (room i.val.2.1))
  have h := Code.generate (X:=Tally)
  have u := Computes.comp (g:=List.flatten) Easy.flatten h
  have q := u.on p
  have g := foldRight (b:=fun _ => 0) (D:=D) (a:=ext) (p:= fun _ n => send (tally n)) (f:=f) (seed:=seed)
    (fun _ _ _ e => (solid_cons ..).mp e |>.2)
    Code.Task.self
    (show Code.Task (X:=I) _ _ _ from (q.bound (b':= fun i : I => i.val.1*room i.val.2.1) 20 (by
      rintro ⟨⟨n,l,_⟩,h⟩
      dsimp only [p,tally_length]
      rw [tally_length,size_tally,tally_length,size_rep]
      have e := (solid_cons ..).mp h
      have hn : 0<n := by omega
      have hl := wide l e.2
      have : n≤n*room l := Nat.le_mul_of_pos_right _ hl
      have : room l ≤ n*room l := Nat.le_mul_of_pos_left _ hn
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_add n, Nat.mul_add n]
      -- normalize n*(2*room l)
      rw [Nat.mul_left_comm n 2]
      omega)).conform (by intro; rfl)
        (by simp [p,f]) (by simp [p,f,tallies]))
  let A := {l : Tape // solid l}
  have e : Code.Task (X:=A) (fun i => size (shape i.val))
      (fun i => send (shape i.val)) (fun i => Tree.fork (send (shape i.val)) (seed ())) :=
    -- supply seed prep block cost placement? pack with new seed needs scan payload
    ((Code.Task.supply (seed ()) (fun i => send (shape i.val))).compose
      (Code.Task.exchange (fun (_:A) => seed ()) _)).bound 15 (by intro x; change 0+(3+size _)+_ ≤ _; omega)
  have gg := g.on (fun i : A => (⟨(i.val,()),i.property⟩))
  simp_rw [← forest_map send tally,forest_send] at gg
  refine (e.compose gg).bound 25 ?_
  rintro ⟨l,j⟩
  dsimp only [ext]
  simp only [Nat.zero_add]
  suffices hi : ∀ (l : Tape), solid l →
      size (shape l)+foldCost (fun n s => n*room s+(send (tally n)).count) l + 1 ≤ 25*room l by
    specialize hi l j
    omega
  intro l i
  induction l with
  | nil => simp [foldCost]
  | cons a l ih =>
    obtain ⟨c,d⟩ := solid_cons _ _ |>.mp i
    specialize ih d
    have hs := wide _ d
    have h₁ : 2*room l≤a*room l := Nat.mul_le_mul_right _ c
    have h₂ : a≤a*room l := Nat.le_mul_of_pos_right _ hs
    rw [shape_cons,size_cons, room_cons,foldCost, show (send (tally a)).count = size (tally a) from rfl,
      size_tally,tally_length]
    omega
end Strip.Dims

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Fat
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
variable {X : Type*}
-- record size height v, number of header/record pairs n (nonzero)
-- measure poly overhead per record even if not enough genuine width.
noncomputable def mass (r : Regime X) (n l : X → ℕ) (k : ℕ) (x : X) : ℝ :=
  (n x:ℝ)*((l x:ℝ)+(r.scale x+1:ℝ)^k)

variable {r : Regime X} {n l : X→ℕ}
theorem unit_mass (h : ∀ x, n x ≥ 1) (k : ℕ) (x) : 1 ≤ mass r n l k x := by
  unfold mass
  have w0 : (1:ℝ) ≤ (r.scale x+1:ℝ)^k := one_le_pow₀ (by simp)
  exact (by norm_num : (1:ℝ) ≤ 1*1).trans (mul_le_mul (by exact_mod_cast h x) (by linarith [Nat.cast_nonneg (α:=ℝ) (l x)])
    (by norm_num) (by positivity))

theorem mass_le {k j : ℕ} (h : k≤j) (x : X) :
    mass r n l k x ≤ mass r n l j x := by unfold mass; gcongr; simp

noncomputable def Rip (r : Regime X) (n l : X→ℕ) (q f : X→Tree) := ∃ k, Carries (mass r n l k) q f
namespace Rip
variable {q f g m x : X→Tree}
theorem chain (h : Rip r n l q f) (j : Rip r n l f g) : Rip r n l q g := by
  obtain ⟨a,h⟩ := h; obtain ⟨b,j⟩ := j
  exact ⟨a+b,(h.larger (mass_le (by omega : a≤a+b))).chain (j.larger (mass_le (by omega : b≤a+b)))⟩
theorem twice (h : Rip r n l q f) (j : Rip r n l q g) :
    Rip r n l q (together f g) := by
  obtain ⟨a,h⟩ := h; obtain ⟨b,j⟩ := j
  exact ⟨a+b,(h.larger (mass_le (by omega : a≤a+b))).twice (j.larger (mass_le (by omega : b≤a+b)))⟩

theorem header (pos : ∀ x, n x ≥ 1) {a : X→Tree} (h : Regime.Small r a) :
    Rip r n l r.header a := by
  obtain ⟨b,⟨k,C,u⟩,ht⟩ := h
  obtain ⟨m,N,g⟩ := r.gauge
  have pass {d : X→ℕ} {D i : ℕ} (e : ∀ x,d x ≤ D*(r.scale x+1)^i)
      (hi : i ≤ k+m) (x : X) :
      (d x : ℝ) ≤ (D:ℝ)*mass r n l (k+m) x := by
    calc
     _ ≤ ((D*(r.scale x+1)^i:ℕ):ℝ) := by exact_mod_cast e x
     _ ≤ (D:ℝ)*mass r n l i x := by
      unfold mass; push_cast
      gcongr; exact (le_add_of_nonneg_left (by positivity)).trans
        (le_mul_of_one_le_left (by positivity) (by exact_mod_cast pos x))
     _ ≤ _ := by gcongr; exact mass_le hi _
  refine ⟨k+m,⟨unit_mass pos _,b,ht,C+1,fun i => ?_⟩, N,pass g (by omega)⟩
  push_cast <;> linarith [pass u (by omega) i, unit_mass (r:=r) (l:=l) pos (k+m) i]

theorem idle (h : Rip r n l q f) : Rip r n l f f := by
  obtain ⟨k,h⟩ := h; exact ⟨k,Carries.idles h.budget h.out⟩
theorem again (h : Rip r n l q f) : Rip r n l q q := by
  obtain ⟨k,h⟩ := h; exact ⟨k,Carries.idles h.budget h.small⟩

theorem left (h : Rip r n l q f) (z : Rip r n l m g) :
    Rip r n l (together q g) (together f g) := by
  obtain ⟨a,i⟩ := h; obtain ⟨b,j⟩ := z
  exact ⟨a+b,(i.larger (mass_le (by omega : a≤a+b))).first
    (j.larger (mass_le (by omega : b≤a+b))).out⟩

theorem split (z : Rip r n l q (together f g)) : Rip r n l q f ∧ Rip r n l q g := by
  obtain ⟨k,h⟩ := z; have p := h.out
  exact ⟨⟨k,h.chain (Carries.dropRight h.budget (Volume.left p) (Volume.right p))⟩,
    ⟨k,h.chain (Carries.dropLeft h.budget (Volume.left p) (Volume.right p))⟩⟩
end Rip
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Across
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Code.Task
variable {I X : Type}

noncomputable def Regime.pull (r : Regime I) (f : X→I) : Regime X :=
  ⟨fun x => r.scale (f x), fun x => r.header (f x), r.gauge.map f⟩
theorem Rip.pull {r : Regime I} {n h : I→ℕ} {p m : I→Tree}
    (e : Rip r n h p m) (f : X→I) :
    Rip (r.pull f) (fun x => n (f x)) (fun x => h (f x)) (fun x => p (f x)) (fun x => m (f x)) := by
  obtain ⟨k,t⟩ := e
  exact ⟨k,t.slide f⟩
variable {r : Regime I} {n l : I → ℕ}
variable (no : ∀ x, 1≤n x)

include no in
theorem Rip.relay {X : Type*} {input a : I→Tree} [Codec X] (f : I→X)
    (p : Rip r n l input (fun i => send (f i))) {u : I→ℕ}
    (s : Code.Task u (send ∘ f) a)
    (h : ∃ k D : ℕ, ∀ i,(u i : ℝ)+1 ≤ (D:ℝ)*mass r n l k i) :
    Rip r n l input a := by
  obtain ⟨k,q⟩ := p
  obtain ⟨j,D,e⟩ := h
  exact ⟨k+j,(q.larger (mass_le (by omega : k≤k+j))).sequence
    ((show Sized _ _ _ from ⟨unit_mass no j,u,s,D,e⟩).mono (mass_le (by omega : j≤k+j)))⟩

/- Generate a tally giving length in records of dynamic digit shape from authorized small shape. -/
include no in
theorem Rip.ruler {s : I → Dims.Tape} (p : r.Has (Dims.shape ∘ s)) (q : ∀ i,Dims.solid (s i))
    (h : ∀ i, Dims.room (s i) ≤ n i) :
    Rip r n l r.header (send ∘ tally ∘ Dims.room ∘ s) := by
  apply Rip.relay no _ (Rip.header no p) (Dims.unary.on (fun i => ⟨s i, q i⟩))
  refine ⟨0,2,fun i => ?_⟩
  have ps : (Dims.room (s i):ℝ) ≤ n i := by exact_mod_cast h i
  have np : (1:ℝ) ≤ n i := by exact_mod_cast no i
  simp [mass]
  have hh : 0≤(n i:ℝ)*(l i) := by positivity
  nlinarith

-- variant carve + lift. No masks version fan. Need bounds convert.
theorem Rip.carve {P B : I → Type} (s : (i:I)→Series (P i)) (t : (i:I)→Series (B i))
    (v : (i:I)→P i × B i→Tree) {p : I→Tree}
    (g : Rip r n l p (fun i => rulers (s i) (t i)))
    (dataR : Rip r n l p (stackRun (fun i => (s i).cart (t i)) v))
    (ps : ∀ i, 1≤(s i).count) (pt : ∀ i,1≤(t i).count)
    (overall : ∀ i,(s i).count*(t i).count ≤ n i) :
    Rip r n l p (stackRun s fun i a => stripe (t i) fun b => v i (a,b)) := by
  obtain ⟨a,j⟩ := g; obtain ⟨b,k⟩ := dataR
  have e := mass_le (r:=r) (n:=n) (l:=l) (by omega : a≤a+b)
  have f := mass_le (r:=r) (n:=n) (l:=l) (by omega : b≤a+b)
  refine ⟨a+b, IntegerMultiplication.Strip.carve _ _ _ (k.larger f) (j.larger e) ⟨4,fun i => ?_⟩⟩
  have g : ((s i).count:ℝ)*(t i).count ≤ n i := by exact_mod_cast overall i
  have pa : (1:ℝ)≤(s i).count := by exact_mod_cast ps i
  have pb : (1:ℝ)≤(t i).count := by exact_mod_cast pt i
  have t0 : (1:ℝ) ≤ ((r.scale i+1:ℝ)^(a+b)) := one_le_pow₀ (by simp)
  calc
   _ ≤ (2:ℝ)*(s i).count*(2*(t i).count) := by gcongr <;> linarith
   _ = (4:ℝ)*((s i).count*(t i).count:ℝ) := by ring
   _ ≤ ((4:ℕ):ℝ)*mass r n l (a+b) i := by
    norm_num
    exact g.trans (le_mul_of_one_le_right (by positivity) (t0.trans (le_add_of_nonneg_left (by positivity))))

theorem Rip.flatten {P B : I→Type} (s : (i:I)→Series (P i)) (t : (i:I)→Series (B i))
    (v : (i:I)→P i × B i→Tree) {p : I→Tree}
    (g : Rip r n l p (stackRun s fun i a => stripe (t i) fun b => v i (a,b))) :
    Rip r n l p (stackRun (fun i => (s i).cart (t i)) v) := by
  obtain ⟨a,h⟩ := g
  exact ⟨a, IntegerMultiplication.Strip.flatten s t v h⟩

-- generalized B' and arbitrary packs sometime
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Adic_Grant
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Adic
open Strip Strip.Dims Code Code.Task
variable {I : Type} {p : ℕ} {n l : I→ℕ} {r : Regime I}
theorem grant (hp : 2 ≤ p) (j : I→ℕ) (h : Regime.Has r (tally ∘ j))
    -- n covers shape
    (e : ∀ i,p^j i ≤ n i) :
    Rip r n l r.header (stackRun (fun i => layout (field p (j i))) fun _ x => send (least x)) := by
  have nP i : 1 ≤ n i := le_trans (Nat.one_le_pow _ _ (by omega)) (e i)
  have hj : Dom r.scale j :=
    (Regime.Small.extent (k := send ∘ tally ∘ j) h).mono (fun i => by
      change _ ≤ size (tally _)
      rw [size_tally,tally_length]; omega)
  -- process stream in two stages: shoots ثم reverse; budget cost proportional via tally_bound
  have t := (Adic.generate p hp).on (fun i : I => tally (j i))
  obtain ⟨k,hK,u⟩ := hj.add (Dom.const r.scale 1)
  let ui := Rip.relay (l:=l) nP (tally ∘ j) (Rip.header nP h) t
    (show ∃ k D : ℕ, ∀ i:I, (((tally (j i)).length+1)*p^(tally (j i)).length:ℕ)+ (1:ℝ) ≤ (D:ℝ)*mass _ _ _ k i from
      ⟨k,hK+1, fun i => by
        rw [tally_length]
        have hu : (j i+1:ℝ)≤hK*(r.scale i+1:ℝ)^k := by exact_mod_cast u i
        have he : ((p^j i:ℕ):ℝ) ≤ n i := by exact_mod_cast e i
        have hx : (j i+1:ℝ)*(p^j i:ℕ)≤ (hK:ℝ)*mass r n l k i := by
          calc
           _ ≤ ((hK:ℝ)*(r.scale i+1:ℝ)^k)*n i := by gcongr
           _ ≤ _ := by
            unfold mass
            have : 0≤(hK:ℝ)*((n i:ℝ)*(l i:ℝ)) := by positivity
            linarith
        have hh := unit_mass (l:=l) (r:=r) nP k i
        push_cast at hx ⊢
        linarith⟩)
  obtain ⟨f,c⟩ := ui
  have g := c.chain (Carries.func c.budget c.out (List.map List.reverse) Easy.reverse.mapping)
  refine ⟨f,?_⟩
  unfold stackRun
  simp_rw [stripe_eq']
  let target (q:ℕ) := (layout (field p q)).tab least
  have eq (q:ℕ) : List.map List.reverse (shoots p (tally q)) = target q := by
    rw [shoots, Series.map_tab]
    change target (tally q).length = target q
    rw [tally_length]
  simpa only [eq] using g

end Adic

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Relay
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.count _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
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
noncomputable abbrev Alive (r : Regime I) (n l : I→ℕ) (p : I→Tree) := Rip r n l p p
namespace Rip
variable {p q v t : I→Tree}
theorem monoSize (h : Rip r n l p q) {N L : I→ℕ}
    (u : ∀ i,n i ≤ N i) (e : ∀ i,l i≤L i) : Rip r N L p q := by
  obtain ⟨k,v⟩ := h; refine ⟨k,v.larger fun x => ?_⟩
  unfold mass; have := (show (0:ℝ) ≤ l x+(r.scale x+1:ℝ)^k by positivity)
  exact mul_le_mul (by exact_mod_cast u _) (by gcongr; exact e _) this (by positivity)
theorem alivePair (h : Alive r n l p) (e : Alive r n l q) : Alive r n l (together p q) :=
  h.left e
end Rip

/-- Marked vehicle. Work can use the descriptor and propagate it. -/
noncomputable abbrev Drive (r : Regime I) (n l : I→ℕ) (p q : I → Tree) :=
  Rip r n l (together r.header p) q

namespace Drive
variable {p q m v : I→Tree}
theorem started (h : ∀ i, 1 ≤ n i) : Alive r n l r.header :=
  Rip.header h Regime.self

theorem fetch (h : ∀ i, 1 ≤ n i) (pv : Alive r n l p) :
    Drive r n l p r.header :=
  Rip.split (Rip.alivePair (started h) pv) |>.1

theorem self (h : ∀ i, 1 ≤ n i) (pv : Alive r n l p) : Drive r n l p p :=
  Rip.split (Rip.alivePair (started h) pv) |>.2

theorem pipe (a : Drive r n l p q) (b : Drive r n l q m) : Drive r n l p m :=
  ((Rip.split a.again |>.1).twice a).chain b

theorem used (h : Drive r n l p q) : Alive r n l p :=
  (Rip.split h.again).2.idle

end Drive
/-- Series geometry supplied from the same descriptor. -/
noncomputable def Station (r : Regime I) {A : I→Type} (s : (i:I)→Series (A i)) :=
  (∀ x, 1≤(s x).count) ∧
    Rip r (fun x => (s x).count) (fun _ => 0) r.header (fun i => send (tally (s i).count))

namespace Station
variable {A B : I→Type} {s : (i:I)→Series (A i)} {t : (i:I)→Series (B i)}
theorem supply (h : Station r s) (e : ∀ x,(s x).count ≤ n x) :
    Rip r n l r.header (fun i => send (tally (s i).count)) :=
  h.2.monoSize e (fun _ => Nat.zero_le _)

theorem pull (h : Station r s) (f : J→I) :
    Station (r.pull f) (fun i => s (f i)) :=
  ⟨fun _ => h.1 _, h.2.pull f⟩

theorem tape {s : I→Dims.Tape} (h : ∀i,Dims.solid (s i)) (g : r.Has (Dims.shape ∘ s)) :
    Station r (fun i => Dims.layout (s i)) := by
  have pos (i) : 1 ≤ (Dims.layout (s i)).count := by rw [Dims.space]; exact Dims.wide _ (h i)
  refine ⟨pos, ?_⟩
  simpa only [Function.comp_def,Dims.space] using
    (Rip.ruler (r:=r) (n:=fun i => (Dims.layout (s i)).count) (l:=fun _ => 0) pos g h (by simp))

theorem product (a : Station r s) (b : Station r t) :
    Station r (fun i => (s i).cart (t i)) := by
  let n i := ((s i).cart (t i)).count
  have es i : (s i).count ≤ n i := by
    unfold n; rw [Series.count_cart]; exact Nat.le_mul_of_pos_right _ (b.1 i)
  have et i : (t i).count ≤ n i := by
    unfold n; rw [Series.count_cart]; exact Nat.le_mul_of_pos_left _ (a.1 i)
  let x (i:I) := (tally (s i).count,tally (t i).count)
  have u := Rip.twice (l:=fun _ => 0) (Station.supply a es) (Station.supply b et)
  let v := (Code.generate (X:=Tally)).on x
  have pn : ∀ i,1≤n i := fun i => (b.1 i).trans (et i)
  refine ⟨pn,?_⟩
  obtain ⟨k,ak⟩ := Rip.relay pn x u v (show ∃ k D : ℕ, ∀ i:I, (((x i).1.length+1)*size (x i).2 : ℕ)+(1:ℝ) ≤ (D:ℝ)*mass r n (fun _ => 0) k i from
      ⟨0,10,fun i => by
        dsimp only [x,n]; rw [tally_length, size_tally,tally_length]
        have ps : (1:ℝ) ≤ (s i).count := by exact_mod_cast a.1 i
        have pb : (1:ℝ) ≤ (t i).count := by exact_mod_cast b.1 i
        simp only [mass, Series.count_cart, Nat.cast_add,Nat.cast_mul,pow_zero,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat]
        nlinarith [mul_nonneg (sub_nonneg.mpr ps) (sub_nonneg.mpr pb)]⟩)
  have ha := ak.chain (Carries.func ak.budget ak.out List.flatten Easy.flatten)
  simpa only [x,tally_length,Dims.tallies,Series.count_cart,n] using
    (show Rip r n (fun _ => 0) r.header _ from ⟨k,ha⟩)

end Station
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Buses
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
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
theorem Rip.coalesce {A : I→Type} {s : (i:I)→Series (A i)} (v u : (i:I)→A i→Tree)
    {input : I→Tree} (p : Rip r n l input (stackRun s v)) (g : Rip r n l input (stackRun s u)) :
    Rip r n l input (stackRun s fun i => together (v i) (u i)) := by
  obtain ⟨a,j⟩ := p; obtain ⟨b,k⟩ := g
  exact ⟨a+b,IntegerMultiplication.Strip.coalesce _ _ _ (j.larger (mass_le (by omega : a≤a+b)))
    (k.larger (mass_le (by omega : b≤a+b)))⟩

/-- Copy a polynomially-small header-derived value once per selected record. -/
theorem clones {A : I→Type} {s : (i:I)→Series (A i)} (h : Station r s)
    (g : ∀ i,(s i).count ≤ n i) (v : I→Tree) (small : r.Small v) :
    Rip r n l r.header (stackRun s fun i _ => v i) := by
  have ps i := (h.1 i).trans (g i)
  obtain ⟨K,k⟩ := (Station.supply (l:=l) h g).twice (Rip.header ps small)
  obtain ⟨n',c,e⟩ := Regime.Small.extent small
  refine ⟨K+n',spread _ _ (k.larger (mass_le (by omega : K≤K+n'))) ⟨2*c,fun i => ?_⟩⟩
  have d : ((v i).count:ℝ) ≤ (c:ℝ)*(r.scale i+1:ℝ)^n' := by exact_mod_cast e i
  calc
   _ ≤ ((n i:ℝ)+(n i:ℝ))*((c:ℝ)*(r.scale i+1:ℝ)^n') := by
    gcongr
    · exact_mod_cast g i
    exact_mod_cast ps i
   _ ≤ ↑(2*c)*mass r n l n' i := by
    unfold mass; push_cast
    have : 0≤(n i:ℝ)*(c:ℝ)*l i := by positivity
    nlinarith
   _ ≤ _ := by gcongr; exact mass_le (by omega) _

-- splitRegime mask authorized
noncomputable def onboard {P : I→Type} (r : Regime I) (hat : (i:I)→P i→Tree)
    (h : Dom (fun x:Sigma P => r.scale x.1) (fun x => (hat x.1 x.2).count)) : Regime (Sigma P) where
  scale x := r.scale x.1
  header x := Tree.fork (r.header x.1) (hat x.1 x.2)
  gauge := by
    simpa only [Code.Tree.count] using (((r.gauge.map (Sigma.fst : Sigma P → I)).add h).add (Dom.const _ 1))

/-- Product layout lift with auxiliary masked per-row query. -/
theorem Drive.buses {A B C : I→Type}
    {s : (i:I)→Series (A i)} {t : (i:I)→Series (B i)} {z : (i:I)→Series (C i)}
    (h : Station r s) (g : Station r t)
    (u : ∀ x,(s x).count*(t x).count ≤ n x)
    (hat : (i:I)→A i→Tree) (hs : Dom (fun x:Sigma A => r.scale x.1) (fun x => (hat x.1 x.2).count))
    (tag : Rip r n l r.header (stackRun s hat))
    (v : (i:I)→A i × B i→Tree) (f : (i:I)→A i × C i→Tree) {input : I→Tree}
    (hw : Drive r n l input (stackRun (fun i => (s i).cart (t i)) v))
    (run : Drive (onboard r hat hs) (fun x : Sigma A => (t x.1).count) (fun x => l x.1)
      (fun x => stripe (t x.1) fun p => v x.1 (x.2,p)) (fun x => stripe (z x.1) fun p => f x.1 (x.2,p))) :
    Drive r n l input (stackRun (fun i => (s i).cart (z i)) f) := by
  have ns i := (Nat.le_mul_of_pos_right _ (g.1 i)).trans (u i)
  have nt i := (Nat.le_mul_of_pos_left _ (h.1 i)).trans (u i)
  have pn i := (h.1 i).trans (ns i)
  have qv := Drive.fetch pn hw.used
  have rs := qv.chain (Station.supply h ns)
  have rt := qv.chain (Station.supply g nt)
  have ac := Rip.carve s t v (Rip.twice (n:=n) (l:=l) rs rt) hw h.1 g.1 u
  have zf := Rip.coalesce (p:=qv.chain (clones h ns r.header Regime.self))
    (g:=qv.chain tag) (fun i _ => r.header i) hat
  have zt := Rip.coalesce _ (fun i a => stripe (t i) fun p => v i (a,p)) zf ac
  apply Rip.flatten s z f
  obtain ⟨j,b⟩ := run
  have hh := IntegerMultiplication.Strip.liftoff s
    (fun i a => together (together (fun _ : A i => r.header i) (hat i)) (fun x : A i => stripe (t i) (fun p => v i (x,p))) a)
    (fun i a => stripe (z i) fun p => f i (a,p)) (mass r (fun i => (t i).count) l j) b
  have m (i : I) : ((s i).count:ℝ)*mass r (fun i => (t i).count) l j i+1 ≤ (2:ℕ)*mass r n l j i := by
    have d : ((s i).count:ℝ)*mass r (fun i => (t i).count) l j i ≤ mass r n l j i := by
      unfold mass; rw [← mul_assoc]; gcongr; exact_mod_cast u _
    have v := unit_mass (r:=r) (l:=l) pn j i
    norm_num
    linarith
  exact zt.chain ⟨j,hh.times (unit_mass pn j) 2 m⟩
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Aero
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Code.Task
variable {I : Type} {r : Regime I} {n l : I→ℕ}
theorem aliveData {A : I→Type} {s : (i:I)→Series (A i)} (h : Station r s)
    (v : (i:I)→A i→Tree) (c : ℕ) (u : ∀ i a,(v i a).count ≤ c*(l i+1))
    (q : ∀ i,(s i).count≤n i) :
    Alive r n l (stackRun s v) := by
  have pn i := (h.1 i).trans (q i)
  refine ⟨0,Carries.idles (unit_mass pn _) ⟨c+3,fun i => ?_⟩⟩
  calc
   ((stackRun s v i).count : ℝ) ≤ ((((s i).count*((c*(l i+1):ℕ)+1)+1:ℕ):ℝ)) := by exact_mod_cast stripe_size _ _ _ (u i)
   _ ≤ _ := by
    unfold mass; push_cast; rw [pow_zero]
    have h0 : (1:ℝ) ≤ n i := by exact_mod_cast pn i
    have h1 : (0:ℝ) ≤ n i * (l i:ℝ) := by positivity
    calc
     _ ≤ (n i:ℝ)*((c:ℝ)*((l i:ℝ)+1)+1)+1 := by
      gcongr
      exact_mod_cast q i
     _ ≤ _ := by linarith

theorem onboard_small {A : I→Type} (hat : (i:I)→A i→Tree)
    (hs : Dom (fun x:Sigma A => r.scale x.1) (fun x => (hat x.1 x.2).count))
    (p : I→Tree) (h : r.Small p) :
    (onboard r hat hs).Small (fun x => p x.1) := by
  have l := (Task.BT.map h (Sigma.fst : Sigma A → I))
  refine Code.Task.BT.compose ?_ l -- p not t
  exact ⟨_,(r.gauge.map (Sigma.fst : Sigma A → I)).add hs,Task.dropRight _ _⟩

theorem onboard_hat {A : I→Type} (hat : (i:I)→A i→Tree)
    (hs : Dom (fun x:Sigma A => r.scale x.1) (fun x => (hat x.1 x.2).count)) :
    (onboard r hat hs).Small (fun x => hat x.1 x.2) :=
  ⟨_,r.gauge.map (Sigma.fst : Sigma A → I),Task.dropLeft _ _⟩

theorem Drive.air {A B C : I→Type}
    {s : (i:I)→Series (A i)} {t : (i:I)→Series (B i)} {z : (i:I)→Series (C i)}
    (h : Station r s) (g : Station r t)
    (u : ∀ x,(s x).count*(t x).count ≤ n x)
    (v : (i:I)→A i × B i→Tree) (f : (i:I)→A i × C i→Tree)
    {input : I→Tree}
    (hw : Drive r n l input (stackRun (fun i => (s i).cart (t i)) v))
    (run : Drive (r.pull (Sigma.fst : Sigma A → I)) (fun x : Sigma A => (t x.1).count) (fun x => l x.1)
      (fun x => stripe (t x.1) fun p => v x.1 (x.2,p)) (fun x => stripe (z x.1) fun p => f x.1 (x.2,p))) :
    Drive r n l input (stackRun (fun i => (s i).cart (z i)) f) := by
  have ns i := (Nat.le_mul_of_pos_right _ (g.1 i)).trans (u i)
  let hat := fun (i:I) (_:A i) => r.header i
  let hs := r.gauge.map (Sigma.fst : Sigma A → I)
  refine Drive.buses h g u hat hs (clones h ns r.header Regime.self) v f hw ?_
  let rr := r.pull (Sigma.fst : Sigma A→I)
  let pts := fun x : Sigma A => stripe (t x.1) fun p => v x.1 (x.2,p)
  let T := fun x:Sigma A => (t x.1).count
  have pn (x:Sigma A) := g.1 x.1
  have hr := Rip.alivePair (Drive.started (r:=rr) (l:=fun x => l x.1) pn)
    (Drive.started (r:=rr) pn)
  let m := Rip.split hr |>.1
  -- precompose header projection first component of pair
  have w := Rip.chain (m.left (Drive.used run)) run
  exact w

end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Adic_Drive
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Adic
open IntegerMultiplication.Code Strip Strip.Dims IntegerMultiplication.Port
variable {p : ℕ} [NeZero p] (hp : 2 ≤ p)
variable {I : Type} {r : Regime I} (j : I→ℕ)
variable (h : Regime.Has r (tally ∘ j))
noncomputable abbrev line (p j : ℕ) := layout (field p j)

include hp h in
omit [NeZero p] in
theorem terminal : Station r (fun i => line p (j i)) := by
  have eq (i : ℕ) : field p i = List.replicate i p := by
    induction i <;> simp_all [field,List.replicate_succ]
  apply Station.tape
  · intro i n hn
    rw [eq] at hn
    have : n=p := (List.eq_of_mem_replicate hn)
    exact this ▸ hp
  have hv : (shape ∘ fun (i:I) => field p (j i)) =
      fun i => (tally (j i)).map (fun _ => tally p) := by
    funext i
    simp [shape,eq,tally]
  rw [hv]
  exact h.ez (show Easy (fun (k:Tally) => k.map fun _ => tally p) from by fun_prop)

theorem lineSize (p j) : (line p j).count=p^j := by rw [Strip.Series.total]; exact count

variable {n l : I→ℕ}
noncomputable section

include hp h in
omit [NeZero p] in
theorem marked (g : ∀ i,p^j i ≤ n i) :
    Rip r n l r.header (stackRun (fun i => line p (j i)) (fun _ x => send (least x))) :=
  grant hp j h g

-- positive transform with arbitrary readable offset and arbitrary outer volume n>=size=line length.
include hp h in
theorem motion (g : ∀ i,p^j i ≤ n i) (a b : Nug p) (o : I→Raw p) (t : (i:I)→Tower p (j i))
    (grantO : r.Has o) (pack : ∀ i,Holds (j i) (o i) (t i))
    (v : (i:I)→Block p (j i)→Tree)
    (e : Alive r n l (stackRun (fun i => line p (j i)) v)) :
    Drive r n l (stackRun (fun i => line p (j i)) v)
      (stackRun (fun i => line p (j i)) fun i x => v i ((swift a b (t i)).symm x)) := by
  have pn (i) := ((Nat.one_le_pow (j i) p (by omega)).trans (g i))
  have q := Drive.fetch pn e
  have k := q.chain (marked hp j h g)
  have m := q.chain (clones (terminal hp j h) (by simpa only [lineSize] using g)
    (fun i => send (o i)) grantO)
  obtain ⟨K,f⟩ := Rip.coalesce _ _ m k
  obtain ⟨d,e⟩ := Drive.self pn e
  exact ⟨K+d,keyed j t (fun i _ => o i) (fun i _ => pack i) v a b (e.larger (mass_le (by omega : d≤K+d)))
    (f.larger (mass_le (by omega : K≤K+d)))⟩

include hp h in
theorem dilation (g : ∀ i,p^j i ≤ n i) (a : Span p)
    (v : (i:I)→Block p (j i)→Tree)
    (e : Alive r n l (stackRun (fun i => line p (j i)) v)) :
    Drive r n l (stackRun (fun i => line p (j i)) v)
      (stackRun (fun i => line p (j i)) fun i x => v i ((sweep a (j i)).symm x)) := by
  have pn (i) := ((Nat.one_le_pow (j i) p (by omega)).trans (g i))
  have k := (Drive.fetch pn e).chain (marked hp j h g)
  obtain ⟨d,e⟩ := Drive.self pn e
  obtain ⟨K,f⟩ := k
  exact ⟨K+d,signs j _ _ (e.larger (mass_le (by omega : d≤K+d)))
    (f.larger (mass_le (by omega : K≤K+d)))⟩

end
end Adic

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Adic_Suffix
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Adic
open Code IntegerMultiplication.Port Strip
variable {p : ℕ} [NeZero p] (hp : 2 ≤ p)
variable {I : Type} {r : Regime I} (j : I→ℕ) {C : I → Type} (s : (i:I) → Series (C i))
variable (h : Regime.Has r (tally ∘ j)) (hs : Station r s)
variable {l : I→ℕ}
noncomputable abbrev stations := fun i => (line p (j i)).cart (s i)
noncomputable abbrev luggage := fun i => p^j i * (s i).count

-- group suffix data then ungroup. arbitrary D→D permutation implemented on axis (with controllers from header)
include hp h hs in
omit [NeZero p] in
theorem orchestrate (e : ∀ i,(Block p (j i))→(Block p (j i)))
    (v : (i:I)→Block p (j i) × C i→Tree)
    (known : Alive r (luggage (p:=p) j s) l (stackRun (stations j s) v))
    (port : ∀ (v : (i:I)→Block p (j i)→Tree),
      Alive r (luggage (p:=p) j s) l (stackRun (fun i => line p (j i)) v) →
      Drive r (luggage (p:=p) j s) l (stackRun (fun i => line p (j i)) v)
        (stackRun (fun i => line p (j i)) fun i x => v i (e i x))) :
    Drive r (luggage (p:=p) j s) l (stackRun (stations j s) v)
        (stackRun (stations j s) fun i x => v i (e i x.1,x.2)) := by
  let t i := line p (j i)
  let n i := (t i).count*(s i).count
  have q := terminal hp j h
  have u i : (t i).count*(s i).count = luggage (p:=p) j s i := by simp only [t,lineSize,luggage]
  have ns i : (t i).count ≤ luggage (p:=p) j s i := (u i) ▸ Nat.le_mul_of_pos_right _ (hs.1 i)
  have nt i : (s i).count ≤ luggage (p:=p) j s i := (u i) ▸ Nat.le_mul_of_pos_left _ (q.1 i)
  have pn i := (q.1 i).trans (ns i)
  let input := stackRun (stations j s) v
  have f := Drive.fetch pn known
  have hz := Rip.carve t s v
    (f.chain ((Station.supply q ns).twice (Station.supply hs nt)))
    (Drive.self pn known) q.1 hs.1 (fun i => (u i).le)
  exact Rip.flatten t s (fun i x => v i (e i x.1,x.2)) (Drive.pipe hz (port _ hz.idle))

noncomputable section
include hp h hs in
theorem sail (a : Span p) (v : (i:I)→Block p (j i) × C i→Tree)
    (known : Alive r (luggage (p:=p) j s) l (stackRun (stations j s) v)) :
    Drive r (luggage (p:=p) j s) l (stackRun (stations j s) v)
        (stackRun (stations j s) fun i x => v i ((sweep a (j i)).symm x.1,x.2)) :=
  orchestrate hp j s h hs _ v known
    (dilation hp j h (fun i => Nat.le_mul_of_pos_right _ (hs.1 i)) a)

theorem easy_apply (b : Pinpoint p) :
    Easy (fun (x : Raw p) => b.elim (no x) (fun a => applyScale a x)) := by
  cases b
  · exact easy_no easy_id
  exact easy_scale _ easy_id

variable {j' : ℕ}
noncomputable def glide (o : Tower p j') := (swift Nug.one Nug.one o)
@[simp] theorem move_nat (o : Tower p j') (x : Block p j') :
    index p j' (glide o x) = index p j' x + o := by
  rw [glide,arrive]
  simp [slide]

/- Gathering from a control (earlier field's digits communicated in LSD
order) to this contiguous axis; prefix applied later. -/
include hp h hs in
theorem takeOff (b : Pinpoint p)
    (signal : I→Raw p) (y : (i:I)→Tower p (j i)) (_sig : ∀ i,Holds (j i) (signal i) (y i)) (_hg : r.Has signal)
    (v : (i:I)→Block p (j i) × C i→Tree)
    (_known : Alive r (luggage (p:=p) j s) l (stackRun (stations j s) v)) :
    Drive r (luggage (p:=p) j s) l (stackRun (stations j s) v)
        (stackRun (stations j s) fun i x => v i ((glide (b.stamp (j i)*y i)).symm x.1,x.2)) := by
  let w := fun i => b.elim (no (signal i)) (fun a => applyScale a (signal i))
  have z i : Holds (j i) (w i) (b.stamp (j i)*y i) := by
    cases b with
    | none =>
      simp only [Pinpoint.none,zero_mul]
      simpa [w,no] using sum 0 0 0 (by decide) (_sig i) (_sig i)
    | some c => exact scaled c (_sig i)
  exact orchestrate hp j s h hs _ v _known (fun v =>
    motion hp j h (fun i => Nat.le_mul_of_pos_right _ (hs.1 i))
      Nug.one Nug.one w _ (_hg.ez (easy_apply _)) z v)
end
end Adic

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fix_Roster
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fix
open Code
noncomputable abbrev Key := List Bool
noncomputable abbrev Store (A : Type) := List (Key × A)

end Fix

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fix_Recover
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fix
open Code
variable {A : Type} [Codec A]
namespace Schedule
noncomputable def total (l : Store A) : ℕ :=
  (l.map (fun i => size i + 1)).sum
@[simp] theorem cons (i : Key × A) (l) : total (i::l)=size i+1+total l := by simp [total]

end Schedule
end Fix

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Fleet
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code
variable {I A : Type}
/-- Main case: number of records budget = count of the layout and each record
Tree length ≤ fixed constant * (length+1). Under sublayout and regrouping may use Drive directly. -/
structure Manifest (s : I→Type) (l : I→ℕ) (v : (i:I)→s i→Tree) : Prop where
  size : ∃ C : ℕ, ∀ i a, (v i a).count ≤ C*(l i+1)

noncomputable abbrev Fleet (r : Regime I) (l : I→ℕ) {S T : I→Type} (s : (i:I)→Series (S i))
    (t : (i:I)→Series (T i)) (v : (i:I)→S i→Tree) (u : (i:I)→T i→Tree) :=
  Drive r (fun i => (s i).count) l (stackRun s v) (stackRun t u)

namespace Manifest
variable {r : Regime I} {l : I→ℕ} {S G : I→Type} {s : (i:I)→Series (S i)}
variable {v : (i:I)→S i→Tree}
theorem lives (h : Manifest S l v) (hs : Station r s) :
    Alive r (fun i => (s i).count) l (stackRun s v) := by
  obtain ⟨C,e⟩ := h.size
  exact aliveData hs v C e (fun _ => le_rfl)

theorem localize {s : (i:I)→G i→S i→Tree}
    (h : Manifest (fun i => G i × S i) l (fun i z => s i z.1 z.2)) :
    Manifest (fun x : Sigma G => S x.1) (fun x => l x.1) fun x a => s x.1 x.2 a := by
  obtain ⟨C,e⟩ := h.size
  exact ⟨C,fun x a => e _ (x.2,a)⟩

end Manifest
namespace Fleet
variable {S B C : I→Type} {r : Regime I} {l : I→ℕ}
variable {s : (i:I)→Series (S i)} {b : (i:I)→Series (B i)} {c : (i:I)→Series (C i)}
noncomputable abbrev cartS (s : (i:I)→Series (S i)) (b : (i:I)→Series (B i)) :=
  fun i => (s i).cart (b i)
theorem keep {v} (h : Manifest _ l v) (u : Station r s) :
    Fleet r l s s v v := Drive.self u.1 (h.lives u)

-- lift through any prefix (fewer copies than h*l)
theorem wind (hs : Station r s) (hb : Station r b)
    {v : (i:I)→S i × B i→Tree} {u : (i:I)→S i × C i→Tree}
    (hw : Manifest _ l v)
    (act : Fleet (r.pull (Sigma.fst : Sigma S → I)) (fun x => l x.1) (fun x => b x.1)
        (fun x => c x.1) (fun x a => v x.1 (x.2,a)) (fun x a => u x.1 (x.2,a))) :
    Fleet r l (cartS s b) (cartS s c) v u :=
  Drive.air hs hb (by simp [cartS]) v u (keep hw (hs.product hb)) act

-- lift with per-prefix signal
theorem guide (hs : Station r s) (hb : Station r b)
    {v : (i:I)→S i × B i→Tree} {u : (i:I)→S i × C i→Tree}
    (hw : Manifest _ l v)
    (sig : (i:I)→S i→Tree) (e : Dom (fun x:Sigma S => r.scale x.1) (fun x => (sig x.1 x.2).count))
    (g : Rip r (fun i => (s i).count) l r.header (stackRun s sig))
    (act : Fleet (onboard r sig e) (fun x:Sigma S => l x.1) (fun x => b x.1) (fun x => c x.1)
        (fun x a => v x.1 (x.2,a)) (fun x a => u x.1 (x.2,a))) :
    Fleet r l (cartS s b) (cartS s c) v u := by
  apply Drive.buses hs hb (by simp ) sig e _ v u (keep hw (hs.product hb)) act
  exact g.monoSize (fun i => by exact (Series.count_cart (s i) (b i)) ▸ Nat.le_mul_of_pos_right _ (hb.1 i)) (fun _ => le_rfl)
end Fleet
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earlier
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code
variable {I : Type}
theorem Station.adapt {P S : I→Type} {r : Regime I} (x : (i:I)→P i→Tree)
    (h : Dom (fun i:Sigma P => r.scale i.1) (fun i => (x i.1 i.2).count))
    (s : (i:I)→Series (S i)) (g : Station r s) :
    Station (onboard r x h) (fun a:Sigma P => s a.1) := by
  refine ⟨fun a => g.1 a.1, ?_⟩
  apply Rip.chain (q := (onboard r x h).header)
    (Rip.header (fun a => g.1 a.1) (onboard_small _ h _ Regime.self : (onboard r x h).Small _)) _
  exact g.2.pull _
end Strip

namespace Adic
open IntegerMultiplication.Port Strip Code
open Strip.Fleet
variable {I : Type} {p : ℕ} [NeZero p] (hp : 2 ≤ p)
variable {r : Regime I} {l : I→ℕ}
variable (j : I→ℕ) (h : r.Has (tally ∘ j))
include hp h
-- no prefix
theorem within {S : I→Type} {s : (i:I)→Series (S i)}
    (g : Station r s)
    (v : (i:I)→Block p (j i) × S i→Tree) (m : Manifest _ l v) (a : Span p) :
    Fleet r l (stations j s) (stations j s) v
      (fun i x => v i ((sweep a (j i)).symm x.1,x.2)) := by
  unfold Fleet
  simp only [stations,Series.count_cart,lineSize]
  apply sail hp _ _ h g
  have e := Manifest.lives m ((terminal hp j h).product g)
  unfold luggage
  simpa only [Series.count_cart,lineSize] using e

theorem offset {S : I→Type} {s : (i:I)→Series (S i)}
    (g : Station r s)
    (sig : I→Raw p) (t : (i:I)→Tower p (j i)) (e : ∀ i,Holds (j i) (sig i) (t i))
    (q : r.Has sig)
    (v : (i:I)→Block p (j i) × S i→Tree) (m : Manifest _ l v) (a : Pinpoint p) :
    Fleet r l (stations j s) (stations j s) v
      (fun i x => v i ((glide (a.stamp (j i)*t i)).symm x.1,x.2)) := by
  unfold Fleet; simp only [stations,Series.count_cart,lineSize]
  apply takeOff hp _ _ h g a sig t e q
  have z := m.lives ((terminal hp j h).product g)
  unfold luggage
  simpa only [Series.count_cart,lineSize] using z

/-- At earlier axis choose an offset at each address (here a rational multiple of
axis value), deliver to later through unchanged dynamic gap. -/
theorem along {G S : I→Type} {g : (i:I)→Series (G i)} {s : (i:I)→Series (S i)}
    (jG : Station r g) (jS : Station r s)
    (v : (i:I)→Block p (j i) × G i × Block p (j i) × S i → Tree) (m : Manifest _ l v)
    (a : Pinpoint p) :
    Fleet r l (cartS (fun i => line p (j i)) (cartS g (stations j s)))
      (cartS (fun i => line p (j i)) (cartS g (stations j s))) v
      (fun i x => v i (x.1,x.2.1,(glide (a.stamp (j i)*index p (j i) x.1)).symm x.2.2.1,x.2.2.2)) := by
  let X i := Block p (j i)
  let t i := line p (j i)
  have z := terminal hp j h
  let sig := (fun (i:I) (x:X i) => send (least x))
  obtain ⟨M,u⟩ : ∃ C : ℕ,∀ d : Fin p,size d+1 ≤ C :=
    ⟨∑ d:Fin p,(size d+1),fun d => Finset.single_le_sum (f:=fun d:Fin p=>size d+1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)⟩
  have hj : Dom r.scale j := (Regime.Small.extent (k:=send ∘ tally ∘ j) h).mono
    (fun i => by change _ ≤ size (tally _); rw [size_tally,tally_length]; omega)
  let ss := fun (x:Sigma X) => r.scale x.1
  have hs : Dom ss (fun x => (sig x.1 x.2).count) := (((Dom.const ss M).mul
    (hj.map Sigma.fst)).add (Dom.const ss 1)).mono (fun i => by
      change size _ ≤ M*j i.1+1; simpa using raw_size _ _ u (least i.2))
  apply Fleet.guide z (jG.product (z.product jS)) m sig hs
    (marked hp j h (fun _ => lineSize .. |>.ge))
  -- Regime I2 header with sig
  let r' := onboard r sig hs
  let f (i:Sigma X) (x : G i.1 × Block p (j i.1) × S i.1) := v i.1 (i.2,x)
  have gT := jG.adapt sig hs g -- parameter order dot
  have hz := jS.adapt sig hs s
  have ht := z.adapt sig hs t
  let m' : Manifest _ (fun i:Sigma X => l i.1) f :=
    Manifest.localize (s:=fun i x y => v i (x,y)) m
  apply Fleet.wind gT (ht.product hz) m'
  let H := fun i:Sigma X => g i.1
  let Y := Sigma (fun i:Sigma X => G i.1)
  let t' (i:Y) := j i.1.1
  let r'' := r'.pull (Sigma.fst : Y → Sigma X)
  have hh : r''.Has (tally ∘ t') :=
    Task.BT.map (onboard_small sig hs _ h) (Sigma.fst : Y → Sigma X)
  have okSig : r''.Has (fun i:Y => least i.1.2) :=
    Task.BT.map (onboard_hat (r:=r) sig hs) (Sigma.fst : Y → Sigma X)
  have m'' := Manifest.localize (s:=fun (i:Sigma X) x y => f i (x,y)) m'
  exact offset hp t' hh (s:=fun (x:Y) => s x.1.1) (hz.pull _) (fun i:Y => least i.1.2)
    (fun i:Y => index p (t' i) i.1.2) (fun i => Holds.std _) okSig _ m'' a
end Adic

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
structure Adopt (s : Series I) (d : Series J) where
  cast : I ≃ J
  route {O : Type} (f : J→O) : d.tab f = s.tab (f ∘ cast)
namespace Adopt
variable {s : Series I} {t : Series J} {u : Series K} {v : Series C}

noncomputable def same (s : Series I) : Adopt s s where
  cast := Equiv.refl I
  route _ := rfl

noncomputable def thenDo (e : Adopt s t) (f : Adopt t u) : Adopt s u where
  cast := e.cast.trans f.cast
  route _ := by rw [f.route,e.route]; rfl

noncomputable def turn (s : Series I) (e : I ≃ J) : Adopt s (s.via e) where
  cast := e
  route f := Series.tab_via s e f
noncomputable def back (e : Adopt s t) : Adopt t s :=
  ⟨e.cast.symm,fun {_} f => by
    rw [e.route]
    have h : (f ∘ ⇑e.cast.symm) ∘ ⇑e.cast=f := by ext x; simp
    rw [h]⟩

noncomputable def split (e : Adopt s t) (h : Adopt u v) : Adopt (s.cart u) (t.cart v) where
  cast := e.cast.prodCongr h.cast
  route f := by
    -- need e.route on t.tab List(Tree) => can't; use general route polymorphism, change definition!
    rw [Series.grouped, Series.grouped,e.route]
    simp only [Function.comp_def,h.route, Equiv.prodCongr_apply]
    rfl

noncomputable def rotate (s : Series I) (t : Series J) (u : Series K) :
    Adopt ((s.cart t).cart u) (s.cart (t.cart u)) :=
  ⟨Equiv.prodAssoc _ _ _,fun {_} f => by
    simp only [Series.grouped,Equiv.prodAssoc_apply,Function.comp_def]
    unfold Series.tab
    induction s.explore with
    | nil => rfl
    | cons x s ih =>
      simp only [List.map_cons,List.flatten_cons,List.flatten_append]
      rw [ih]⟩

@[simp] theorem tab_one (s : Unit → O) : Series.one.tab s = [s ()] := rfl

noncomputable def skip (s : Series I) :
    Adopt (s.cart Series.one) s := ⟨Equiv.prodPUnit _,fun {_} v => by
      rw [Series.grouped]
      simp_rw [tab_one]
      unfold Series.tab
      induction s.explore with
      | nil => rfl
      | cons x l ih => simp only [List.map_cons,List.flatten_cons,ih,List.singleton_append]; rfl⟩
noncomputable def omitL (s : Series I) :
    Adopt (Series.one.cart s) s := ⟨Equiv.punitProd _,fun {_} v => by
      rw [Series.grouped,tab_one]
      rw [List.flatten_cons,List.flatten_nil,List.append_nil]
      rfl⟩

end Adopt
open Code
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Slot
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
variable {A F T U C : Type} {D P R S B : Tape}
variable {a : Series A} {f : Series F} {t : Series T} {u : Series U} {c : Series C}

/-! Change of flat physical key to a run of variable-width fields,
with Dims segments on both sides. Adopt ensures tabulation byte-compatible.
Explicit Lens accessors make logic independent of any layout compatibility
assumptions. Insert/remove/tune one and two identical fields. -/
noncomputable abbrev Board (P : Tape) (t : Series T) (S : Tape) := (layout P).cart (t.cart (layout S))
noncomputable abbrev Path (P : Tape) (t : Series T) (R : Tape) (u : Series U) (S : Tape) :=
  (layout P).cart (t.cart (Board R u S))
noncomputable abbrev Seal (s : Series A) (P : Tape) := Adopt s (layout P)

noncomputable def unite (p r : Tape) : Seal ((layout p).cart (layout r)) (p++r) :=
  ⟨Union p r,fun {_} => tab_cat p r⟩

structure Slot (a : Series A) (P : Tape) (t : Series T) (S : Tape) where
  view : Adopt a (Board P t S)
structure Axis (a : Series A) (P : Tape) (t : Series T) (R : Tape) (u : Series U) (S : Tape) where
  view : Adopt a (Path P t R u S)

namespace Slot
noncomputable def read (e : Slot a P t S) (x : A) : T := (e.view.cast x).2.1
noncomputable def alter (e : Slot a P t S) (x : A) (v : T) : A :=
  let w := e.view.cast x
  e.view.cast.symm (w.1,v,w.2.2)
@[simp] theorem changed (e : Slot a P t S) (x : A) (v : T) :
    e.view.cast (e.alter x v) = ((e.view.cast x).1,v,(e.view.cast x).2.2) := by
  simp [alter]
@[simp] theorem fetch (e : Slot a P t S) (x : A) (v : T) :
    e.read (e.alter x v) = v := by simp [read]
@[simp] theorem recover (e : Slot a P t S) (x : A) :
    e.alter x (e.read x) = x := by apply e.view.cast.injective; simp [read]
@[simp] theorem later (e : Slot a P t S) (x : A) (v w : T) :
    e.alter (e.alter x v) w = e.alter x w := by
  apply e.view.cast.injective; simp

noncomputable def arrive (e : Slot a P t S) (h : Adopt f a) : Slot f P t S :=
  ⟨h.thenDo e.view⟩
@[simp] theorem endorse (e : Slot a P t S) (h : Adopt f a) (x) (y) :
    h.cast ((e.arrive h).alter x y) = e.alter (h.cast x) y := by
  dsimp only [arrive,alter, Adopt.thenDo,Equiv.trans_apply,Equiv.symm_trans_apply]
  simp

noncomputable def sole (t : Series T) : Slot t [] t [] :=
  ⟨((Adopt.skip _).back.thenDo (Adopt.omitL _).back)⟩
@[simp] theorem sole_check (t : Series T) (x) : (sole t).read x=x := rfl
@[simp] theorem sole_exchange (t : Series T) (x y) : (sole t).alter x y=y := rfl

/-- Product with an earlier complete region. -/
noncomputable def enter (e : Slot a P t S) (q : Seal f D) :
    Slot (f.cart a) (D++P) t S :=
  let h := q.split e.view
  let j := (Adopt.rotate (layout D) (layout P) (t.cart (layout S))).back
  ⟨(h.thenDo j).thenDo ((unite D P).split (Adopt.same _))⟩
@[simp] theorem enter_read (e : Slot a P t S) (q : Seal f D) (i x) :
    (e.enter q).read (i,x)=e.read x := rfl
@[simp] theorem enter_alter (e : Slot a P t S) (q : Seal f D) (i x v) :
    (e.enter q).alter (i,x) v = (i,e.alter x v) := by
  apply (e.enter q).view.cast.injective
  rw [changed]
  change
    (Union D P (q.cast i,(e.view.cast x).1),v,(e.view.cast x).2.2) =
    (Union D P (q.cast i,(e.view.cast (e.alter x v)).1),
      (e.view.cast (e.alter x v)).2)
  simp

noncomputable def exit (e : Slot a P t S) (q : Seal f D) :
    Slot (a.cart f) P t (S++D) :=
  let h := e.view.split q
  let j := Adopt.rotate (layout P) (t.cart (layout S)) (layout D)
  let k := (Adopt.rotate t (layout S) (layout D)).thenDo
    ((Adopt.same t).split (unite S D))
  ⟨(h.thenDo j).thenDo ((Adopt.same _).split k)⟩
@[simp] theorem exit_read (e : Slot a P t S) (q : Seal f D) (i x) :
    (e.exit q).read (x,i) = e.read x := rfl
@[simp] theorem exit_alter (e : Slot a P t S) (q : Seal f D) (i x v) :
    (e.exit q).alter (x,i) v = (e.alter x v,i) := by
  apply (e.exit q).view.cast.injective
  rw [changed]
  change ((e.view.cast x).1,v,Union S D ((e.view.cast x).2.2,q.cast i)) =
    ((e.view.cast (e.alter x v)).1,(e.view.cast (e.alter x v)).2.1,
      Union S D ((e.view.cast (e.alter x v)).2.2,q.cast i))
  simp
end Slot

namespace Axis
variable {E : Axis a P t R u S}
noncomputable def pair (e : Axis a P t R u S) (x : A) : T × U :=
  let v := (e.view.cast x).2
  (v.1,v.2.2.1)
noncomputable def bridge (e : Axis a P t R u S) (x : A) (v : T × U) : A :=
  let w := e.view.cast x
  e.view.cast.symm (w.1,v.1,w.2.2.1,v.2,w.2.2.2.2)
@[simp] theorem changed (e : Axis a P t R u S) (x : A) (v) :
    e.view.cast (e.bridge x v) =
      ((e.view.cast x).1,v.1,(e.view.cast x).2.2.1,v.2,(e.view.cast x).2.2.2.2) := by
  simp [bridge]
@[simp] theorem fetch (e : Axis a P t R u S) (x : A) (v) :
    e.pair (e.bridge x v) = v := by simp [pair]
@[simp] theorem recover (e : Axis a P t R u S) (x) :
    e.bridge x (e.pair x)=x := by apply e.view.cast.injective; simp [pair]
@[simp] theorem later (e : Axis a P t R u S) (x v w) :
    e.bridge (e.bridge x v) w = e.bridge x w := by apply e.view.cast.injective; simp

noncomputable def arrive (e : Axis a P t R u S) (h : Adopt f a) : Axis f P t R u S :=
  ⟨h.thenDo e.view⟩
@[simp] theorem endorse (e : Axis a P t R u S) (h : Adopt f a) (x) (y) :
    h.cast ((e.arrive h).bridge x y) = e.bridge (h.cast x) y := by
  dsimp only [arrive,bridge, Adopt.thenDo,Equiv.trans_apply,Equiv.symm_trans_apply]
  simp
noncomputable def both (e : Slot a P t R) (q : Slot f D u S) :
    Axis (a.cart f) P t (R++D) u S :=
  let h := e.view.split q.view
  let j := Adopt.rotate (layout P) (t.cart (layout R)) (Board D u S)
  let k := Adopt.rotate t (layout R) (Board D u S)
  let g := (Adopt.rotate (layout R) (layout D) (u.cart (layout S))).back.thenDo
    ((unite R D).split (Adopt.same _))
  ⟨(h.thenDo j).thenDo ((Adopt.same _).split (k.thenDo ((Adopt.same _).split g)))⟩
@[simp] theorem both_pair (e : Slot a P t R) (q : Slot f D u S) (x y) :
    (both e q).pair (x,y) = (e.read x,q.read y) := rfl
@[simp] theorem both_bridge (e : Slot a P t R) (q : Slot f D u S) (x y j k) :
    (both e q).bridge (x,y) (j,k) = (e.alter x j, q.alter y k) := by
  apply (both e q).view.cast.injective
  have key (x : A) (y : F) : (both e q).view.cast (x,y) =
      ((e.view.cast x).1,(e.view.cast x).2.1,
       Union R D ((e.view.cast x).2.2,(q.view.cast y).1),(q.view.cast y).2) := rfl
  rw [changed,key,key]; simp

noncomputable def enter (e : Axis a P t R u S) (q : Seal f D) :
    Axis (f.cart a) (D++P) t R u S :=
  let h := q.split e.view
  let j := (Adopt.rotate (layout D) (layout P) (t.cart (Board R u S))).back
  ⟨(h.thenDo j).thenDo ((unite D P).split (Adopt.same _))⟩
@[simp] theorem enter_pair (e : Axis a P t R u S) (q : Seal f D) (i x) :
    (e.enter q).pair (i,x)=e.pair x := rfl
@[simp] theorem enter_bridge (e : Axis a P t R u S) (q : Seal f D) (i x v) :
    (e.enter q).bridge (i,x) v = (i,e.bridge x v) := by
  apply (e.enter q).view.cast.injective
  have key (x : F) (y : A) : (e.enter q).view.cast (x,y) =
      (Union D P (q.cast x,(e.view.cast y).1),(e.view.cast y).2) := rfl
  rw [changed,key,key]; simp

noncomputable def exit (e : Axis a P t R u S) (q : Seal f D) :
    Axis (a.cart f) P t R u (S++D) :=
  let h := e.view.split q
  let j := Adopt.rotate (layout P) (t.cart (Board R u S)) (layout D)
  let k := Adopt.rotate t (Board R u S) (layout D)
  let g := Adopt.rotate (layout R) (u.cart (layout S)) (layout D)
  let b := (Adopt.rotate u (layout S) (layout D)).thenDo ((Adopt.same _).split (unite S D))
  ⟨(h.thenDo j).thenDo
    ((Adopt.same _).split (k.thenDo ((Adopt.same _).split (g.thenDo ((Adopt.same _).split b)))))⟩
@[simp] theorem exit_pair (e : Axis a P t R u S) (q : Seal f D) (i x) :
    (e.exit q).pair (x,i)=e.pair x := rfl
@[simp] theorem exit_bridge (e : Axis a P t R u S) (q : Seal f D) (i x v) :
    (e.exit q).bridge (x,i) v = (e.bridge x v,i) := by
  apply (e.exit q).view.cast.injective
  have key (x : A) (y : F) : (e.exit q).view.cast (x,y) =
      ((e.view.cast x).1,(e.view.cast x).2.1,(e.view.cast x).2.2.1,(e.view.cast x).2.2.2.1,
       Union S D ((e.view.cast x).2.2.2.2,q.cast y)) := rfl
  rw [changed,key,key]; simp
end Axis
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Tracks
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
variable {X : Type} (x : Series X) {i j n : ℕ}
/-- n repeats of X chunk, first most significant. -/
noncomputable def emptyVec (X : Type) : Unit ≃ (Fin 0 → X) where
  toFun _ := Fin.elim0
  invFun _ := ()
  left_inv _ := rfl
  right_inv _f := funext fun j => j.elim0
noncomputable def Track : (n : ℕ) → Series (Fin n → X)
| 0 => Series.one.via (emptyVec X)
| n+1 => (x.cart (Track n)).via (Fin.consEquiv (fun _:Fin (n+1) => X))
noncomputable abbrev join {n} := (Fin.consEquiv (fun _ => X) : X × (Fin n → X) ≃ _)
@[simp] theorem first_j (f : X) (g : Fin n → X) :
    join (f,g) 0 = f := by simp only [join,Fin.consEquiv_apply]; rfl
@[simp] theorem tail_j (f : X) (g : Fin n → X) (i : Fin n) :
    join (f,g) i.succ = g i := by simp [join,Fin.consEquiv_apply]
@[simp] theorem leave (f : Fin (n+1) → X) :
    join.symm f = (f 0,fun i : Fin n => f i.succ) := rfl
noncomputable def step (n : ℕ) : Adopt (Track x (n+1)) (x.cart (Track x n)) := ((Adopt.turn _ join).back)

noncomputable def Rack (d : Tape) : ℕ → Tape
| 0 => []
| n+1 => d++Rack d n
@[simp] theorem pieces (d : Tape) (n) : (Rack d n).length = d.length*n := by
  induction n with
  | zero => simp [Rack]
  | succ n ih => simp [Rack,ih, Nat.mul_add]; omega

noncomputable def park (d : Tape) (e : Seal x d) :
    (n : ℕ) → Seal (Track x n) (Rack d n)
| 0 => (Adopt.turn _ (emptyVec X)).back
| n+1 => ((step x n).thenDo (e.split (park d e n))).thenDo (unite d _)

end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Port_Lag
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable abbrev Duplex (J R : Type) := (J→R) × (J→R)
-- phase of address coordinates
noncomputable abbrev Wing := Bool -- false = H (first)
noncomputable abbrev Spot (J : Type) := Wing × J
noncomputable def hear (x : Duplex J R) (s : Spot J) := if s.1 then x.2 s.2 else x.1 s.2
noncomputable def place [DecidableEq J] (x : Duplex J R) (s : Spot J) (r : R) : Duplex J R :=
  if s.1 then (x.1,Function.update x.2 s.2 r) else (Function.update x.1 s.2 r,x.2)
@[simp] theorem placed [DecidableEq J] (x : Duplex J R) (s t : Spot J) (r : R) :
    hear (place x s r) t = if t=s then r else hear x t := by
  rcases s with ⟨_ | _, j⟩; all_goals rcases t with ⟨_ | _, i⟩
  all_goals by_cases e : i=j <;> simp [place, hear, e]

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
noncomputable abbrev Keys (P G B : Tape) (J T : Type) :=
  Pin P × (J→T) × Pin G × (J→T) × Pin B

variable {P G B} in
noncomputable def ask (x : Keys P G B J T) (s : Spot J) : T :=
  if s.1 then x.2.2.2.1 s.2 else x.2.1 s.2
variable {P G B} in
noncomputable def give (x : Keys P G B J T) (s : Spot J) (v : T) : Keys P G B J T :=
  if s.1 then (x.1,x.2.1,x.2.2.1,Function.update x.2.2.2.1 s.2 v,x.2.2.2.2) else
    (x.1,Function.update x.2.1 s.2 v,x.2.2.1,x.2.2.2.1,x.2.2.2.2)
variable {P G B} in
@[simp] theorem got (x : Keys P G B J T) (s i : Spot J) (v : T) :
    ask (give x s v) i = if i=s then v else ask x i := by
  rcases s with ⟨_ | _, s⟩; all_goals rcases i with ⟨_ | _,i⟩
  all_goals by_cases e : i=s <;> simp [give, ask, e]

noncomputable def ranking (i : J) := (f i).val
noncomputable abbrev leftF (d : Tape) (i : J) := Rack d (ranking f i)
noncomputable abbrev rightF (d : Tape) (i : J) := Rack d (n-ranking f i-1)
noncomputable abbrev midF (d : Tape) (i j : J) := Rack d (ranking f j-ranking f i-1)

variable (d : Tape)
noncomputable def preamble (s : Spot J) : Tape :=
  P ++ if s.1 then Rack d n ++ (G ++ leftF f d s.2)
       else leftF f d s.2
noncomputable def appendix (s : Spot J) : Tape :=
  if s.1 then rightF f d s.2 ++ B
  else rightF f d s.2 ++ (G ++ (Rack d n ++ B))
-- parenthesization match Slot.exit applied once q on G×D×B via Seal. use rw append_assoc for discrepancy
noncomputable def silence (s q : Spot J) : Tape :=
  if s.1=q.1 then midF f d s.2 q.2 else
    rightF f d s.2 ++ (G ++ leftF f d q.2)

omit [DecidableEq J] in
@[simp] theorem preamble_false (i : J) : preamble f P G d (false,i) = P ++ leftF f d i := rfl
omit [DecidableEq J] in
@[simp] theorem preamble_true (i : J) : preamble f P G d (true,i) = P ++ (Rack d n ++ (G ++ leftF f d i)) := rfl
omit [DecidableEq J] in
@[simp] theorem appendix_false (i : J) : appendix f G B d (false,i) = rightF f d i ++ (G ++ (Rack d n ++ B)) := rfl
omit [DecidableEq J] in
@[simp] theorem appendix_true (i : J) : appendix f G B d (true,i) = rightF f d i ++ B := rfl
omit [DecidableEq J] in
@[simp] theorem silence_false_false (i j : J) : silence f G d (false,i) (false,j) = midF f d i j := rfl
omit [DecidableEq J] in
@[simp] theorem silence_false_true (i j : J) : silence f G d (false,i) (true,j) = rightF f d i ++ (G ++ leftF f d j) := rfl
omit [DecidableEq J] in
@[simp] theorem silence_true_true (i j : J) : silence f G d (true,i) (true,j) = midF f d i j := rfl
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Arrivals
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
structure Told (r : Regime I) (v : I→Tape) : Prop where
  solid i : Dims.solid (v i)
  shape : r.Has (Dims.shape ∘ v)

end Loom

end IntegerMultiplication
end Computability
end OAI
end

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
inductive Amount
| none
| unit (neg : Bool)
| half (neg : Bool)
deriving DecidableEq, Fintype

namespace Amount
noncomputable def flip : Amount → Amount
| none => none
| unit b => unit (!b)
| half b => half (!b)

noncomputable def read {R : Type} [Ring R] (halfElem : R) : Amount → R
| none => 0
| unit b => if b then -1 else 1
| half b => if b then -halfElem else halfElem

@[simp] theorem read_none {R : Type} [Ring R] (h : R) : read h none = 0 := rfl
@[simp] theorem read_flip {R : Type} [Ring R] (h : R) (a : Amount) :
    read h a.flip = -read h a := by
  cases a with
  | none => simp [flip, read]
  | unit b => cases b <;> simp [flip, read]
  | half b => cases b <;> simp [flip, read]

@[simp] theorem flip_flip (a : Amount) : a.flip.flip = a := by cases a <;> simp [flip]
@[simp] theorem flip_eq_none (a : Amount) : a.flip = none ↔ a = none := by cases a <;> simp [flip]
end Amount

namespace Hop
variable {W L R : Type}

-- inclusive add
variable [Fintype W] [Ring R]

variable {O : Type}
-- representations are additive and respect amount-coefficients from R
structure Frames (L O R : Type) [Ring R] where
  act : L → (O → R) ≃ (O → R)
  add l f g : act l (f + g) = act l f + act l g
  scale l (a : R) f : act l (fun o => a * f o) = fun o => a * act l f o

end Hop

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
noncomputable abbrev Row (P W G : Type) := (P×W) ⊕ G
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
noncomputable abbrev Aux := (T×T) ⊕ C
noncomputable abbrev Local := T ⊕ (T ⊕ (Aux T C))
noncomputable def repr {T C R : Type} (x y : T → R) (q : T → T → R) (a : C → R) : Local T C → R
| .inl t => x t
| .inr (.inl t) => y t
| .inr (.inr (.inl (t,u))) => q t u
| .inr (.inr (.inr i)) => a i
variable {T C} {R : Type}

-- Only data bank and one scratch class interact at one step
inductive PhysicalBank
| x
| y
deriving DecidableEq

noncomputable abbrev lx (t : T) : Local T C := Sum.inl t
noncomputable abbrev ly (t : T) : Local T C := Sum.inr (.inl t)
noncomputable abbrev aux (r : Aux T C) : Local T C := Sum.inr (.inr r)
noncomputable def role : PhysicalBank → T → Local T C
| .x, t => lx t
| .y, t => ly t

-- routing view of a stage
structure View (T C R : Type) where
  x : T → R
  y : T → R
  scratch : Aux T C → R

namespace View
noncomputable def val (w : View T C R) : Local T C → R
| .inl t => w.x t
| .inr (.inl t) => w.y t
| .inr (.inr r) => w.scratch r
noncomputable def load (z : Local T C → R) : View T C R where
  x := fun t => z (lx t)
  y := fun t => z (ly t)
  scratch := fun r => z (aux r)

@[simp] theorem val_load (z : Local T C → R) : (load z).val = z := by
  funext w
  rcases w with _|_|_ <;> rfl
@[simp] theorem load_val (z : View T C R) : load z.val = z := rfl
@[simp] theorem val_scratch (z : View T C R) (a : Aux T C) : z.val (aux a) = z.scratch a := rfl
@[simp] theorem val_x (z : View T C R) (a : T) : z.val (lx a) = z.x a := rfl
@[simp] theorem val_y (z : View T C R) (a : T) : z.val (ly a) = z.y a := rfl
noncomputable def bank : PhysicalBank → View T C R → T → R
| .x, z => z.x
| .y, z => z.y
@[simp] theorem val_role (p : PhysicalBank) (z : View T C R) (a : T) : z.val (role p a) = bank p z a := by
  cases p <;> rfl

end View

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
-- local operation script (labels supplied separately)
structure Touch (T C : Type) where
  which : PhysicalBank
  receive : Bool
  weight : T → Aux T C → Amount

namespace Touch
variable {T C R : Type}

noncomputable def invert (q : T → Aux T C → Amount) (b : Bool) : T → Aux T C → Amount :=
  fun t a => if b then (q t a).flip else q t a

@[simp] theorem invert_false (q : T → Aux T C → Amount) : invert q false = q := rfl
@[simp] theorem invert_none (q : T → Aux T C → Amount) (b t a) :
    invert q b t a = .none ↔ q t a = .none := by cases b <;> simp [invert]

variable [Fintype T] [Fintype C] [Ring R]
noncomputable def readSrc (h : R) (q : T → Aux T C → Amount) (b : T → R)
    (a : Aux T C) : R := ∑ t, Amount.read h (q t a) * b t
noncomputable def readAux (h : R) (q : T → Aux T C → Amount) (x : Aux T C → R)
    (t : T) : R := ∑ a, Amount.read h (q t a) * x a

@[simp] theorem readAux_neg (h : R) (q : T → Aux T C → Amount) (x : Aux T C → R) :
    readAux h (invert q true) x= -readAux h q x := by
  funext t
  simp [readAux, Finset.sum_neg_distrib, invert]

omit [Fintype C] in
@[simp] theorem readSrc_neg (h : R) (q : T → Aux T C → Amount) (x : T → R) :
    readSrc h (invert q true) x= -readSrc h q x := by
  funext t
  simp [readSrc, Finset.sum_neg_distrib, invert]

end Touch

/-- weights for one source/target pair of banks -/
structure Pairing (T C : Type) where
  copy : T → Aux T C → Amount
  gather : T → Aux T C → Amount
  inj : T → Aux T C → Amount
  scatter : T → Aux T C → Amount

namespace Pairing
variable {T C : Type}
open PhysicalBank (x y)
open Touch

-- rows in actual time order
noncomputable def fwd (q : Pairing T C) : List (Touch T C) :=
  [⟨y,true,invert q.inj true⟩,
   ⟨y,true,invert q.scatter true⟩,
   ⟨x,false,q.copy⟩,
   ⟨x,false,q.gather⟩,
   ⟨y,true,q.scatter⟩,
   ⟨y,true,q.inj⟩,
   ⟨x,false,invert q.gather true⟩,
   ⟨x,false,invert q.copy true⟩]
noncomputable def back (q : Pairing T C) : List (Touch T C) :=
  [⟨y,false,q.copy⟩,
   ⟨y,false,q.gather⟩,
   ⟨x,true,invert q.inj true⟩,
   ⟨x,true,invert q.scatter true⟩,
   ⟨y,false,invert q.gather true⟩,
   ⟨y,false,invert q.copy true⟩,
   ⟨x,true,q.scatter⟩,
   ⟨x,true,q.inj⟩]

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
-- j=0,1,2
noncomputable abbrev S := Fin 3
noncomputable abbrev Keys (T : Type) := S → T
noncomputable abbrev Sub (T : Type) := Fin 2 → T
variable {T : Type}
noncomputable def fill (j : S) (p : Sub T) (t : T) : Keys T := Fin.insertNth j t p
noncomputable def trim (j : S) (a : Keys T) : Sub T := a ∘ (j.succAbove)
@[simp] theorem trim_fill (j : S) (p : Sub T) (t : T) : trim j (fill j p t) = p := by
  ext i; simp [trim, fill]
@[simp] theorem fill_current (j : S) (p : Sub T) (t : T) : fill j p t j = t := by simp [fill]
@[simp] theorem fill_trim (j : S) (a : Keys T) : fill j (trim j a) (a j) = a := by
  unfold fill; exact Fin.insertNth_eq_iff.mpr ⟨rfl,rfl⟩
theorem fill_other (j : S) (p : Sub T) (t z : T) {k : S} (h : k ≠ j) :
    fill j p t k = fill j p z k := by
  induction k using j.succAboveCases
  · exact (h rfl).elim
  simp [fill]

noncomputable abbrev Bank (T C : Type) := Keys T ⊕ Keys T ⊕ S × Sub T × Aux T C
variable {C : Type}
noncomputable abbrev xW (a : Keys T) : Bank T C := Sum.inl a
noncomputable abbrev yW (a : Keys T) : Bank T C := Sum.inr (.inl a)
noncomputable abbrev qW (j : S) (p : Sub T) (a : Aux T C) : Bank T C :=
  Sum.inr (.inr (j,p,a))
noncomputable abbrev Idler (T C : Type) (j : S) := {k : S // k ≠ j} × Sub T × Aux T C
noncomputable abbrev Crate (T C : Type) (j : S) := Parallel.Row (Sub T) (Local T C) (Idler T C j)

noncomputable def splitBank (j : S) : Bank T C → Crate T C j
| .inl t => .inl (trim j t,lx (t j))
| .inr (.inl t) => .inl (trim j t,ly (t j))
| .inr (.inr (k,p,a)) => if h:k=j then .inl (p,aux a) else .inr (⟨k,h⟩,p,a)
noncomputable def mixBank (j : S) : Crate T C j → Bank T C
| .inl (p,.inl t) => xW (fill j p t)
| .inl (p,.inr (.inl t)) => yW (fill j p t)
| .inl (p,.inr (.inr a)) => qW j p a
| .inr (k,p,a) => qW k p a

noncomputable def parcel (j : S) : Bank T C ≃ Crate T C j where
  toFun := splitBank j
  invFun := mixBank j
  left_inv := by
    rintro (_|_|⟨k,p,a⟩)
    · simp [mixBank, splitBank, lx]
    · simp [mixBank, splitBank, ly]
    by_cases h : k=j
    · subst k; simp [splitBank, mixBank, aux]
    simp [splitBank, mixBank, h]
  right_inv := by
    rintro (⟨p,(_|_|_)⟩|⟨k,p,a⟩)
    all_goals simp [mixBank, splitBank, xW, yW, qW, lx, ly, aux]
    exact k.property

@[simp] theorem parcel_app (j : S) (a : Bank T C) : parcel j a = splitBank j a := rfl
@[simp] theorem parcel_rev (j : S) (a : Crate T C j) : (parcel j).symm a = mixBank j a := rfl

end Net.Motif

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Wiring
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
/-- Fixed maps on an *ordered* set of triples.
near : which side links are active (symmetric wrt application). S argument first=T
control, second=T target.
center maps specified at a triple (types arbitrary here; use h vs h+1 centers). -/
structure Loom (T C : Type) where
  near : T → T → Bool
  sideCoef : T → T → Amount
  getCoef : T → C → Amount
  putCoef : T → C → Amount

noncomputable def position {T : Type} (rev : Bool) (ctrl dst : T) : T × T :=
  if rev then (dst,ctrl) else (ctrl,dst)
namespace Loom
variable {T C : Type}
noncomputable def copy [DecidableEq T] (z : Loom T C) (rev : Bool) (ctrl : T) : Aux T C → Amount
| .inr _ => .none
| .inl (x,y) =>
  if rev then (if y=ctrl && z.near y x then .unit false else .none)
  else if x=ctrl && z.near x y then .unit false else .none

noncomputable def inj [DecidableEq T] (z : Loom T C) (rev : Bool) (dst : T) : Aux T C → Amount
| .inr _ => .none
| .inl (x,y) =>
  if rev then (if x=dst && z.near y x then z.sideCoef y x else .none)
  else if y=dst && z.near x y then z.sideCoef x y else .none

noncomputable def pairs [DecidableEq T] (z : Loom T C) (rev : Bool) : Pairing T C where
  copy := z.copy rev
  gather := fun t a => match a with
    | .inl _ => .none
    | .inr c => z.getCoef t c
  inj := z.inj rev
  scatter := fun t a => match a with
    | .inl _ => .none
    | .inr c => z.putCoef t c

@[simp] theorem copy_pos [DecidableEq T] (z : Loom T C) (b : Bool) (t u v : T) :
    (z.pairs b).copy t (.inl (position b u v)) =
      if u=t && z.near u v then .unit false else .none := by cases b <;> rfl
@[simp] theorem inj_pos [DecidableEq T] (z : Loom T C) (b : Bool) (t u v : T) :
    (z.pairs b).inj t (.inl (position b u v)) =
      if v=t && z.near u v then z.sideCoef u v else .none := by cases b <;> rfl
@[simp] theorem copy_inr [DecidableEq T] (z : Loom T C) (b : Bool) (t : T) (c : C) :
    (z.pairs b).copy t (.inr c) = .none := rfl
@[simp] theorem inj_inr [DecidableEq T] (z : Loom T C) (b : Bool) (t : T) (c : C) :
    (z.pairs b).inj t (.inr c) = .none := rfl

open Touch

end Loom
end Net.Motif

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Labels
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
/-- Frame names. In the bit shear construction the opening label additionally
 carries a negative sign (edge change counted with surcharge). -/
inductive Place (T : Type)
| opening (a : Keys T)
| box (past : ℕ) (a : Keys T)
| ybox (past : ℕ) (a : Keys T)
| low (j : S) (p : Sub T)
| leanOn (j : S) (p : Sub T) (t : T)
| high (j : S) (p : Sub T)
| full
| clear
deriving DecidableEq

namespace Place
variable {T : Type}
noncomputable def charge (h : ℤ) : Place T → ℤ
| .opening _ => 1
| .box b _ => h^b
| .ybox b _ => h^b-1
| .low j _ => h^(j.val+1)-h
| .leanOn j _ _ => h^(j.val+1)-h+1
| .high j _ => h^(j.val+1)
| .full => h^3
| .clear => 0
noncomputable def isOp : Place T → Bool
| .opening _ => true
| _ => false
/-- count bound. Charge an extra one leaving a negative source. -/
noncomputable def allowance (h : ℤ) (u v : Place T) : ℤ :=
  |charge h v - charge h u| +
  if isOp u && !(isOp v) then 1 else 0
@[simp] theorem stay_allowance (h : ℤ) (u : Place T) : allowance h u u = 0 := by simp [allowance]

noncomputable def xEntry (n : ℕ) (a : Keys T) : Place T := if n = 0 then opening a else box n a

/-- permitted changes, for extracting the edge interface later. -/
inductive road (adj : T → T → Prop) : Place T → Place T → Prop where
| still l : road adj l l
| entry j p t :
    road adj (xEntry j.val (fill j p t)) (.leanOn j p t)
| fromY j p t : road adj (.ybox j.val (fill j p t)) (.low j p)
| sideStart j p t : road adj .clear (.ybox j.val (fill j p t))
| side0 j p s t (e : adj t s) : road adj (.ybox j.val (fill j p s)) (.leanOn j p t)
| centerStart j p : road adj .clear (.low j p)
| centerGo j p : road adj (.low j p) (.high j p)
| centerDrop j p : road adj (.high j p) (.low j p)
| growX j p t : road adj (.leanOn j p t) (.high j p)
| growY j p t : road adj (.low j p) (.ybox (j.val+1) (fill j p t))
| core j p t u (e : adj t u) :
    road adj (.leanOn j p t) (.ybox (j.val+1) (fill j p u))
| sideDone j p t : road adj (.ybox (j.val+1) (fill j p t)) (.high j p)
| finishX j p t : road adj (.high j p) (.box (j.val+1) (fill j p t))
| finishQ j p : road adj (.high j p) .full
| skip : road adj .clear .full

-- side0 ybox(s)->lean(t) needs simultaneous basis of TWO pinned lines s,t!!!
-- only neighbor, add e argument.
end Place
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
noncomputable def r0 : Local T C → Place T :=
  repr (fun t => xEntry j.val (fill j p t)) (fun t => .ybox j.val (fill j p t))
    (fun x y => if z.near x y then .ybox j.val (fill j p y) else .clear) (fun _ => .clear)
noncomputable def r1 : Local T C → Place T :=
  repr (fun t => xEntry j.val (fill j p t)) (fun _ => .low j p)
    (fun x y => if z.near x y then .ybox j.val (fill j p y) else .clear) (fun _ => .low j p)
noncomputable def r2 : Local T C → Place T :=
  repr (fun t => .leanOn j p t) (fun _ => .low j p)
    (fun x y => if z.near x y then .leanOn j p x else .clear) (fun _ => .low j p)
noncomputable def r3 : Local T C → Place T :=
  repr (fun _ => .high j p) (fun _ => .low j p)
    (fun x y => if z.near x y then .leanOn j p x else .clear) (fun _ => .high j p)
noncomputable def r4 : Local T C → Place T :=
  repr (fun _ => .high j p) (fun _ => .low j p)
    (fun x y => if z.near x y then .leanOn j p x else .clear) (fun _ => .low j p)
noncomputable def r5 : Local T C → Place T :=
  repr (fun _ => .high j p) (fun t => .ybox (j.val+1) (fill j p t))
    (fun x y => if z.near x y then .ybox (j.val+1) (fill j p y) else .clear) (fun _ => .low j p)
noncomputable def r6 : Local T C → Place T :=
  repr (fun _ => .high j p) (fun t => .ybox (j.val+1) (fill j p t))
    (fun x y => if z.near x y then .ybox (j.val+1) (fill j p y) else .clear) (fun _ => .high j p)
noncomputable def r7 : Local T C → Place T :=
  repr (fun _ => .high j p) (fun t => .ybox (j.val+1) (fill j p t))
    (fun x y => if z.near x y then .high j p else .clear) (fun _ => .high j p)

noncomputable def rhythm (z : Loom T C) (j : S) : List (Sub T → Local T C → Place T) :=
  [r0 z j, r1 z j, r2 z j, r3 z j, r4 z j, r5 z j, r6 z j, r7 z j]
@[simp] theorem rhythm_len : (rhythm z j).length = 8 := rfl

variable [DecidableEq T]
noncomputable def march (z : Loom T C) (b : Bool) : List (Touch T C) :=
  if b then (z.pairs true).back else (z.pairs false).fwd
@[simp] theorem march_len (b : Bool) : (march z b).length = 8 := by cases b <;> rfl

end Beat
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
noncomputable abbrev Triple (J : Type) := { x : Finset J // x.card = 3 }
namespace Triple
variable {J : Type} [Fintype J] [DecidableEq J]
noncomputable def common (a b : Triple J) : ℕ := (a.val ∩ b.val).card
omit [Fintype J] in
theorem common_symm (a b : Triple J) : common a b = common b a := by
  rw [common, common, inter_comm]
omit [Fintype J] in
@[simp] theorem common_self (a : Triple J) : common a a = 3 := by simp [common, a.property]
omit [Fintype J] in
@[simp] theorem max_iff (a b : Triple J) : common a b = 3 ↔ a = b := by
  refine ⟨fun ha => ?_, fun e => by simp [e]⟩
  have al : a.val ∩ b.val = a.val :=
    Finset.eq_of_subset_of_card_le inter_subset_left (by rw [show (a.val ∩ b.val).card = 3 from ha, a.property])
  have bl : a.val ∩ b.val = b.val :=
    Finset.eq_of_subset_of_card_le inter_subset_right (by rw [show (a.val ∩ b.val).card = 3 from ha, b.property])
  exact Subtype.ext (al.symm.trans bl)

omit [DecidableEq J] in
theorem count : Fintype.card (Triple J) = (Fintype.card J).choose 3 := by
  have hh := Set.powersetCard.card (α:=J) (n:=3)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact hh

noncomputable def spot (t : Triple J) (c : J) : Amount := if c ∈ t.val then .unit false else .none
noncomputable def bit : Loom (Triple J) J where
  near := fun a b => decide (common a b = 1)
  sideCoef := fun _ _ => .unit false
  getCoef := spot
  putCoef := spot

variable {R : Type} [Ring R]

omit [Fintype J] in
@[simp] theorem read_spot (t : Triple J) (j : J) (h : R) :
    Amount.read h (spot t j) = if j ∈ t.val then 1 else 0 := by
  unfold spot; split <;> simp [Amount.read, *]

end Triple
end Net

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Count
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Motif

-- specialization
noncomputable abbrev Core := Fin 100
noncomputable abbrev Piece := Triple Core
theorem v : Fintype.card Piece = 161700 := by
  rw [Triple.count, Fintype.card_fin]
  -- avoid norm_num choose huge
  -- choose = descFactorial / factorial
  have hx := Nat.descFactorial_eq_factorial_mul_choose 100 3
  norm_num [Nat.descFactorial, Nat.factorial] at hx
  omega

end Net.Motif

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Tensor
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Tensor
open Finset Matrix
variable {I J R : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [CommRing R]
noncomputable abbrev Mat J R := Matrix J J R
noncomputable abbrev Vec J R := J → R

/-- entrywise tensor product -/
noncomputable def mat (a : I → Mat J R) : Mat (I → J) R := Matrix.of
  (fun x y => ∏ i, a i (x i) (y i))
noncomputable def vec (a : I → Vec J R) : Vec (I → J) R := fun x => ∏ i, a i (x i)
omit [Fintype J] [DecidableEq I] [DecidableEq J] in
@[simp] theorem app (a : I → Mat J R) (x y : I → J) :
    mat a x y = ∏ i, a i (x i) (y i) := rfl

omit [DecidableEq J] in
theorem multiply (a b : I → Mat J R) :
    mat a * mat b = mat (fun i => a i * b i) := by
  ext x y
  simp_rw [app, Matrix.mul_apply, app, ← Finset.prod_mul_distrib, Fintype.prod_sum]

omit [DecidableEq I] in
theorem prod_indicator (p : I → Prop) [DecidablePred p] :
    ∏ i, (if p i then (1:R) else 0) = if ∀ i, p i then 1 else 0 := by
  classical
  by_cases h : ∀ i, p i
  · simp [h]
  have : ∃ i, ¬p i := not_forall.mp h
  obtain ⟨i, hi⟩ := this
  rw [Finset.prod_eq_zero (Finset.mem_univ i)]
  · simp [h]
  simp [hi]

omit [Fintype J] in
omit [DecidableEq I] in
theorem unit : mat (fun _ : I => (1 : Mat J R)) = 1 := by
  ext x y
  simp_rw [app, Matrix.one_apply, prod_indicator (R:=R),
    show (∀ i, x i = y i) ↔ x = y from funext_iff.symm]

omit [Fintype J] [DecidableEq I] in
theorem diag (a : I → Vec J R) :
    mat (fun i => Matrix.diagonal (a i)) = Matrix.diagonal (vec a) := by
  ext x y
  classical
  by_cases h : x = y
  · subst y; simp [app, vec]
  rw [Matrix.diagonal_apply_ne _ h, app]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := not_forall.mp (fun h' => h (funext h'))
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (Matrix.diagonal_apply_ne _ hi)

/-- reversible coordinate matrix -/
structure Chart (J R : Type) [Fintype J] [DecidableEq J] [CommRing R] where
  push : Mat J R
  pull : Mat J R
  rev : pull * push = 1
  rev' : push * pull = 1

noncomputable def weave (Z : I → Chart J R) : Chart (I → J) R where
  push := mat (fun i => (Z i).push)
  pull := mat (fun i => (Z i).pull)
  rev := by rw [multiply]; simpa only [Chart.rev] using unit (I:=I) (J:=J) (R:=R) -- fails simpa direction?
  rev' := by rw [multiply]; simpa only [Chart.rev'] using unit (I:=I) (J:=J) (R:=R)

namespace Chart
variable (z : Chart J R)
/-- operator diagonal in this chart (projection when d labels 0/1). -/
noncomputable def slice (d : Vec J R) := z.push * Matrix.diagonal d * z.pull
noncomputable def primal (i : J) : Vec J R := fun u => z.push u i
noncomputable def dual (i : J) : Vec J R := fun u => z.pull i u
noncomputable def ray (i : J) : Mat J R := vecMulVec (z.primal i) (z.dual i)

theorem sum_rays (d : Vec J R) :
    z.slice d = ∑ i, d i • z.ray i := by
  ext x y
  simp [slice, Matrix.mul_apply, Matrix.diagonal_apply, ray, primal, dual, vecMulVec_apply,
    Matrix.sum_apply]
  apply sum_congr rfl
  intros; ring

@[simp] theorem slice_zero : z.slice 0 = 0 := by simp [sum_rays]
@[simp] theorem slice_unit : z.slice (fun _ => 1) = 1 := by
  simp [slice, z.rev']
theorem slice_add (d e : Vec J R) : z.slice (d+e)= z.slice d + z.slice e := by
  simp [sum_rays, add_smul, Finset.sum_add_distrib]
theorem slice_sub (d e : Vec J R) : z.slice (d-e)= z.slice d - z.slice e := by
  simp [sum_rays, sub_smul, Finset.sum_sub_distrib]

theorem slice_one_at (k : J) : z.slice (fun i => if i=k then 1 else 0)= z.ray k := by
  rw [sum_rays, Finset.sum_eq_single k] <;> aesop

end Chart
theorem slice (Z : I → Chart J R) (d : I → Vec J R) :
    (weave Z).slice (vec d) = mat (fun i => (Z i).slice (d i)) := by
  simp only [weave, Chart.slice, ← diag d, multiply]
end Net.Tensor

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Complete
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Explicit completions to a coordinate chart. -/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Tensor
open Finset Matrix
namespace Notch
variable {J R : Type} [Fintype J] [DecidableEq J] [CommRing R]
variable (P : Finset J) (v w : J → Vec J R)
-- pinned columns have independent pivot rows: v j i = δ(i,j) on P
-- w are specified duals with w dot v=δ(i,j).
noncomputable def col (j : J) : Vec J R :=
  if j∈P then v j else
    Pi.single j 1 - ∑ i ∈ P, w i j • v i
noncomputable def line (i : J) : Vec J R :=
  if i∈P then w i else
    Pi.single i 1 - ∑ j ∈ P, v j i • Pi.single j 1

variable (hb : ∀ i ∈ P, ∀ j ∈ P, w i ⬝ᵥ v j = if i=j then 1 else 0)
variable (hp : ∀ i ∈ P, ∀ j ∈ P, v j i = if i=j then 1 else 0)

include hp in
theorem almost (i j : J) (hj : j∈P) :
    (Pi.single i 1 - ∑ k ∈ P, v k i • Pi.single k 1) ⬝ᵥ v j =
      if i∈P then (v j i - v j i) else 0 := by
  rw [sub_dotProduct, sum_dotProduct, single_one_dotProduct,
    Finset.sum_eq_single_of_mem _ hj]
  · rw [smul_dotProduct, single_one_dotProduct, smul_eq_mul, hp _ hj _ hj]
    simp
  intro k hk ne
  rw [smul_dotProduct, single_one_dotProduct, hp _ hk _ hj]
  simp [ne]

include hb hp in
theorem inverse (i j : J) :
    line P v w i ⬝ᵥ col P v w j = if i=j then 1 else 0 := by
  unfold line col
  by_cases hi : i∈P
  · rw [ite_eq_left hi]
    split_ifs with hj he
    · simpa only [ite_eq_left he] using hb _ hi _ hj
    · simpa only [ite_eq_right he] using hb _ hi _ hj
    · subst_vars; contradiction
    rw [dotProduct_sub, dotProduct_single_one, dotProduct_sum,
      Finset.sum_eq_single_of_mem _ hi]
    · rw [dotProduct_smul, smul_eq_mul, hb _ hi _ hi]
      simp
    intro k hk ne
    rw [dotProduct_smul, hb _ hi _ hk]
    simp [Ne.symm ne]
  rw [ite_eq_right hi]
  by_cases hj : j∈P
  · rw [ite_eq_left hj, ite_eq_right (show i ≠ j by rintro rfl; contradiction), almost P v hp _ _ hj]
    simp
  rw [ite_eq_right hj, dotProduct_sub, dotProduct_single_one, dotProduct_sum]
  have hw : ∀ k ∈ P, (Pi.single i 1 - ∑ l ∈ P, v l i • Pi.single l 1) ⬝ᵥ (w k j • v k) = 0 := by
    intro k hk
    rw [dotProduct_smul, almost P v hp i k hk]
    simp
  rw [Finset.sum_eq_zero hw]
  have ht : ∀ k ∈ P, v k i * ((Pi.single k 1 : J → R) j) = 0 := by
    intro k hk
    have : j ≠ k := fun e => hj (e ▸ hk)
    simp [Pi.single_eq_of_ne this]
  by_cases eq : j=i <;>
    simp [Finset.sum_apply, Pi.single_apply, eq, smul_eq_mul]
  · simp [hi]
  simp [hj, Ne.symm eq]

include hb hp in
noncomputable def mint (P : Finset J) (v w : J → Vec J R)
    (hb : ∀ i ∈ P, ∀ j ∈ P, w i ⬝ᵥ v j = if i=j then 1 else 0)
    (hp : ∀ i ∈ P, ∀ j ∈ P, v j i = if i=j then 1 else 0) :
    Chart J R :=
  let A : Mat J R := Matrix.of fun i j => col P v w j i
  let B : Mat J R := Matrix.of fun i => line P v w i
  have Z : B * A = 1 := by
    ext i j
    simpa [B, A, Matrix.mul_apply, Matrix.one_apply, dotProduct] using inverse P v w hb hp i j
  ⟨A,B,Z,mul_eq_one_comm.mp Z⟩

@[simp] theorem pins (hb hp i) (hi : i∈P) :
    (mint P v w hb hp).ray i = vecMulVec (v i) (w i) := by
  ext k j
  simp [mint, Chart.ray, Chart.primal, Chart.dual, vecMulVec_apply, col, line, hi]
end Notch
end Net.Tensor

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Pulse
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Notch.pins
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Tensor
open Finset Matrix
namespace Kick
variable {J R : Type} [Fintype J] [DecidableEq J] [CommRing R]
variable (P : Finset J) (v : J → Vec J R)
-- supported orthonormal vectors (no component on P), in char 2
noncomputable def direction (i : J) : Vec J R := v i + Pi.single i 1
noncomputable def extend (i : J) : Vec J R :=
  Pi.single i 1 + ∑ j ∈ P, direction v j i • direction v j
variable (z2 : ∀ a : R, a+a=0)
variable (hs : ∀ i ∈ P, ∀ j ∈ P, v j i = 0)
variable (ho : ∀ i ∈ P, ∀ j ∈ P, v i ⬝ᵥ v j = if i=j then 1 else 0)

include z2 hs ho in
theorem annul (i j : J) (hi : i∈P) (hj : j∈P) :
    direction v i ⬝ᵥ direction v j = 0 := by
  by_cases e : i=j
  · subst j
    simp [direction, add_dotProduct, dotProduct_add, ho _ hi _ hi,
      hs _ hi _ hi, z2]
  simp [direction, add_dotProduct, dotProduct_add, ho _ hi _ hj, e,
    hs _ hi _ hj, hs _ hj _ hi, Ne.symm e]

include z2 hs in
omit [Fintype J] in
theorem pinned (i : J) (hi : i∈P) : extend P v i = v i := by
  rw [extend, Finset.sum_eq_single_of_mem _ hi]
  · simp only [direction, Pi.add_apply, hs _ hi _ hi, Pi.single_eq_same, zero_add, one_smul]
    have : Pi.single i (1:R) + (Pi.single i 1 : Vec J R) = 0 := by
      funext; exact z2 _
    rw [add_left_comm, this, add_zero] -- needed
  intro b hb e
  simp [direction, hs _ hi _ hb, Ne.symm e]

include z2 hs ho in
theorem kick_dot (i j : J) :
    extend P v i ⬝ᵥ extend P v j = if i=j then 1 else 0 := by
  simp only [extend, add_dotProduct, dotProduct_add, dotProduct_single_one,
    single_one_dotProduct, sum_dotProduct, dotProduct_sum]
  simp_rw [smul_dotProduct, dotProduct_smul]
  -- simplify
  rw [Finset.sum_congr rfl (g:=fun x => (direction v x j • direction v x) i) (s₁:=P) (by
    intro k hk
    rw [Finset.sum_eq_zero]
    · rw [add_zero]
    intro l hl
    rw [annul P v z2 hs ho l k hl hk, smul_zero, smul_zero])] -- parameter s₁?
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_assoc]
  have eq : ∑ x ∈ P, direction v x j * direction v x i =
      ∑ x ∈ P, direction v x i * direction v x j := sum_congr rfl (by intros; rw [mul_comm])
  rw [eq, z2, add_zero]
  simp [Pi.single_apply, eq_comm]
noncomputable def mint (P : Finset J) (v : J → Vec J R)
    (z2 : ∀ a : R, a+a=0)
    (hs : ∀ i ∈ P, ∀ j ∈ P, v j i = 0)
    (ho : ∀ i ∈ P, ∀ j ∈ P, v i ⬝ᵥ v j = if i=j then 1 else 0) :
    Chart J R :=
  let H : Mat J R := Matrix.of fun i j => extend P v j i
  have Z : H.transpose * H = 1 := by
    ext i j
    simpa [H, Matrix.mul_apply, Matrix.one_apply, dotProduct] using kick_dot P v z2 hs ho i j
  ⟨H,H.transpose,Z,mul_eq_one_comm.mp Z⟩

@[simp] theorem orthog (z2 hs ho) : (mint P v z2 hs ho).pull =
    (mint P v z2 hs ho).push.transpose := rfl
@[simp] theorem pins (z2 hs ho i) (hi : i∈P) :
    (mint P v z2 hs ho).ray i = vecMulVec (v i) (v i) := by
  ext k j
  simp [mint, Chart.ray, Chart.primal, Chart.dual, vecMulVec_apply, pinned P v z2 hs i hi]
end Kick
end Net.Tensor

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Pins
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Tensor
open Finset Matrix Chart
/-- up to two specified line projectors match chart rays. Provide a code identifying
their chart indices (needed below). Other lines unconstrained. -/
structure License (T J R : Type) [DecidableEq T] [Fintype J] [DecidableEq J] [CommRing R]
    (cond : Chart J R → Prop) (project : T → Mat J R) (t u : T) where
  board : Chart J R
  safe : cond board
  identify : T → J
  distinct : t ≠ u → identify t ≠ identify u
  pin : ∀ a, a=t ∨ a=u → project a = board.ray (identify a)

namespace License
variable {T J R : Type} [DecidableEq T] [Fintype J] [DecidableEq J] [CommRing R]

variable (v w : T → Vec J R) {t u : T}
variable (hb : ∀ a, a=t ∨ a=u → ∀ b, b=t ∨ b=u → w a ⬝ᵥ v b = if a=b then 1 else 0)
variable (atA : T → J) (diff : t ≠ u → atA t ≠ atA u)
-- encoding for the two lines
noncomputable def ids (atA : T → J) (t u : T) : Finset J := {atA t, atA u}
noncomputable def decode (t u : T) (i : J) : T := if i=atA u then u else t
include diff in
omit [Fintype J] in
theorem decode_at (a) (e : a=t ∨ a=u) : decode atA t u (atA a) = a := by
  by_cases h : t=u
  · rcases e with rfl|rfl <;> simp [decode, h]
  rcases e with rfl|rfl
  · rw [decode, ite_eq_right (diff h)]
  rw [decode, ite_eq_left rfl]
include diff in
omit [Fintype J] in
theorem roundtrip (i) (hi : i∈ids atA t u) : atA (decode atA t u i)=i := by
  rcases (show i=atA t ∨ i=atA u by simpa [ids] using hi) with c|c
  · rw [c, decode_at atA diff _ (Or.inl rfl)]
  rw [c, decode_at atA diff _ (Or.inr rfl)]
omit [DecidableEq T] [Fintype J] in
theorem decode_bound (i : J) : decode atA t u i = t ∨ decode atA t u i = u := by
  unfold decode; split <;> simp

include hb diff in
theorem vec_ortho (i) (hi : i∈ids atA t u) (j) (hj : j∈ids atA t u) :
    (w ∘ decode atA t u) i ⬝ᵥ (v ∘ decode atA t u) j = if i=j then 1 else 0 := by
  rw [Function.comp_apply, Function.comp_apply, hb _ (decode_bound ..) _ (decode_bound ..)]
  by_cases c : i=j
  · simp [c]
  have : decode atA t u i ≠ decode atA t u j := by
    intro e; apply c
    rw [← roundtrip atA diff _ hi, ← roundtrip atA diff _ hj, e]
  simp [c, this]

include diff hb in
theorem byNotch (pivot : ∀ a, a=t ∨ a=u → ∀ b, b=t ∨ b=u →
    v b (atA a) = if a=b then 1 else 0) :
    Nonempty (License T J R (fun _ => True) (fun a => vecMulVec (v a) (w a)) t u) := by
  let P := ids atA t u
  let X := decode atA t u
  have oo := vec_ortho v w hb atA diff
  have ex : ∀ i ∈ P, ∀ j ∈ P,
      (v ∘ X) j i = if i=j then 1 else 0 := by
    intro i hi j hj
    have va := pivot (X i) (decode_bound ..) (X j) (decode_bound ..)
    change v (X j) i = _
    have r : atA (X i) = i := roundtrip atA diff _ hi
    rw [← r, va]
    simp only [r]
    by_cases c : i=j
    · simp [c]
    have : X i ≠ X j := fun o => c (by rw [← r,o, roundtrip atA diff _ hj])
    simp [this,c]
  refine ⟨⟨Notch.mint P (v ∘ X) (w ∘ X) oo ex, trivial, atA, diff, ?_⟩⟩
  intro a h
  have ha : atA a ∈ P := by rcases h with rfl|rfl <;> simp [P, ids]
  rw [Notch.pins P _ _ oo ex _ ha]
  simp only [Function.comp_apply, decode_at atA diff a h]

end License
end Net.Tensor

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Reward
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

/-- incidence line -/
noncomputable def oneIn (R) [One R] [Zero R] (a : Triple J) : Vec J R := fun i => if i ∈ a.val then 1 else 0
/-- rational dual for the box -/
noncomputable def back (a : Triple J) : Vec J ℚ :=
  (1/2:ℚ) • (oneIn ℚ a - (1/3:ℚ) • 1)
theorem dot_total (a : Triple J) : 1 ⬝ᵥ oneIn R a = (3:R) := by
  rw [one_dotProduct]
  unfold oneIn
  rw [← Finset.sum_filter]
  have u : univ.filter (fun i : J => i∈a.val)=a.val := by ext; simp
  rw [u,sum_const,a.property]
  simp

noncomputable def rational (t : Triple J) : Mat J ℚ := vecMulVec (oneIn ℚ t) (back t)

end Net.Triple

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Picture
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.orthog _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.pins _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Notch.pins
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Cube projectors as chart slices. -/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Tensor
open Finset Matrix
namespace Plate
variable {I J T : Type}
noncomputable abbrev Spec (I T : Type) := I → Option T

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
/-- cube spec σ is pattern of pinned and free axes -/
noncomputable def tile (idx : I → T → J) (σ : Spec I T) : Finset (I → J) :=
  Fintype.piFinset fun i => (σ i).elim univ fun t => {idx i t}

omit [DecidableEq J] in
@[simp] theorem inside (idx : I → T → J) (σ : Spec I T) (x) :
    x ∈ tile idx σ ↔ ∀ i t, σ i = some t → x i = idx i t := by
  rw [tile, Fintype.mem_piFinset]
  constructor
  · intro a i t h
    specialize a i
    simpa [h] using a
  intro a i
  cases e : σ i with
  | none => simp
  | some t => simpa using a i t e

omit [DecidableEq J] in
theorem area (idx : I → T → J) (σ : Spec I T) :
    (tile idx σ).card =
      ∏ i, (if (σ i).isSome then 1 else Fintype.card J) := by
  rw [tile, Fintype.card_piFinset]
  refine Finset.prod_congr rfl ?_
  intro i _
  cases σ i <;> simp

omit [DecidableEq J] in
theorem encloses (idx : I → T → J) (σ τ : Spec I T)
    (h : ∀ i t, τ i = some t → σ i = some t) : tile idx σ ⊆ tile idx τ := by
  intro x hx; rw [inside] at *
  exact fun i t ht => hx i t (h i t ht)

variable {R : Type} [CommRing R]
noncomputable def shade (R : Type) [CommRing R] {A : Type} [DecidableEq A] (u : Finset A) : Vec A R :=
  fun i => if i∈u then 1 else 0

theorem shadow (idx : I → T → J) (σ : Spec I T) :
    shade R (tile idx σ) =
      vec (fun i k => (σ i).elim 1 (fun t => if k=idx i t then 1 else 0)) := by
  classical
  funext x
  let p := fun i => ∀ t, σ i = some t → x i = idx i t
  have e : ∀ i, ((σ i).elim (1:R) (fun t => if x i=idx i t then 1 else 0)) =
      if p i then 1 else 0 := by
    intro i
    dsimp only [p]
    cases eq : σ i with
    | none => simp
    | some t =>
      by_cases h : x i = idx i t
      · have hp : p i := fun u q => by
          have : t=u := by simp_all
          simp_all
        simp [p] at hp
        simp [h]
      simp [h]
  unfold vec shade
  simp_rw [e]
  rw [prod_indicator (p:=p)]
  simp [p]

theorem sdiff {A : Type} [DecidableEq A] (U V : Finset A) (h : V ⊆ U) :
    shade R (U\V) = shade R U - shade R V := by
  funext t
  by_cases u : t∈U <;> by_cases v : t∈V
  · simp [shade,u,v]
  · simp [shade,u,v]
  · exact (u (h v)).elim
  simp [shade,u,v]
theorem disjsum {A : Type} [DecidableEq A] (U V : Finset A) (h : Disjoint U V) :
    shade R (U∪V) = shade R U + shade R V := by
  funext t
  by_cases u : t∈U <;> by_cases v : t∈V
  · exact (Finset.disjoint_left.mp h u v).elim
  all_goals simp [shade,u,v]

noncomputable def cube (P : T → Mat J R) (σ : Spec I T) : Mat (I → J) R :=
  mat (fun i => (σ i).elim 1 P)
theorem model (σ : Spec I T) (idx : I → T → J) (P : T → Mat J R)
    (Z : I → Chart J R)
    (fit : ∀ i t, σ i = some t → P t = (Z i).ray (idx i t)) :
    cube P σ = (weave Z).slice (shade R (tile idx σ)) := by
  rw [cube, shadow, slice]
  congr 1
  funext i
  cases e : σ i
  · simp [Chart.slice_unit]
  · simp [fit _ _ e, Chart.slice_one_at]
end Plate
end Net.Tensor

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Boxes
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Beat.rhythm_len
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Motif
open Finset Matrix Tensor Plate
namespace Halo
variable {T : Type}

noncomputable def tail (n : ℕ) (a : Keys T) : Spec S T :=
  fun k => if n ≤ k.val then some (a k) else none
noncomputable def minus (j : S) (p : Sub T) : Spec S T :=
  fun k => if k=j then none else some (fill j p (p 0) k)

noncomputable def wide (j : S) (p : Sub T) : Spec S T :=
  tail (j.val+1) (fill j p (p 0))
theorem wide_acts (j : S) (p : Sub T) (t : T) :
    wide j p = tail (j.val+1) (fill j p t) := by
  funext k
  unfold wide tail
  split_ifs with h
  · have hj : k ≠ j := by intro e; subst k; omega
    rw [fill_other j p _ t hj]
  rfl
@[simp] theorem tail_none (a : Keys T) (k : S) : tail 3 a k = none := by
  unfold tail; have : k.val < 3 := k.isLt; simp [Nat.not_le_of_lt this]

variable {J : Type} [DecidableEq J] [Fintype J] [DecidableEq T]
noncomputable def grain (idx : S → T → J) (a : Keys T) := tile idx (tail 0 a)
omit [DecidableEq J] [DecidableEq T] in
theorem grain_in (idx : S → T → J) (n : ℕ) (a : Keys T) : grain idx a ⊆ tile idx (tail n a) := by
  apply encloses
  intro i t e
  unfold tail at *
  simp only [Nat.zero_le, ite_true, if_true]
  split at e <;> simp_all
omit [DecidableEq J] [DecidableEq T] in
theorem minus_in (idx : S → T → J) (j : S) (p : Sub T) :
    tile idx (minus j p) ⊆ tile idx (wide j p) := by
  apply encloses
  intro i t e
  unfold wide tail at e
  split_ifs at e with hn
  · have ne : i ≠ j := by rintro rfl; omega
    simpa [minus, ne] using e
omit [DecidableEq J] [DecidableEq T] in
theorem grain_slab (idx : S → T → J) (j : S) (p : Sub T) (u : T) :
    grain idx (fill j p u) ⊆ tile idx (minus j p) := by
  apply encloses
  intro i t e
  by_cases ne : i=j
  · simp [minus, ne] at e
  simpa [tail, fill_other j p u (p 0) ne] using (by simpa [minus, ne] using e : fill j p (p 0) i = t)
omit [DecidableEq J] [DecidableEq T] in
theorem end_in (idx : S → T → J) (j : S) (p : Sub T) (t : T) :
    tile idx (tail j.val (fill j p t)) ⊆ tile idx (wide j p) := by
  rw [wide_acts _ _ t]
  apply encloses
  intro k u e
  unfold tail at e ⊢
  have : j.val+1 ≤ k.val := by
    by_contra h
    simp [h] at e
  simpa [this, show j.val ≤ k.val by omega] using e

omit [DecidableEq T] in
theorem overlap (idx : S → T → J) (j : S) (p : Sub T) (t : T) :
    tile idx (tail j.val (fill j p t)) ∩ tile idx (minus j p) =
      grain idx (fill j p t) := by
  apply Subset.antisymm
  · intro x e
    rw [mem_inter, inside, inside] at e
    rw [grain, inside]
    intro k r h
    have he : fill j p t k = r := by simpa [tail] using h
    by_cases hj : k=j
    · subst k
      exact e.1 j r (by simpa [tail] using he)
    apply e.2 k r
    simp only [minus, ite_eq_right hj, Option.some.injEq]
    rwa [fill_other j p (p 0) t hj]
  exact subset_inter (grain_in ..) (grain_slab ..)

omit [DecidableEq J] [DecidableEq T] in
theorem apart (idx : S → T → J) (j : S) (p : Sub T) (t u : T)
    (diff : idx j t ≠ idx j u) :
    Disjoint (grain idx (fill j p t)) (grain idx (fill j p u)) := by
  apply Finset.disjoint_left.mpr
  intro x a b
  apply diff
  rw [grain, inside] at a b
  have at0 := a j t (by simp [tail])
  have bt0 := b j u (by simp [tail])
  rw [← at0, bt0]
omit [DecidableEq J] [DecidableEq T] in
theorem area_tail (idx : S → T → J) (n : ℕ) (a : Keys T) (h : n≤3) :
    (tile idx (tail n a)).card = (Fintype.card J)^n := by
  rw [area, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
  interval_cases n <;> norm_num [tail,S] <;> ring
omit [DecidableEq J] [DecidableEq T] in
theorem area_minus (idx : S → T → J) (j : S) (p : Sub T) :
    (tile idx (minus j p)).card = (Fintype.card J) := by
  rw [area, Finset.prod_eq_single j]
  · simp [minus]
  · intro i _ e; simp [minus,e]
  simp

end Halo
end Net.Motif

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Scene
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Beat.rhythm_len _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.orthog _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.pins _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Notch.pins
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Motif.Halo
open Finset Matrix Tensor Plate
variable {T J : Type} [DecidableEq T] [DecidableEq J] [Fintype J]

noncomputable abbrev crowd (idx : S → T → J) (j : S) (p : Sub T) :=
  tile idx (wide j p) \ tile idx (minus j p)
variable (idx : S → T → J)
noncomputable def canvas : Place T → Finset (S → J)
| .opening a => grain idx a
| .box n a => tile idx (tail n a)
| .ybox n a => tile idx (tail n a) \ grain idx a
| .low j p => crowd idx j p
| .leanOn j p t => crowd idx j p ∪ grain idx (fill j p t)
| .high j p => tile idx (wide j p)
| .full => univ
| .clear => ∅

omit [DecidableEq T] in
theorem clean (j : S) (p : Sub T) (t : T) :
    Disjoint (crowd idx j p) (grain idx (fill j p t)) := by
  refine Finset.disjoint_left.mpr (fun x hx ht => ?_)
  exact (mem_sdiff.mp hx).2 (grain_slab idx j p t ht)

noncomputable def limit : Place T → Prop
| .box n _ => n≤3
| .ybox n _ => n≤3
| _ => True

-- identify size exactly
omit [DecidableEq T] in
theorem eval (l : Place T) (li : limit l) :
    ((canvas idx l).card : ℤ) = Place.charge (Fintype.card J) l := by
  have g (a : Keys T) : (grain idx a).card = 1 := by
    simp [grain, area_tail idx 0 a (by decide)]
  have e (j : S) : j.val+1 ≤ 3 := by omega
  have y (j : S) (p : Sub T) :
      ((crowd idx j p).card : ℤ) =
        (Fintype.card J : ℤ)^(j.val+1) - (Fintype.card J) := by
    rw [card_sdiff_of_subset (minus_in idx j p),
      Nat.cast_sub (card_le_card (minus_in idx j p)), area_minus, wide, area_tail _ _ _ (e j),
      Nat.cast_pow]
  cases l with
  | opening a => rw [canvas, g, Place.charge]; simp
  | box n a => rw [canvas,area_tail _ _ _ li, Place.charge]; simp
  | ybox n a =>
    rw [canvas, card_sdiff_of_subset (grain_in idx n a),
      Nat.cast_sub (card_le_card (grain_in idx n a)), g, area_tail _ _ _ li, Place.charge]
    simp
  | high j p => rw [canvas, wide, area_tail _ _ _ (e j), Place.charge]; simp
  | low j p => exact y j p
  | leanOn j p t =>
    rw [canvas, card_union_of_disjoint (clean idx j p t), Nat.cast_add, g, y, Place.charge]
    simp
  | full => simp [canvas, Place.charge, S]
  | clear => simp [canvas, Place.charge]

variable {R : Type} [CommRing R]
variable (P : T → Mat J R)
-- projection formula at tail pins
noncomputable abbrev proj (n : ℕ) (a : Keys T) : Mat (S→J) R := cube P (tail n a)
noncomputable abbrev upper (j : S) (p : Sub T) := cube P (wide j p) - cube P (minus j p)

noncomputable def operator : Place T → Mat (S → J) R
| .opening a => proj P 0 a
| .box n a => proj P n a
| .ybox n a => proj P n a - proj P 0 a
| .low j p => upper P j p
| .leanOn j p t => upper P j p + proj P 0 (fill j p t)
| .high j p => cube P (wide j p)
| .full => 1
| .clear => 0

omit [DecidableEq T] [Fintype J] in
@[simp] theorem finalForm (a : Keys T) : proj P 3 a = 1 := by
  unfold proj cube
  simp_rw [tail_none]
  exact Tensor.unit
omit [DecidableEq T] [Fintype J] in
@[simp] theorem finalForm' (p : Keys T) : operator P (.box 3 p) = 1 := finalForm P p
omit [DecidableEq T] [Fintype J] in
@[simp] theorem finalForm'' (p : Keys T) : operator P (.ybox 3 p) = 1-proj P 0 p := by
  rw [operator, finalForm]

/-- When P is honored by Z on contributing tensor positions, the place operator is a slice. -/
noncomputable def material (Z : S → Chart J R) (l : Place T) :=
  operator P l = (weave Z).slice (shade R (canvas idx l))

variable (Z : S → Chart J R)
noncomputable def grant (A : Keys T) := ∀ i, P (A i) = (Z i).ray (idx i (A i))

omit [DecidableEq T] in
theorem ray_tail (a : Keys T) (n : ℕ) (g : grant idx P Z a) :
    cube P (tail n a) = (weave Z).slice (shade R (tile idx (tail n a))) := by
  apply model
  intro i b e
  simp [tail] at e
  rw [← e.2]; exact g i

omit [DecidableEq T] in
theorem entry (j : S) (a : Keys T) (g : grant idx P Z a) :
    material idx P Z (Place.xEntry j.val a) ∧
      canvas idx (Place.xEntry j.val a) = tile idx (tail j.val a) := by
  by_cases q : j.val=0
  · rw [Place.xEntry, ite_eq_left q, q]
    exact ⟨ray_tail idx P Z a 0 g,rfl⟩
  simp only [Place.xEntry, ite_eq_right q, material, operator, canvas, proj,
    ray_tail idx P Z a _ g, true_and]

omit [DecidableEq T] in
theorem box (a : Keys T) (n : ℕ) (g : grant idx P Z a) :
    material idx P Z (.box n a) := ray_tail idx P Z a n g
omit [DecidableEq T] in
theorem ybox (a : Keys T) (n : ℕ) (g : grant idx P Z a) :
    material idx P Z (.ybox n a) := by
  rw [material,canvas,operator, Plate.sdiff _ _ (grain_in idx n a),
    Chart.slice_sub, proj, proj, grain, ray_tail idx P Z a n g, ray_tail idx P Z a 0 g]
omit [DecidableEq T] in
theorem commonl (j : S) (p : Sub T) (t : T)
    (g : grant idx P Z (fill j p t)) : material idx P Z (.high j p) ∧ material idx P Z (.low j p) := by
  have a : material idx P Z (.high j p) := by
    rw [material,canvas,operator,wide_acts j p t, ray_tail idx P Z _ _ g]
  refine ⟨a,?_⟩
  unfold material at *
  rw [operator,canvas] at a
  rw [operator,canvas,crowd,Plate.sdiff _ _ (minus_in idx j p), Chart.slice_sub,
    upper, a]
  rw [model (minus j p)]
  intro i b e
  simp [minus] at e
  obtain ⟨hi, ho⟩ := e
  rw [← ho, fill_other j p (p 0) t hi]
  exact g i
omit [DecidableEq T] in
theorem support (j : S) (p : Sub T) (t : T)
    (g : grant idx P Z (fill j p t)) : material idx P Z (.leanOn j p t) := by
  have s := (commonl idx P Z j p t g).2
  rw [material,operator,canvas,Plate.disjsum (R:=R) _ _ (clean idx j p t), Chart.slice_add,
    proj, grain, ray_tail idx P Z _ _ g]
  unfold material at s; rw [operator, canvas] at s; rw [s]
omit [DecidableEq T] in
theorem empty : material idx P Z .clear := by
  rw [material, operator, canvas, show shade R (∅ : Finset (S → J))=0 by ext; simp [Plate.shade], Chart.slice_zero]
omit [DecidableEq T] in
theorem saturated : material idx P Z .full := by
  rw [material, operator, canvas, show shade R (univ : Finset (S → J))=(fun _ => 1) by ext; simp [Plate.shade], Chart.slice_unit]
end Net.Motif.Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Visitor
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Beat.rhythm_len
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Motif.Halo
open Finset Matrix Tensor Plate Place
variable {T J R : Type} [DecidableEq T] [DecidableEq J] [Fintype J] [CommRing R]
variable (P : T → Mat J R) (cond : Chart J R → Prop)
variable (adj : T → T → Prop)
variable (supply : ∀ t u, t=u ∨ adj t u → Nonempty (License T J R cond P t u))

include supply in
theorem host (j : S) (p : Sub T) (t u : T) (e : t=u ∨ adj t u) :
    ∃ (idx : S → T → J) (Z : S → Chart J R), (∀ i, cond (Z i)) ∧
      grant idx P Z (fill j p t) ∧ grant idx P Z (fill j p u) ∧
      (t≠u → idx j t ≠ idx j u) := by
  have ha (i : S) : fill j p t i = fill j p u i ∨ adj (fill j p t i) (fill j p u i) := by
    by_cases h : i=j
    · subst i; simpa
    exact Or.inl (fill_other _ _ _ _ h)
  let w := fun i => Classical.choice (supply _ _ (ha i))
  refine ⟨fun i => (w i).identify, fun i => (w i).board, fun i => (w i).safe,
    fun i => (w i).pin _ (Or.inl rfl), fun i => (w i).pin _ (Or.inr rfl), ?_⟩
  simpa using (w j).distinct

/-- edges have a certificate for oriented residual with the same size accounting -/
noncomputable def decorated (u v : Place T) :=
  limit u ∧ limit v ∧
  ∃ (idx : S → T → J) (Z : S → Chart J R),
    (∀ i, cond (Z i)) ∧ material idx P Z u ∧ material idx P Z v ∧
      (canvas idx u ⊆ canvas idx v ∨ canvas idx v ⊆ canvas idx u)

-- index relative containment
omit [DecidableEq T] in
theorem y_stowed (idx : S → T → J) (j : S) (p : Sub T) (t : T) :
    canvas idx (.ybox j.val (fill j p t)) ⊆ canvas idx (.low j p) := by
  intro x e
  obtain ⟨e1,e2⟩ := mem_sdiff.mp e
  refine mem_sdiff.mpr ⟨end_in idx j p t e1,?_⟩
  intro hit; apply e2
  rw [← overlap idx j p t]
  exact mem_inter.mpr ⟨e1,hit⟩

omit [DecidableEq T] [DecidableEq J] in
theorem between (idx : S → T → J) (j : S) (p : Sub T) (t : T) :
    grain idx (fill j p t) ⊆ tile idx (wide j p) :=
  (grain_slab idx j p t).trans (minus_in idx j p)
omit [DecidableEq T] in
theorem clean_y (idx : S → T → J) (j : S) (p : Sub T) (t : T) :
    canvas idx (.low j p) ⊆ canvas idx (.ybox (j.val+1) (fill j p t)) := by
  intro x e
  obtain ⟨e1,e2⟩ := mem_sdiff.mp e
  rw [wide_acts j p t] at e1
  exact mem_sdiff.mpr ⟨e1,fun k => e2 (grain_slab idx j p t k)⟩

include supply in
theorem passes [Nonempty T] (post : ∀ t u, adj t u → t≠u) (u v : Place T) (h : road adj u v) :
    u=v ∨ decorated P cond u v := by
  have lm (j : S) : j.val+1 ≤ 3 := by omega
  have lm' (j : S) (a : Keys T) : limit (xEntry j.val a) := by
    unfold xEntry; split <;> simp [limit]
  let t0 := Classical.arbitrary T
  cases h with
  | still l => exact Or.inl rfl
  | entry j p t =>
    obtain ⟨i,Z,c,g,_,_⟩ := host P cond adj supply j p t t (.inl rfl)
    obtain ⟨a,f⟩ := Halo.entry i P Z j _ g
    refine Or.inr ⟨lm' _ _,trivial,i,Z,c,a,support i _ _ _ _ _ g,Or.inl ?_⟩
    rw [f]
    intro x e
    by_cases hit : x ∈ grain i (fill j p t)
    · exact mem_union_right _ hit
    exact mem_union_left _ (y_stowed i j p t (mem_sdiff.mpr ⟨e,hit⟩))
  | fromY j p t =>
    obtain ⟨i,Z,c,g,_,_⟩ := host P cond adj supply j p t t (.inl rfl)
    exact Or.inr ⟨Nat.le_of_lt j.isLt,trivial,i,Z,c,Halo.ybox _ _ _ _ _ g,(commonl _ _ _ _ _ _ g).2,
      Or.inl (y_stowed i j p t)⟩
  | sideStart j p t =>
    obtain ⟨i,Z,c,g,_,_⟩ := host P cond adj supply j p t t (.inl rfl)
    exact Or.inr ⟨trivial,Nat.le_of_lt j.isLt,i,Z,c,empty ..,Halo.ybox _ _ _ _ _ g,
      Or.inl (empty_subset _)⟩
  | side0 j p s t e =>
    obtain ⟨i,Z,c,a,b,_⟩ := host P cond adj supply j p t s (.inr e)
    exact Or.inr ⟨Nat.le_of_lt j.isLt,trivial,i,Z,c,Halo.ybox _ _ _ _ _ b,support _ _ _ _ _ _ a,
      Or.inl ((y_stowed i j p s).trans (subset_union_left))⟩
  | centerStart j p =>
    obtain ⟨i,Z,c,g,_,_⟩ := host P cond adj supply j p t0 t0 (.inl rfl)
    exact Or.inr ⟨trivial,trivial,i,Z,c,empty ..,(commonl _ _ _ _ _ _ g).2, Or.inl (empty_subset _)⟩
  | centerGo j p =>
    obtain ⟨i,Z,c,g,_,_⟩ := host P cond adj supply j p t0 t0 (.inl rfl)
    have r := commonl _ _ _ _ _ _ g
    exact Or.inr ⟨trivial,trivial,i,Z,c,r.2,r.1,Or.inl sdiff_subset⟩
  | centerDrop j p =>
    obtain ⟨i,Z,c,g,_,_⟩ := host P cond adj supply j p t0 t0 (.inl rfl)
    have r := commonl _ _ _ _ _ _ g
    exact Or.inr ⟨trivial,trivial,i,Z,c,r.1,r.2,Or.inr sdiff_subset⟩
  | growX j p t =>
    obtain ⟨i,Z,c,g,_,_⟩ := host P cond adj supply j p t t (.inl rfl)
    exact Or.inr ⟨trivial,trivial,i,Z,c,support _ _ _ _ _ _ g,(commonl _ _ _ _ _ _ g).1,
      Or.inl (union_subset sdiff_subset (between i j p t))⟩
  | growY j p t =>
    obtain ⟨i,Z,c,g,_,_⟩ := host P cond adj supply j p t t (.inl rfl)
    exact Or.inr ⟨trivial,lm j,i,Z,c,(commonl _ _ _ _ _ _ g).2,Halo.ybox _ _ _ _ _ g,
      Or.inl (clean_y i j p t)⟩
  | core j p t u e =>
    -- needs t ≠ u! adjacency should imply this. add hypothesis
    obtain ⟨i,Z,c,a,b,d⟩ := host P cond adj supply j p t u (.inr e)
    refine Or.inr ⟨trivial,lm j,i,Z,c,support _ _ _ _ _ _ a,Halo.ybox _ _ _ _ _ b, Or.inl ?_⟩
    apply union_subset (clean_y i j p u)
    intro x h
    apply mem_sdiff.mpr
    exact ⟨wide_acts j p u ▸ between i j p t h, Finset.disjoint_left.mp (apart i j p t u (d (post t u e))) h⟩
  | sideDone j p t =>
    obtain ⟨i,Z,c,g,_,_⟩ := host P cond adj supply j p t t (.inl rfl)
    refine Or.inr ⟨lm j,trivial,i,Z,c,Halo.ybox _ _ _ _ _ g,(commonl _ _ _ _ _ _ g).1,Or.inl ?_⟩
    simp only [canvas]
    rw [wide_acts j p t]
    exact sdiff_subset
  | finishX j p t =>
    obtain ⟨i,Z,c,g,_,_⟩ := host P cond adj supply j p t t (.inl rfl)
    refine Or.inr ⟨trivial,lm j,i,Z,c,(commonl _ _ _ _ _ _ g).1,Halo.box _ _ _ _ _ g,Or.inl ?_⟩
    simp [canvas, wide_acts j p t]
  | finishQ j p =>
    obtain ⟨i,Z,c,g,_,_⟩ := host P cond adj supply j p t0 t0 (.inl rfl)
    exact Or.inr ⟨trivial,trivial,i,Z,c,(commonl _ _ _ _ _ _ g).1,saturated .., Or.inl (subset_univ _)⟩
  | skip =>
    obtain ⟨i,Z,c,g,_,_⟩ := host P cond adj supply 0 (fun _ => t0) t0 t0 (.inl rfl)
    exact Or.inr ⟨trivial,trivial,i,Z,c,empty ..,saturated .., Or.inl (subset_univ _)⟩

end Net.Motif.Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Rational
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Motif.Halo
open Finset Matrix Tensor
open Plate
variable {J R T : Type} [DecidableEq J] [Fintype J] [CommRing R]

theorem shade_rays (z : Chart J R) (s : Finset J) :
    z.slice (Plate.shade R s) = ∑ i ∈ s, z.ray i := by
  rw [z.sum_rays]
  let ee (i : J) (_ : i∈univ) : Plate.shade R s i • z.ray i =
      if i∈s then z.ray i else 0 := by
    by_cases h : i∈s <;> simp [Plate.shade,h]
  rw [Finset.sum_congr rfl ee, ← Finset.sum_filter, show (univ.filter fun i => i ∈ s)=s by ext; simp]

-- Outer product script
noncomputable abbrev Outer (J R : Type) := Vec J R × Vec J R
noncomputable def value (x : Outer J R) : Mat J R := vecMulVec x.1 x.2
noncomputable def ordered (c : R) (z : Chart J R) (s : Finset J) : List (Outer J R) :=
  s.toList.map fun i => (c • z.primal i, z.dual i)
theorem presents (c : R) (z : Chart J R) (s : Finset J) :
    ((ordered c z s).map value).sum = c • z.slice (Plate.shade R s) := by
  rw [shade_rays, Finset.smul_sum, ordered, List.map_map]
  have e : value ∘ (fun i => (c • z.primal i, z.dual i)) =
      fun i => c • z.ray i := by
    funext i
    exact Matrix.smul_vecMulVec _ _ _
  rw [e]
  exact Finset.sum_map_toList _ _
@[simp] theorem book (c : R) (z : Chart J R) (s : Finset J) :
    (ordered c z s).length = s.card := by simp [ordered]

variable [DecidableEq T]
-- opening relation means f negative on the singleton
noncomputable def directionQ (P : T → Mat J R) (a : Place T) :=
  if a.isOp then -(operator P a) else operator P a

omit [DecidableEq T] in
theorem release_order (P : T → Mat J R) (a b : Place T)
    (ad : decorated P (fun _ => True) a b) (hb : b.isOp=false) :
    ∃ l : List (Outer (S→J) R),
      directionQ P b - directionQ P a = (l.map value).sum ∧
        (l.length : ℤ) ≤ Place.allowance (Fintype.card J) a b := by
  obtain ⟨ha,hb',idx,W,_,ma,mb,hx⟩ := ad
  let U := canvas idx a
  let V := canvas idx b
  let H := weave W
  have sizes : |Place.charge (Fintype.card J) b-Place.charge (Fintype.card J) a| =
      |(V.card : ℤ)-(U.card:ℤ)| := by rw [Halo.eval idx b hb', Halo.eval idx a ha]
  have inter_op : H.slice (Plate.shade R U) = operator P a := ma.symm
  have exter_op : H.slice (Plate.shade R V) = operator P b := mb.symm
  unfold Place.allowance
  rw [hb,sizes]
  cases op : a.isOp
  · simp only [Bool.not_false, Bool.false_and, Bool.false_eq_true, ite_false, if_false, add_zero]
    rcases hx with h|h
    · refine ⟨ordered 1 H (V\U),?_,?_⟩
      · simp [presents,directionQ, op,hb, ← inter_op, ← exter_op]
        rw [Plate.sdiff (R:=R) V U h, Chart.slice_sub]

      rw [book, card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]
      exact le_abs_self _
    refine ⟨ordered (-1) H (U\V),?_,?_⟩
    · rw [presents,directionQ,directionQ,op,hb,Plate.sdiff (R:=R) _ _ h,
        Chart.slice_sub,exter_op,inter_op]
      simp
    rw [book, card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]
    rw [abs_sub_comm]
    exact le_abs_self _
  have one : U.card = 1 := by
    have he := Halo.eval idx a ha
    change ((U.card : ℕ) : ℤ) = _ at he
    have : Place.charge (Fintype.card J) a = 1 := by cases a <;> simp_all [Place.isOp, Place.charge]
    omega
  rcases hx with h|h
  · refine ⟨ordered 1 H (V\U) ++ ordered (1+1:R) H U,?_,?_⟩
    · simp only [List.map_append, List.sum_append,presents]
      rw [Plate.sdiff (R:=R) _ _ h, Chart.slice_sub,directionQ,directionQ,op,hb,
          inter_op,exter_op]
      simp [add_smul]
    rw [List.length_append, Nat.cast_add, book, book, one,
      card_sdiff_of_subset h, Nat.cast_sub (card_le_card h), one]
    have := le_abs_self ((V.card:ℤ)-1)
    simpa using this
  -- V subset of U use ordered twice to bound? if equal overlap count1 via (1+1) V, with U\V positive. OK
  refine ⟨ordered 1 H (U\V) ++ ordered (1+1:R) H V,?_,?_⟩
  · simp only [List.map_append, List.sum_append,presents]
    rw [Plate.sdiff (R:=R) _ _ h, Chart.slice_sub,directionQ,directionQ,op,hb,
        inter_op,exter_op]
    simp [add_smul]
    abel
  rw [List.length_append, Nat.cast_add, book, book,
    card_sdiff_of_subset h, Nat.cast_sub (card_le_card h), one]
  have := abs_nonneg ((V.card:ℤ)-1)
  simp
  dsimp only [V] at *
  omega

omit [DecidableEq T] in
theorem notOpening (a b : Place T) {adj} (h : Place.road adj a b) (ne : a≠b) : b.isOp=false := by
  cases h <;> first | contradiction | rfl

end Net.Motif.Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_First
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Shuttle
open Finset Matrix Motif Tensor _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo
noncomputable abbrev Point := S → Core
noncomputable abbrev Mark := Place Piece

theorem pieces : Nonempty Piece := Fintype.card_pos_iff.mp (by rw [v]; omega)

noncomputable abbrev align (a b : Piece) : Prop := Triple.bit.near a b = true
noncomputable abbrev allow : Mark → Mark → ℤ := Place.allowance 100
noncomputable def addressFrame (m : Mark) : Mat Point ℚ := directionQ Triple.rational m
end Net.Shuttle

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
noncomputable def fixture : Finset (Place T) :=
  (univ.image Place.opening) ∪
  ((univ : Finset (Fin 4 × Keys T)).image (fun w => Place.box w.1.val w.2)) ∪
  ((univ : Finset (Fin 4 × Keys T)).image (fun w => Place.ybox w.1.val w.2)) ∪
  ((univ : Finset (S × Motif.Sub T)).image (fun w => Place.low w.1 w.2)) ∪
  ((univ : Finset (S × Motif.Sub T × T)).image (fun w => Place.leanOn w.1 w.2.1 w.2.2)) ∪
  ((univ : Finset (S × Motif.Sub T)).image (fun w => Place.high w.1 w.2)) ∪
  {.full,.clear}
attribute [local irreducible] fixture

noncomputable def gather {L I : Type} [DecidableEq I] [Fintype I]
    (F : Finset L) (M : L→Mat I ℚ) (book : L → L → List (Outer I ℚ)) : Finset ℚ :=
  ((F ×ˢ ((univ:Finset I) ×ˢ (univ:Finset I))).image
    (fun v => M v.1 v.2.1 v.2.2)) ∪
  ((F ×ˢ F).biUnion fun v =>
    (book v.1 v.2).toFinset.biUnion fun x => univ.image x.1 ∪ univ.image x.2)

end
end Net.Shuttle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Launch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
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

noncomputable def shear {R : Type} [CommRing R] (M : Mat J R) (x : Duplex J R) : Duplex J R :=
  (x.1 + M *ᵥ x.2,x.2)
omit [DecidableEq J] in
@[simp] theorem sheen {R} [CommRing R] (M N : Mat J R) (x : Duplex J R) :
    shear M (shear N x)=shear (N+M) x := by simp [shear,add_mulVec,add_assoc]

end Rank

end
end Net.Shuttle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Peel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Code Strip Dims
variable {I X W : Type} [Codec X] {T A : I→Type} {r : Regime I} {n l : I→ℕ} {p : I→Tree}
variable (d : Series W) (s : (i:I)→Series (A i)) (t : (i:I)→Series (T i))
variable (v : (i:I)→A i→T i × W → X)
-- notation for rectangular symbol words
noncomputable abbrev strip {T' : Type} (s : Series T') (v : T' → X) := stripe s (fun a => send (v a))
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Match
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Code Strip
variable {I A X Y Z : Type} [Codec X] [Codec Y] [Codec Z] {T U : I→Type}
variable (s : (i:I)→Series (T i)) (t : (i:I)→Series (U i))
variable {r : Regime I} {n h : I→ℕ} {p : I→Tree}
noncomputable abbrev cloth (x : (i:I)→T i→U i→X) :=
  stackRun s (fun i a => stripe (t i) (fun b => send (x i a b)))

end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Skein
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Code Strip
noncomputable abbrev Bead := ZMod 2
noncomputable section
noncomputable def notify : Bead ≃ Bool := Nonempty.some ((Fintype.card_eq.mp (show Fintype.card Bead= Fintype.card Bool from by simp)))
noncomputable instance instCodecBead : Codec Bead := ⟨fun x => Tree.atom (notify x)⟩
noncomputable instance instFiniteStateBead : FiniteState Bead where
  identify := fun _ _ h => notify.injective (Tree.atom.inj h)
variable {I J W : Type} [Fintype W] {A T : I→Type} {r : Regime I} {n l : I→ℕ} {p : I→Tree}
variable (s : (i:I)→Series (A i)) (t : (i:I)→Series (T i))
variable (R : Series W) (v : (i:I)→W→A i→T i→Bead)

open Net

variable (W)
-- payload layout fixed role tree but addressed flat, enabling continuous cost, no divisibility at each node.
noncomputable def Frame (base : ℕ) : ℕ → Type
| 0 => Fin base
| k+1 => Frame base k × W

noncomputable def skein (R : Series W) (base : ℕ) : (k:ℕ) → Series (Frame W base k)
| 0 => Series.natural base
| k+1 => (skein R base k).cart R

@[simp] theorem strands (R : Series W) (a k : ℕ) :
    (skein W R a k).count=a*Fintype.card W^k := by
  induction k with
  | zero => change (Series.natural a).count = _; simp
  | succ k ih => change (@Series.count (Frame W a k × W) ((skein W R a k).cart R)) = _; rw [Series.count_cart,ih,pow_succ,Series.total,mul_assoc]

end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Priority
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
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
-- include descendant controllers
noncomputable def beacon (D : ℕ) : ℕ → Tree
| 0 => .fork (.atom false) (.fork (send (tally 1)) (.atom false))
| k+1 => .fork (.atom true) (.fork (send (tally (D^(k+1)))) (beacon D k))
noncomputable def green : ℕ→Bool
| 0 => false
| _+1 => true
noncomputable def trunk (D : ℕ) : ℕ→Tree
| 0 => .atom false
| k+1 => beacon D k
@[simp] theorem nook (D k : ℕ) : beacon D k =
    .fork (.atom (green k)) (.fork (send (tally (D^k))) (trunk D k)) :=
  match k with
  | 0 => rfl
  | _+1 => rfl

end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Rotor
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

@[simp] theorem field_length (p j : ℕ) : (field p j).length=j := by induction j <;> simp_all [field]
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

noncomputable abbrev runrate (f : I → ℝ) (r : Regime I) (n l : I→ℕ) (k : ℕ) :=
  fun i => mass r n l k i*f i

/-- Factor over fat record mass. -/
noncomputable def Breeze (f : I→ℝ) (r : Regime I) (n l : I → ℕ) (p q : I→Tree) :=
  (∀ i,1≤f i) ∧ ∃ k,Carries (runrate f r n l k) p q

end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Spindle_Rate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Code Finset
noncomputable def acres (τ : ℝ) (D : ℕ) (l : List Tally) :=
  (l.map fun i => ((D:ℝ)^τ)^i.length).sum
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Spindle_Parcel
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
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
@[simp] theorem plus_acres (x : ℝ) (a : Tally) (l : List Tally) :
    acres x D (a::l)=((D:ℝ)^x)^a.length+acres x D l := by simp [acres]
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Mask
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code
variable {A B S : Type}
-- monotone padded series s into t, replicated s K times
variable (s : Series A) (t : Series B) (C : ℕ)
noncomputable def widen (l : List A) := (List.replicate C l).flatten
theorem lw (l : List A) : (widen C l).length=l.length*C := by
  induction C with
  | zero => simp [widen]
  | succ C ih =>
    simp only [widen,List.replicate_succ,List.flatten_cons,List.length_append,Nat.mul_add,Nat.mul_one]
    change l.length+(widen C l).length=l.length*C+_
    rw [ih,Nat.add_comm]
theorem subw (l : List A) (d : 1≤C) (b : ℕ) (h : b≥l.length) :
    ((widen C l).take b).take l.length=l := by
  obtain ⟨C,e⟩ := Nat.exists_eq_add_of_le d
  subst e
  rw [Nat.add_comm 1,widen,List.replicate_succ,List.flatten_cons,List.take_take]
  simp [Nat.min_eq_left h]

structure Gap where
  fit : s.count ≤ t.count
  maxfold : t.count ≤ s.count*C
  step : 1≤C

noncomputable def intro_ (e : Gap s t C) : A → B :=
  fun i => t.index.symm ⟨(s.index i).val, lt_of_lt_of_le (s.index i).isLt e.fit⟩
noncomputable def expand (e : Gap s t C) : B→A :=
  t.untab ((widen C s.explore).take t.count) (by simp [lw]; exact e.maxfold)
theorem material (e : Gap s t C) (v : A→S) :
    t.tab (v ∘ expand s t C e) = (widen C (s.tab v)).take t.count := by
  rw [← Series.map_tab,expand,Series.recover, List.map_take] -- lemma orientation
  unfold widen Series.tab
  simp [List.map_flatten]
theorem cede (e : Gap s t C) (v : B→S) :
    s.tab (v ∘ intro_ s t C e)=(t.tab v).take s.count := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left e.fit]
  intro i h y
  let j : Fin s.count := ⟨i,by simpa using h⟩
  rw [s.get _ j,List.getElem_take]
  rw [t.get _ (show Fin t.count from ⟨i,lt_of_lt_of_le j.isLt e.fit⟩)]
  simp [intro_,j]

@[simp] theorem home (e : Gap s t C) (i : A) : expand s t C e (intro_ s t C e i)=i := by
  apply congrFun (s.faithful (show s.tab (expand s t C e ∘ intro_ s t C e)=s.tab id from ?_)) i
  rw [cede,show t.tab (expand s t C e)=t.tab (id ∘ expand s t C e) from rfl,material]
  have h := subw C (s.explore) e.step t.count (show t.count ≥ s.explore.length from e.fit)
  simpa only [Series.count,Series.tab_id] using h
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Rep
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.field_length _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Strip.home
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
noncomputable def tile (p n m) : Adopt ((line p n).cart (line p m)) (line p (n+m)) :=
  ⟨binary p n m,fun {_} => Adic.schedule⟩

-- expand relation by heterogeneous list:
noncomputable def scan : (l : Tape) → Pin l → List ℕ
| [],_ => []
| a::l,i => (look (n:=a) (l:=l) i).1.val :: scan l (look (n:=a) (l:=l) i).2
theorem union_ (l t : Tape) (i : Pin l) (j : Pin t) :
    scan (l++t) (Union l t (i,j))=scan l i ++ scan t j := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨b,c⟩ := i
    change b.val :: scan (l++t) (Dims.Union l t (c,j)) = b.val::(scan l c ++ scan t j)
    rw [ih]

theorem tiled (x : Block p n) : scan (field p n) x = (most x).map Fin.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,c⟩ := x
    change a.val :: scan _ c = a.val :: _
    rw [ih]; rfl

theorem tile_most (x : Block p n) (y : Block p m) :
    most ((tile p n m).cast (x,y)) = most x ++ most y := by
  apply (List.map_injective_iff.mpr Fin.val_injective)
  rw [List.map_append,← tiled,← tiled,← tiled]
  unfold tile Adic.binary
  rw [Equiv.trans_apply]
  -- generalized cast
  have h {l s : Tape} (e:l=s) (i : Pin l) :
      scan s ((Equiv.cast (congrArg Pin e)) i) = scan l i := by subst s; rfl
  erw [h]
  apply union_
  exact (field_add ..).symm
theorem tile_n (x : Block p n) (y : Block p m) :
    number ((tile p n m).cast (x,y))=p^m*number x + number y := by
  simp only [number,least,tile_most,List.reverse_append,Adic.cat,List.length_reverse,Adic.length]
  rw [Nat.add_comm]

noncomputable def castN (p n m : ℕ) (h:n=m) : Adopt (line p n) (line p m) :=
  h ▸ Adopt.same _
theorem castN_most (x : Block p n) (h : n=m) :
    most ((castN p n m h).cast x) = most x := by subst m; rfl
theorem castN_n (x : Block p n) (h : n=m) :
    number ((castN p n m h).cast x) = number x := by simp [number,least,castN_most]

variable (p n : ℕ) {A : Type} (x : Series A)
noncomputable def wound (d : Adopt x (line p n)) :
    (i : ℕ) → Adopt (Track x i) (line p (i*n))
| 0 => (park x (field p n) d 0).thenDo (show Adopt (layout (Rack (field p n) 0)) (line p (0*n)) by rw [Nat.zero_mul]; exact Adopt.same _)
| i+1 =>
  let t := (step x i).thenDo (d.split (wound d i))
  (t.thenDo (tile p n (i*n))).thenDo (castN p _ _ (by ring))
variable {p n}
@[simp] theorem wind (d : Adopt x (line p n)) (r : Fin (i+1)→A) :
    number ((wound p n x d (i+1)).cast r) =
      p^(i*n)*number (d.cast (r 0))+number ((wound _ _ _ d i).cast (fun j:Fin i => r j.succ)) := by
  change number ((castN p _ _ _).cast ((tile p n (i*n)).cast (_, _))) = _
  rw [castN_n,tile_n]; rfl
@[simp] theorem weave_step (d : Adopt x (line p n)) (r : Fin (i+1)→A) :
    most ((wound p n x d (i+1)).cast r) =
      most (d.cast (r 0)) ++ most ((wound _ _ _ d i).cast (fun j:Fin i => r j.succ)) := by
  change most ((castN p _ _ _).cast ((tile p n (i*n)).cast (_, _))) = _
  rw [castN_most,tile_most]; rfl

-- a chunk of H+1+L=K bits; chosen bit (offset L, counted from LSU) embedded between. use Fin 2.
variable (H L : ℕ)
noncomputable abbrev width := H+1+L
noncomputable abbrev Top (h : ℕ) := Block 2 h × Fin 2
noncomputable abbrev Tail (b : ℕ) := Block 2 b
noncomputable abbrev Chunk := Top H × Tail L
noncomputable abbrev dart := (line 2 H).cart (Series.natural 2)
noncomputable abbrev chunks := (dart H).cart (line 2 L)
noncomputable def chip (p : ℕ) : Adopt (Series.natural p) (line p 1) :=
  (Adopt.skip _).back.thenDo (Adopt.turn _ (hinge p []))
noncomputable def flag : Adopt (dart H) (line 2 (H+1)) :=
  ((Adopt.same _).split (chip 2)).thenDo (tile 2 H 1)
noncomputable def chord : Adopt (chunks H L) (line 2 (width H L)) :=
  ((flag H).split (Adopt.same _)).thenDo (tile 2 (H+1) L)
noncomputable abbrev Seg L H := Tail L × Top H
noncomputable abbrev segments := (line 2 L).cart (dart H)
noncomputable def furrow : Adopt (segments H L) (line 2 (width H L)) :=
  (((Adopt.same _).split (flag H)).thenDo (tile 2 L (H+1))).thenDo (castN 2 _ _ (by unfold width; omega))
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
noncomputable abbrev evencar (i) := v.cart ((Track (w.cart v) i).cart w)
variable {i : ℕ}
variable {G P : Tape} (g : Seal v G) (p : Seal w P)

variable (H L : ℕ)
noncomputable abbrev Queue (i : ℕ) := Top H × (Fin i→Seg L H) × Tail L
noncomputable abbrev lineQ (i : ℕ) := evencar (dart H) (line 2 L) i

noncomputable def package (i:ℕ) : Adopt (lineQ H L i) (line 2 ((i+1)*width H L)) :=
  let v := flag H
  let w := wound 2 (width H L) (segments H L) (furrow H L) i
  let g := (w.split (Adopt.same _)).thenDo (tile 2 (i*(width H L)) L)
  ((v.split g).thenDo (tile 2 _ _)).thenDo (castN _ _ _ (by unfold width; ring))

end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Sequence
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
noncomputable abbrev cap (n w u : ℕ) := (n+1)*width w u
noncomputable section

noncomputable abbrev Omega (H L i : ℕ) := Tower 2 (cap i H L)
noncomputable def flight (x : Queue H L i) := index 2 (cap i H L) ((package H L i).cast x)
noncomputable def plane : Queue H L i ≃ Omega H L i := (package H L i).cast.trans (index 2 (cap i H L))
@[simp] theorem flown (x : Queue H L i) : plane x=flight x := rfl

end
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Off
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
noncomputable abbrev Triple (T : Type) := T × T × T
noncomputable section

-- true XOR at bit
noncomputable def other (a c : Fin 2) : Fin 2 := if c=0 then a else if a=0 then 1 else 0
@[simp] theorem self (a c : Fin 2) :
    other (other a c) c=a := by fin_cases a <;> fin_cases c <;> decide
noncomputable def guide (x y : Queue H L i) : Queue H L i :=
  (y.1,(fun j => ((y.2.1 j).1,(y.2.1 j).2.1,other (y.2.1 j).2.2 (x.2.1 j).2.2)),y.2.2)
@[simp] theorem guided (x y : Queue H L i) :
    guide x (guide x y)=y := by simp [guide]
end
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Index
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
/-- Address markers obtainable from descriptor in lexicographic record order.
Permit polynomial time per address only; Regime.Has controls. -/
structure Trace {A : I→Type} (r : Regime I) (s : (i:I)→Series (A i)) (f : (i:I)→A i→Tree) : Prop where
  valid : Station r s
  meter : Dom (fun i:Sigma A => r.scale i.1) (fun i => (f i.1 i.2).count)
  offer : Rip r (fun i => (s i).count) (fun _ => 0) r.header (stackRun s f)

end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Mixture
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined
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

noncomputable abbrev Dim := Tally × Tally × Tally -- H,L,i
noncomputable def signs (H L i : ℕ) : Dim := (tally H,tally L,tally i)
noncomputable abbrev Script := Raw 2 × List (Raw 2) × Raw 2
noncomputable def badge (x : Queue H L i) :=
  least ((package H L i).cast x)
@[simp] theorem allbits (v : Queue H L i) : (badge v).length=cap i H L := by simp [badge,cap]

noncomputable def rulersH (v : Dim) : Tally := ()::v.1
noncomputable def rulersK (v : Dim) := rulersH v ++ v.2.1
@[simp] theorem period : (rulersK (signs H L i)).length=width H L := by simp [signs,rulersK,rulersH,width]; omega

end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Iter
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

-- unary comparisons, enumeration, index helpers
namespace Code.Iter
variable {X T Y R : Type} [Codec X] [Codec Y] [Codec T] [Codec R]

theorem search_size (l:List X) (s:X) (n:Tally) :
    size (pick s (l,n)) ≤ size l + size s := by
  unfold pick
  dsimp only
  cases e : l.drop n.length with
  | nil=> simp
  | cons x t=>
    have m : x∈l := by
      rw [← List.take_append_drop n.length l,e]; simp
    have := size_bel m
    simpa only [List.headD_cons] using this.le.trans (Nat.le_add_right ..)

end Code.Iter

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Ask_Search
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Ask
open Code Bits Iter
variable {X : Type} [Codec X] (x₀ : X)
noncomputable abbrev Card (X : Type) := Word × X
noncomputable abbrev Tab := List (Card X)
noncomputable def code (x : Word × Word) := !(more x || more x.swap)
@[fun_prop] theorem code_easy : Easy code := by
  unfold code
  apply Easy.compose _ negate
  exact ((easy_more Easy.identity).pair (easy_more Easy.exchange)).compose conn_easy
@[simp] theorem code_true (x y : Word) :
    code (x,y) = true ↔ Bits.value x=Bits.value y := by
  simp only [code,Bool.not_eq_true',Bool.or_eq_false_iff] -- name?
  have h := more_lt x y
  have e := more_lt y x
  cases b : more (x,y) <;> cases v : more (y,x) <;> simp [b,v] at * <;> omega

noncomputable def foldC (x : Word × Card X) : List X :=
  bif code (x.1,x.2.1) then [x.2.2] else []
@[fun_prop] theorem fold_easy : Easy (foldC (X:=X)) := by
  let u := fun (x:Word × Card X) => (x.1,x.2.1)
  unfold foldC
  have q := Easy.compose (show Easy u from by unfold u; fun_prop) code_easy
  exact (q.pair (Easy.snd (X:=Word) (Y:=Card X))).compose (Easy.ifst (Easy.const ([]:List X))
    (show Easy (fun i:Card X=> [i.2]) from by fun_prop))

noncomputable def request (w : Word) (t : Tab (X:=X)) :=
  (polyPush foldC (w,t)).flatten
noncomputable def label (w : Word) (t : Tab (X:=X)) :=
  (request w t).headD x₀
@[fun_prop] theorem poly_label : Poly (fun i:Word × Tab=> label x₀ i.1 i.2) := by
  unfold label request
  exact (Poly.push ([]:Word) (([]:Word),x₀) fold_easy.poly).compose
    (Easy.flatten.compose (leader x₀)).poly
-- precise coverage without layout assumptions
namespace Table
omit [Codec X] in
theorem value (f : ℕ→X) (x : Word) (l : Tab)
    (h : ∀ z∈l, z.2=f (Bits.value z.1))
    (d : ∃ z∈l, Bits.value z.1=Bits.value x) :
    label x₀ x l=f (Bits.value x) := by
  induction l with
  | nil =>
    simp at d
  | cons a l ih =>
    have t := h _ List.mem_cons_self
    have e : label x₀ x (a::l)=(foldC (x,a)++request x l).headD _ := rfl
    rw [e]
    unfold foldC
    by_cases g : Bits.value a.1=Bits.value x
    · rw [(code_true _ _).2 g.symm]; exact t.trans (congrArg f g)
    · rw [show code (x,a.1)=false from Bool.eq_false_iff.mpr (fun h=>g ((code_true _ _).1 h).symm)]
      apply ih (fun z h' => h z (List.mem_cons_of_mem _ h'))
      obtain ⟨z,t,h⟩ := d
      exact ⟨z,(List.mem_cons.mp t).resolve_left (fun d=> g (by rwa [← d])),h⟩
end Table
-- cost theorem for search using known volume budget
variable {I:Type} {p:I→ℝ} {z:I→Tree}
    (t:I→Tab (X:=X)) (w:I→Word)
variable (h : Carries p z (fun i=>send (w i)))
variable (f : Carries p z (fun i=>send (t i)))
include h f
/-- replicated key per table entry; consume O(table + key + table.length*key.length).
Factors table.capacity paid by caller. -/
theorem find (d : ∃ a:ℕ,∀ i,
      ((t i).length+1:ℝ)* (Code.size (w i):ℝ) ≤ (a:ℝ)*p i) :
    Carries p z (fun i=>send (label x₀ (w i) (t i))) := by
  let b := Iter.lineup -- use length cert
  have t0 := f.chain (Carries.func f.budget f.out ruler (Easy.ruler Easy.identity))
  have j := t0.twice h
  obtain ⟨a,d⟩ := d
  let u i := (ruler (t i),w i)
  have v : Carries p z (fun i=> send ((t i).map (fun _=> w i))) := by
    have e := Task.on (Code.generate (X:=Word)) u
    simp only [u,ruler_length,← List.map_const'] at e
    refine j.sequence ⟨f.budget,_,e,a+1,?_⟩
    intro i; specialize d i
    push_cast at d ⊢
    linarith [f.budget i]
  let y := fun i=> ((t i).map (fun _=> w i),t i)
  have x := v.twice f
  have A := x.chain (Carries.func (y:=y) f.budget x.out
    (fun (p:List Word × Tab)=> ((lock foldC [] ([],x₀) p).flatten).headD x₀)
    (((Code.easy_lock foldC fold_easy [] ([],x₀)).compose Easy.flatten).compose (leader _)))
  suffices e : ∀i:I,
      lock foldC ([]:Word) (([]:Word),x₀) (y i) = polyPush foldC (w i,t i) by
    simpa only [e,label,request] using A
  intro i
  have f := IntegerMultiplication.Code.fair (fun _=>w i) id (t i) ([]:Word) (([]: Word),x₀)
  simp only [List.map_id] at f
  unfold lock y
  rw [f,List.map_map]
  rfl
end Ask

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Ask_Deal
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Ask
open Strip Code Iter Bits
variable {I X:Type} [Codec X] {p:I→Tree} {r:Regime I} {L:I→ℕ}
variable {A:I→Type} (s:(i:I)→Series (A i))
variable (t:I→Tab (X:=X)) (u:(i:I)→ A i→Word)
variable (σ : Rip r (fun i=>(s i).count) L p (fun i=>send (t i)))
    (ρ : Rip r (fun i=>(s i).count) L p r.header)
    (h : Strip.Trace r s (fun i a=>send (u i a)))
variable (A₀ : ∃ C:ℕ,∀i,size (t i)≤ C*(L i+1))
    (A₁ : ∃ C:ℕ,∀ i a,((t i).length+1)*Code.size (u i a) ≤ C*(L i+1))
include σ ρ h A₀ A₁
theorem deal (x₀ : X) :
    Rip r (fun i=>(s i).count) L p (stackRun s (fun i a=>send (label x₀ (u i a) (t i)))) := by
  let N i := (s i).count; let K := mass r N L
  obtain ⟨c,v⟩ := (Strip.Station.supply (n:=N) (l:=L) h.valid (fun _=>le_rfl))
  have l := ρ.chain (Rip.monoSize h.offer (fun _=> le_refl _) (fun i=> Nat.zero_le (L i)))
  obtain ⟨k,d⟩ := ρ.chain (show Rip r N L r.header _ from ⟨_,v⟩) |>.twice σ
  obtain ⟨C,A₀⟩ := A₀; obtain ⟨D,A₁⟩ := A₁
  have E i : (N i:ℝ)*((L i:ℝ)+1)≤K k i := by
    unfold K mass; gcongr
    exact one_le_pow₀ (by simp)
  have τ : Carries (K k) p (stackRun s (fun i _=>Code.send (t i))) := by
    apply Strip.spread s _ d
    refine ⟨2*C,fun i=>?_⟩
    change ((N i:ℝ)+1)*(Code.size (t i):ℝ) ≤ _
    have a : (1:ℝ) ≤ N i := by exact_mod_cast h.valid.1 i
    apply le_trans _ (mul_le_mul_of_nonneg_left (E i) (by positivity : (0:ℝ)≤↑(2*C:ℕ)))
    push_cast
    have e : (Code.size (t i):ℝ) ≤ (C:ℝ)*((L i:ℝ)+1) := by exact_mod_cast A₀ i
    calc
     _ ≤ (2*(N i:ℝ))*((C:ℝ)*((L i:ℝ)+1)) := by gcongr; linarith
     _ = _ := by ring
  have h₁ := Rip.coalesce (n:=N) (l:=L) (fun i a=> send (u i a)) (fun i _=> send (t i)) l ⟨k,τ⟩
  let q0 (i : Sigma A) := t i.fst
  let u0 (i: Sigma A) := u i.1 i.2
  let W (i : I) : ℝ := L i+1
  let Z := Sigma A
  let Q := W ∘ (Sigma.fst (β:=A))
  let V i a := Tree.fork (send (u i a)) (send (t i))
  have Small : Volume Q (fun i:Z=> V i.1 i.2) := by
    refine ⟨D+C+1,fun i=>?_⟩
    have E1 : size (u i.1 i.2) ≤ D*(L i.1+1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos ((t i.1).length)) |>.trans (A₁ _ _)
    have e:= A₀ i.1
    unfold V Q W; dsimp only [Function.comp_apply,Tree.count]
    change ((size (u i.1 i.2)+size (t i.1)+1:ℕ):ℝ) ≤ _
    exact_mod_cast (show size (u0 i)+size (q0 i)+1 ≤ (D+C+1)*(L i.1+1) from by unfold u0 q0; nlinarith)
  have T := Carries.idles (show ∀ i, 1 ≤ Q i from fun i=>by dsimp only [Q,W,Function.comp_apply] <;> simp) Small
  have U : Carries Q (fun i:Z=> V i.1 i.2) _ := Ask.find x₀ q0 u0
    (T.chain (Carries.dropRight T.budget (Volume.left Small) (Volume.right Small)))
    (T.chain (Carries.dropLeft T.budget (Volume.left Small) (Volume.right Small)))
    ⟨D,fun i=> by change (_+1:ℝ)*_ ≤ (D:ℝ)*((L i.1:ℝ)+1); exact_mod_cast A₁ i.1 i.2⟩
  have Y := liftoff s V (fun i a=> send (label x₀ (u i a) (t i))) W U
  refine h₁.chain ⟨k,Y.times (d.budget) 2 ?_⟩
  intro i
  change _ ≤ (2:ℕ)*K k i
  have a := d.budget i
  dsimp only [W]
  norm_num
  change (N i:ℝ)*((L i:ℝ)+1)+1 ≤ _
  linarith [E i]
end Ask

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Ask_Broadcast
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Ask
open Code Bits Strip Loom
variable {I X Y Z : Type} {r:Regime I} {N k w : I→ℕ} {f:I→ℝ}
variable [Codec X] [Codec Y] [Codec Z] {A C : I→Type}
section simple
variable (s:(i:I)→Series (C i))
    (x:(i:I)→C i→Y) (a : I→X) (q:I→Y × X→Z)
    (c : ∃ D:ℕ, ∀ i y,size (x i y)≤ D*(w i+1))
    (e : ∃ D:ℕ, ∀ i,size (a i)≤ D*(w i+1))
    (h : Carries (fun i:Sigma C=> (w i.1+1:ℝ)*f i.1)
      (fun i=>send (x i.1 i.2,a i.1)) (fun i=> send (q i.1 (x i.1 i.2,a i.1))))
    (b : ∀ i,1≤f i)
include c e h b
-- broadcast weights over one row. overhead table.length times W.
theorem weight :
    let V := fun i=> (((s i).count+1:ℝ)*((w i:ℝ)+1))*f i
    Carries V (fun i=>Tree.fork (send (a i)) (strip (s i) (x i)))
      (fun i=> strip (s i) (fun y=> q i (x i y,a i))) := by
  obtain ⟨d,c⟩ := c
  obtain ⟨l,e⟩ := e
  let W (i:I) : ℝ := w i+1
  let V i := (((s i).count+1:ℝ)*W i)*f i
  let A (i:I) := send (a i)
  let T i := strip (s i) (x i)
  let K := together A T
  have ss (i:I) : 1 ≤ (s i).count+1 ∧ (1:ℝ)≤(s i).count+1 := by constructor <;> simp
  have s0 (i:I) : 1≤ W i := by simp [W]
  have s₁ (i:I) : (1:ℝ)≤ ((s i).count+1)*W i := one_le_mul_of_one_le_of_one_le (ss i).2 (s0 i)
  have s₂ (i:I) : 1≤V i := one_le_mul_of_one_le_of_one_le (s₁ i) (b i)
  have law (i:I) : ((s i).count+1:ℝ)*W i ≤ V i :=
    le_mul_of_one_le_right (le_trans (by norm_num) (s₁ i)) (b i)
  have law₂ (i:I) : W i≤V i :=
    (le_mul_of_one_le_left (by dsimp only [W] <;> positivity) (ss i).2).trans (law i)
  have τ : Volume V A :=
    ⟨l,fun i=> (show ((A i).count:ℝ)≤ (l:ℝ)*W i by unfold W; change (size (a i):ℝ) ≤ _; exact_mod_cast e i).trans (by gcongr; exact law₂ i)⟩
  have M : Volume V T := by
    have h : Volume (fun i:Sigma C=> W i.1) (fun i=>send (x i.1 i.2)) :=
      ⟨d,fun i=> by change (size (x i.1 i.2):ℝ)≤↑d*((w i.1:ℝ)+1); exact_mod_cast c i.1 i.2⟩
    obtain ⟨D,f⟩ := stripe_volume s (fun i y=>send (x i y)) W h s0
    refine ⟨D,fun i=> (f i).trans ?_⟩
    gcongr
    calc
     _ ≤ ((s i).count+1)*W i := by have := s0 i; nlinarith
     _ ≤ _ := law i
  have pa := Carries.dropRight (p:=A) s₂ τ M
  have pt := Carries.dropLeft (p:=A) s₂ τ M
  have P := pt
  change Carries _ _ (fun i=>stripe (s i) _) at P
  simp_rw [stripe_eq'] at P
  have U := (P.chain (Carries.func (y:=fun i=>(s i).tab (x i)) s₂ P.out Code.ruler (Easy.ruler Easy.identity))).twice pa
  have eq i : ruler ((s i).tab (x i))=tally (s i).count := by simp [ruler,tally]
  have d : Carries V K (stackRun s (fun i _=>A i)) := by
    apply spread s _
    · simp_rw [eq] at U; exact U
    refine ⟨l,fun i=> ?_⟩
    calc
     _ ≤ ((s i).count+1:ℝ)*((l:ℝ)*W i) := by gcongr; change (size (a i):ℝ)≤ (l:ℝ)*((w i:ℝ)+1); exact_mod_cast e i
     _ = (l:ℝ)*(((s i).count+1)*W i) := by ring
     _ ≤ _ := by gcongr; exact law i
  have M := Strip.coalesce s (fun i y=>send (x i y)) (fun i _=>send (a i)) (show Carries V K _ from pt) d
  have q₁ := liftoff s (fun i y=>Tree.fork (send (x i y)) (A i)) (fun i y=> send (q i (x i y,a i))) (fun i=> W i*f i) h
  exact M.chain (q₁.larger (d:=V) (fun i=> by
    have : 1≤ W i*f i := one_le_mul_of_one_le_of_one_le (s0 i) (b i)
    unfold V; nlinarith [(s0 i)]))
end simple

variable (s:(i:I)→Series (A i)) (t:(i:I)→Series (C i))
variable (x:(i:I)→A i→C i→Y) (b:(i:I)→A i→X)
variable (P:I→Tree) (u : Rip r (fun i=>(s i).count) k P (cloth s t x))
    (v : Rip r (fun i=>(s i).count) k P (stackRun s fun i a=> send (b i a)))
variable (q:(i:I)→ Y×X → Z)
variable (c r₀:ℕ) (d : ∀ i a,size (b i a) ≤ c*(w i+1)) (h : ∀ i a y,size (x i a y) ≤ r₀*(w i+1))
variable (e : ∀ i,((t i).count+1)*(w i+1) ≤ k i+1)
    (F : ∀ i,1≤f i)
    (H : Carries (fun i: Sigma (fun i=>A i × C i)=> ((w i.1:ℝ)+1)*f i.1)
        (fun i=> send (x i.1 i.2.1 i.2.2,b i.1 i.2.1))
        (fun i=> send (q i.1 (x i.1 i.2.1 i.2.2,b i.1 i.2.1))))
    (j : ∀ i,1≤(s i).count)
include u v d h e F H j
theorem paid :
    Breeze f r (fun i=>(s i).count) k P (cloth s t fun i a c=> q i (x i a c,b i a)) := by
  obtain ⟨y,w0⟩ := Rip.coalesce (fun i a=> send (b i a)) (fun i a=> strip (t i) (x i a)) v u
  let Q := Sigma A; let _x (i:Q):=i.1
  let V (i:Q) := t (_x i)
  have U :=
    weight V (fun i=> x i.1 i.2) (fun i=>b i.1 i.2) (q ∘ _x)
      (c:=⟨r₀,fun i j=>h _ _ _⟩) -- name?
      (w:=w ∘ _x) (f:=f ∘ _x) (e:=⟨c,fun i=> d _ _⟩)
      (H.slide (fun (g:Sigma fun i:Sigma A=> C i.fst)=>⟨g.1.1,g.1.2,g.2⟩))
      (fun i=>F (_x i))
  let n i:= (s i).count
  let W i := ((t i).count+1:ℝ)*((w i:ℝ)+1)*f i
  have S := liftoff s (fun i a=> Tree.fork (send (b i a)) (strip (t i) (x i a)))
    (fun i a=> strip (t i) (fun c=> q i (x i a c,b i a))) W U
  let K i:=mass r n k y i
  let ω i:=runrate f r n k y i
  have k₁ i : (n i:ℝ)*((k i:ℝ)+1) ≤ K i := by unfold K mass; gcongr; exact one_le_pow₀ (by simp)
  have k₂ i : 1≤K i := unit_mass j y i
  have κ i : K i≤ ω i := le_mul_of_one_le_right (le_trans (by norm_num) (k₂ i)) (F i)
  refine ⟨F,y,(w0.larger (d:=ω) κ).chain (S.times (fun i=> (k₂ i).trans (κ i)) 2 ?_)⟩
  intro i
  have g : ((t i).count+1:ℝ)*((w i:ℝ)+1) ≤ (k i)+1 := by exact_mod_cast e i
  have y0 := (k₂ i).trans (κ i)
  norm_num
  apply add_le_add _ y0 |>.trans (by linarith : ω i + ω i ≤ 2*ω i)
  unfold W; change (n i : ℝ) * _ ≤ _
  calc
   _ = (n i:ℝ)*(((t i).count+1)*((w i:ℝ)+1))*f i := by ring
   _ ≤ (n i:ℝ)*((k i:ℝ)+1)*f i := by gcongr; linarith [F i]
   _ ≤ _ := mul_le_mul_of_nonneg_right (k₁ _) (by linarith [F i])

end Ask

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Phase
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open scoped BigOperators Real
open Complex

/-- Angles measured in whole turns (positive sign). -/
noncomputable def cis (r : ℝ) : ℂ :=
  Complex.exp (↑(r*(2*π)) * I)

/-- Cyclic characters of integer order n. -/
noncomputable def phase (n : ℕ) (i : ℤ) : ℂ :=
  cis ((i : ℝ)/n)

theorem cis_add (a b : ℝ) : cis (a+b)=cis a*cis b := by
  rw [cis,add_mul, ofReal_add,add_mul,exp_add]
  rfl

@[simp] theorem cis_int (a : ℤ) : cis (a : ℝ)=1 := by
  unfold cis
  push_cast
  rw [mul_assoc]
  exact exp_int_mul_two_pi_mul_I a

@[simp] theorem cis_zero : cis 0=1 := by simp [cis]
@[simp] theorem cis_one : cis 1=1 := by simpa using cis_int 1

theorem cis_neg (a : ℝ) : cis (-a)=(cis a)⁻¹ := by simp [cis, exp_neg]

theorem cis_sub (a b : ℝ) : cis (a-b)=cis a/cis b := by rw [sub_eq_add_neg,cis_add,cis_neg,div_eq_mul_inv]

@[simp] theorem cis_norm (a : ℝ) : ‖cis a‖=1 := by
  simp [cis, norm_exp]

theorem phase_sub (n) (i j : ℤ) :
    phase n (i-j)=phase n i/phase n j := by rw [phase, Int.cast_sub,sub_div,cis_sub]; rfl

@[simp] theorem phase_norm (n) (i : ℤ) : ‖phase n i‖=1 := cis_norm _

@[simp] theorem phase_divides (n : ℕ) [NeZero n] (k : ℤ) : phase n (k*n)=1 := by
  have h : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [phase,h]

theorem phase_eq_one (n : ℕ) [NeZero n] (i : ℤ) :
    phase n i=1 ↔ (n:ℤ)∣i := by
  have h : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  constructor
  · intro e
    obtain ⟨k,hk⟩ := exp_eq_one_iff.mp e
    use k
    unfold phase cis at * -- hk doesn't mention phase? e
    push_cast at hk
    rw [mul_assoc, mul_left_inj' two_pi_I_ne_zero] at hk
    field_simp at hk
    exact_mod_cast hk
  · intro hh
    obtain ⟨x,rfl'⟩ := hh
    rw [rfl', mul_comm]
    exact phase_divides n x

theorem phase_inj (n : ℕ) [NeZero n] (i j : ℤ) :
    phase n i=phase n j ↔ (n:ℤ)∣(i-j) := by
  rw [← phase_eq_one, phase_sub]
  refine (div_eq_one_iff_eq ?_).symm
  exact exp_ne_zero _

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Index
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
variable (n : ℕ) [NeZero n]

noncomputable abbrev Spot (n : ℕ) := Fin n
noncomputable abbrev Arr (n : ℕ) (X : Type*) := Fin n → X

/-- Use integer formulas for index shifts. -/
noncomputable def rep {n : ℕ} (x : Spot n) : ℤ := x.val

noncomputable def wrap (i : ℤ) : Spot n :=
  ⟨(i%(n:ℤ)).toNat, by
    have h₁ : 0 ≤ i%(n:ℤ) := Int.emod_nonneg _ (by exact_mod_cast NeZero.ne n)
    have h₂ : i%(n:ℤ)<(n:ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))
    omega⟩

@[simp] theorem rep_wrap (i : ℤ) : rep (wrap n i)=i%(n:ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne n))

omit [NeZero n] in
@[simp] theorem rep_nonneg (x : Spot n) : 0 ≤ rep x := (Int.natCast_nonneg _)

omit [NeZero n] in
theorem rep_lt (x : Spot n) : rep x<n := by unfold rep; exact_mod_cast x.isLt

@[simp]
theorem wrap_rep (x : Spot n) : wrap n (rep x)=x := by
  have : rep (wrap n (rep x)) = rep x := by rw [rep_wrap, Int.emod_eq_of_lt (rep_nonneg ..) (rep_lt n x)]
  change (↑_ : ℤ)=↑_ at this
  exact Fin.ext (Int.natCast_inj.mp this)

@[simp] theorem wrap_phase (i : ℤ) : phase n (rep (wrap n i))=phase n i := by
  rw [rep_wrap, phase_inj]
  apply Int.modEq_iff_dvd.mp
  -- i ≡ i % n
  simp [Int.ModEq]

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Window
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A window with finite Fourier expansion
-/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open scoped BigOperators Real
open Finset Complex

noncomputable def rad (D : ℕ) : Finset ℤ :=
  Icc (-(D:ℤ)) D

@[simp]
theorem mem_rad {i : ℤ} {D : ℕ} : i ∈ rad D ↔ -(D : ℤ) ≤ i ∧ i ≤ (D : ℤ) := mem_Icc

noncomputable def unoff (D : ℕ) (r : ℤ) : ℕ := (r+(D:ℤ)).toNat

noncomputable def coef (D : ℕ) (r : ℤ) : ℝ :=
  if r∈rad D then
    ((Nat.choose (2*D) (unoff D r) : ℕ) : ℝ)/4^D
  else 0

noncomputable def window (D n : ℕ) (i : ℤ) : ℝ :=
  (Real.cos (π*((i:ℝ)/n)))^(2*D)

theorem window_abs_le (D n : ℕ) (i : ℤ) :
    |window D n i| ≤ 1 := by
  rw [window, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Nearest
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
variable (s t : ℕ) [NeZero s] [NeZero t]

noncomputable def pickRaw (y : Spot s) : ℕ := (2*t*y.val+s)/(2*s)

noncomputable def delta (y : Spot s) : ℤ := (s:ℤ)*pickRaw s t y - t*rep y

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Coefficient
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open Finset Real

@[simp] theorem coef_nonneg (D i) : 0 ≤ coef D i := by unfold coef; split <;> positivity

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Residual
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open Finset Real

noncomputable def ratio (t D : ℕ) (delta j : ℤ) : ℝ :=
  coef D (delta-t*j) / coef D delta

@[simp] theorem ratio_nonneg (t D delta j) : 0 ≤ ratio t D delta j := by
  exact div_nonneg (coef_nonneg ..) (coef_nonneg ..)

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Truncate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open Finset Real

variable {s t : ℕ} [NeZero s] [NeZero t]

noncomputable def win (D : ℕ) (k : Spot t) (j : Spot s) : ℂ :=
  (window D (s*t) ((t : ℤ)*rep j-(s:ℤ)*rep k) : ℂ)

omit [NeZero s] [NeZero t] in
@[simp]
theorem win_bound (D : ℕ) (k : Spot t) (j : Spot s) :
    ‖win D k j‖ ≤ 1 := by simpa [win] using window_abs_le D (s*t) ((t : ℤ)*rep j-(s:ℤ)*rep k)

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Mixer
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open Finset Real
variable {s t : ℕ} [NeZero s] [NeZero t]

noncomputable def off (t D : ℕ) (d : Finset ℤ) (w : Arr s ℂ) (x : Spot s) : ℂ :=
  ∑ j ∈ d, (ratio t D (delta s t x) j : ℂ)*w (wrap s (rep x+j))

omit [NeZero t] in
@[simp]
theorem off_zero {D d} : off t D d (0 : Arr s ℂ) = 0 := by unfold off; ext; simp

/-- Each term uses data within the designated offsets d, though this is not the eventual
precomputed/flattened matrix definition. -/
noncomputable def iter (t D : ℕ) (d : Finset ℤ) (v : Arr s ℂ) : ℕ → Arr s ℂ
  | 0 => v
  | k+1 => v - off t D d (iter t D d v k)

omit [NeZero t] in
@[simp]
theorem iter_zero {D d} (k) : iter t D d (0 : Arr s ℂ) k=0 := by
  induction k <;> simp [*,iter]

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dusk_Moat
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Dusk
open Code Bits
-- word width k+1, retain canonical. modulus one allowed.
noncomputable def period (k : ℕ) := 2^(k+1)-1
theorem period_s (k : ℕ) : period k+1=2^(k+1) := by
  rw [period]
  have : 1≤2^(k+1) := Nat.one_le_pow _ _ (by decide)
  omega
theorem certain (k : ℕ) : 0<period k := by
  have := period_s k
  rw [pow_succ] at this
  have : 1≤2^k := Nat.one_le_pow _ _ (by decide)
  omega
noncomputable abbrev day (k : ℕ) := ZMod (period k)
noncomputable instance instNeZeroNatPeriod (k : ℕ) : NeZero (period k) := ⟨(certain _).ne'⟩
noncomputable def trip {k : ℕ} (x : day k) := phrase (k+1) x.val
@[simp] theorem trip_length {k} (x : day k) : (trip x).length=k+1 := phrase_length _ _
@[simp] theorem trips {k} (x : day k) : Bits.value (trip x)=x.val := by
  have e := ZMod.val_lt x
  have z := period_s k
  exact value_phrase (by omega)

-- reduce a Word up to 2*period, once. compute lengths from gauge ruler supplied.
noncomputable def era (j : Tally) : Word := fill true j
theorem peak (w : Tally) : Bits.value (era w)+1=2^w.length := by
  have h (n : ℕ) : Bits.value (List.replicate n true)+1=2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ,value_cons, ← d1.symm,pow_succ]
      omega
  rw [era,fill_eq,h]

noncomputable def plan (m : Tally × Word) : Word :=
  let y := Bits.sub (m.2,era m.1)
  resize (m.1,bif y.2 then m.2 else y.1)
theorem planned : Easy plan := by
  let g := fun m : Tally × Word => Bits.sub (m.2,era m.1)
  have h₁ : Easy (era) := easy_fill true (easy_id)
  have h₂ : Easy g := by unfold g; fun_prop
  have e := (h₂.sndCompose.pair (h₂.fstCompose.pair (Easy.snd (X:=Tally) (Y:=Word)))).compose
    (Easy.ifst Easy.fst Easy.snd)
  exact easy_resize (Easy.fst.pair e)

theorem plan_lt {w : Tally} {k} (t : w.length=k+1)
    (x : Word) (z : Bits.value x < 2*period k) :
    plan (w,x)=trip ((Bits.value x:day k)) := by
  have q : Bits.value (era w)=period k := by
    have := peak w
    have := period_s k
    rw [t] at *; omega
  let v := era w
  let i := Bits.sub (x,v)
  change Bits.resize (w,bif i.2 then x else i.1)=_
  rw [show w=tally (k+1) from by
      calc w = List.replicate w.length () := List.eq_replicate_length.mpr (by simp)
           _ = tally (k+1) := by rw [t]; rfl]
  apply Bits.word_inject
  · exact (sized_length ..).trans (trip_length _).symm
  change Bits.value (sized (k+1) _) = _
  rw [sized_low,trips,ZMod.val_natCast]
  have e := period_s k
  by_cases a : Bits.value x < period k
  · rw [show i.2=true from (sub_borrow x v).mpr (by simpa [v,q])]
    simp only [Bool.cond_true]
    exact (Nat.mod_eq_of_lt (by omega)).trans (Nat.mod_eq_of_lt a).symm
  have b : i.2=false := by
    have h : i.2≠true := fun m => a (by simpa [v,q] using (sub_borrow x v).mp m)
    cases g : i.2 <;> simp_all
  rw [b]
  change Bits.value (sub (x,v)).1 % _=_
  rw [sub_val_le x v (by simp [v,q,le_of_not_gt a]),q]
  have g : Bits.value x % period k = Bits.value x-period k := by
    have := certain k
    -- omega nonlin modulo variable period. use mod via sub
    exact (Nat.mod_eq_sub_mod (by omega)).trans (Nat.mod_eq_of_lt (by omega))
  rw [g,Nat.mod_eq_of_lt (by omega)]

noncomputable def mug (x : Word × Word) := plan (ruler x.1,Bits.add x)
noncomputable def shade (x : Word) := plan (ruler x,(Bits.sub (era (ruler x),x)).1)
theorem mug_easy : Easy mug := by
  apply (Easy.pair (Easy.ruler Easy.fst) (easy_add (easy_id (X:=Word×Word)))).compose planned
theorem shade_easy : Easy shade := by
  have e : Easy era := easy_fill true easy_id
  exact (show Easy (fun x : Word => (ruler x,(Bits.sub (era (ruler x),x)).1)) from by fun_prop).compose planned
theorem mugged {k} (x y : day k) :
    mug (trip x,trip y) = trip (x+y) := by
  have v : Bits.value (Bits.add (trip x,trip y))=x.val+y.val := by simp [add_val]
  have z := ZMod.val_lt x; have j := ZMod.val_lt y
  unfold mug
  have hr : (ruler (trip x)).length = k+1 := by simp
  rw [plan_lt hr _ (by rw [v]; omega),v,Nat.cast_add,
    ZMod.natCast_val,ZMod.natCast_val]
  simp
theorem shaded {k} (x : day k) :
    shade (trip x) = trip (-x) := by
  let w := ruler (trip x)
  have t : w.length=k+1 := by simp [w]
  have q : Bits.value (era w)=period k := by have := peak w; have := period_s k; rw [t] at *; omega
  have z := ZMod.val_lt x
  let y := (Bits.sub (era w,trip x)).1
  have e : Bits.value y=period k-x.val := by
    unfold y -- ?
    rw [sub_val_le _ _ (by rw [q,trips]; omega),q,trips]
  change plan (w,y)=_
  rw [plan_lt t _ (by rw [e]; omega)]
  congr
  rw [e,Nat.cast_sub z.le,ZMod.natCast_self, ZMod.natCast_val,zero_sub]
  rw [ZMod.cast_id]
end Dusk

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Weight
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Walsh
noncomputable abbrev B := ZMod 2
noncomputable abbrev Clock := ZMod 4

noncomputable def digit (b : B) : Clock := if b=0 then 0 else 1
noncomputable def twice_digit (b : B) : Clock := 2 * digit b

theorem twist : ∀ b c, twice_digit (b+c) = twice_digit b + twice_digit c := by decide
theorem bit_value (b : B) : b=0 ∨ b=1 := by
  revert b; decide
theorem double (b : B) : b+b=0 := by revert b; decide
theorem pale : twice_digit 0 = 0 := by decide
noncomputable def exp2 : B →+ Clock := ⟨⟨twice_digit,pale⟩,twist⟩

open Finset Matrix Tensor
variable {J : Type} [Fintype J] [DecidableEq J]
noncomputable abbrev Addr (J : Type) := Vec J B
noncomputable def weight (v : Addr J) : Clock := ∑ i, digit (v i)

omit [DecidableEq J] in
@[simp] theorem weight_zero : weight (0 : Addr J)=0 := by simp [weight, digit]
omit [Fintype J] [DecidableEq J] in
@[simp] theorem add_self (v : Addr J) : v+v=0 := funext fun t => double (v t)
end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Scalar
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Walsh
open Finset
structure Quarter (R : Type) [CommRing R] where
  i : R
  half : R
  ii : i*i = -1
  two : half+half = 1
namespace Quarter
variable {R : Type} [CommRing R] (c : Quarter R)
theorem twice'' : 2*c.half=1 := by rw [two_mul,c.two]

noncomputable def ph (j : Clock) : R := if j=0 then 1 else if j=1 then c.i else if j=2 then -1 else -c.i

theorem four (j : Clock) : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by revert j; decide
theorem of_add (a b : Clock) : c.ph (a+b) = c.ph a * c.ph b := by
  rcases four a with ea|ea|ea|ea
  all_goals rcases four b with eb|eb|eb|eb
  all_goals
    rw [ea,eb]
    simp (config := {decide:=true}) [ph,c.ii]
@[simp] theorem null : c.ph 0 = 1 := rfl
@[simp] theorem bright : c.ph 1 = c.i := rfl

noncomputable def raySign (x : B) : R := if x=0 then 1 else -1
@[simp] theorem sing : raySign (R:=R) 1 = -1 := by simp [raySign, show (1:B)≠0 by decide]
@[simp] theorem fine : raySign (R:=R) 0 = 1 := ite_eq_left rfl

noncomputable def glaze (invert : Bool) :=
  c.half * (1 + (if invert then -c.i else c.i))
noncomputable def streak (invert : Bool) :=
  c.half * (1 - (if invert then -c.i else c.i))

end Quarter
end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Butter
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm' _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm'' _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.orthog _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.pins _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Notch.pins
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

theorem duo (g : B → R) : ∑ i, g i = g 0 + g 1 := by
  -- univ B equality via decide
  change Finset.sum (univ : Finset B) g = _
  rw [show (univ : Finset B)={0,1} by decide, Finset.sum_insert (by decide),Finset.sum_singleton]

noncomputable def F : Mat B R := Matrix.of fun x y => if x*y=1 then -1 else 1
noncomputable def Fb := c.half • (F : Mat B R)

theorem collapse : F * Fb c = 1 := by
  ext i j; rcases bit_value i with e|e <;> rcases bit_value j with h|h <;> subst i <;> subst j
  all_goals
    simp (config := {decide:=true}) [F,Fb,Matrix.mul_apply, duo, c.two]
  exact c.twice''

theorem settle : Fb c * F = 1 := mul_eq_one_comm.mp (collapse c)

end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Spectrum
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm' _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm'' _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.orthog _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.pins _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Notch.pins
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
noncomputable abbrev Field (J R : Type) := Mat (Addr J) R
noncomputable def WalshM : Field J R := mat (fun _ => F)
noncomputable def WalshI : Field J R := mat (fun _ => Fb c)
noncomputable def through (d : Addr J → R) : Field J R := WalshM * Matrix.diagonal d * WalshI c
noncomputable def oscillate (g : Addr J → Clock) : Field J R := through c (c.ph ∘ g)
theorem Wi : (WalshI (J:=J) c) * WalshM = 1 := by
  rw [WalshI, WalshM, multiply]; simpa [settle] using Tensor.unit (I:=J) (J:=B) (R:=R)
theorem WM : WalshM * WalshI (J:=J) c = 1 := by
  rw [WalshI,WalshM,multiply]; simpa [collapse] using Tensor.unit (I:=J) (J:=B) (R:=R)

@[simp] theorem common (x : R) : through c (fun _ : Addr J => x) = x • 1 := by
  have d : Matrix.diagonal (fun _ : Addr J => x) = x • 1 := by
    ext i j; by_cases e : i=j <;> simp [e]
  rw [through,d, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, WM c]

theorem through_mul (d e : Addr J → R) :
    through c d * through c e = through c (d*e) := by
  unfold through
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc (WalshM * diagonal d) (WalshI c), Wi c, Matrix.mul_one,
    Matrix.mul_assoc WalshM (Matrix.diagonal d) (Matrix.diagonal e), Matrix.diagonal_mul_diagonal]
  rfl

@[simp] theorem osc_zero : oscillate c (0 : Addr J → Clock) = 1 := by
  have t : c.ph ∘ (0 : Addr J → Clock) = fun _ => (1:R) := by ext; simp
  rw [oscillate,t,common,one_smul]
theorem osc_add (d e : Addr J → Clock) :
    oscillate c d * oscillate c e = oscillate c (d+e) := by
  unfold oscillate; rw [through_mul]
  congr 1; funext; simp [c.of_add]
theorem between (d e : Addr J → Clock) :
    oscillate c d * oscillate c (-e) = oscillate c (d-e) := by rw [osc_add, sub_eq_add_neg]

noncomputable def shade (v : Addr J) : Field J R := Matrix.of fun x y => if y=x+v then 1 else 0

noncomputable def kernel (inverted : Bool) (v : Addr J) : Field J R :=
  c.glaze inverted • 1 + c.streak inverted • shade v
@[simp] theorem kernel_at (inv : Bool) (v : Addr J) (f : Vec (Addr J) R) (x) :
    (kernel c inv v *ᵥ f) x = c.glaze inv * f x + c.streak inv * f (x+v) := by
  rw [kernel, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
  simp [shade,mulVec,dotProduct,Pi.smul_apply,smul_eq_mul]

end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dusk_Trail
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Dusk
open Code Bits Net.Walsh
theorem noon (k : ℕ) :
    (2 : day k)^(k+1)=1 := by
  rw [show (2:day k)=((2:ℕ):day k) from rfl,← Nat.cast_pow,← period_s k,Nat.cast_add,ZMod.natCast_self,
    Nat.cast_one,zero_add]

noncomputable def bend (k : ℕ) := (2:day k)^k
theorem bend_r (k : ℕ) : bend k + bend k=1 := by rw [← mul_two,bend, ← pow_succ,noon]

theorem bends (k b : ℕ) (h : b≤k+1) :
    bend k^b = 2^((k+1)-b) := by
  -- 2^b multiply invertibly
  have t : k+1-b+b=k+1 := Nat.sub_add_cancel h
  have z : bend k*2=1 := by rw [mul_two,bend_r]
  calc
    bend k^b = bend k^b * (2:day k)^(k+1) := by rw [noon,mul_one]
    _ = (bend k*2)^b * 2^(k+1-b) := by
      conv_lhs => arg 2; rw [← t,pow_add]
      rw [mul_pow]; ring
    _ = _ := by rw [z,one_pow,one_mul]

noncomputable def turn (x : Tally × Word) :=
  let y := cutLists x
  y.2++y.1
theorem easy_turn : Easy turn := by
  unfold turn; fun_prop

/-- rotate little-endian words, never need a wrap normalization because
canonical payload excludes all ones. Proof via one normalization nonetheless. -/
noncomputable def wind (x : Tally × Word) := plan (ruler x.2,turn x)
theorem wind_easy : Easy wind := by
  exact ((Easy.ruler Easy.snd).pair easy_turn).compose planned

theorem windy (w : Tally) {k} (e : w.length≤k+1) (x : day k) :
    wind (w,trip x)=trip (bend k^w.length * x) := by
  let B := w.length
  let L := (trip x).take B
  let H := (trip x).drop B
  have q : L++H=trip x := List.take_append_drop B (trip x)
  have n : L.length=B := by simp [L,B,e]
  have m : H.length=k+1-B := by simp [H]
  have b : turn (w,trip x)=H++L := rfl
  have t : (ruler (trip x)).length=k+1 := by simp
  have h₁ : B+(k+1-B)=k+1 := by change B≤k+1 at e; omega
  have h : (H++L).length=k+1 := by rw [List.length_append,n,m,Nat.add_comm,h₁]
  unfold wind
  rw [plan_lt (k:=k) t]
  · congr
    rw [b,Bits.value_append,m,bends k _ e]
    have d : x=((Bits.value L+2^B*Bits.value H:ℕ):day k) := by
      rw [← n,← Bits.value_append L H] -- length n mismatch
      rw [q,trips,ZMod.natCast_val,ZMod.cast_id]
    rw [d]
    push_cast
    change _ = (2:day k)^((k+1)-B)*(_+_)
    rw [mul_add,← mul_assoc,← pow_add, add_comm _ B, h₁,noon,one_mul,add_comm]
  rw [b]
  have a := Bits.value_lt (H++L)
  rw [h] at a
  have := certain k; have := period_s k
  omega

noncomputable abbrev Grain k := QuadraticAlgebra (day k) (-1) 0
noncomputable abbrev Pair := Word × Word
noncomputable def mark {k} (x : Grain k) : Pair := (trip x.re,trip x.im)

noncomputable def gaunt (k : ℕ) : Quarter (Grain k) where
  i := ⟨0,1⟩
  half := ⟨bend k,0⟩
  ii := by
    ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  two := by
    ext <;> simp [bend_r,QuadraticAlgebra.im_one,QuadraticAlgebra.re_one]

variable (k : ℕ)
noncomputable def gather (x : Pair × Pair) : Pair :=
  (mug (x.1.1,x.2.1),mug (x.1.2,x.2.2))
noncomputable def lower (x : Pair) : Pair := (shade x.1,shade x.2)
noncomputable def lunar (x : Pair) : Pair := (shade x.2,x.1)
noncomputable def moon (x : Tally × Pair) : Pair := (wind (x.1,x.2.1),wind (x.1,x.2.2))
@[fun_prop] theorem gather_easy : Easy gather := by
  have z := mug_easy
  unfold gather; fun_prop
@[fun_prop] theorem lower_easy : Easy lower := by have z := shade_easy; unfold lower; fun_prop
@[fun_prop] theorem lunar_easy : Easy lunar := by have z := shade_easy; unfold lunar; fun_prop
@[fun_prop] theorem moon_easy : Easy moon := by have z := wind_easy; unfold moon; fun_prop

@[simp] theorem meet (x y : Grain k) : gather (mark x,mark y)=mark (x+y) := Prod.ext (mugged ..) (mugged ..)
@[simp] theorem lowered (x : Grain k) : lower (mark x)=mark (-x) := Prod.ext (shaded ..) (shaded ..)
theorem lunatic (x : Grain k) : lunar (mark x)=mark ((gaunt k).i*x) := by
  unfold lunar mark; rw [shaded]
  congr 1 <;> simp [gaunt]
theorem way (a) : (gaunt k).half^a=(⟨bend k^a,0⟩ : Grain k) := by
  induction a with
  | zero => ext <;> simp [QuadraticAlgebra.im_one,QuadraticAlgebra.re_one]
  | succ a ih =>
    rw [pow_succ, ih]
    ext <;> simp [gaunt,pow_succ]
theorem moonlit (x : Grain k) (w : Tally) (h : w.length≤k+1) :
    moon (w,mark x)=mark ((gaunt k).half^w.length*x) := by
  unfold moon mark; dsimp only; rw [windy w h, windy w h,way]
  congr 1 <;> simp

noncomputable def half (x : Pair) := moon ([()],x)
@[fun_prop] theorem half_easy : Easy half :=
  ((Easy.const [()]).pair easy_id).compose moon_easy
@[simp] theorem halve (x : Grain k) : half (mark x)=mark ((gaunt k).half*x) := by
  simpa [half] using moonlit k x [()] (by simp)

-- needed sign masks only {-1, +1, i, 0, -i, ±b}
noncomputable def lunarPhase (j : Clock) : Pair → Pair :=
  if j=0 then id else if j=1 then lunar else if j=2 then lower else lower ∘ lunar
@[fun_prop] theorem phase_easy (j : Clock) : Easy (lunarPhase j) := by
  unfold lunarPhase
  split; exact easy_id
  split; exact lunar_easy
  split; exact lower_easy
  exact lunar_easy.compose lower_easy

-- glaze/streak
noncomputable def join_ (s : Bool) (x : Pair) :=
  let y := lunar x
  half (gather (x,bif s then lower y else y))
@[fun_prop] theorem join_easy (s : Bool) : Easy (join_ s) := by
  unfold join_
  cases s <;> simp only [Bool.cond_true,Bool.cond_false] <;> fun_prop
@[simp] theorem joined (s : Bool) (x : Grain k) :
    join_ s (mark x)=mark ((gaunt k).glaze s*x) := by
  cases s <;> simp [join_,lunatic,Quarter.glaze,mul_add,add_mul,mul_assoc]

end Dusk

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Pleat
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
variable {X J : Type} (s : Series X)

-- reopen private via note? use Series.explore with index? Eq:
noncomputable def sealZero : Adopt (Track s 0) Series.one :=
  (Adopt.turn _ _).back

noncomputable def jack {m n} (e : m=n) : Adopt (Track s m) (Track s n) :=
  e ▸ Adopt.same _

noncomputable def spire (n : ℕ) : (m : ℕ) →
    Adopt ((Track s m).cart (Track s n)) (Track s (m+n))
| 0 =>
  ((sealZero s).split (Adopt.same _)).thenDo
    ((Adopt.omitL (Track s n)).thenDo (jack s (Nat.zero_add n).symm))
| m+1 =>
  (((step s m).split (Adopt.same _)).thenDo
    ((Adopt.rotate _ _ _).thenDo ((Adopt.same s).split (spire n m)))).thenDo
    ((step s (m+n)).back.thenDo (jack s (by omega)))

variable {m n : ℕ}

noncomputable def sheet (n : ℕ) : (m : ℕ) →
    Adopt (Track (Track s n) m) (Track s (m*n))
| 0 =>
  (sealZero _).thenDo ((sealZero _).back.thenDo (jack s (Nat.zero_mul n).symm))
| m+1 => ((step _ _).thenDo ((Adopt.same (Track s n)).split (sheet n m))).thenDo
    ((spire s (m*n) n).thenDo (jack s (by ring)))

end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Offset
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
noncomputable def toll (s : Raw 2) := s.reverse.headD 0
theorem facile_toll : Easy toll := by
  have e : Easy (fun x : Raw 2 => x.headD 0) := by
    -- defeq listCase maybe
    have h := Easy.listCase (X:=Fin 2) (0:Fin 2) Easy.fst
    suffices hh : (fun x : Raw 2 => x.headD 0) = (fun x => List.casesOn (motive:=fun _=>Fin 2) x 0 fun u _ => u) from hh ▸ h
    funext x; cases x <;> rfl
  exact Easy.reverse.compose e

noncomputable def empty_ (l : Raw 2) : Raw 2 := fill 0 (ruler l)
@[simp] theorem empty_len (l : Raw 2) : (empty_ l).length=l.length := by simp [empty_,fill_eq]
@[simp] theorem empty_rev (l : Raw 2) : (empty_ l).reverse=empty_ l := by simp [empty_,fill_eq]
@[simp] theorem empty_val (l : Raw 2) : code (empty_ l)=0 := by
  suffices e : ∀ n, code (List.replicate n (0:Fin 2))=0 by simp [empty_,fill_eq,e]
  intro n; induction n with
  | zero => simp [code]
  | succ n ih => simp [code,List.replicate_succ,ih]

end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Rank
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
noncomputable abbrev Dome := Pin P × K × Pin G × K × Pin R × K × Pin S
variable {K}
noncomputable abbrev layouts (k : Series K) :=
  (layout P).cart (k.cart ((layout G).cart (k.cart ((layout R).cart
    (k.cart (layout S))))))

variable {P G R S}
noncomputable abbrev peek (x : Dome P G R S K) : Triple K :=
  (x.2.1,x.2.2.2.1,x.2.2.2.2.2.1)
noncomputable abbrev wipe (x : Dome P G R S K) (y : Triple K) : Dome P G R S K :=
  (x.1,y.1,x.2.2.1,y.2.1,x.2.2.2.2.1,y.2.2,x.2.2.2.2.2.2)

inductive Pos
| sun | noon | moon
deriving DecidableEq
open Pos

noncomputable def note (a : Triple K) : Pos→K
| sun => a.1
| noon => a.2.1
| moon => a.2.2
noncomputable def mark (f : Pos→K) : Triple K := (f sun, f noon, f moon)

@[simp] theorem noted (f : Pos→K) : note (mark f)=f := by ext (i:Pos) : 1; cases i <;> rfl
@[simp] theorem marked (f : Triple K) : mark (note f)=f := rfl
-- perm: α ≃ α, given n : logical positions ≃ physical so convert physical to logical by note∘n
noncomputable def arrange (u : Pos ≃ Pos) : Triple K ≃ Triple K where
  toFun x := mark (note x ∘ u)
  invFun x := mark (note x ∘ u.symm)
  left_inv x := by dsimp only; rw [noted]; simp [Function.comp_def]
  right_inv x := by dsimp only; rw [noted]; simp [Function.comp_def]
@[simp] theorem arrange_symm (n : Pos≃Pos) : ((arrange n).symm : Triple K ≃ Triple K)=arrange n.symm := rfl
@[simp] theorem closed (n m : Pos ≃ Pos) :
    ((arrange n).trans (arrange m) : Triple K ≃ Triple K)=arrange (m.trans n) := by
  apply Equiv.ext; intro x
  change mark (note (mark _) ∘ _) = _
  rw [noted]; rfl

noncomputable def agent (q : Pos≃Pos) (p : Equiv.Perm (Triple K)) :=
  ((arrange q).trans p).trans (arrange q).symm
@[simp] theorem agent_con (q : Pos≃Pos) (p r : Equiv.Perm (Triple K)) :
    (agent q p).trans (agent q r)=agent q (p.trans r) := by
  ext x : 1
  simp only [agent,Equiv.trans_apply,Equiv.apply_symm_apply]

end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Badger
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
noncomputable def capslot (H L i) :
    Slot (lineQ H L i) [] (line 2 (cap i H L)) [] :=
  (Slot.sole _).arrive (package H L i)
@[simp] theorem readcap (x : Queue H L i) :
    (capslot H L i).read x = (package H L i).cast x := rfl
@[simp] theorem altercap (x : Queue H L i) (y) :
    (capslot H L i).alter x y=(package H L i).cast.symm y := rfl

open Pos
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Fore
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
noncomputable abbrev fore (P G R : Tape) (Q : Type) := Pin P × Q × Pin G × Q × Pin R
noncomputable abbrev foreOrder (P G R : Tape) {Q : Type} (s : Series Q) :=
  (layout P).cart (s.cart ((layout G).cart (s.cart (layout R))))
noncomputable def fors (v : Dome P G R S A) : fore P G R A :=
  (v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1)
noncomputable def joinD {A : Type} (q : Series A) (P G R S : Tape) :
    Adopt (layouts P G R S q) ((foreOrder P G R q).cart (q.cart (layout S))) :=
  let t := layout P; let v := layout G; let g := layout R
  let h := q.cart (layout S)
  let e := (Adopt.rotate q g h).back
  let z := ((Adopt.same v).split e).thenDo (Adopt.rotate v (q.cart g) h).back
  let d := ((Adopt.same q).split z).thenDo (Adopt.rotate q (v.cart (q.cart g)) h).back
  ((Adopt.same _).split d).thenDo (Adopt.rotate t _ h).back
@[simp] theorem join_to (q : Series A) (v : Dome P G R S A) :
    (joinD q P G R S).cast v=(fors v,v.2.2.2.2.2) := rfl
@[simp] theorem join_back (q : Series A) (v : fore P G R A) (t : A) (s : Pin S) :
    (joinD q P G R S).cast.symm (v,t,s)=(v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2,t,s) := rfl

end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Light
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
noncomputable def allThree {K A : Type} (f : K→A) (x : Triple K) := (f x.1,f x.2.1,f x.2.2)
@[simp] theorem under {K A : Type} (v : Triple K) (f : K→A) (x : Pos) :
    note (allThree f v) x = f (note v x) := by cases x <;> rfl
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Column
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Strip Code Loom Adic Port Dims Strip.Optic

-- transfer packet from actual layout
variable {h j n : ℕ}
noncomputable def bind (x y : Chunk h j) : Chunk h j :=
  ((y.1.1,other y.1.2 x.1.2),y.2)
@[simp] theorem retains (x y : Chunk h j) : bind x (bind x y)=y := by simp [bind]
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Kernel
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Dusk.halve _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen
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
-- address column interface; as fixed number m basis coordinates and f columns, K spectator
noncomputable abbrev Batch (N J : Type) := N → Addr J
noncomputable abbrev Layout (O N J K : Type) := Lens O (Batch N J) K
noncomputable abbrev broadcast (M : Mat (Addr J) R) : Mat (Batch N J) R :=
  mat (fun _ : N => M)
variable (l : Layout O N J K)
noncomputable def pipe (M : Mat (Addr J) R) := operate l (broadcast M)
theorem pipe_mul (M S : Mat (Addr J) R) (x : O→R) :
    pipe l M (pipe l S x) = pipe l (M*S) x := by
  rw [pipe,pipe,dot,broadcast,broadcast,multiply]
  rfl
@[simp] theorem pipe_one : pipe l (1 : Mat (Addr J) R) = id := by
  rw [pipe,broadcast,Net.Tensor.unit, Optic.one]

theorem input_scale (M : Mat (Addr J) R) (x : O→R) (r : R) :
    pipe l M (r • x) = r • pipe l M x := by
  funext i
  unfold pipe operate everywhere beamAll attach fiber
  -- change fibers
  let k := (l i).2
  let y := fun t => x (l.symm (t,k))
  change (broadcast M *ᵥ (r • y)) (l i).1 = (r • (broadcast M *ᵥ y)) (l i).1
  rw [Matrix.mulVec_smul]

theorem input_add (M : Mat (Addr J) R) (x y : O → R) :
    pipe l M (x+y) = pipe l M x + pipe l M y := by
  funext i
  let f := fun (x : O→R) => fun t => x (l.symm (t,(l i).2))
  change (broadcast M *ᵥ (f x + f y)) (l i).1 =
    (broadcast M *ᵥ f x + broadcast M *ᵥ f y) (l i).1
  rw [Matrix.mulVec_add]

variable {G : Type} (q : G → Addr J → Clock) (c : Quarter R)

noncomputable def codec : Hop.Frames G O R where
  act m := {
    toFun := pipe l (oscillate c (q m))
    invFun := pipe l (oscillate c (-q m))
    left_inv := fun w => by rw [pipe_mul, osc_add,neg_add_cancel,osc_zero, pipe_one]; rfl
    right_inv := fun w => by rw [pipe_mul, osc_add,add_neg_cancel,osc_zero,pipe_one]; rfl }
  add _ := input_add l _
  scale _ r f := input_scale l _ f r

@[simp] theorem advance (a b : G) (x : O→R) :
    (codec l q c).act b (((codec l q c).act a).symm x) =
      pipe l (oscillate c (q b - q a)) x := by
  exact (pipe_mul ..).trans (by rw [Net.Walsh.between ..])

end Optic

end Strip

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
-- spectral implementation on stripes indexed by fixed shape
noncomputable abbrev Base (P T : Tape) (I : Type) := Pin P × I × Pin T
noncomputable abbrev order (P T : Tape) (s : Series I) : Series (Base P T I) := Loom.Board P s T
noncomputable abbrev Screen (h g : ℕ) (I : Type) := I → Chunk h g
noncomputable abbrev plain (p b : Tape) (h g n : ℕ) := order p b (Track (chunks h g) n)

end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Contact
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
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
noncomputable instance instCodecClock : Codec Clock := inferInstanceAs (Codec (Fin 4))
noncomputable instance instFiniteStateClock : FiniteState Clock := inferInstanceAs (FiniteState (Fin 4))

noncomputable def count4 (s : List Clock) : Clock := s.sum

theorem easy_count : Easy count4 := by
  let t := fun (i j : Clock) => (j+i, ([]:List Unit))
  have h := Easy.machine (step:=t) (easy_id (X:=List Clock) |>.pair (Easy.const 0))
  have m (s : List Clock) (j : Clock) : (machine t (s,j)).2=j+count4 s := by
    induction s generalizing j with
    | nil => rw [machine_nil]; simp [count4]
    | cons a s ih =>
      rw [machine_cons]
      obtain ⟨u,k,e⟩ : ∃ u k,machine t (s,j+a)=(u,k) := ⟨_,_,rfl⟩
      specialize ih (j+a); rw [e] at ih
      simp [t,e,count4,add_assoc] at * --?
      exact ih
  simpa only [m,zero_add] using h.sndCompose

noncomputable def time (v : Tally) := count4 (fill (1:Clock) v)
@[fun_prop] theorem easy_time : Easy time :=
  (easy_fill _ easy_id).compose easy_count
@[simp] theorem timely (v : Tally) : time v=(v.length:Clock) := by
  induction v <;> simp_all [time,count4,fill,add_comm]

noncomputable abbrev readX (b : Walsh.B) : Clock := Walsh.digit b
noncomputable def panel (v : Script) : Clock :=
  count4 ((readX (toll v.1)) :: ((v.2.1.map toll).map (show Fin 2→Clock from readX)))
@[fun_prop] theorem easy_panel : Easy panel := by
  let q : Fin 2→Clock := readX
  have d := Easy.finite q
  have g := facile_toll
  apply Easy.compose _ easy_count
  exact (((Easy.fst.compose g).compose d).pair (((Easy.snd.compose Easy.fst).compose g.mapping).compose d.mapping)).compose Easy.cons

end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dusk_Nerve
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Dusk
open Code Bits Strip Loom
-- template from arbitrary values, can decode and expand in Easy (linear)
noncomputable abbrev Film := List Bead
noncomputable section
noncomputable def tie (x : Pair) : Film := (x.1++x.2).map notify.symm
noncomputable def tore (w : Pair) (x : Film) : Pair :=
  cutLists (ruler w.1,x.map notify)
@[fun_prop] theorem tie_easy : Easy tie := by
  have h := Easy.finite (show Bool→Bead from notify.symm)
  exact (show Easy (fun i : Pair => i.1++i.2) from by fun_prop).compose h.mapping
@[fun_prop] theorem tore_easy : Easy (fun i : Pair × Film => tore i.1 i.2) := by
  have h : Easy (fun l : Film => l.map notify) := (Easy.finite notify).mapping
  refine easy_cut ((Easy.ruler (Easy.fst (X:=Pair) (Y:=Film)).fstCompose).pair (Easy.snd.compose h))
noncomputable def spool (x : List Pair) : Film :=
  (x.map tie).flatten
noncomputable def storm (x : List Pair × Film) :=
  let s := (x.1.map (fun w => ruler (w.1++w.2)))
  let u := (Piecework.segment s x.2).1
  lock (fun p => tore p.1 p.2) ([],[]) [] (x.1,u)
@[fun_prop] theorem spool_easy : Easy spool :=
  tie_easy.mapping.compose Easy.flatten
@[fun_prop] theorem storm_easy : Easy storm := by
  have h : Easy (fun w : Pair => ruler (w.1++w.2)) := by fun_prop
  apply Easy.compose _ (easy_lock _ tore_easy _ [])
  exact Easy.fst.pair (((Easy.fst.compose h.mapping).pair Easy.snd).compose Piecework.easy |>.fstCompose)

end
end Dusk

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Rig
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Strip Dims Loom Packed
variable {O A X : Type} {P G R S D : Tape} {a : Series O} {x : Series X}
variable {b : Series A}

/-- compatibility for forming the flat subaddress in a row add -/
noncomputable abbrev Rig (a : Series O) (P G R S : Tape) (x : Series X) :=
  Adopt a (layouts P G R S x)
namespace Rig
variable (z : Rig a P G R S x)

noncomputable def why (i : O) := peek (z.cast i)
noncomputable def serve (i : O) (t : Triple X) := z.cast.symm (wipe (z.cast i) t)
@[simp] theorem set_r (i t) :
    z.cast (serve z i t) = wipe (z.cast i) t := by simp [serve]

@[simp] theorem carry (t : Adopt b a) i : why (t.thenDo z) i = why z (t.cast i) := rfl
@[simp] theorem shipped (t : Adopt b a) i k :
    serve (t.thenDo z) i k = t.cast.symm (serve z (t.cast i) k) := rfl
end Rig
open Rig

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
variable {r : Regime I}
  {Y : I→Q→Prop}
variable (p v : I→Tape) (h g e w : I→ℕ)
variable {S : I→ Type} (s : (i:I)→Series (S i)) (L : I→ℕ)
variable (hp : Told r p) (hv : Told r v)

noncomputable def safe (f K : ℕ) : Prop := (3*(f*K)+1)*(32*(f-1)) ≤ 2^K
theorem safe_r {f k K} (h : k≤f) (t : safe f K) : safe k K := by
  refine le_trans (b:=((3*(f*K)+1)*(32*(f-1)))) ?_ t
  gcongr

end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earth_Half
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Earth
open Code Strip Net Net.Walsh Dusk
noncomputable def logic (_ : Unit) (s : Fin 2) : Fin 2 × Tally :=
  if s=0 then (1,[]) else (0,[()])
noncomputable def orbit (l : Tally) := machine logic (l,0)
@[fun_prop] theorem easy_orbit : Easy orbit :=
  Easy.machine (easy_id.pair (Easy.const _))

noncomputable abbrev tabK := Clock × Fin 2 × Tally -- phase power mod4, odd, half count
noncomputable section -- Codec Clock
noncomputable def badge (l : Tally) : tabK :=
  let x := orbit l
  (Phase.time x.1,x.2,x.1)

theorem badge_easy : Easy badge := by
  exact ((easy_orbit.fstCompose.compose Phase.easy_time).pair (easy_orbit.sndCompose.pair easy_orbit.fstCompose))
noncomputable def turnK' (x : (Clock×Fin 2) × Dusk.Pair) : Dusk.Pair :=
  let s := x.1.2 != 0
  let y := if s then Dusk.join_ true x.2 else x.2
  Dusk.lunarPhase (-x.1.1) y
-- select via Task.finite_select (Phase.select_ private)
theorem finiteRule {A Y Z} [Codec A] [Codec Y] [Codec Z] [FiniteState A]
    (f : A→Y→Z) (h : ∀ a,Easy (f a)) : Easy (fun i : A×Y=> f i.1 i.2) := by
  apply Task.finite_select (W:=A×Y) Prod.fst
  intro a
  let K := {i : A × Y // i.1=a}
  have q := (h a).on (Prod.snd ∘ (Subtype.val : K → _))
  refine (q.mono (b':=fun i=> size i.val) (by rintro ⟨⟨x,y⟩,_⟩; simp; omega)).conform (by simp) (by simp) ?_
  rintro ⟨⟨x,y⟩,rfl⟩; rfl
theorem turn_easy : Easy turnK' := by
  apply finiteRule (fun i : Clock × Fin 2=> fun y => turnK' (i,y))
  intro a
  unfold turnK'
  dsimp only
  split
  · exact (join_easy _).compose (phase_easy (-a.1))
  exact phase_easy _
noncomputable def lift_run (v : tabK × Dusk.Pair) :=
  Dusk.moon (v.1.2.2,turnK' ((v.1.1,v.1.2.1),v.2))
@[fun_prop] theorem lift_easy : Easy lift_run := by
  have u := turn_easy; unfold lift_run; fun_prop

end
end Earth

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earth_Charge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Earth
open Code Strip Strip.Dims Strip.Optic Loom Adic Net Net.Tensor Net.Walsh Packed Phase
open Finset Matrix
variable {H K G N : ℕ} {J O U C R W : Type} [CommRing R]
variable [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U]
variable [Fintype C] [DecidableEq C] [Fintype O]
noncomputable section
noncomputable abbrev bitK (x : Block 2 K) (i : Fin K) : B := (most x)[i.val]'(by simp)
noncomputable def layBit (K : ℕ) : Block 2 K ≃ Addr (Fin K) :=
  Equiv.ofBijective bitK (Fintype.bijective_iff_injective_and_card _ |>.mpr
    ⟨fun x y e=> distinct _ _ (List.ext_getElem (by simp) (fun i hx hy=>congrFun (show bitK x=bitK y from e) ⟨i,by simpa using hx⟩)),
    by rw [Adic.count,Fintype.card_pi]; simp [B] ⟩)

noncomputable def letter (i : Fin K) : Adopt (chunks i.val (K-i.val-1)) (line 2 K) :=
  (chord ..).thenDo (castN 2 _ _ (by unfold width; have := i.isLt; omega))

-- compatibility lemma with range filtering
variable (M : Tensor.Mat B R) (t : U↪J)
noncomputable def patch (f : J→Bool) : Tensor.Mat (Addr J) R :=
  mat (fun i=> if f i then M else 1)

end
end Earth

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earth_Stamp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Earth
open Code Loom Strip Strip.Dims Net Net.Tensor Net.Walsh Phase Packed Dusk Adic
open Matrix Finset
noncomputable section
noncomputable def each {S T} (s : Series S) (t : Series T) (e : Adopt s t) :
    (n:ℕ) → Adopt (Track s n) (Track t n)
| 0 => (sealZero _).thenDo (sealZero _).back
| n+1 => ((Loom.step s n).thenDo (e.split (each s t e n))).thenDo
    (Loom.step t n).back
theorem per {A B} (s : Series A) (t : Series B) (e : Adopt s t)
    (n : ℕ) (x : Fin n → A) :
    (each s t e n).cast x=e.cast ∘ x := by
  induction n with
  | zero => ext i; exact i.elim0
  | succ n ih =>
    let a := Loom.join.symm x |>.2
    change Loom.join (_, (each s t e n).cast a)=_
    rw [ih]
    funext i
    refine Fin.cases ?_ (fun i=>?_) i
    · rfl
    exact Loom.tail_j .. -- target mismatch tail_j yields value fin tail defeq

variable {P V:Tape} {K N:ℕ}
noncomputable abbrev fieldK p v K n := Base p v (Fin n → Block 2 K)
noncomputable abbrev rangeK p v K n := Phase.order p v (Track (line 2 K) n)
noncomputable def connector (P V:Tape) (n) (j : Fin K) :
    Adopt (plain P V j.val (K-j.val-1) n)
      (rangeK P V K n) :=
  (Adopt.same _).split ((each _ _ (letter j) n).split (Adopt.same _))
@[simp] theorem contract (j : Fin K) (x : Base P V (Screen j.val (K-j.val-1) (Fin N))) :
    (connector P V N j).cast x = (x.1,(letter j).cast ∘ x.2.1,x.2.2) := by
  change (x.1,(each _ _ _ _).cast _,x.2.2)=_
  rw [per]

noncomputable abbrev Duo (N K : ℕ) := Fin N × Fin K
/-- row-major address bits -/
noncomputable def file (P V:Tape) (K n) : Lens (fieldK P V K n) (Addr (Duo n K)) (Pin P × Pin V) where
  toFun x := (fun i=> layBit K (x.2.1 i.1) i.2,x.1,x.2.2)
  invFun x := (x.2.1,(fun i=> (layBit K).symm (fun j=>x.1 (i,j))),x.2.2)
  left_inv x := by simp
  right_inv x := by simp

variable {R : Type} [CommRing R] (M : Tensor.Mat B R)
noncomputable def combos (X : Finset (Fin K)) := Strip.Optic.operate (file P V K N)
  (patch M (fun i=> decide (i.2 ∈ X)))

@[simp] theorem combos_nil :
    combos (K:=K) (P:=P) (V:=V) (N:=N) M ∅ = id := by
  simp [combos,patch,Tensor.unit, Strip.Optic.one]

@[simp] theorem combos_all :
    combos (K:=K) (P:=P) (V:=V) (N:=N) M Finset.univ =
    Strip.Optic.operate (file P V K N) (Tensor.mat (fun _=>M)) := by simp [combos,patch]
end
end Earth

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earth_Bolt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Earth
open Code Loom Strip Strip.Dims Strip.Optic Adic Net Net.Tensor Net.Walsh Phase Packed
open Matrix Finset
noncomputable section
-- binary mirror using canonical most bit order
noncomputable abbrev canon (K) := Track (Series.natural 2) K
noncomputable def bolt : (K : ℕ) → Adopt (canon K) (line 2 K)
| 0 => sealZero _
| K+1 =>
  ((Loom.step (Series.natural 2) K).thenDo ((Adopt.same _).split (bolt K))).thenDo
    (Adopt.turn _ (Dims.hinge ..))

variable {K n m : ℕ} {P T : Tape}
@[simp] theorem lightning (x : Net.Walsh.Addr (Fin K)) :
    layBit K ((bolt K).cast x)=x := by
  induction K with
  | zero => funext i; exact i.elim0
  | succ k ih =>
    funext i
    refine Fin.cases ?_ (fun i=> ?_) i
    · rfl
    change (most (@Adic.head 2 k (x 0) ((bolt k).cast (fun i : Fin k=>x i.succ))))[i.val+1]'(by rw [Adic.length]; have := i.isLt; omega) = _
    have hlen : (most ((bolt k).cast (fun i : Fin k => x i.succ))).length = k := Adic.length _
    have hl : (x 0 :: most ((bolt k).cast (fun i : Fin k => x i.succ))).length = k+1 := by
      exact congrArg Nat.succ hlen
    change (x 0 :: most ((bolt k).cast (fun i:Fin k=>x i.succ)))[i.val+1]'(by rw [hl]; omega) = _
    have e := congrFun (ih (fun i : Fin k=>x i.succ)) i
    exact e
noncomputable def equate {A B:Type} {a : Series A} {b : Series B} (e:Adopt a b) :
    (n:ℕ)→Adopt (Track a n) (Track b n)
| 0 => (sealZero _).thenDo (sealZero _).back
| m+1=> ((Loom.step _ _).thenDo (e.split (equate e m))).thenDo (Loom.step _ _).back
noncomputable def atoms (m k : ℕ) :
    Adopt (Track (line 2 k) m) (line 2 (m*k)) :=
  (equate (bolt k).back m).thenDo ((sheet (Series.natural 2) k m).thenDo (bolt _))

-- correspondence of Mat opera
variable {O J C R Z : Type} [CommRing R] [Fintype O] [Fintype C]
variable [DecidableEq O] [DecidableEq C]
variable (M : Tensor.Mat B R)

noncomputable abbrev comfort (P T:Tape) (N : ℕ) := Phase.order P T (line 2 N)

end
end Earth

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Axon_Count
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Axon
open Code Adic Packed Net Net.Walsh Strip.Dims Earth IntegerMultiplication.Fourier Loom
open Finset Matrix
variable {k : ℕ}
noncomputable abbrev Face (k:ℕ) := Walsh.Addr (Fin k)
noncomputable abbrev alpha (x:Face k) : List (Fin 2) := List.ofFn (fun i : Fin k => (x i : Fin 2))
theorem alpha_length (x : Face k) : (alpha x).length = k := List.length_ofFn
theorem alpha_getElem (x : Face k) (i : Fin k) :
    (alpha x)[i.val]'(by rw [alpha_length]; exact i.isLt) = x i := by
  have hh : i.val < (alpha x).length := by rw [alpha_length]; exact i.isLt
  unfold alpha
  exact List.getElem_ofFn hh
noncomputable abbrev bold (x:Face k) := Adic.code (alpha x).reverse
theorem shadow (x : Block 2 k) : alpha (layBit k x)=most x := by
  apply List.ext_getElem ((alpha_length _).trans (Adic.length x).symm)
  intro i hi hi'
  have hik : i < k := by rw [alpha_length] at hi; exact hi
  rw [show (alpha (layBit k x))[i] = (layBit k x) ⟨i,hik⟩ from alpha_getElem _ ⟨i,hik⟩]
  rfl
theorem bright (x : Block 2 k) : bold (layBit k x)=number x := by simp [bold,shadow,number,least]

theorem vellum (x : Face k) : bold x < 2^k := by
  simpa only [bold, List.length_reverse, alpha_length] using Adic.limit (alpha x).reverse
noncomputable def localV (x : Face k) : Spot (2^k) := ⟨bold x,vellum x⟩
theorem unique : Function.Bijective (localV (k:=k)) := by
  apply (Fintype.bijective_iff_injective_and_card ..).mpr
  constructor
  · intro a b t
    obtain ⟨a,rfl⟩ := (layBit k).surjective a
    obtain ⟨b,rfl⟩ := (layBit k).surjective b
    have e := congrArg Fin.val t
    change bold (layBit k a) = bold (layBit k b) at e
    rw [bright,bright] at e
    rw [Adic.number_inj _ _ e]
  simp only [Face,Walsh.Addr,Net.Tensor.Vec, Fintype.card_fun,Fintype.card_fin,B, Spot,ZMod.card]

noncomputable def localE (k) := Equiv.ofBijective (localV (k:=k)) unique
end Axon

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Static
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code.Task
variable {X Y U : Type*}

/-- Finite interpolation allowed where both query and reply have bounded size.
Only applies on the promised ghost domain. `he` states that the answer is determined
by the actual input. All constants/tables are independent of U data. -/
theorem restricted (t : U → ℕ) (q w : U → Tree) (k m : ℕ)
    (h : ∀ i, (q i).count ≤ k) (g : ∀ i, (w i).count ≤ m)
    (he : ∀ i j, q i=q j → w i=w j) : Task t q w := by
  classical
  let c (v : Tree) := if hl : ∃ i, q i=v then Task.prepare 0 (w hl.choose) else Prog.pass
  have hm (i : U) : c (q i)=Task.prepare 0 (w i) := by
    unfold c
    split
    · next e => exact congrArg _ (he _ i e.choose_spec)
    · next e => simp_all
  exact ⟨parse k 0 c,5*m+4*k,fun i env r =>
    (fits_parse _ _ _ _ _ _ _ _ (by rw [hm]; exact fits_prepare 0 (w i) _ _) (h i)).mono (by
      have e₁ := h i
      have e₂ := g i
      rw [Nat.mul_add,Nat.mul_one]
      omega)⟩

/-- Query (forest l, p), branch on whether l is empty using constant overhead. -/
theorem byForest (f : X → Tree) {l : U → List X} {p v : U → Tree} {t : U → ℕ}
    (a : Task (fun i : {i // l i=[]} => t i.val) (fun i => p i.val) (fun i => v i.val))
    (b : Task (fun i : {i // l i≠[]} => t i.val)
      (fun i => .fork (forest f (l i.val)) (p i.val)) (fun i => v i.val)) :
    Task t (fun i => .fork (forest f (l i)) (p i)) v := by
  obtain ⟨c,C,hc⟩ := a
  obtain ⟨d,D,hd⟩ := b
  refine ⟨splitRoot 0 (fun _ => .pass)
    (splitRoot 0 (fun _ => c) (.join (pack 0) (.join (pack 0) d))),
    C+D+20, fun i env r => ?_⟩
  cases e : l i with
  | nil =>
    have h := hc ⟨i,e⟩ env r
    beta_reduce
    rw [e]
    refine (fits_pair (fits_bit (c := fun _ => c) (b:=false) h)).mono ?_
    simp only [Nat.add_mul]
    omega
  | cons x y =>
    have h := hd ⟨i,by simp [e]⟩ env r
    simp only [e] at *
    refine (fits_pair (fits_pair ((fits_pack (f x) (forest f y) (pile 0 (p i) r) _ _).join ((fits_pack _ _ _ _ _).join h)))).mono ?_
    simp only [Nat.add_mul]
    omega
end Code.Task

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Toom_Model
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Toom
open Finset Matrix
variable {n K : ℕ}

section Table
-- Natural evaluation and scaling.
noncomputable def weigh (x : ℕ) (q : Fin n → ℕ) : ℕ :=
  ∑ i, q i*x^i.val

noncomputable def V (n : ℕ) := vandermonde (fun i : Fin n => (↑i.val : ℤ))
noncomputable def pivot (n : ℕ) := (V n).det
noncomputable def numer (n : ℕ) := (V n).adjugate

theorem pivot_good : 0<pivot n := by
  rw [pivot,V,det_vandermonde]
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j h
  apply sub_pos.mpr
  have e : i<j := mem_Ioi.mp h
  exact_mod_cast (show i.val<j.val from e)

noncomputable def denom (n : ℕ) := (pivot n).toNat
theorem denom_cast : ((denom n:ℕ):ℤ)= pivot n :=
  Int.toNat_of_nonneg pivot_good.le
theorem denom_pos : 0<denom n := by have := pivot_good (n:=n); unfold denom; omega

theorem numer_good (i j : Fin n) :
    ∑ k : Fin n, numer n i k*((k.val:ℤ)^j.val) =
      if i=j then (denom n : ℤ) else 0 := by
  have he := adjugate_mul (V n)
  have h := congrArg (fun x : Matrix (Fin n) (Fin n) ℤ => x i j) he
  simpa [mul_apply,V,numer,one_apply,denom_cast,mul_ite,pivot] using h

theorem weigh_expand (f g : Fin K → ℕ) (x : ℕ) :
    ((weigh x f * weigh x g : ℕ) : ℤ) =
      ∑ i : Fin K, ∑ j : Fin K, (f i:ℤ) * g j * (x:ℤ)^(i.val+j.val) := by
  unfold weigh
  push_cast
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  congr 1
  funext i
  congr 1
  funext j
  rw [pow_add]; ring

/-- Integral Toom reconstruction identity: positional output, still over integers.
Use 2*K samples (one extra). -/
theorem recover (f g : Fin K → ℕ) (x : ℕ) :
    ∑ i : Fin (2*K), ∑ k : Fin (2*K),
      numer (2*K) i k*(x:ℤ)^i.val * (weigh k.val f:ℤ)*(weigh k.val g:ℤ)
    = (denom (2*K):ℤ) * weigh x f * weigh x g := by
  have hsum (j l : Fin K) :
      ∑ i : Fin (2*K), ∑ k : Fin (2*K),
        numer (2*K) i k*(x:ℤ)^i.val *
        ((f j:ℤ)*g l*(k.val:ℤ)^(j.val+l.val)) =
        (denom (2*K):ℤ)*((f j:ℤ)*g l*(x:ℤ)^(j.val+l.val)) := by
    let b : Fin (2*K) := ⟨j.val+l.val,by omega⟩
    have h (i : Fin (2*K)) : ∑ k : Fin (2*K),
        numer (2*K) i k*(x:ℤ)^i.val *((f j:ℤ)*g l*(k.val:ℤ)^(j.val+l.val)) =
        (if i=b then (denom (2*K):ℤ) else 0) * ((x:ℤ)^i.val * f j * g l) := by
      rw [← numer_good i b,sum_mul]
      apply sum_congr rfl
      intro k _
      change _=numer (2*K) i k*(k.val:ℤ)^(j.val+l.val)*_
      ring
    simp only [h,ite_mul,zero_mul, sum_ite_eq',mem_univ,ite_true, if_true]
    change (denom (2*K):ℤ)*((x:ℤ)^(j.val+l.val)*f j*g l)=_
    ring
  simp_rw [mul_assoc (numer .. * (x:ℤ)^_) _ _, mul_assoc (↑(denom ..) : ℤ)]
  simp_rw [← Nat.cast_mul (weigh _ f),weigh_expand,mul_sum]
  calc
    _ = ∑ j : Fin K, ∑ l : Fin K, ∑ i : Fin (2*K), ∑ k : Fin (2*K),
        numer (2*K) i k*(x:ℤ)^i.val *
        ((f j:ℤ)*g l*(k.val:ℤ)^(j.val+l.val)) := by
          -- reorder
          conv_lhs =>
            arg 2; ext i
            rw [sum_comm]
            arg 2; ext j
            rw [sum_comm]
          rw [sum_comm]
          exact sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by simp_rw [hsum]

-- Split positive and negative sums before exact division.
noncomputable def positive (z : ℤ) := z.toNat
noncomputable def negative (z : ℤ) := (-z).toNat
noncomputable def combine (c : ℤ → ℕ) (n x : ℕ) (r : Fin n → ℕ) :=
  ∑ i, ∑ k, c (numer n i k)*x^i.val *r k

theorem recover_sub (f g : Fin K → ℕ) (x : ℕ) :
    let n := 2*K
    let r (i : Fin n) := weigh i.val f * weigh i.val g
    combine positive n x r =
      (denom n)*weigh x f * weigh x g + combine negative n x r := by
  dsimp only
  let n := 2*K
  let r (i : Fin n) := weigh i.val f * weigh i.val g
  suffices h : ((combine positive n x r : ℕ):ℤ) - (combine negative n x r:ℕ) =
    (((denom n)*weigh x f*weigh x g:ℕ):ℤ) by
    change combine positive n x r = denom n * weigh x f * weigh x g + combine negative n x r
    omega
  have h := recover f g x
  unfold combine
  push_cast
  rw [← h, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  dsimp only [r]
  push_cast
  have ha (z : ℤ) : z = (positive z:ℤ)-(negative z:ℤ) := by unfold positive negative; omega
  change _=_
  conv_rhs => rw [ha (numer (2*K) i j)]
  unfold n
  ring

end Table
end Toom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Toom_Evaluate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Toom
open Code Bits Finset
variable {K : ℕ}

/-- Counting ticks for the call width. `K` fixed in the machine. Extra K-1 ticks yield
the ceiling division needed. -/
noncomputable def tick (_ : Unit) (j : Fin K) : Fin K × List Unit :=
  if h : j.val+1<K then (⟨j.val+1,h⟩,[]) else (⟨0, by have := j.isLt; omega⟩,[()])

theorem tick_bounds (x : Tally) (j : Fin K) :
    x.length + j.val = ((machine tick (x,j)).1.length * K + (machine tick (x,j)).2.val) := by
  induction x generalizing j with
  | nil => simp [machine_nil]
  | cons a l ih =>
    rw [machine_cons,tick]
    split_ifs with hk
    ·
      obtain ⟨v,j',he⟩ : ∃ v j', machine tick (l,(⟨j.val+1,hk⟩:Fin K))=(v,j') := ⟨_,_,rfl⟩
      specialize ih ⟨_,hk⟩
      simp [he] at ih ⊢
      omega
    ·
      have hk₀ : 0<K := by have := j.isLt; omega
      obtain ⟨v,j',he⟩ : ∃ v j', machine tick (l,(⟨0,hk₀⟩:Fin K))=(v,j') := ⟨_,_,rfl⟩
      specialize ih ⟨0,hk₀⟩
      simp [he,Nat.add_mul] at ih ⊢
      have h' := j.isLt
      omega

noncomputable def piece (K : ℕ) [NeZero K] (l : Tally) : Tally :=
  (machine tick (l++tally (K-1),(0 : Fin K))).1

variable [NeZero K]

@[fun_prop]
theorem easy_piece {X : Type*} [Codec X] {f : X → Tally} (h : Easy f) :
    Easy (fun x => piece K (f x)) := by
  apply Easy.fstCompose
  apply Easy.machine
  fun_prop

theorem piece_bounds (l : Tally) :
    l.length ≤ (piece K l).length*K ∧
    (piece K l).length*K < l.length+K := by
  have h := tick_bounds (l++tally (K-1)) (0 : Fin K)
  unfold piece
  simp only [List.length_append,tally_length, Fin.val_zero,Nat.add_zero] at h
  have he := (machine tick (l++tally (K-1),(0 : Fin K))).2.isLt
  have hk := Nat.pos_of_ne_zero (NeZero.ne K)
  omega

/-- Retrieve chunk number j by repeating cutLists a *fixed* number of times. -/
noncomputable def chunk (j : ℕ) (l : Tally × Word) : Word :=
  match j with
  | 0 => (cutLists l).1
  | j+1 => chunk j (l.1,(cutLists l).2)

@[fun_prop]
theorem easy_chunk {X : Type*} [Codec X] {f : X→ Tally × Word} (h : Easy f) (j) :
    Easy (fun i => chunk j (f i)) := by
  induction j generalizing X with
  | zero =>
    change Easy (fun i => (cutLists (f i)).1)
    exact (easy_cut (X:=Bool) h).fstCompose
  | succ j ih =>
    unfold chunk
    apply ih
    apply h.fstCompose.pair
    exact (easy_cut (X:=Bool) h).sndCompose

theorem chunk_length (j l) : (chunk j l).length≤ l.1.length := by
  induction j generalizing l with
  | zero => simp [chunk,cutLists]
  | succ j ih => unfold chunk; exact ih _

/-- coverage: all digits of x, possibly including shorter final or empty chunks. -/
theorem chunks {n : ℕ} {r : Tally} {x : Word} (h : x.length ≤ r.length*n) :
    weigh (2^r.length) (fun i : Fin n => value (chunk i.val (r,x))) = value x := by
  induction n generalizing x with
  | zero =>
    have hx : x=[] := List.length_eq_zero_iff.mp (by simpa using h)
    simp [hx,weigh]
  | succ n ih =>
    rw [weigh, Fin.sum_univ_succ]
    let y := (cutLists (r,x)).2
    have he (i : Fin n) :
        value (chunk i.succ.val (r,x)) * (2^r.length)^(i.succ.val) =
        value (chunk i.val (r,y)) * (2^r.length)^i.val * 2^r.length := by
      change value (chunk (i.val+1) (r,x))*_^ (i.val+1)=_
      rw [chunk,pow_succ,← Nat.mul_assoc]
    simp_rw [he, ← sum_mul, show (0 : Fin (n+1)).val=0 from rfl]
    change _ + weigh (2^r.length) (fun i : Fin n => value (chunk i.val (r,y)))* _ = _
    rw [ih, chunk,Nat.pow_zero,mul_one]
    · have hq := value_append (x.take r.length) (x.drop r.length)
      by_cases e : r.length≤x.length
      · rw [List.take_append_drop,List.length_take, Nat.min_eq_left e] at hq
        exact (by rw [Nat.mul_comm (2^r.length)] at hq; exact hq.symm)
      · have hh := (show x.length ≤ r.length by omega)
        simp [y,cutLists, List.take_of_length_le hh, List.drop_eq_nil_of_le hh]
    · rw [Nat.mul_succ] at h
      simp [y,cutLists]
      omega

noncomputable def sumbits (l : List Word) := l.foldr (fun x y => add (x,y)) []

@[simp] theorem sumval (l : List Word) :
    value (sumbits l)=(l.map value).sum := by
  induction l <;> simp_all [sumbits,add_val]

/-- run finite matrix/list. use List.ofFn to connect with weigh/recover identities. -/
theorem easy_ofFn {X Z : Type*} [Codec X] [Codec Z] {n : ℕ} (l : Fin n → X → Z) (h : ∀ i, Easy (l i)) :
    Easy (fun x : X => List.ofFn (fun i : Fin n => l i x)) := by
  induction n with
  | zero => simpa using (Easy.const ([] : List Z) : Easy (fun (_:X) => []))
  | succ n ih =>
    simp_rw [List.ofFn_succ]
    have htail := ih (fun i => l i.succ) (fun i => h _)
    have h := h 0
    exact (h.pair htail).compose Easy.cons

theorem easy_big_sum {X : Type*} [Codec X] {n : ℕ} (l : Fin n → X → Word) (h : ∀ i, Easy (l i)) :
    Easy (fun x : X => sumbits (List.ofFn (fun i => l i x))) := by
  induction n with
  | zero => exact Easy.const _
  | succ n ih =>
    simp only [List.ofFn_succ,sumbits,List.foldr_cons]
    have htail := ih (fun i => l i.succ) (fun i => h _)
    have h := h 0
    apply easy_add
    exact h.pair htail

noncomputable def eval (n x : ℕ) (i : Tally × Word) :=
  sumbits (List.ofFn (fun j : Fin n => scale (x^j.val) (chunk j.val i)))

@[fun_prop] theorem easy_eval (n x : ℕ) {X : Type*} [Codec X] {f : X → Tally × Word} (h : Easy f) :
    Easy (fun i => eval n x (f i)) :=
  h.compose <| easy_big_sum _ (fun _ => easy_scale _ (easy_chunk (Easy.identity) _))

theorem eval_eq (n x) (r : Tally) (w : Word) :
    value (eval n x (r,w)) = weigh x (fun i : Fin n => value (chunk i.val (r,w))) := by
  unfold eval weigh
  rw [sumval, List.map_ofFn, List.sum_ofFn]
  apply sum_congr rfl
  intro i _
  change value (scale ..) = _
  rw [scale_exact,Nat.mul_comm]

noncomputable def allowance (n : ℕ) := ∑ i : Fin n, (2*n)^i.val

theorem eval_small (n : ℕ) (x) (r : Tally) (w : Word) (h : x<2*n) :
    value (eval n x (r,w)) < 2^(r.length+allowance n) := by
  rw [eval_eq,weigh]
  have he (i : Fin n) :
      value (chunk i.val (r,w)) * x^i.val ≤ (2*n)^i.val * 2^r.length := by
    rw [Nat.mul_comm]
    apply Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) i.val)
    calc
      _ ≤ 2^(chunk i.val (r,w)).length := (value_lt _).le
      _ ≤ 2^r.length := pow_le_pow_right₀ (by norm_num) (chunk_length i.val (r,w))
  apply lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => he i))
  rw [← sum_mul,Nat.pow_add,Nat.mul_comm (2^r.length)]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self (n := allowance n)) (Nat.pow_pos (by decide))

-- m+allowance exact cropped representation.
noncomputable def tiny (n x : ℕ) (i : Tally × Word) : Word :=
  resize (i.1 ++ tally (allowance n), eval n x i)

@[fun_prop] theorem easy_tiny (n x : ℕ) {X : Type*} [Codec X] {f : X → Tally × Word} (h : Easy f) :
    Easy (fun i => tiny n x (f i)) := by
  apply easy_resize
  apply Easy.pair
  · fun_prop
  exact easy_eval _ _ h

theorem tiny_exact {n x : ℕ} (hx : x<2*n) (r : Tally) (w : Word) :
    value (tiny n x (r,w)) = weigh x (fun i : Fin n => value (chunk i.val (r,w))) := by
  have h (r : Tally) : r=tally r.length := by
    induction r with
    | nil => rfl
    | cons x l ih =>
      rw [List.length_cons,tally_succ]
      cases x
      exact congrArg (() :: ·) ih
  have hh := h (r++tally (allowance n))
  rw [List.length_append,tally_length] at hh
  unfold tiny
  simp only
  rw [hh,← sized,sized_low,Nat.mod_eq_of_lt (eval_small _ _ _ _ hx),eval_eq]

theorem tiny_length (n x : ℕ) (r : Tally) (w : Word) :
    (tiny n x (r,w)).length = r.length+allowance n := by simp [tiny,resize,cutLists,fill]

end Toom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Toom_Use
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Toom
open Code Bits Finset

variable {K : ℕ} [NeZero K]

noncomputable def fetch (k : ℕ) (l : List Word) : Word := l[k]?.getD []

@[fun_prop] theorem easy_fetch {X : Type*} (k : ℕ) [Codec X] {f : X → List Word} (h : Easy f) :
    Easy (fun x => fetch k (f x)) := by
  apply h.compose
  induction k with
  | zero =>
    have h := Easy.listCase (X := Word) [] Easy.fst
    convert h
    rename_i i; cases i <;> rfl
  | succ k ih =>
    have h := Easy.listCase [] (Easy.snd.compose (show Easy (fetch k) from ih))
    convert h
    rename_i i; cases i <;> rfl

noncomputable def mulR (n : ℕ) (r : Tally) : Tally :=
  match n with
  | 0 => []
  | k+1 => r ++ mulR k r

@[simp] theorem mulR_length (n r) : (mulR n r).length=n*r.length := by induction n <;> simp_all [mulR,add_mul,Nat.add_comm]

@[fun_prop] theorem easy_mulR {X : Type*} (n) [Codec X] {f : X → Tally} (h : Easy f) :
    Easy (fun x => mulR n (f x)) := by
  induction n
  · exact Easy.const _
  · unfold mulR; fun_prop

noncomputable def gather (n : ℕ) (c : ℤ → ℕ) (q : List Word × Tally) : Word :=
  sumbits (List.ofFn fun j : Fin n => shift (mulR j.val q.2,
    sumbits (List.ofFn fun i : Fin n =>
      scale (c (numer n j i)) (fetch i.val q.1))))

@[fun_prop] theorem easy_gather {X : Type*} (n c) [Codec X] {f : X→List Word × Tally} (h : Easy f) :
    Easy (fun i => gather n c (f i)) := by
  unfold gather
  apply easy_big_sum (n:=n)
  intro j
  apply easy_shift
  apply Easy.pair (easy_mulR _ h.sndCompose)
  apply easy_big_sum (n:=n)
  intro k
  exact easy_scale _ (easy_fetch _ h.fstCompose)

theorem gather_spec (n c q) :
    value (gather n c q) = combine c n (2^q.2.length) (fun i => value (fetch i.val q.1)) := by
  unfold gather combine
  simp [List.map_ofFn,List.sum_ofFn,Function.comp_def,scale_exact,pow_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [← pow_mul, ← pow_mul,Nat.mul_comm j.val]
  ring

noncomputable def joiner (K : ℕ) (q : List Word × Tally) :=
  let z := (sub (gather (2*K) positive q,gather (2*K) negative q)).1
  have : NeZero (denom (2*K)) := ⟨Nat.ne_of_gt denom_pos⟩
  qword (p := denom (2*K)) z

@[fun_prop] theorem easy_joiner {X : Type*} (K) [Codec X] {f : X→List Word × Tally} (h : Easy f) :
    Easy (fun i => joiner K (f i)) := by
  have : NeZero (denom (2*K)) := ⟨Nat.ne_of_gt denom_pos⟩
  unfold joiner
  apply easy_qword
  apply Easy.fstCompose
  apply easy_sub
  fun_prop

omit [NeZero K] in
theorem joiner_spec (f g : Fin K → ℕ) (r : Tally) (l : Fin (2*K) → Word)
    (h : ∀ i, value (l i)=weigh i.val f*weigh i.val g) :
    value (joiner K (List.ofFn l,r))= weigh (2^r.length) f * weigh (2^r.length) g := by
  have : NeZero (denom (2*K)) := ⟨Nat.ne_of_gt denom_pos⟩
  let a := gather (2*K) positive (List.ofFn l,r)
  let b := gather (2*K) negative (List.ofFn l,r)
  have he := recover_sub f g (2^r.length)
  have eq (c) : value (gather (2*K) c (List.ofFn l,r)) =
      combine c (2*K) (2^r.length) (fun i : Fin (2*K) => weigh i.val f*weigh i.val g) := by
    rw [gather_spec]; congr 1
    funext i; simp [fetch,h]
  have hpos := eq positive
  have hneg := eq negative
  change value a = _ at hpos
  change value b = _ at hneg
  rw [joiner,qword_value]
  change value (sub (a,b)).1/denom (2*K)=_
  have hw : value a = denom (2*K) * weigh (2^r.length) f * weigh (2^r.length) g + value b := by rw [hpos,hneg]; exact he
  rw [sub_val_le _ _ (by omega),hw,Nat.add_sub_cancel,Nat.mul_assoc,Nat.mul_div_cancel_left _ denom_pos]

-- Input described by a pair of words. Calls use equal operand widths.
noncomputable abbrev IW := Word × Word

noncomputable def recQuery (K : ℕ) [NeZero K] (x : IW) : List IW :=
  let t := piece K (ruler x.1)
  List.ofFn fun i : Fin (2*K) => (tiny K i.val (t,x.1), tiny K i.val (t,x.2))

@[fun_prop] theorem easy_recQuery {X : Type*} [Codec X] {f : X → IW} (h : Easy f) :
    Easy (fun i => recQuery K (f i)) := by
  unfold recQuery
  apply easy_ofFn (n:=2*K)
  intro j
  apply Easy.pair <;> apply easy_tiny _ _ <;>
    apply Easy.pair (easy_piece (K:=K) _) <;> fun_prop

theorem eqSize_queries (x : IW) :
    ∀ v∈recQuery K x, v.1.length = v.2.length := by
  simp only [recQuery, List.mem_ofFn]
  intro _ ⟨i,e⟩
  subst_vars
  simp [tiny_length]

theorem rec_bound (x : IW) :
    ∀ v∈recQuery K x, v.1.length*K < x.1.length + K + allowance K*K := by
  intro _ hu
  simp only [recQuery, List.mem_ofFn] at hu
  obtain ⟨i,e⟩ := hu
  subst_vars
  rw [tiny_length, Nat.add_mul]
  have hp := (piece_bounds (K:=K) (ruler x.1)).2
  rw [ruler_length] at hp
  omega

noncomputable def reply (x : IW) : Word :=
  short (x.1.length+x.2.length) (value x.1*value x.2)

@[simp] theorem reply_val (x : IW) :
    value (reply x)=value x.1*value x.2 := by
  simp only [reply,value_short]
  apply Nat.mod_eq_of_lt
  rw [pow_add]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (value_lt _).le (value_lt _) (Nat.zero_le _) (by positivity)

@[simp] theorem reply_len (x) : (reply x).length=x.1.length+x.2.length := short_length _ _

noncomputable def useChildren (K : ℕ) [NeZero K] (i : List Word × IW) : Word :=
  resize (ruler i.2.1 ++ ruler i.2.2, joiner K (i.1,piece K (ruler i.2.1)))

@[fun_prop]
theorem easy_use {X : Type*} [Codec X] {f : X → List Word × IW} (h : Easy f) :
    Easy (fun i => useChildren K (f i)) := by
  unfold useChildren
  apply easy_resize
  apply Easy.pair
  · fun_prop
  apply easy_joiner K
  apply Easy.pair h.fstCompose
  apply easy_piece (K:=K)
  fun_prop

theorem kids_work (x : IW) (h : x.1.length=x.2.length) :
    useChildren K ((recQuery K x).map reply,x) = reply x := by
  let r := piece K (ruler x.1)
  let f (w : Word) (i : Fin K) := value (chunk i.val (r,w))
  let Q (w : Word) (i : Fin (2*K)) := tiny K i.val (r,w)
  have he : (recQuery K x).map reply = List.ofFn (fun i => reply (Q x.1 i,Q x.2 i)) :=
    List.map_ofFn ..
  have hv := joiner_spec (f x.1) (f x.2) r _ (fun i : Fin (2*K) => show value (reply (Q x.1 i,Q x.2 i))=_ from by
    simp [Q,tiny_exact i.isLt,f])
  have hw := (piece_bounds (K:=K) (ruler x.1)).1
  rw [ruler_length] at hw
  change x.1.length ≤ r.length*K at hw
  dsimp only [f] at hv
  rw [chunks hw,chunks (x:=x.2) (by rwa [← h])] at hv
  have ht : ruler x.1 ++ ruler x.2 = tally (x.1.length+x.2.length) := by
    have e (l : Tally) : l=tally l.length := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.length_cons,tally_succ]; cases a; exact congrArg (() :: ·) ih
    simpa only [List.length_append,ruler_length] using e (ruler x.1++ruler x.2)
  apply word_inject
  · simp only [useChildren,ht,reply_len]; exact sized_length _ _
  unfold useChildren
  dsimp only
  rw [ht,← sized,sized_low,he,hv]
  simp only [reply,value_short]

end Toom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Toom_Recursive
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Loom.instFiniteStateBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Toom
open Bits Code

/- Number of parts, height scale (cutoff fixedK). -/
variable (fixedK : ℕ) [NeZero fixedK]

noncomputable def cutoff (n : ℕ) : ℕ := n*(1+allowance n)

/-- All scheduling budgets for this lemma use the ghost class: inputs ≤2^j.
This avoids any continuity assumptions about running time. The ghost is never
used by the computation. -/
structure Job where
  j : ℕ
  x : IW
  sameSize : x.1.length=x.2.length
  bound : x.1.length≤2^j

class Accord (n : ℕ) : Prop where
   k : n=2^128

variable [hk : Accord fixedK]
include hk
omit [NeZero fixedK] in
theorem k_eq : fixedK = 2*2^127 := hk.k.trans (pow_succ' 2 127)

omit [NeZero fixedK] in
theorem level (z : Job) (h : (cutoff fixedK) < z.x.1.length) : 128 ≤ z.j := by
  by_contra! e
  have hh : 2^z.j < fixedK := hk.k.symm ▸ pow_right_strictMono₀ (by decide) e
  have hz : fixedK ≤ (cutoff fixedK) := Nat.le_mul_of_pos_right fixedK (by omega) -- inspect
  have := z.bound
  omega

theorem shrinks (z : Job) (h : (cutoff fixedK) < z.x.1.length) {v}
    (hv : v ∈ recQuery fixedK z.x) : v.1.length≤2^(z.j-127) := by
  have he := rec_bound z.x v hv
  have hz := z.bound
  have hl := level fixedK z h
  have hc : fixedK + allowance fixedK * fixedK = (cutoff fixedK) := by unfold cutoff; ring
  have htwo : 2*(2^z.j) = 2^(z.j-127)*fixedK := by
    rw [k_eq fixedK, show (2:ℕ)^ (z.j-127)*(2*2^127) = 2*(2^(z.j-127)*2^127) by ring,← pow_add,Nat.sub_add_cancel (by omega)]
  have := lt_of_lt_of_le h hz
  have hlength : v.1.length * fixedK ≤ 2^(z.j-127)*fixedK := by omega
  have hk : 0<fixedK := Nat.pos_of_ne_zero (NeZero.ne fixedK)
  exact Nat.le_of_mul_le_mul_right hlength hk

noncomputable def sons (fixedK : ℕ) [NeZero fixedK] [Accord fixedK] (z : Job) : List Job :=
  if h : (cutoff fixedK) < z.x.1.length then
    ((recQuery fixedK z.x).attach).map
      fun v => { j := z.j-127, x:=v.val, sameSize := eqSize_queries z.x v.val v.property, bound := shrinks fixedK z h v.property }
  else []

@[simp]
theorem sons_arguments (z : Job) : (sons fixedK z).map Job.x =
    if (cutoff fixedK) < z.x.1.length then recQuery fixedK z.x else [] := by
  simp only [sons]
  split <;> simp [* ,List.map_map,Function.comp_def]
  exact List.unattach_attach

theorem sons_count (z : Job) : (sons fixedK z).length =
    if (cutoff fixedK) < z.x.1.length then 2*fixedK else 0 := by
  have h := congrArg List.length (sons_arguments fixedK z)
  simp only [List.length_map] at h
  split <;> rename_i hp <;> simp_all [-sons_arguments,recQuery]

theorem sons_height {z v : Job} (hv : v ∈ sons fixedK z) : v.j=z.j-127 := by
  unfold sons at hv
  split at hv
  · obtain ⟨_,_,e⟩ := List.mem_map.mp hv
    subst_vars; rfl
  · simp at hv

omit hk in
-- Cutoff guard, uniform in the supplied data. C is a fixed constant.
theorem dropEasy {X : Type*} [Codec X] (c : ℕ) :
    Easy (fun l : List X => l.drop c) := by
  have hh := easy_cut (g := fun i : List X => (tally c,i))
    (show Easy (fun i : List X => (tally c,i)) by fun_prop)
  simpa [cutLists] using hh.sndCompose

omit hk in
theorem emptyEasy {X : Type*} [Codec X] :
    Easy (fun i : List X => i.isEmpty) := by
  convert Easy.listCase (X:=X) true (f:=fun _ => false) (Easy.const false)
  rename_i x; cases x <;> rfl

noncomputable def needed (fixedK : ℕ) [NeZero fixedK] (x : IW) :=
  bif (x.1.drop (cutoff fixedK)).isEmpty then [] else recQuery fixedK x

theorem needed_eq (z) : needed fixedK z.x = (sons fixedK z).map Job.x := by
  rw [sons_arguments]
  unfold needed
  split
  · next e =>
    rw [show (z.x.1.drop (cutoff fixedK)).isEmpty=false from List.isEmpty_eq_false_iff.mpr (fun h => by
      have heq := congrArg List.length h
      simp only [List.length_drop,List.length_nil] at heq
      omega)]
    rfl
  · next e =>
    simp [List.drop_eq_nil_of_le (show z.x.1.length ≤ cutoff fixedK from by omega)]

omit hk in
protected theorem needed_easy : Easy (needed fixedK) := by
  let h : IW → Bool := fun x : IW => (x.1.drop (cutoff fixedK)).isEmpty
  have hh : Easy h := Easy.fst.compose ((dropEasy ..).compose emptyEasy)
  exact (hh.pair Easy.identity).compose
    (Easy.ifst (easy_recQuery (K:=fixedK) Easy.identity) (Easy.const []))

noncomputable def q (z : Job) := send z.x
noncomputable def w (z : Job) := send (reply z.x)
noncomputable def gc (z : Job) := size z.x
noncomputable def mc (fixedK : ℕ) [NeZero fixedK] [Accord fixedK] (z : Job) : ℕ :=
  (Tree.fork (Task.forest w (sons fixedK z)) (q z)).count -- noncomputable?

theorem generate :
    Task gc q fun i => .fork (Task.forest q (sons fixedK i)) (q i) := by
  have h := Task.on ((IntegerMultiplication.Toom.needed_easy fixedK).pair Easy.identity) Job.x
  refine h.conform (fun i => rfl) (fun i => rfl) fun i => ?_
  rw [send_prod]; dsimp only
  rw [needed_eq fixedK i]
  rw [← Task.forest_send,Task.forest_map]; rfl

omit hk in
theorem identify {l s : Word} (e : send l=send s) : l=s := by
  induction l generalizing s with
  | nil => cases s <;> simp_all
  | cons x l ih =>
    cases s with
    | nil => simp_all
    | cons v s =>
      simp only [send_cons,Tree.fork.injEq] at e
      have hh := FiniteState.identify e.1
      rw [hh, ih e.2]

theorem process :
    Task (mc fixedK) (fun i => .fork (Task.forest w (sons fixedK i)) (q i)) w := by
  apply Task.byForest
  · apply Task.restricted _ _ _ (4*(cutoff fixedK)+3) (4*(cutoff fixedK)+1)
    · intro x
      have h : ¬(cutoff fixedK)<x.val.x.1.length := by
        intro hp
        have hh := sons_count fixedK x.val
        rw [x.property,List.length_nil,ite_eq_left hp] at hh
        have hf : 0 < fixedK := Nat.pos_of_ne_zero (NeZero.ne fixedK)
        omega
      dsimp only [q]
      rw [← size,size_prod,size_word,size_word]
      have := x.val.sameSize
      omega
    · intro x
      rw [w,← size,size_word,reply_len]
      have hs := x.val.sameSize
      have hf : 0 < fixedK := Nat.pos_of_ne_zero (NeZero.ne fixedK)
      have hh := sons_count fixedK x.val
      rw [x.property,List.length_nil] at hh
      split at hh <;> omega
    · intro a b he
      apply congrArg (fun p : IW => send (reply p))
      exact Prod.ext (identify (Tree.fork.inj he).1) (identify (Tree.fork.inj he).2)
  · -- nonempty: use ordinary child outputs in their list order
    have hw := Task.on (easy_use (K:=fixedK) Easy.identity)
      (fun i : {i // sons fixedK i≠[]} => ((sons fixedK i.val).map (reply ∘ Job.x),i.val.x))
    refine hw.conform (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · dsimp only [mc,q,w]
      rw [size_prod]
      dsimp only
      unfold size
      rw [Tree.count, ← Task.forest_send (List.map _ _),Task.forest_map]
      rfl
    · simp only [send_prod]; dsimp only [q,w]
      rw [← Task.forest_send (List.map _ _),Task.forest_map]; rfl
    · dsimp only
      rw [← List.map_map, sons_arguments]
      split
      · exact congrArg send (kids_work _ i.val.sameSize)
      · next h => have := i.property; simp [sons,h] at this


noncomputable def budget (j) := (2:ℕ)^j*8^(j/127)

omit hk in
theorem budget_ge (j) : 2^j ≤ budget j := by
  apply Nat.le_mul_of_pos_right
  exact Nat.pow_pos (by decide)

omit [NeZero fixedK] in
theorem budget_down (z : ℕ) (e : 127≤z) :
    2*(2*fixedK)*budget (z-127)=budget z := by
  unfold budget
  rw [k_eq fixedK]
  have h : z - 127 + 127 = z := by omega
  have hdiv : z/127=(z-127)/127+1 := by omega
  conv_rhs =>
    arg 1
    rw [← h,pow_add]
  rw [hdiv,pow_succ]
  ring

-- Diminishing-returns proof: exact coefficient on recursive calls. Include enough
-- fixed linear volume for both side and child packet processing.
theorem multiplier_equal :
    Task (fun i : Job => budget i.j) q w := by
  let D := 100*(fixedK+1)
  refine (Task.children (a := fun i : Job => D * budget i.j) (sons fixedK) q
    (generate fixedK) (process fixedK) ?_).bound D (fun x => ?_)
  · intro z
    have hgc (i : Job) : gc i ≤ 7*budget i.j := by
      change size i.x ≤ _
      simp only [size_prod,size_word,i.sameSize]
      have hi := i.sameSize
      have hh := budget_ge i.j -- implicit fixedK?
      have hz := i.bound
      have ht := Nat.pow_pos (n := i.j) (by decide : 0 < (2:ℕ))
      omega
    have hw (i : Job) : (w i).count ≤ 7*budget i.j := by
      change size (reply i.x) ≤ _
      rw [size_word,reply_len]
      have hs := i.sameSize
      have hh := budget_ge i.j
      have hz := i.bound
      have ht := Nat.pow_pos (n:=i.j) (by decide : 0 < (2:ℕ))
      omega
    have he := budget_ge z.j
    have hn := sons_count fixedK z
    have hbb : budget z.j ≥ 1 :=
      (show 1 ≤ (2:ℕ)^z.j from Nat.pow_pos (by decide)).trans he
    change gc z + mc fixedK z + _ + _ + _ ≤ _
    by_cases ha : cutoff fixedK < z.x.1.length
    · rw [ite_eq_left ha] at hn
      have hlevel := level fixedK z ha
      have hvol := budget_down fixedK z.j (by omega)
      have eqi (g : ℕ → ℕ) :
          costSum (fun i => g (budget i.j)) (sons fixedK z) = 2*fixedK*g (budget (z.j-127)) := by
        unfold costSum
        have he : List.map (fun i => g (budget i.j)) (sons fixedK z) =
          List.map (fun _ => g (budget (z.j-127))) (sons fixedK z) :=
          List.map_congr_left (fun i e => by rw [sons_height fixedK e])
        rw [he,List.map_const',List.sum_replicate,hn,smul_eq_mul]
      have hu : costSum (fun i => (w i).count) (sons fixedK z) ≤ 2*fixedK*(7*budget (z.j-127)) :=
        (costSum_le (fun i _ => hw i)).trans (eqi (fun n => 7*n)).le
      have hr := hgc z
      dsimp only [mc]
      rw [Tree.count,Task.forest_count,hn, show (q z).count= gc z from rfl,eqi (fun n => D*n)]
      have hh := mul_le_mul_of_nonneg_left hbb (show 0≤fixedK from Nat.zero_le _)
      simp only [D]
      nlinarith [Nat.zero_le (budget (z.j-127)), Nat.zero_le (fixedK), congrArg (fixedK * ·) hvol]
    · have hz : sons fixedK z=[] := by simp [sons,ha]
      dsimp only [mc]
      rw [hz]
      have hr := hgc z
      simp only [Task.forest_nil,costSum_nil,Tree.count,D, show (q z).count=gc z from rfl]
      nlinarith
  rw [Nat.mul_add]
  unfold D at *
  omega

/-- The short multiplier accepts any equal length coding. j (analysis height, NOT an
instruction or a descriptor) can be picked in any application. No computable cutoff
size required by API; all cutoffs and tables compiled in. -/
theorem equal_mul :
    Task (fun i : {v : IW × ℕ // v.1.1.length=v.1.2.length ∧ v.1.1.length≤2^v.2} =>
        budget i.val.2)
      (fun i => send i.val.1)
      (fun i => send (reply i.val.1)) := by
  -- specialize once we prove without fixedK args as corollary later
  exact (multiplier_equal fixedK).on fun i : {v : IW × ℕ // v.1.1.length=v.1.2.length ∧ v.1.1.length≤2^v.2} => ⟨i.val.2,i.val.1,i.property.1,i.property.2⟩

end Toom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Bits_Multiply
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Bits
open Code

-- For unequal lengths just pad to their sum. Keep the redundant high zeros.
noncomputable def multPad (x : Toom.IW) : Toom.IW :=
  (x.1 ++ fill false (ruler x.2), x.2 ++ fill false (ruler x.1))

theorem lengths_multPad (x : Toom.IW) :
    (multPad x).1.length=x.1.length+x.2.length ∧
    (multPad x).2.length=x.1.length+x.2.length := by simp [multPad,fill,add_comm]

noncomputable def product (x : Toom.IW) : Word :=
  Toom.reply (multPad x)

theorem length_prod (x) : (product x).length=2*(x.1.length+x.2.length) := by
  simp [product,(lengths_multPad x).1,(lengths_multPad x).2]
  ring

/-- external interface, specializing *only* proof. -/
theorem word_product :
    Task (fun i : {i : Toom.IW × ℕ // i.1.1.length+i.1.2.length ≤ 2^i.2} => Toom.budget i.val.2)
      (fun i => send i.val.1)
      (fun i => send (product i.val.1)) := by
  let W := {i : Toom.IW × ℕ // i.1.1.length+i.1.2.length ≤ 2^i.2}
  have : NeZero (2^128 : ℕ) := ⟨(Nat.pow_pos (by decide)).ne'⟩
  have : Toom.Accord (2^128 : ℕ) := ⟨rfl⟩
  have h := (Toom.equal_mul (2^128)).on (fun i : W => ⟨(multPad i.val.1,i.val.2), ⟨
    by dsimp only; rw [(lengths_multPad i.val.1).1,(lengths_multPad i.val.1).2],
    by dsimp only; rw [(lengths_multPad i.val.1).1]; exact i.property⟩⟩)
  have g : Easy multPad := by
    unfold multPad
    apply Easy.pair <;> apply easy_append <;> first | exact Easy.fst | exact Easy.snd | (apply easy_fill; apply Easy.ruler; first | exact Easy.fst | exact Easy.snd)
  refine ((Task.on g fun i : W => i.val.1).compose h).bound 8 ?_
  intro i
  simp only [size_prod,size_word]
  have e := Toom.budget_ge i.val.2
  have u := i.property
  omega

theorem Poly.product_base : Poly product := by
  -- pick witness k= least i with total lengths <2^i; budget ≤ polynomial via estimates
  let N (i : Toom.IW) := i.1.length+i.2.length
  let k (i : Toom.IW) := Nat.clog 2 (N i)
  have h (i : Toom.IW) : N i ≤ 2^(k i) := Nat.le_pow_clog (by decide) _
  apply Poly.of_bound (p:=fun i => Toom.budget (k i)) (Task.on word_product (fun (i : Toom.IW) => ⟨(i,k i),h i⟩))
  refine ⟨4,4^4,fun i => ?_⟩
  have he : 2^(k i) ≤ 2*(N i+1) := by
    by_cases hv : 1<N i
    · have he := Nat.clog_pos (b:=2) (by decide) hv
      have hh := Nat.pow_pred_clog_lt_self (b:=2) (by decide) hv
      change 0 < k i at he
      change 2^(k i).pred < _ at hh
      calc
        _ = 2 * 2^(k i).pred := by rw [← pow_succ',show (k i).pred+1=k i from Nat.succ_pred_eq_of_pos he]
        _ ≤ _ := by omega
    · have heq : k i≤0 := (Nat.clog_le_iff_le_pow (b:=2) (by decide)).mpr (by simpa using Nat.le_of_not_gt hv)
      rw [show k i=0 by omega,pow_zero]; omega
  have hs : N i ≤ size i := by unfold N; rw [size_prod,size_word,size_word]; omega
  unfold Toom.budget
  calc
    _ ≤ 2^k i * (8:ℕ)^k i := by
      apply Nat.mul_le_mul_left
      exact pow_le_pow_right₀ (by decide) (Nat.div_le_self ..)
    _ = (2^k i)^4 := by
      rw [show (8:ℕ)=2^3 from rfl,← pow_mul, Nat.mul_comm 3, pow_mul]
      ring
    _ ≤ (4*(size i+1))^4 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by ring

@[fun_prop]
theorem poly_product {X : Type*} [Codec X] {f : X → Toom.IW} (h : Poly f) :
    Poly (fun i => product (f i)) := h.compose Poly.product_base

end Bits

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Signs
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Code Bits Iter
noncomputable abbrev dept (s : S) := s.2.length
theorem sign_area (x:S) : Code.size x=2*dept x+3 := by rw [size_prod,show size x.1=1 from rfl,size_word,dept]; omega
noncomputable def neg (x : S) : S := (!x.1,x.2)
@[fun_prop] theorem easy_neg : Easy neg := by unfold neg; fun_prop

-- generic ternary solver
theorem easy_bool {X Y} [Codec X] [Codec Y] (f : X→ Sign) (a b : X→ Y)
    (h : Easy f) (v:Easy a) (q : Easy b) :
    Easy fun x=> bif f x then a x else b x :=
  (h.pair (v.pair q)).compose (Easy.ifst Easy.snd Easy.fst)

@[fun_prop] theorem easy_plus : Easy plus := by
  have d : Easy takePlus := by unfold takePlus; fun_prop
  have m : Easy takeSub := by unfold takeSub; fun_prop
  have x : Easy borrow := by unfold borrow; fun_prop
  have y : Easy minusMax := easy_bool _ _ _ x (Easy.exchange.compose m) m
  exact easy_bool _ _ _ (Easy.compose (show Easy (fun i:S×S=> (i.1.1,i.2.1)) from by fun_prop)
    (Easy.finite (fun i:Sign×Sign => decide (i.1=i.2)))) d y

noncomputable def truncate0 (x:Tally × S) : S :=
  (x.2.1, Bits.resize (x.1,x.2.2))
@[fun_prop] theorem easy_t : Easy truncate0 := by unfold truncate0; fun_prop
@[simp] theorem t_len (n : ℕ) (s:S) : dept (truncate0 (tally n,s))=n := sized_length ..

noncomputable def divpow (x : Tally × S) : S :=
  (x.2.1,(cutLists (x.1,x.2.2)).2)
@[fun_prop] theorem easy_divpow : Easy divpow := Easy.snd.fstCompose.pair ((easy_cut (g:=fun x:Tally×S=>(x.1,x.2.2)) (Easy.fst.pair Easy.snd.sndCompose)).sndCompose)

end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Tax
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Code Bits
/-- clock for all short integer multiplications. argument w = supplied width, estimates eventually used at w=Cp. -/
noncomputable def hail (w:ℕ) := Nat.clog 2 (w+1)
noncomputable def tax (w:ℕ) := 8^(hail w / 127)

theorem roof (w) :
    2^hail w ≤ 2*(w+1) := by
  cases w with
  | zero => simp [hail]
  | succ w =>
    have v : 0< hail (w+1) := Nat.clog_pos (by decide) (by omega)
    have t : 2^(hail (w+1)).pred < w+1+1 :=
      Nat.pow_pred_clog_lt_self (by decide) (by omega)
    rw [show hail (w+1)=(hail (w+1)).pred+1 from (Nat.succ_pred_eq_of_pos v).symm,pow_succ]
    omega

theorem tax_pos (w) : 1 ≤ tax w := Nat.pow_pos (by decide)

-- bound under constant factors (produced by Easy op).
theorem rise (c x w) (h:x≤ c*(w+1)) : hail x ≤ hail w + Nat.clog 2 (c+1) := by
  rw [hail,Nat.clog_le_iff_le_pow (by decide),pow_add]
  have u := Nat.le_pow_clog (b:=2) (by decide) (w+1)
  have v := Nat.le_pow_clog (b:=2) (by decide) (c+1)
  have t := Nat.mul_le_mul u v
  unfold hail; nlinarith
theorem snow (c) :
    ∃ k : ℕ,∀ x w:ℕ, x≤ c*(w+1) → tax x≤ k*tax w := by
  refine ⟨8^(Nat.clog 2 (c+1)+1),fun x w h=>?_⟩
  unfold tax
  have := rise _ _ _ h
  simp only [← pow_add]
  apply pow_le_pow_right₀ (by decide)
  omega

variable {I : Type}
noncomputable abbrev cost (a : I→ℕ) (i:I) : ℝ := ((a i:ℝ)+1)*tax (a i)

theorem cost_pos (w : I→ℕ) (i) : 1 ≤ cost w i :=
  one_le_mul_of_one_le_of_one_le (by simp) (by exact_mod_cast tax_pos (w i))

variable {A Q Z H : Type} {x : I→ A} {s : I→ℕ} [Codec A] [Codec H] [Codec Q] [Codec Z]
/-- narrow result engineering. Retain linear output budget so these compose. -/
structure Chore (s : I→ℕ) (x : I→A) (y:I→Q) : Prop where
  input_ : ∃ D:ℕ,∀ i, Code.size (x i) ≤ D*(s i+1)
  output_ : ∃ D:ℕ,∀ i,size (y i) ≤ D*(s i+1)
  bill : Carries (cost s) (send ∘ x) (send ∘ y)

-- simplifies API: Charming f if chore on inputs at width n=size; closure ultimately.
@[fun_prop] noncomputable def Charming (f:A→Q) := Chore size (id (α:=A)) f
theorem smooth {f:A→Q} (h:Easy f):Charming f := by
  obtain ⟨C,T⟩ := h.length
  have g := cost_pos (I:=A) Code.size
  let i : Volume (cost size) (send (X:=A)) := ⟨1,fun x=> ?_⟩
  · exact ⟨⟨1,by simp⟩,⟨C,fun i=> (T _).trans (by gcongr; omega)⟩,
      Carries.func g i f h⟩
  unfold cost; push_cast; rw [one_mul]
  have h : (1:ℝ)≤ tax (size x) := by exact_mod_cast tax_pos _
  change (size x:ℝ)≤ _
  nlinarith [Nat.cast_nonneg (α:=ℝ) (size x)]

theorem Charming.slide {f:A→Q} (d:I→A) {b:I→ℕ} (u:Charming f)
    (C:ℕ) (h:∀ i,size (d i)≤ C*(b i+1)) :
    Chore b d (f ∘ d) := by
  obtain ⟨_,⟨g,t⟩,z⟩ := u
  obtain ⟨k,e⟩ := snow C
  refine ⟨⟨_,h⟩,⟨g*(C+1),fun i=>?_⟩,(z.slide d).times (cost_pos b) ((C+1)*k) (fun i=> ?_)⟩
  · specialize h i; specialize t (d i)
    dsimp only [Function.comp_apply]
    nlinarith
  specialize h i; specialize e _ _ h
  unfold cost
  dsimp only [Function.comp_apply]
  exact_mod_cast (show (size (d i)+1)*tax (size (d i)) ≤ (C+1)*k*((b i+1)*tax (b i)) by
    nlinarith [Nat.mul_le_mul (by nlinarith : size (d i)+1 ≤ (C+1)*(b i+1)) e])

namespace Charming
@[fun_prop] theorem leads {f : A→Q} {g:Q→H} (h: Charming f) (i: Charming g) :
    Charming (fun x=>g (f x)) := by
  obtain ⟨C,e⟩ := h.output_
  have v := slide f i C e
  exact ⟨h.input_,v.output_,h.bill.chain v.bill⟩
@[fun_prop] theorem staring : Charming (fun i:A=>i) := smooth Easy.identity
@[fun_prop] theorem constant (q : Q) : Charming (fun _:A=>q) := smooth (Easy.const _)
@[fun_prop] theorem fst_ {f:A→H×Q} (h:Charming f) :
    Charming (fun i=> (f i).1) := h.leads (smooth Easy.fst)
@[fun_prop] theorem snd_ {f:A→H×Q} (h:Charming f) :
    Charming (fun i=> (f i).2) := h.leads (smooth Easy.snd)
@[fun_prop] theorem pairing {f:A→H} {g:A→Q} (p:Charming f) (q:Charming g) :
    Charming (fun x=>(f x,g x)) := by
  obtain ⟨C,e⟩ := p.output_; obtain ⟨B,d⟩ := q.output_
  refine ⟨⟨1,by simp⟩,⟨C+B+1,fun i=>?_⟩,p.bill.twice q.bill⟩
  specialize e i; specialize d i
  rw [size_prod]; nlinarith
end Charming
-- specialize Toom with hail W bound
@[fun_prop] theorem product_value : Charming Bits.product := by
  refine ⟨⟨1,by simp⟩,?_,?_⟩
  · refine ⟨4,fun i=> ?_⟩
    rw [size_word,Bits.length_prod,size_prod,size_word,size_word]
    omega
  let i : Toom.IW → ℕ := size
  have e := Bits.word_product.on (fun x: Word×Word=> ⟨(x,hail (i x)),by
    rcases x with ⟨a,b⟩; dsimp only
    unfold hail i
    apply le_trans _ (Nat.le_pow_clog (by decide) _)
    rw [size_prod,size_word,size_word]; dsimp only; omega⟩)
  let v := (smooth (Easy.identity (X:=Toom.IW))).bill
  refine v.sequence ⟨v.budget,Toom.budget ∘ hail ∘ i,e,3,fun x=>?_⟩
  dsimp only [Function.comp_apply, i]
  unfold Toom.budget
  have C := roof (Code.size x)
  have H := tax_pos (Code.size x)
  unfold cost tax
  exact_mod_cast (show 2^hail (Code.size x)*tax (Code.size x)+1≤3*((Code.size x+1)*tax (Code.size x)) by nlinarith only [Nat.mul_le_mul_right (tax (size x)) C,H,Nat.zero_le (Code.size x),Nat.zero_le (Code.size x*tax (Code.size x))])
theorem sign_r (a b) : tag (signX (a,b)) = tag a*tag b := by cases a <;> cases b <;> decide
noncomputable def prod (x : S × S) : S :=
  (signX (x.1.1,x.2.1),Bits.product (x.1.2,x.2.2))
@[fun_prop] theorem pay_product : Charming prod := by
  unfold prod; have s := smooth (Easy.finite signX); fun_prop
end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Moon
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Code Bits Dusk
noncomputable def insert (x : S) :=
  let z := plan (ruler x.2,x.2)
  bif x.1 then shade z else z
@[fun_prop] theorem facile_ins : Easy insert := by
  have y := ((Easy.ruler Easy.snd).pair (Easy.snd (X:=Bool) (Y:=Word))).compose planned
  unfold insert; dsimp only
  exact easy_bool _ _ _ Easy.fst (y.compose shade_easy) y
variable {k:ℕ}

-- centered interval [-(2^k-1),2^k-1] exactly unique representative. prove through sign unpack and mod
noncomputable def pull (w : Word) : S :=
  bif w.reverse.headD false then (true,shade w) else (false,w)
@[fun_prop]
theorem facile_pull : Easy pull := by
  refine easy_bool _ _ _ (Easy.reverse.compose (Iter.leader false)) ((Easy.const _).pair shade_easy) ((Easy.const _).pair Easy.identity)

noncomputable def lift (x : day k) : ℤ :=
  if x.val < 2^k then x.val else -((Dusk.period k - x.val:ℕ):ℤ)
@[simp] theorem lift_congr (x:day k): ((lift x:ℤ):day k)=x := by
  unfold lift
  split
  next => simp
  next =>
    rw [Int.cast_neg,Int.cast_natCast,Nat.cast_sub (ZMod.val_lt x).le,ZMod.natCast_self,ZMod.natCast_val,ZMod.cast_id]
    simp

theorem lift_limit (x : day k) : |lift x|< (2:ℤ)^k := by
  have q : (0:ℤ)< 2^k := pow_pos (by decide) _
  unfold lift; split
  next h =>
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast h
  next h =>
    rw [abs_neg,abs_of_nonneg (Int.natCast_nonneg _)]
    have hi : period k-x.val < 2^k := by
      have e := period_s k; rw [pow_succ] at *
      omega
    exact_mod_cast hi

theorem send_lift {t:ℤ} (d:|t|< 2^k) :
    lift (k:=k) (t:day k) = t := by
  have ts : (0:ℤ)< 2^k := pow_pos (by decide) _
  unfold lift
  have est : (Dusk.period k:ℤ)+1=2^k*2 := by norm_cast; rw [Dusk.period_s,pow_succ]
  rw [abs_lt] at d
  by_cases h:0≤ t
  · have e : ((t:day k).val:ℤ)=t := by
      rw [ZMod.val_intCast,Int.emod_eq_of_lt h (by omega)]
    rw [ite_eq_left (by exact_mod_cast (e.trans_lt d.2))]
    exact e
  have h : -(Dusk.period k:ℤ) ≤ t := by omega
  have e : ((t:day k).val:ℤ)=t+Dusk.period k := by
    rw [ZMod.val_intCast,← show (t+(period k:ℤ))%(period k:ℤ)=t%(period k:ℤ) by simp]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [ite_eq_right (by
    suffices f : (2:ℤ)^k ≤ ↑(t:day k).val by exact (not_lt.mpr (by exact_mod_cast f))
    omega), Nat.cast_sub (ZMod.val_lt _).le,e]
  omega

end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Bond
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Bits Code Dusk
noncomputable abbrev Cell := QuadraticAlgebra ℤ (-1) 0
noncomputable def wrapMap (k : ℕ) : Cell→+* Grain k where
  toFun x := ⟨x.re,x.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_zero' := by ext <;> simp
  map_add' := by intro _ _; ext <;> simp
  map_mul' := by
    intro x y; ext <;> simp

variable {k : ℕ}
noncomputable def aspect (x : Grain k) : Cell := ⟨Grid.lift x.re,Grid.lift x.im⟩
@[simp] theorem back (x : Grain k) : wrapMap k (aspect x)=x := by
  unfold wrapMap aspect
  ext <;> simp

noncomputable def tiny (s k : ℕ) (x:Cell) : Prop := |x.re| < (s:ℤ)^k ∧ |x.im|< (s:ℤ)^k
noncomputable def focus (k : ℕ) (x:Cell) : Prop := tiny 2 k x
theorem recovers (x : Cell) (h : focus k x) :
    aspect (wrapMap k x)=x := by
  unfold aspect wrapMap
  ext
  · exact send_lift h.1
  exact send_lift h.2
noncomputable abbrev Coef := S × S
noncomputable def plusG (x : Coef × Coef) : Coef :=
  (Grid.plus (x.1.1,x.2.1),Grid.plus (x.1.2,x.2.2))
@[fun_prop] theorem facile_G : Easy plusG := by unfold plusG; fun_prop
noncomputable def timesG (x : Coef × Coef) : Coef :=
  let A := Grid.prod (x.1.1,x.2.1)
  let B := Grid.prod (x.1.2,x.2.2)
  let C := Grid.prod (x.1.1,x.2.2)
  let D := Grid.prod (x.1.2,x.2.1)
  (Grid.plus (A,Grid.neg B),Grid.plus (C,D))
@[fun_prop] theorem payG : Charming timesG := by
  have t := smooth easy_plus
  have u := smooth easy_neg
  unfold timesG
  fun_prop

noncomputable def disp (x : Dusk.Pair) : Coef := (pull x.1,pull x.2)
noncomputable def spell (x : Coef) : Dusk.Pair := (insert x.1,insert x.2)
noncomputable def rest (x : Tally× Coef) : Coef :=
  (divpow (x.1,x.2.1),divpow (x.1,x.2.2))
noncomputable def fit (x : Tally× Coef) : Coef :=
  (truncate0 (x.1,x.2.1),truncate0 (x.1,x.2.2))
@[fun_prop]
theorem disp_easy : Easy disp := by unfold disp; fun_prop
@[fun_prop]
theorem spell_easy : Easy spell := by unfold spell; fun_prop
@[fun_prop]
theorem rest_easy : Easy rest := by unfold rest; fun_prop
@[fun_prop]
theorem fit_easy : Easy fit := by unfold fit; fun_prop

-- common phase multiplication: factors passed carrying sigma; result wrapped
noncomputable abbrev Orb := Tally×Dusk.Pair
noncomputable def adjust (x : Dusk.Pair × Orb) : Dusk.Pair :=
  let w := ruler x.1.1
  spell (fit (w,rest (x.2.1,timesG (disp x.1,disp x.2.2))))
@[fun_prop] theorem adjust_p : Charming adjust := by
  have w : Charming (fun x:Dusk.Pair×Orb=> ruler x.1.1) := smooth (by fun_prop)
  have p := smooth spell_easy; have h := smooth fit_easy; have e := smooth rest_easy
  have a := smooth disp_easy; unfold adjust; fun_prop

end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Net Net.Walsh Net.Tensor Matrix Finset
variable {I J K R : Type} [Fintype I] [DecidableEq I]
variable {k l : ℕ}
noncomputable section
noncomputable def toC : Cell→+*ℂ where
  toFun x := x.re + Complex.I*(x.im:ℤ)
  map_one' := by simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_zero' := by simp
  map_add' x y := by simp <;> ring
  map_mul' x y := by
    simp
    have q := Complex.I_mul_I
    linear_combination -(x.im:ℂ)*(y.im:ℂ)*q
-- need noncomputable
noncomputable def meaning (p:ℕ) (k : ℕ) (x : Dusk.Grain k) : ℂ :=
  toC (aspect x)/(2:ℂ)^p

end
end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Choice
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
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
noncomputable abbrev Count := Tally
noncomputable abbrev Roll := List Count
noncomputable def star (x : Roll×Count) := pick [] x
@[fun_prop] theorem pyS : Poly star := (facile []).poly

-- repeated lookup arbitrary input
noncomputable def sig (v : Count × Roll × Count) := (fun x=> star (v.2.1,x))^[v.1.length] v.2.2
@[fun_prop] theorem polyS : Poly sig :=
  Poly.bounder star pyS 2 (by
    intro x y
    have u := search_size x ([] : List Unit) y
    simp only [size_nil] at u
    apply u.trans
    have := size_pos x; omega)

noncomputable def look (g : (Roll × Count) × Count) : Count × Count :=
  (sig (g.2,g.1),g.2)
@[fun_prop] theorem findSig : Poly look := by unfold look; fun_prop

noncomputable abbrev Coat := Count × Count
-- pick minimum of visited value via suffices select. Genuine poly on arbitrary.
noncomputable def shade (x : Coat×Coat) : Coat :=
  bif small (x.2.1,x.1.1) then x.2 else x.1
@[fun_prop] theorem polyShade : Poly shade := by
  have u : Poly (small (X:=Unit) (Y:=Unit)) := small_easy.poly
  unfold shade
  fun_prop

noncomputable def twig (g : List Coat× Coat) := g.1.foldl (fun i a=> shade (i,a)) g.2
@[fun_prop] theorem polyTwig : Poly twig :=
  Poly.fold_left polyShade 2 1 (fun s l h=> by
    suffices e : ∀ (z:List Coat) (x:Coat),size (twig (z,x)) ≤ size z+ size x by
      have i : size l ≤ size s.1 := by
        obtain ⟨t,ht⟩ := h
        have := size_append_right l t
        have := size_pos t
        rw [← ht]; omega
      obtain ⟨v,x⟩ := s
      rw [pow_one]
      exact (e l x).trans (by dsimp at i; have z1 : size (v,x) = size v+size x+1 := rfl; omega)
    intro z
    induction z with
    | nil=> intro v; simp [twig]
    | cons a z ih=>
      intro v; change size (twig (z,shade (v,a))) ≤ size (a::z)+size v
      apply (ih _).trans
      unfold shade
      cases small (a.1,v.1) <;> simp <;> omega)

noncomputable def scene (x : Roll × Count) : Coat :=
  twig (polyPush look (x,lineup (ruler x.1)),(x.2,[]))
@[fun_prop] theorem polyScene : Poly scene := by
  have a := Poly.push (([]:Roll),([]:Tally)) ([]:Tally) findSig
  have v : Poly (fun x : Roll × Count => lineup (ruler x.1)) :=
    (Easy.ruler Easy.fst).poly.compose poly_line
  unfold scene
  fun_prop

noncomputable def frost (x : Roll × Coat) : Count :=
  sig (x.2.2,x.1,x.2.1)
noncomputable def sunlight (v : Roll × Count) : Count :=
  frost (v.1,scene v)
noncomputable def picture (s : Bool) (v : Roll × Count) :=
  bif s then star (v.1,sunlight v) else sunlight v
@[fun_prop] theorem polyPic (s) : Poly (picture s) := by
  unfold picture sunlight frost
  cases s <;> simp <;> fun_prop

noncomputable def painted (s : Bool) (v : Roll) :=
  polyPush (picture s) (v,lineup (ruler v))
@[fun_prop] theorem poly_mot (s) : Poly (painted s) := by
  unfold painted
  apply Poly.compose _ (Poly.push ([]:Roll) ([]:Count) (polyPic s))
  have a : Poly (fun v : Roll=> ruler v) := (Easy.ruler Easy.identity).poly
  fun_prop
end Curtain

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Lace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Curtain
open Net.Walsh Net.Tensor Finset Matrix
variable (J F U : Type)
noncomputable abbrev Sigs := F ⊕ U×B
noncomputable abbrev Pin := Sigs F U ≃ J
variable {J F U}
namespace Pin
variable (p : Pin J F U)
-- position perm
noncomputable abbrev alone (k : F) := p (Sum.inl k)
noncomputable abbrev mate (k : U) (q : B) := p (Sum.inr (k,q))
noncomputable def resp (k : Sigs F U) : Sigs F U :=
  Sum.elim Sum.inl (fun (k:U×B)=> Sum.inr (k.1,k.2+1)) k

noncomputable def pos : Equiv.Perm J :=
  let d : Equiv.Perm (Sigs F U) := {
    toFun := resp
    invFun := resp
    left_inv k := by
      rcases k with k|⟨k,b⟩
      · rfl
      change Sum.inr (k,b+1+1)= _
      rw [add_assoc,show (1:B)+1=0 by decide,add_zero]
    right_inv k := by
      cases k with
      | inl => rfl
      | inr x =>
        obtain ⟨x,b⟩ := x
        change Sum.inr (x,b+1+1) = _
        rw [add_assoc,show (1:B)+1=0 by decide,add_zero] }
  p.symm.trans (d.trans p)
@[simp] theorem still k : pos p (alone p k)=alone p k := by
  unfold pos alone
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl
@[simp] theorem spill k b : pos p (mate p k b)= mate p k (b+1) := by
  unfold pos mate
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl
@[simp] theorem neutral j : pos p (pos p j)=j :=
  (pos p).symm_apply_apply j

noncomputable def ret (x : Addr J) : Addr J := x ∘ pos p
noncomputable def dx (x : Addr J) (k : F) := x (alone p k)
noncomputable def lo (x : Addr J) (k : U) := x (mate p k 0)
noncomputable def hi (x : Addr J) (k : U) := x (mate p k 1)
@[simp] theorem retain x : ret p (ret p x) = x := by ext; simp [ret]

variable [Fintype J] [DecidableEq J] [Fintype F] [Fintype U]
noncomputable def q (x : Addr J) : Clock :=
  (∑ k,digit (dx p x k)) + ∑ k, exp2 (lo p x k * hi p x k)

end Pin
-- methods dot and W
variable {R:Type} [CommRing R] (c : Quarter R)
namespace Pin
variable [Fintype J] [DecidableEq J] [Fintype F] [Fintype U] [DecidableEq F] [DecidableEq U]
variable (p : Pin J F U)
noncomputable abbrev D (a : Addr J) : R := c.ph (q p a)
end Pin
end Curtain

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earth_Splint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Earth
open Code Loom Strip Strip.Optic Strip.Dims Adic Net Net.Tensor Net.Walsh Phase Packed
open Finset Matrix
noncomputable section
variable {p t : Tape} {m n : ℕ}
noncomputable def splint (n m) :
    Adopt ((line 2 n).cart (line 2 m)) (line 2 (n+m)) :=
  (((bolt _).back.split (bolt _).back).thenDo (Loom.spire _ m n)).thenDo (bolt _)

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
open Code Loom Strip Strip.Dims Strip.Optic Adic Net Net.Tensor Net.Walsh Phase Packed Dusk
open Matrix Finset
variable {I J W L : Type}
  [Fintype J]
  [DecidableEq J]
  [Fintype W]
  (R : Series W)
variable {r : Regime I} (p v : I→Tape) (K e m w U : I→ℕ) {T:I→ Type} (s : (i:I)→Series (T i))
variable (hp : Told r p)
  (hv : Told r v)
variable (H : r.Has (tally ∘ K)) (n : r.Has (tally ∘ e)) (B : r.Has (tally ∘ m)) (y : r.Has (tally ∘ w))
variable (l : ∀i,1≤e i)
variable (t : ∀ i,(s i).count*(w i+1)≤U i) (f : ∀i,safe (e i) (K i)) (h : ∀i,e i≤w i+1)

noncomputable section
noncomputable abbrev spec (i:I) := comfort (p i) (v i) (m i)
end
end Earth

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Scanner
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
noncomputable abbrev Solo := Tally
noncomputable abbrev Alliance := Tally × Tally
noncomputable abbrev Report := List Solo × List Alliance

noncomputable section
noncomputable def skim (x : Raw 2 × Tally) := (x.1.drop x.2.length).headD 0
@[fun_prop]
theorem easy_skim : Easy skim := by
  have a : Easy (fun p : Raw 2=>p.headD 0) :=
    by simpa only [toll,List.reverse_reverse] using Easy.reverse.compose facile_toll
  exact (Easy.exchange.compose (easy_cut Easy.identity).sndCompose).compose a

noncomputable def take1 (x : Raw 2 × Tally) := readX (skim x)
@[fun_prop] theorem take1_easy : Easy take1 := easy_skim.compose (Easy.finite (fun (a : Fin 2)=> readX a))
noncomputable def hitch (x : Fin 2 × Fin 2) : Clock := exp2 ((x.1:B)*(x.2:B))
noncomputable def take2 (x : Raw 2 × Alliance) :=
    hitch (skim (x.1,x.2.1),skim (x.1,x.2.2))
@[fun_prop] theorem take2_easy : Easy take2 := by
  have z := Easy.finite hitch
  unfold take2
  apply Easy.compose _ z; fun_prop

section
variable {T X Y : Type} [Codec T] [Codec X] [Codec Y]
-- move to Code later. lock t.map x
noncomputable def stripes (f : X×T→Y) (g:X×List T) := g.2.map (fun t=> f (g.1,t))
@[fun_prop] theorem flatten_stripes (f : X × T → Y) (x0 : X) (a:T) (h : Easy f) : Poly (stripes f) := by
  let w := fun (g:X×List T)=> (g.2.map (fun _=>g.1),g.2)
  have q (p : X) (t : List T) :
      lock f x0 a (t.map (fun _=> p),t)=t.map (fun s=> f (p,s)) := by
    -- use fair map
    unfold lock
    have v := IntegerMultiplication.Code.fair (fun _=>p) id t x0 a
    simp only [List.map_id] at v
    rw [v,List.map_map]; rfl
  have e : Poly w := by
    have d :
        Poly (fun g : X×List T => (ruler g.2).map (fun _=> g.1)) :=
      ((Easy.pair (by fun_prop) Easy.fst).poly).compose chamber
    simp only [ruler,List.map_map] at d
    exact d.pair Easy.snd.poly
  unfold stripes
  simpa only [w,q,stripes] using e.compose (easy_lock f h x0 a).poly
end

noncomputable def space (p : Raw 2 × Report) : Clock :=
  count4 (stripes take1 (p.1,p.2.1)++stripes take2 (p.1,p.2.2))
@[fun_prop]
theorem measure : Poly space := by
  have a := flatten_stripes take1 [] [] take1_easy
  have q := flatten_stripes take2 [] ([],[]) take2_easy
  unfold space
  apply Poly.compose _ easy_count.poly
  fun_prop

end

end Curtain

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

omit e

open Code Code.Iter
-- compile reports by list filter+map
noncomputable def title (s : Bool) (x : Roll×Count) :=
  bif s then decide (x.2.length=(star x).length) else decide (x.2.length<(star x).length)
@[fun_prop] theorem poly_t (d) : Poly (title d) := by
  unfold title
  cases d
  · exact (Easy.snd.poly.pair pyS).compose (small_easy.poly)
  exact (Easy.snd.poly.pair pyS).compose (linked.poly)
noncomputable def playbill (v:Roll×Bool) :=
  (polyPush (fun x=>
    bif title v.2 x then [x.2] else []) (v.1,lineup (ruler v.1))).flatten
-- fix v.2
theorem bills (d) : Poly (fun v:Roll=> playbill (v,d)) := by
  unfold playbill
  have a := Poly.push ([]:Roll) ([]:Count)
    (show Poly (fun x:Roll×Count=> bif title d x then [x.2] else []) by have u:=poly_t d; fun_prop)
  have h : Poly (fun v:Roll=> lineup (ruler v)) := (Easy.ruler Easy.identity).poly.compose poly_line
  exact (((Poly.identity.pair h).compose a).compose Easy.flatten.poly)

noncomputable def billrun (s : Roll) : Report :=
  (playbill (s,true), polyPush (fun x=> (x.2,star x)) (s,playbill (s,false)))
@[fun_prop] theorem poly_run : Poly billrun := by
  unfold billrun
  have r := Poly.push ([]:Roll) ([]:Count) (Easy.snd.poly.pair pyS)
  have j : Poly (fun s:Roll=>playbill (s,false)) := bills _
  have d : Poly (fun s:Roll=>playbill (s,true)) := bills _
  fun_prop
end Curtain

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Flux
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Dusk.halve _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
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

noncomputable def charm : Net.Walsh.Field J R := WalshM * diagonal (D c p)
noncomputable def bar : Net.Walsh.Field J R := WalshI c * diagonal (D c p)

@[simp] theorem chi (x y : Addr J) :
    charm c p x y = WalshM x y * D c p y := by
  simp [charm,Matrix.mul_apply,Matrix.diagonal_apply]
@[simp] theorem rho (x y : Addr J) :
    bar c p x y = WalshI c x y * D c p y := by
  simp [bar,Matrix.mul_apply,Matrix.diagonal_apply]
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
open Adic Net Net.Tensor Net.Walsh Phase Packed
open Matrix Finset

noncomputable section
-- normalize all
noncomputable def unsung (x : Report × Dusk.Pair) :=
  lift_run (Earth.badge (ruler x.1.1),moon (ruler x.1.2,x.2))
@[fun_prop] theorem un_easy : Easy unsung := by
  unfold unsung
  have h := badge_easy
  fun_prop
-- but delivering report is O(poly p) PER COEFFICIENT, cannot use unsung full! supply tally lengths only
noncomputable def freed (x : (Tally × Tally) × Dusk.Pair) :=
  lift_run (Earth.badge x.1.1,moon (x.1.2,x.2))
@[fun_prop] theorem free_easy : Easy freed := by unfold freed; have h := badge_easy; fun_prop

variable {I J W L : Type}
  [Fintype J]
  [DecidableEq J]
  [Fintype W]
  (R : Series W)
variable {r : Regime I} (p v : I→Tape) (K e m w U f z : I→ℕ) {T:I→ Type} (s : (i:I)→Series (T i))
variable (hp : Told r p)
  (hv : Told r v)
variable (H : r.Has (tally ∘ K)) (n : r.Has (tally ∘ e)) (B : r.Has (tally ∘ m)) (y : r.Has (tally ∘ w))
variable (l : ∀i,1≤e i) (m0 : ∀i,m i≤K i)
variable (t : ∀ i,(s i).count*(w i+1)≤U i) (a₀ : ∀i,safe (e i) (K i)) (h : ∀i,e i≤w i+1)
noncomputable abbrev V (i:I) := e i*K i+m i

end
end Curtain

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Staff_Nat
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Staff
open Strip Code Loom Dims Iter

variable {I : Type} (r : Regime I)
variable {r}

namespace Realizes
variable {u v : I→ℕ} (x : Realizes r u) (y : Realizes r v)
include x y
theorem below :
    Classified r (fun i=> u i<v i) := by
  refine ⟨fun i=> decide (u i<v i),?_,fun i=>by simp⟩
  simpa only [Function.comp_def,Realizes,box,Iter.small,tally_length] using (Regime.Has.pair x y).ez (Iter.small_easy (X:=Unit) (Y:=Unit))
theorem select {p : I→Prop} [DecidablePred p] (t:Classified r p) :
    Realizes r (fun i=> if p i then u i else v i) := by
  obtain ⟨s,h,e⟩ := t
  have z := (h.pair (Regime.Has.pair y x)).ez (Easy.ifst Easy.fst Easy.snd)
  unfold Realizes
  convert z using 1
  all_goals try with_reducible_and_instances rfl
  funext i
  cases u:s i <;> have r:=e i <;> simp [u ▸ r]
end Realizes

namespace Realizes
variable {r : Regime I} {x y : I→ℕ} (v : Realizes r x) (w : Realizes r y)
include v w
theorem rem :
    Realizes r (fun i=>x i%y i) := by
  simpa only [Realizes,Function.comp_def,quot_r] using
    (Regime.Has.pair v w).thenDo stable_q.sndCompose
end Realizes
-- transfer Realizes premise across any Has tally from back transport
end Staff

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
variable {I J W L : Type}
  [Fintype J]
  [DecidableEq J]
  [Fintype W]
  (R₁ : Series W)
variable {r : Regime I} (p t : I→Tape) (N K e m w : I→ℕ)
structure Slice (r : Regime I) (N K e m w:I→ℕ) : Prop where
  kn : Realizes r K
  en : Realizes r e
  mn : Realizes r m
  shape : N = V K e m
  pos i : 1≤e i
  small i : m i≤K i
  lock i : Phase.safe (e i) (K i)
  range_ i : e i≤w i+1
  area i : N i≤w i+1
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Gloss
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Strip Loom Dims Code Iter Adic Packed Net Net.Walsh Phase Axon Earth Staff Dusk Bits
variable {I : Type} {r : Regime I}
variable (p t:I→Tape)
  (f g j y w : I→ℕ)
  (F:Realizes r f)
  (G:Realizes r g)
  (J:Realizes r j)
  (Y:Realizes r y)

noncomputable section
-- q⊕u inner product exact then resize
noncomputable def switch0 (x:Fin 2) : Bool := decide (x.val=1)
noncomputable def tone (x : Raw 2) : Word :=
  x.reverse.map switch0
@[fun_prop] theorem poly_tone : Poly tone :=
  (Easy.reverse.compose (Easy.finite switch0).mapping).poly

noncomputable def boundary (x : Tally× Raw 2) : Word :=
  tone (cutLists (()::x.1,x.2)).2
@[fun_prop] theorem boundary_p : Poly boundary := by
  unfold boundary
  exact ((easy_cut ((show Easy (fun i : Tally × Raw 2=> ()::i.1) from by fun_prop).pair Easy.snd)).sndCompose.poly).compose poly_tone
variable {n m : ℕ}

noncomputable abbrev Clip := Tally × Word × Raw 2
noncomputable def multiplier (x : Clip) := product (x.2.1,boundary (x.1,x.2.2))
noncomputable def lightest (x : Clip) : Word :=
  bif switch0 (Iter.pick 0 (x.2.2,x.1)) then multiplier x else []
@[fun_prop] theorem poly_l : Poly lightest := by
  have n := (Easy.finite switch0).poly
  have e := (facile (0:Fin 2)).poly
  unfold lightest multiplier
  fun_prop

noncomputable def sumN (v:List Word) := v.foldl (fun a b=>Bits.add (a,b)) []
theorem gain (v:List Word) (b : Word) :
    let Z := v.foldl (fun a b=>Bits.add (a,b)) b
    (size Z ≤ 3*size v+size b) ∧ Bits.value Z=(v.map Bits.value).sum + Bits.value b := by
  dsimp only
  induction v generalizing b with
  | nil=> simp
  | cons a v ih=>
    specialize ih (Bits.add (b,a))
    simp only [List.map_cons,List.foldl_cons,List.sum_cons,size_cons]
    rw [add_val] at ih
    have y := ih.1
    rw [size_word (add (b,a)),add_length] at y
    simp only [size_word] at y ⊢
    constructor
    · omega
    exact ih.2.trans (by omega)
@[fun_prop] theorem sumN_p : Poly sumN := by
  unfold sumN
  refine Poly.compose (g:=fun x:List Word × Word=> x.1.foldl (fun a b=>Bits.add (a,b)) x.2) ((Poly.identity).pair (Code.Poly.const (X:=List Word) ([]:Word))) ?_
  apply Poly.fold_left (f:=Bits.add) ((easy_add Easy.identity).poly) 4 1
  intro p i h
  obtain ⟨s,h⟩ := h
  have e := size_append_right i s
  have r := (gain i p.2).1
  rw [pow_one,size_prod,← h]
  omega

noncomputable def wrap (x : (Tally × Tally) × (List Word × List (Raw 2))) :=
  let v := sumN (polyPush (fun (i : Tally × Word×Raw 2)=> lightest i) (x.1.1,lock id ([]:Word) ([]:Raw 2) x.2))
  Bits.resize (x.1.2,Bits.shift (x.1.1,v))
@[fun_prop] theorem polyWrap : Poly wrap := by
  have h := Poly.push ([]:Tally) (([]:Word),([]:Raw 2)) poly_l
  have q := (easy_lock id Easy.identity ([]:Word) ([]:Raw 2)).poly
  have P : Poly Bits.resize := (easy_resize Easy.identity).poly
  have Z : Poly Bits.shift := (easy_shift Easy.identity).poly
  unfold wrap; dsimp only [id_eq]
  fun_prop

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

theorem logBound (n : ℕ) : 2^Nat.clog 2 n ≤ 2*(n+1) := by
  cases n with
  | zero => simp
  | succ n =>
    by_cases e : 1 < n+1
    · have h : 0 < Nat.clog 2 (n+1) := Nat.clog_pos (by decide) e
      have t : 2^(Nat.clog 2 (n+1)).pred < n+1 :=
        Nat.pow_pred_clog_lt_self (by decide) e
      rw [show Nat.clog 2 (n+1)=(Nat.clog 2 (n+1)).pred+1 from (Nat.succ_pred_eq_of_pos h).symm,pow_succ]
      omega
    · have : n=0 := by omega
      subst n; simp

noncomputable def beta n := max 1 (Nat.clog 2 n)
noncomputable def height n := Nat.clog 2 (4*beta n) /32 +1
noncomputable def lanes n := (2:ℕ)^height n
noncomputable def budget n := lanes n^32
-- eventual lower bounds

theorem lanes_pos (n) : 0 < lanes n := Nat.pow_pos (by decide)
theorem budget_p (n) : 0 < budget n := Nat.pow_pos (lanes_pos _)
theorem budget_shape (n) : budget n=2^(height n*32) := by rw [budget,lanes,pow_mul]

theorem four_beta (n): 4*beta n ≤ budget n := by
  rw [budget_shape]
  apply (Nat.le_pow_clog (b:=2) (by decide) _).trans
  apply Nat.pow_le_pow_right (by decide)
  unfold height
  omega

theorem beyond (n) : budget n ≤ 2^36 * beta n := by
  rw [budget_shape]
  have h : height n*32 ≤ 32+Nat.clog 2 (4*beta n) := by unfold height; omega
  have w : 0< beta n := by unfold beta; omega
  apply (Nat.pow_le_pow_right (n:=2) (by decide) h).trans
  rw [pow_add]
  have l := logBound (4*beta n)
  norm_num1 at *
  omega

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

/-- upper division -/
noncomputable def rise (n a:ℕ) := (n+a-1)/a

theorem rise_lower {a n} (h : 1≤a) : a*rise n a < n+a := by
  let b := n+a-1
  have u : b%a + a*rise n a = b := Nat.mod_add_div b a
  unfold b at *; omega
theorem rise_le {a n} (h : 1≤a) : rise n a ≤ n := by
  have v := rise_lower (a:=a) (n:=n) h
  by_contra! e
  have t : a*(n+1)≤ a*rise n a := Nat.mul_le_mul_left _ e
  nlinarith [Nat.mul_le_mul_right n h]

noncomputable def amount n := rise n (budget n)
noncomputable def total n := Nat.clog 2 (4*amount n)
noncomputable def span_ n := rise (total n) (lanes n)
noncomputable def slack n := lanes n*span_ n-total n
noncomputable def reach n := span_ n-slack n
noncomputable def load n := (2:ℕ)^total n
noncomputable def wall n := (2:ℕ)^span_ n
noncomputable def room n := (2:ℕ)^reach n

theorem amount_l (n) : amount n ≤n := rise_le (budget_p n)

theorem total_below (n) : total n ≤ beta n+2 := by
  rw [total,Nat.clog_le_iff_le_pow (by decide),pow_add,mul_comm (2^_) (2^_)]
  have t : n ≤ 2^beta n := (Nat.le_pow_clog (b:=2) (by decide) n).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..))
  exact Nat.mul_le_mul_left _ ((amount_l n).trans t)

theorem split_lo (n) : lanes n*span_ n < total n+lanes n :=
  rise_lower (lanes_pos n)
-- wall ≤2^p needs sharpen
theorem wall_small (n) : lanes n*span_ n ≤ budget n := by
  have h := split_lo n
  have b := total_below n
  have g := four_beta n
  -- prove 2*lanes ≤ budget, beta≥2 or height >=1 -> room
  have x : 1 ≤ height n := by unfold height; omega
  let d := lanes n
  have d₁ : 2≤ d :=
    (show 2≤2^(1:ℕ) by decide).trans (Nat.pow_le_pow_right (n:=2) (by decide) x)
  have y : 2*d ≤ budget n := by
    refine (Nat.mul_le_mul_right d d₁).trans ?_
    rw [← pow_two]; exact Nat.pow_le_pow_right (lanes_pos n) (by decide : 2≤32)
  have w : 16 ≤ budget n :=
    (show 16 ≤ (2:ℕ)^4 by decide).trans ((Nat.pow_le_pow_left d₁ 4).trans
      (Nat.pow_le_pow_right (lanes_pos n) (by decide : 4 ≤ 32)))
  unfold d at *; omega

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

-- K contour
noncomputable def giant:ℕ := 2^90
noncomputable def level n := height n / giant
noncomputable def chunk n := (2:ℕ)^level n
noncomputable def batches n := span_ n/chunk n - 1
noncomputable def border n := chunk n + span_ n%chunk n
noncomputable def scouts n := lanes n-2
noncomputable def facing n := scouts n*span_ n
noncomputable def faces n := facing n/chunk n

theorem level_le (n) : level n ≤ height n := Nat.div_le_self _ _
theorem chunk_l (n) :
    chunk n ≤ lanes n := Nat.pow_le_pow_right (by decide) (level_le n)
theorem chunk_pos (n) : 0 < chunk n := pow_pos (by decide) _

theorem face_margin (n) : faces n ≤ facing n ∧ facing n ≤ budget n :=
  ⟨Nat.div_le_self _ _,le_trans (Nat.mul_le_mul_right _ (show scouts n ≤ lanes n from Nat.sub_le _ _)) (wall_small n)⟩

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Spacing
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Nat URL-gap construction from project independent variant Docs/Roadmap. -/
namespace Param

structure Margin (d t s : ℕ) : Prop where
  above : (8*d-2)*t ≤ (8*d)*s
  below : (8*d)*s ≤ (8*d-1)*t

-- short odd square
noncomputable def high8 (d : ℕ) := 8*d
noncomputable def seed (d t : ℕ) := ((high8 d-1)*t)/(high8 d)
noncomputable def root_ d t := 2*(Nat.sqrt (seed d t)/2)-1

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Progression
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param

-- generate sizes inside full gap
noncomputable def red (d J : ℕ) := 2*Nat.factorial d*J
noncomputable def lift_ (d t D : ℕ) := (8*d-2)*t/(8*d*D)+1
noncomputable def stage (d t D i : ℕ) := (lift_ d t D+i)*D+1
end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Axis
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- CRT axis parameter stream. Index from 0. Short second from last when >=2.
Tapes use these formulas (not choose/min over relation). -/
namespace Param
open Filter

noncomputable def abbreviated n := lanes n-2
noncomputable def short n (i : ℕ) := i=abbreviated n
noncomputable instance decShort n i : Decidable (short n i) := Nat.decEq i (abbreviated n)
noncomputable def axle n i :=
  if short n i then reach n else span_ n
noncomputable def side n i := (2:ℕ)^axle n i
noncomputable def nugget n := max 1 (root_ (lanes n) (room n))
noncomputable def moduli n i :=
  if short n i then (nugget n)^2 else stage (lanes n) (wall n) (red (lanes n) (nugget n)) i

theorem sides (n i) :
    side n i= if short n i then room n else wall n := by
  unfold side axle; split <;> rfl

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Space
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param
open Filter Finset

noncomputable abbrev Direction n := Fin (lanes n)
noncomputable def modSize n := ∏ i : Direction n, moduli n i.val
noncomputable def landscape n := ∏ i : Direction n, side n i.val

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Scale_Season
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Scale
open IntegerMultiplication.Fourier Param Filter

noncomputable def P(n:ℕ) := Param.budget n
noncomputable def F(n:ℕ) := 4096*P n
noncomputable def W(n:ℕ):= 8192*P n
noncomputable def H0:ℕ:=5000
noncomputable abbrev ell (n):=Param.span_ n

/-- Structural assumptions throughout large case. Other eventual conditions may be adjoined.
Filter lift maps to obtain for variant indices. -/
structure Season (n:ℕ) : Prop where
  scatter : 64*(H0+20) ≤ lanes n
  budget_ i (v:i<lanes n): budget n ≤ moduli n i
  margin i (v:i<lanes n) : Margin (lanes n) (side n i) (moduli n i)
  odd i (v:i<lanes n) : Odd (moduli n i)
  volume : landscape n=load n
  enough : load n ≤ 2*modSize n
  wide : P n*load n≤32*n
  face : 1≤faces n
  batch : chunk n≤ span_ n ∧ batches n * chunk n + border n = span_ n
  safe : Phase.safe (scouts n) (chunk n) ∧ Phase.safe (scouts n) (border n) ∧
      Phase.safe (faces n) (chunk n)
  shortWidth : reach n+slack n=ell n
  warm : 1≤ reach n

namespace Season
variable {n:ℕ} (h:Season n)
include h
theorem dim : 3≤lanes n := by have t := h.scatter; unfold H0 at t; omega
end Season
end Scale

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cap_Mix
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
noncomputable abbrev Bounds (d:ℕ) := Fin d → ℕ
noncomputable abbrev Vector_ {d} (s:Bounds d) := (i:Fin d)→Fin (s i)
noncomputable def space (s:Bounds d) := ∏ i,s i
noncomputable def body (s:Bounds (d+1)) : Bounds d:= fun i=> s i.succ
noncomputable def base (s:Bounds d) (i:Fin d) :=
  ∏ j:Fin d,if j < i then s j else 1

@[simp] theorem base0 (s:Bounds (d+1)) : base s 0=1 := by
  unfold base; simp
@[simp] theorem base_next (s:Bounds (d+1)) (i:Fin d):
    base s i.succ=s 0 * base (body s) i := by
  unfold base body; rw [Fin.prod_univ_succ]
  simp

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
noncomputable def Lex (ia : A→A→Prop) (ib:B→B→Prop) (x y:A×B) :=
  ia x.1 y.1 ∨ x.1=y.1 ∧ ib x.2 y.2

noncomputable abbrev Runs (s:Series A) (L:A→A→Prop):=s.explore.Pairwise L

variable (s:Series A) (e:A≃B)

noncomputable abbrev Digit (n:ℕ):Fin n→Fin n→Prop:=fun i j=>i.val<j.val
variable {d:ℕ} {r : Bounds d}
noncomputable def Rise (a b:Vector_ r):Prop:=∃i : Fin d, Digit (r i) (a i) (b i) ∧ ∀j,j< i → a j=b j
noncomputable def Fall (a b:Vector_ r):Prop:=∃i : Fin d, Digit (r i) (a i) (b i) ∧ ∀j,i<j→a j=b j

noncomputable abbrev Vacant (r : Bounds 0) : Unit≃Vector_ r where
  toFun _:=fun i=>Fin.elim0 i; invFun _:=()
  left_inv _:=rfl;right_inv _x:=funext fun v=>v.elim0
noncomputable abbrev Expand (r:Bounds (d+1)):= (Fin.consEquiv (fun i:Fin (d+1)=>Fin (r i)))
noncomputable abbrev Contract (r:Bounds (d+1)):= (Equiv.prodComm _ _).trans (Expand r)

noncomputable def top : {d:ℕ}→(r:Bounds d)→ Series (Vector_ r)
| 0,r => Series.one.via (Vacant r)
| _d+1,r=> ((Series.natural (r 0)).cart (top (body r))).via (Expand r)
noncomputable def bot : {d:ℕ}→(r:Bounds d)→ Series (Vector_ r)
| 0,r => top r
| _d+1,r=> ((bot (body r)).cart (Series.natural (r 0))).via (Contract r)

end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cap_Harmony
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Cap
open Finset Complex IntegerMultiplication.Fourier
variable {d:ℕ} (s:Bounds d) (q:Fin d→ℤ)
noncomputable abbrev Along (s:Bounds d) := Vector_ s → ℂ

-- general reindexed tensor library
noncomputable def strand (k:(i:Fin d)→Spot (s i)→Spot (s i)→ℂ)
    (x:Along s) (v:Vector_ s) : ℂ :=
  ∑ y: Vector_ s,(∏ i,k i (v i) (y i))* x y

end Cap

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Carry_Many
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.IntegerMultiplication.Toom.reply_len _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sons_arguments _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Carry
open Code Bits

-- factors n! via formula list descending
noncomputable def chain_ (t:Tally) :=
  (((Iter.lineup t).map (fun i => ()::i)).map (fun s => born s.length)).reverse

@[fun_prop] theorem chainPoly : Poly chain_ :=
  ((Iter.poly_line.compose (Easy.mapping (f:=fun i:Tally=> ()::i) (by fun_prop)).poly).compose
    (easy_chart.mapping.poly)).rev
theorem chain_rule (p) :
    chain_ (tally (p+1)) = born (p+1)::chain_ (tally p) := by
  unfold chain_
  simp only [Iter.lined,List.ofFn_succ',Fin.val_castSucc,List.concat_eq_append,
    Fin.val_last,List.map_append,List.map_cons,List.length_cons,tally_length,
    List.map_nil,List.reverse_append]
  simp

noncomputable def factors (t:Tally) := count [true] (chain_ t)
@[fun_prop] theorem factorCost : Poly factors :=
  ((Code.Poly.const ([true]:Word)).pair chainPoly).compose countPoly
@[simp] theorem factors_v (p):
    value (factors (tally p))=Nat.factorial p := by
  unfold factors; rw [countVal]
  simp only [value_cons,d1,value_nil,Nat.mul_zero,Nat.add_zero, one_mul]
  induction p with
  | zero=>rfl
  | succ p ih=> rw [chain_rule,List.map_cons,List.prod_cons,birthValue,ih,Nat.factorial_succ]
end Carry

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Brief_Plan
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Brief
open Code Strip Carry Bits Staff Param
variable {I : Type} {r : Regime I} (n : I→ℕ)
structure Guide (r : Regime I) (n:I→ℕ) : Prop where
  amount_ : Figure r n

namespace Guide
variable (g:Guide r n)
include g
omit g in
theorem maximize {m t:I→ℕ} (h:Realizes r m) (v:Realizes r t) :
    Realizes r (fun i=>max (m i) (t i)) := by
  simpa only [max_def_lt] using v.select h (h.below v)
theorem logarithm : Realizes r (beta ∘ n) :=
  maximize (.fix _) g.amount_.short_log
theorem neck : Realizes r (height ∘ n) :=
  let z := Realizes.times (.fix 4) (g.logarithm n)
  Realizes.plus (Realizes.dividing
    (Figure.short_log (Figure.of_spoken z)) (.fix 32)) (.fix 1)

theorem cap :
    Dom r.scale (budget ∘ n) :=
  let u := ((Dom.const _ (2^36)).mul (Staff.diameter _ (g.logarithm n)))
  u.mono (fun _i=>beyond _)
theorem spread : Realizes r (lanes ∘ n) :=
  ((Figure.natural 2).repeated (g.neck n)).pay
    ((g.cap n).mono (fun i=>Nat.le_self_pow (by decide) _ : ∀ i,(lanes ∘ n) i≤(budget ∘ n) i))
theorem fund : Realizes r (budget ∘ n) :=
  ((Figure.of_spoken (g.spread n)).repeated (.fix 32)).pay (g.cap n)

theorem raise_ : Figure r (amount ∘ n) := by
  let x := Figure.of_spoken (g.fund n)
  exact ((g.amount_.added x).subtracted (.natural 1)).quotients x
theorem exSize :
    Realizes r (total ∘ n) :=
  ((Figure.natural 4).multiplied (g.raise_ n)).short_log
theorem tensorSize :
    Realizes r (span_ ∘ n) :=
  let t := g.spread n
  (((g.exSize n).plus t).minused (.fix 1)).dividing t
theorem missing :
    Realizes r (slack ∘ n) :=
  ((g.spread n).times (g.tensorSize n)).minused (g.exSize n)
theorem reducedTensor :
    Realizes r (reach ∘ n) :=
  (g.tensorSize n).minused (g.missing n)
theorem generator :
    Realizes r (chunk ∘ n) :=
  ((Figure.natural 2).repeated ((g.neck n).dividing (.fix giant))).pay
    ((diameter _ (g.spread n)).mono (fun i=>chunk_l (n i)))
theorem positions :
    Realizes r (scouts ∘ n) :=
  (g.spread n).minused (.fix 2)
end Guide
end Brief

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Brief_Mantissa
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Polynomial-sized signed integer code -/
namespace Brief
open Code Carry Grid Bits Staff Strip

noncomputable def register (w:Word): S := (false,w)
@[fun_prop] theorem positivist : Poly register := by unfold register; fun_prop

@[simp] theorem timeV (u v:S) :
    whole (times (u,v))=whole u*whole v := by unfold times whole; rw [tm_value,Nat.cast_mul, sign_r]; ring
theorem timeS (u v : S) :
    size (times (u,v)) ≤ size u+size v := by unfold times; rw [sign_area,sign_area,sign_area]; unfold dept; rw [tm_length]; dsimp only; omega

theorem plusS (x y:S) :
    size (_root_.OAI.Computability.IntegerMultiplication.Grid.plus (x,y)) ≤ size x+size y := by
  simp only [Grid.plus,minusMax,takePlus,takeSub, sign_area]
  cases u:decide (x.1=y.1) <;> cases v:Grid.borrow (x,y)
  <;> simp [dept, sub_length, add_length] <;> omega

-- is x ≥ 0? quadratic
noncomputable def negative (x:S): Bool :=
  x.1 && (lt_ ([],x.2))
@[fun_prop] theorem negativeP : Poly negative := by
  unfold negative
  exact Poly.compose ((Poly.identity.fstCompose).pair ((show Poly (fun x:S=> (([]:Word),x.2)) from by fun_prop).compose ltPoly)) (Easy.finite (fun x:Bool×Bool=>x.1&&x.2)).poly

noncomputable def before (x:S×S):Bool :=
  negative (_root_.OAI.Computability.IntegerMultiplication.Grid.plus (x.1,Grid.neg x.2))
@[fun_prop] theorem beforeP : Poly before :=
  (Easy.poly (f:=fun x:S×S=> _root_.OAI.Computability.IntegerMultiplication.Grid.plus (x.1,Grid.neg x.2)) (by fun_prop)).compose negativeP

noncomputable abbrev sq (x:S×Word) : S :=
  (x.1.1,(nat_div (x.1.2,x.2)).1)
@[fun_prop] theorem quotientP : Poly sq := by unfold sq; fun_prop

-- list sum and product
noncomputable def wave (x:List S): S := trek (fun i:Unit×S×S=> Grid.plus i.2) (x,(),false,[])
noncomputable def chains (x:List S) : S := trek (fun i:Unit×S×S=>times i.2) (x,(),false,[true])
@[fun_prop] theorem waveP : Poly wave := by
  unfold wave
  exact Poly.compose (show Poly (fun i:List S=> (i,(),false,([]:Word))) from by fun_prop)
    (polyTrek _ ((Easy.snd.compose easy_plus).poly) 1 (by intro _ x y; dsimp only; have h:=plusS x y; omega))
@[fun_prop] theorem chainsP : Poly chains := by
  unfold chains
  exact Poly.compose (show Poly (fun i:List S=> (i,(),false,([true]:Word))) from by fun_prop)
    (polyTrek _ (by fun_prop) 1 (by intro _ x y; have h:=timeS x y; dsimp only; omega))

noncomputable def stepper (x:S×Tally) := chains (x.2.map fun _=>x.1)
@[fun_prop] theorem stepP : Poly stepper := by
  have p : Poly (fun x:S×Tally=> x.2.map fun _=>x.1) := Easy.exchange.poly.compose Packed.chamber
  exact p.compose chainsP
end Brief

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Garden_Ground
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Generic polynomial time iterator for dyadic/integer table generation.
No assumption that iterating polynomial time routines is polynomial: *fixed width
at each temporary vector*. -/
namespace Garden
open Code Brief Grid Staff
noncomputable abbrev Rows := List S
noncomputable abbrev Brick := S × Rows
noncomputable abbrev F := Rows × S
noncomputable abbrev Plan := List Brick × S × Tally
-- also lock dot, truncate
noncomputable abbrev Z0 : S := (false,[])
noncomputable def dot (x:Rows × Rows) := Brief.wave (lock Brief.times Z0 Z0 x)
@[fun_prop] theorem dotP : Poly dot :=
  ((easy_zip Z0 Z0).poly.compose (Poly.maps _ Brief.timeP)).compose Brief.waveP

noncomputable def fire (x:F × Brick) :=
  Grid.plus (Brief.times (x.2.1,x.1.2),dot (x.2.2,x.1.1))
@[fun_prop] theorem fireP : Poly fire := by unfold fire; have v:= easy_plus.poly; fun_prop
noncomputable def light (x:Plan×F) : F :=
  ((polyPush fire (x.2,x.1.1)).map (fun y=>Grid.truncate0 (x.1.2.2,y)),
    Grid.truncate0 (x.1.2.2,Brief.times (x.1.2.1,x.2.2)))
@[fun_prop] theorem lamp : Poly light := by
  have H := Poly.push (([],Z0):F) ((Z0,[]):Brick) fireP
  have V := Poly.push ([]:Tally) Z0 Grid.easy_t.poly
  have t := Grid.easy_t.poly
  unfold light
  apply Poly.pair
  · change Poly (fun x : Plan×F=> polyPush Grid.truncate0 (x.1.2.2,polyPush fire (x.2,x.1.1)))
    fun_prop
  fun_prop

theorem list_caps {A:Type} [Codec A] (l:List A) (u:ℕ) (h:∀x∈l,size x ≤ u):
    size l≤(u+1)*l.length+1 := by
  induction l with
  | nil=>simp
  | cons a b ih=>
    have t := h a (by simp)
    have v:= ih (fun x h_=> h x (by simp [h_]))
    rw [size_cons,List.length_cons]
    nlinarith

theorem lightSize (p : Plan) (v : F) :
    size (light (p,v)) ≤12*(size p+1)^2 := by
  have a : p.1.length≤ size p := (duration p.1).le.trans (by rw [size_prod (x:=p)]; omega)
  have b : p.2.2.length≤ size p := (duration p.2.2).le.trans (by rw [size_prod (x:=p),size_prod (x:=p.2)]; omega)
  unfold light
  dsimp only; rw [size_prod]
  have S (x:S): size (truncate0 (p.2.2,x)) ≤2*size p+3 := by
    rw [← Code.recover_tally p.2.2,sign_area,t_len] -- rewrites in rhs p?
    omega
  dsimp only
  let r := (polyPush fire (v,p.1)).map (fun y=>truncate0 (p.2.2,y))
  have v0 : r.length=p.1.length := by simp [r,polyPush]
  have e := list_caps r (2*size p+3) (fun y h=> by obtain ⟨i,w,rfl⟩:= List.mem_map.mp h; exact S _)
  rw [v0] at e
  change size r+size (truncate0 _)+1 ≤ _
  have B := S (times (p.2.1,v.2))
  nlinarith [Nat.mul_le_mul_left (2*size p+3+1) a]

-- Poly iteration without hypotheses when sized by control
variable {C A:Type} [Codec C] [Codec A]
theorem sole (u k:ℕ) (f : C × A→A)
    (p: Poly f) (q : ∀ c x,size (f (c,x)) ≤ u*(size c+1)^k) :
    Poly (fun t:Tally× (C × A)=>
      ((fun a=> f (t.2.1,a))^[t.1.length]) t.2.2) := by
  let F (x : (C×A)×Unit):= (x.1.1,f x.1)
  have T : Poly F := by unfold F; fun_prop
  have p0 (l:Tally) (x:C) (p:A) :
      l.foldl (fun v b=> F (v,b)) (x,p)=(x,((fun a=> f (x,a))^[l.length]) p) := by
    induction l generalizing p with
    | nil=>rfl
    | cons b l ih=>
      change List.foldl _ (x,f (x,p)) l=_
      rw [ih,List.length_cons,Function.iterate_succ_apply]
  have W := Poly.fold_left T (u+3) (k+1) (fun s l e=> by
    rcases s with ⟨t,x,a⟩
    rw [size_prod,size_prod]
    dsimp only; rw [p0,size_prod]; dsimp only
    let w := size t+(size x+size a+1)+1+1
    change _ ≤ (u+3)*w^(k+1)
    have E : w≥1 := by unfold w; omega
    have a1 : w≤w^(k+1) := Nat.le_self_pow (by omega) _
    have X : size x+size a+1≤ w := by unfold w; omega
    cases h:l.length with
    | zero=> simp only [Function.iterate_zero_apply] <;> nlinarith
    | succ d=>
      rw [Function.iterate_succ_apply']
      let b := q x ((fun p:A=>f (x,p))^[d] a)
      have R : (size x+1)^k ≤ w^(k+1) := by
        gcongr
        all_goals omega
      nlinarith [Nat.mul_le_mul_left u R])
  -- reduce projections
  have e (i:Tally×C×A) :
      (List.foldl (fun v b=>F (v,b)) i.2 i.1).2 = ((fun a=> f (i.2.1,a))^[i.1.length]) i.2.2 := by cases i with | mk l v=> cases v with | mk c x => exact congrArg Prod.snd (p0 l c x)
  simpa only [e] using W.sndCompose
noncomputable def orbit (x:Tally × Plan × F) : F :=
  (fun v:F=>light (x.2.1,v))^[x.1.length] x.2.2
@[fun_prop] theorem polyOrbit : Poly orbit :=
  sole 12 2 light lamp lightSize
end Garden

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Brief_Fraction
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Brief
open Code Carry Bits Grid Staff Strip

noncomputable abbrev Ticket:= S × Word -- assume pos denom; all operations can preserve
noncomputable def fuse (x:Ticket×Ticket):Ticket :=
  (_root_.OAI.Computability.IntegerMultiplication.Grid.plus (times (x.1.1, register x.2.2),times (x.2.1,register x.1.2)),
    times0 (x.1.2,x.2.2))
@[fun_prop] theorem fuseP : Poly fuse := by unfold fuse; have v:=easy_plus.poly; fun_prop

noncomputable def sumTicket (x:List Ticket) :=
  x.foldl (fun s y => fuse (s,y)) ((false,([]:Word)),[true])

noncomputable abbrev cap (x:Ticket):=size x.2
theorem fuseS (i j:Ticket) :
    cap (fuse (i,j)) ≤ cap i+size j ∧
    size (fuse (i,j)) ≤ size i+cap i+4*size j+4 := by
  unfold cap fuse
  dsimp only
  rw [size_prod,size_word,tm_length]
  have A := timeS i.1 (register j.2)
  have B := timeS j.1 (register i.2)
  have p := plusS (times (i.1,register j.2)) (times (j.1,register i.2))
  have r (w:Word): size (register w)=size w+2 := by unfold register; rw [size_prod]; rw [show size (false:Bool)=1 from rfl]; dsimp only; omega
  rw [r] at A B
  rw [size_prod (x:=i)] -- j already
  rw [size_prod (x:= (Grid.plus (times (i.1,register j.2),times (j.1, register i.2)), times0 (i.2,j.2))),size_word (times0 (i.2,j.2)),tm_length]
  simp only [size_word] at *
  omega

theorem costTicket (x:List Ticket×Ticket) (y:List Ticket)
    (d:y <+: x.1) :
    size (y.foldl (fun s y=> fuse (s,y)) x.2) ≤ 16*(size x+1)^2 := by
  let W:=size x
  have u {i} (a:i∈x.1) :
      size i ≤ W := (Code.size_bel a).le.trans (by unfold W; simp; omega)
  have l : y.length≤W := le_trans (List.IsPrefix.length_le d) (le_trans (duration _).le (by unfold W; simp; omega))
  have G (z: List Ticket) (s:Ticket) :
      let t:=z.foldl (fun s y=>fuse (s,y)) s
      size t ≤ size s+(cap s+6*costSum size z+4)*z.length := by
    induction z generalizing s with
    | nil=> simp
    | cons a z ih=>
      dsimp only [List.foldl_cons]; rw [costSum_cons,List.length_cons]
      specialize ih (fuse (s,a))
      dsimp only at ih
      obtain ⟨v,w⟩:=fuseS s a
      apply ih.trans
      rw [Nat.mul_add,Nat.mul_one]
      have h := Nat.mul_le_mul_right z.length
        (by omega : cap (fuse (s,a))+6*costSum size z+4 ≤ cap s +6*(size a+costSum size z)+4)
      omega
  have b : costSum size y ≤ W := by
    obtain ⟨l,h⟩:=d
    have u := Code.costSum_le_length_size x.1
    change y++l=x.1 at h
    rw [← h,costSum_cat,List.length_append,h] at u
    unfold W; rw [size_prod]; omega
  have b1 : size x.2 ≤ W := by unfold W; rw [size_prod (x:=x)]; omega
  have b2 : cap x.2 ≤ W := le_trans (by rw [size_prod (x:=x.2)]; unfold cap; omega : cap x.2≤ size x.2) b1
  have E := G y x.2
  have P := Nat.mul_le_mul (by omega: cap x.2+6*costSum size y+4≤ W+6*W+4) l
  change _≤ 16*(W+1)^2
  nlinarith

@[fun_prop] theorem sumTicketP : Poly sumTicket := by
  unfold sumTicket
  exact ((Poly.pair (Code.Poly.identity (X:=List Ticket)) (Code.Poly.const (((false,([]:Word)),([true]:Word)):Ticket))).compose (Poly.fold_left fuseP 16 2 costTicket))
/-  Poly.compose (Poly.pair Code.Poly.identity (Code.Poly.const (((false,([]:Word)),([true]:Word)):Ticket)))
    (Poly.fold_left (by unfold fuse; have v:=easy_plus.poly; fun_prop) 16 2 costTicket) -/
end Brief

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Echo_Field
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Echo
open Cap IntegerMultiplication.Fourier Finset Scale Param
variable {d:ℕ} (s:Bounds d)
noncomputable abbrev Square := (i:Fin d) → Spot (s i) → Spot (s i) → ℂ

end Echo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Echo_Pad
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Echo
open Finset IntegerMultiplication.Fourier Cap
variable {s t:ℕ}
noncomputable abbrev glue (e:s≤t) := fun i:Spot s=> (⟨i.val,i.isLt.trans_le e⟩:Spot t)
noncomputable def hair {A:Type*} [Zero A] (f:Spot s→A) (a:Spot t) : A :=
  if h:a.val< s then f ⟨a.val,h⟩ else 0
@[simp] theorem glue_inj (e:s≤t) : Function.Injective (glue e) :=
  fun _i _j v=> Fin.ext (congrArg (@Fin.val t) v)
@[simp] theorem validGlue (e:s≤t) (i:Spot s) : (glue e i).val < s := i.isLt
@[simp] theorem collect {A:Type*} [Zero A] (e:s≤t) (f:Spot s→A) (i:Spot s):
    hair f (glue e i)=f i := by unfold hair; simp
-- any pi dimension
variable {d:ℕ} {n m : Bounds d}
noncomputable abbrev patch (e:n≤ m) (v:Vector_ n):Vector_ m := fun i=> glue (e i) (v i)

noncomputable def Valid (n:Bounds d) (x:Vector_ m):Prop := ∀ i,(x i).val < n i
noncomputable def recover (n:Bounds d) (x:Vector_ m) (h : Valid n x) : Vector_ n:=fun i=>⟨(x i).val,h i⟩
@[simp] theorem unpack (e:n≤ m) (x:Vector_ n) (h : Valid n (patch e x)):
    recover n (patch e x) h=x := rfl
@[simp] theorem box (e:n≤ m) (x:Vector_ m) (h:Valid n x):
    patch e (recover n x h)=x:= rfl

noncomputable def cast_ (k:Square n) : Square m :=
  fun i x y=> hair (fun x' => hair (k i x') y) x
@[simp] theorem cast_eq (e:n≤ m) (k:Square n) (x y:Vector_ n) (i:Fin d):
    cast_ k i (patch e x i) (patch e y i)=k i (x i) (y i) := by unfold cast_ patch; rw [collect,collect]
end Echo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Echo_Sample
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Echo
open Finset Scale Param IntegerMultiplication.Fourier Cap
open scoped BigOperators ComplexConjugate
noncomputable section
-- linear forms in padded layout, one axis
variable {s t:ℕ} [NeZero s] [NeZero t]
noncomputable abbrev Local t:= Spot t→Spot t→ℂ
noncomputable def page (L: Local t) (x : Arr t ℂ) (i : Spot t) : ℂ :=
  ∑ j,L i j * x j
noncomputable def after (B A: Local t) : Local t := fun i j=> page B (fun a=> A a j) i
omit [NeZero t] in
@[simp] theorem after_page (B A: Local t) (x:Arr t ℂ):
    page (after B A) x=page B (page A x) := by
  funext i; unfold page after; unfold page
  simp_rw [sum_mul,mul_sum,mul_assoc]; rw [sum_comm]

end
end Echo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Echo_Global
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Echo
open Finset Scale Param IntegerMultiplication.Fourier Cap
open scoped ComplexConjugate
noncomputable abbrev criterion (n:ℕ) : Cap.Bounds (lanes n):= fun i=> side n i

end Echo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cone_Stroke
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Cone
open Finset Scale Grid Dusk
variable {n:ℕ}
noncomputable abbrev G (n:ℕ) := Grain (W n)
noncomputable def look (n) (x:G n): ℂ := meaning (Scale.F n) (W n) x
@[simp] theorem lookingZero (n):look n 0=0 := by
  unfold look meaning
  rw [← map_zero (wrapMap (W n)), Grid.recovers _ (show focus (W n) 0 from by
    unfold focus Grid.tiny; simp),map_zero, zero_div]

end Cone

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Echo_Shade
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Echo
open Finset Cap IntegerMultiplication.Fourier
variable {d:ℕ} {n:Bounds d}

variable (k:Square n)
noncomputable def profile (l:List (Fin d)) : Square n :=
  fun i=> if i ∈ l then k i else fun x y=>if x=y then 1 else 0

theorem deltaProd (x y:Vector_ n) :
    ∏ i,(if x i=y i then (1:ℂ) else 0) =
    if x=y then 1 else 0 := by
  classical
  split
  · next p=> subst y; simp
  · next p =>
    obtain ⟨i,t⟩ : ∃ i,x i≠y i := not_forall.mp (fun h=>p (funext h))
    apply prod_eq_zero (mem_univ i); rw [ite_eq_right t]

@[simp] theorem erased (v:Along n) :
    strand n (profile k []) v = v := by
  classical
  funext x
  unfold strand profile
  simp only [List.not_mem_nil,↓reduceIte]
  simp_rw [deltaProd]
  simp

end Echo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Prism
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Halo
open Param Scale Echo Cap IntegerMultiplication.Fourier Finset
variable (n:ℕ)
noncomputable abbrev Focn := scouts n
noncomputable abbrev Scouts := Fin (Focn n)

noncomputable abbrev sucV := Spot (room n)
noncomputable abbrev dayV := Spot (wall n)
noncomputable abbrev primeV := Scouts n→ dayV n
noncomputable abbrev Jade := primeV n×sucV n×dayV n
noncomputable abbrev Tri := Vector_ (criterion n)
variable {n} (h:Season n)

noncomputable def rook (j : Scouts n) : Direction n :=
  ⟨j.val,Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩
noncomputable def near : Direction n :=
  ⟨Focn n,by have v:= h.dim; unfold Focn scouts; omega⟩
noncomputable def rear : Direction n :=
  ⟨Focn n+1,by have v:= h.dim; unfold Focn scouts; omega⟩

theorem rook_f (j : Scouts n) : criterion n (rook j)=wall n := by
  apply Eq.trans (sides _ _) (ite_eq_right ?_)
  have v:= j.isLt
  unfold short abbreviated rook
  change j.val ≠ _
  exact Nat.ne_of_lt v
theorem near_s : criterion n (near h)=room n := Eq.trans (sides _ _) (ite_eq_left rfl)
theorem rear_f : criterion n (rear h)=wall n := by
  apply Eq.trans (sides _ _) (ite_eq_right ?_)
  change Focn n+1 ≠ Focn n
  omega

-- induction on directions
include h
theorem cases_ (f:Direction n→Prop) (P:∀j:Scouts n,f (rook j))
    (S:f (near h)) (R:f (rear h)) (i:Direction n) : f i := by
  by_cases k:i.val<Focn n
  · exact P ⟨i.val,k⟩
  by_cases b:i.val=Focn n
  · rwa [show i=near h from Fin.ext b]
  have v:= i.isLt
  have w:= h.dim
  have Q:Focn n=lanes n-2:=rfl
  have A:i=rear h := Fin.ext (show i.val=Focn n+1 by omega)
  rwa [A]

-- positional packing
noncomputable abbrev splitter (x:Tri n) : Jade n :=
  (fun i=>Fin.cast (rook_f i) (x (rook i)),
    Fin.cast (near_s h) (x (near h)),
    Fin.cast (rear_f h) (x (rear h)))

noncomputable def numeral (x:Jade n) (i:Direction n):ℕ :=
  if k:i.val<Focn n then (x.1 ⟨i,k⟩).val else if i=near h then x.2.1.val else x.2.2.val

@[simp] theorem numeralP (x:Jade n) (i:Scouts n): numeral h x (rook i)=(x.1 i).val :=
  dite_eq_left i.isLt
@[simp] theorem numeralS (x:Jade n): numeral h x (near h)=x.2.1.val := by
  unfold numeral; rw [dite_eq_right (by exact lt_irrefl _),ite_eq_left rfl]
@[simp] theorem numeralR (x:Jade n): numeral h x (rear h)=x.2.2.val := by
  unfold numeral
  rw [dite_eq_right (by change ¬ Focn n+1<Focn n; omega),ite_eq_right (by
    intro e; have := congrArg Fin.val e
    change Focn n+1=Focn n at this
    omega)]

theorem scope_n (x:Jade n) (i:Direction n): numeral h x i < criterion n i := by
  refine cases_ h (fun i=>numeral h x i < criterion n i) ?_ ?_ ?_ i
  · intro v; rw [numeralP,rook_f]; exact (x.1 v).isLt
  · rw [numeralS,near_s h]; exact x.2.1.isLt
  rw [numeralR,rear_f h]; exact x.2.2.isLt
noncomputable abbrev gluer (x:Jade n) : Tri n := fun i=> ⟨_,scope_n h x i⟩

noncomputable def prism : Tri n≃ Jade n where
  toFun := splitter h
  invFun := gluer h
  left_inv x := funext (cases_ h (fun i=> gluer h (splitter h x) i=x i)
    (fun j=>Fin.ext (numeralP h _ j))
    (Fin.ext (numeralS h _))
    (Fin.ext (numeralR h _)))
  right_inv x := Prod.ext (funext fun j=>Fin.ext (numeralP h _ j))
    (Prod.ext (Fin.ext (numeralS h x)) (Fin.ext (numeralR h x)))

-- tensor prod split via image direction type
noncomputable abbrev rays := Scouts n⊕ Bool -- false short
noncomputable def origin (i:Direction n): rays (n:=n) :=
  if e:i.val<Focn n then Sum.inl ⟨_,e⟩ else Sum.inr (decide (i=rear h))

@[simp] theorem originP (j:Scouts n) : origin h (rook j)=Sum.inl j:= dite_eq_left j.isLt
@[simp] theorem originR : origin h (rear h)=Sum.inr true:= by
  unfold origin; rw [dite_eq_right (by change ¬ Focn n+1<Focn n; omega)]
  simp
@[simp] theorem originS : origin h (near h)=Sum.inr false:= by
  unfold origin; rw [dite_eq_right (by exact lt_irrefl _)]
  simp only [Sum.inr.injEq,decide_eq_false_iff_not]
  intro i; have := congrArg Fin.val i
  change Focn n=Focn n+1 at this; omega

end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Group
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Halo
open Param Scale Echo Cap IntegerMultiplication.Fourier Finset Cone Grid Axon
noncomputable section
variable {n k f:ℕ}
section slit
variable {X S α:Type}
-- abstract pulls along oriented group
noncomputable def orbit (e : Tri n ≃ X × S) (o:(X→α)→X→α) : (Tri n→α)→Tri n→α :=
  fun g i=>
    let u:=e i
    o (fun v=>g (e.symm (v,u.2))) u.1
@[simp] theorem cup (e : Tri n ≃ X × S) (o:(X→α)→X→α) (x:Tri n→α) (a:X) (s:S) :
    orbit e o x (e.symm (a,s)) = o (fun b=>x (e.symm (b,s))) a := by simp only [orbit,Equiv.apply_symm_apply]

end slit
end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Strand
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Halo
open Param Scale Echo Cap IntegerMultiplication.Fourier Finset Cone Grid Axon
noncomputable section
variable {n:ℕ} (h:Season n)
variable (x:primeV n)
  (y:sucV n)
  (z:dayV n)
noncomputable abbrev uX x y z:=gluer h (x,y,z)

end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Minor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Halo
open Param Scale Echo Cap IntegerMultiplication.Fourier Finset Cone Grid Axon Dusk
open scoped ComplexConjugate
noncomputable section
variable {n:ℕ} (i:Bool)
noncomputable def jolt {k:ℕ}(x:Grain k):Grain k:= ⟨x.re,-x.im⟩
noncomputable def clime (x:G n) := bif i then jolt x else x
noncomputable def wist (x:ℂ) := bif i then conj x else x
variable (h: Season n) (b:ℕ→ G n)

theorem negL {k:ℕ} (x:day k):
    lift (-x)= -lift x := by
  have e := send_lift (t:=-Grid.lift x) (by simpa only [abs_neg] using lift_limit x)
  simpa using e
@[simp] theorem meaningJ (k j : ℕ) (x : Grain j) :
    meaning k j (jolt x) = conj (meaning k j x) := by
  unfold meaning jolt toC Grid.aspect
  simp [negL,map_ofNat]

@[simp] theorem look_s (x:G n):
    look n (clime i x)=wist i (look n x) := by cases i <;> simp [look,clime,wist]
end
end Halo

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
noncomputable def noir : Adopt (line 2 k) (Series.natural (2^k)) := by
  let L:=line 2 k
  let v : Block 2 k≃Spot (2^k) := (layBit k).trans (localE k)
  refine ⟨v,fun {O} f=>?_⟩
  let d : Spot (2^k) → Spot (2^k) → Prop:=fun i j=>i.val<j.val
  let q:=Series.natural (2^k)
  let W:=q.explore; let H:= L.tab v
  have e : W.Pairwise d := by
    change (List.finRange _).Pairwise _
    apply List.pairwise_iff_getElem.mpr
    intro i j h t b
    simp [d,b]
  have h : H.Pairwise d :=
    List.pairwise_map.mpr ((clean 2 k).imp (by
      intro x y a
      change bold (layBit _ x)<bold (layBit _ y)
      rwa [Axon.bright,Axon.bright]))
  let : Std.Antisymm d := ⟨fun _ _ t g=> by unfold d at *; omega⟩
  let : Std.Irrefl d := ⟨fun _=>Nat.lt_irrefl _⟩
  have t : W=H := by
    apply e.eq_of_mem_iff h
    intro i
    exact ⟨fun _=> (Series.elements ..).mpr ⟨v.symm i,v.apply_symm_apply i⟩,fun _=>q.complete i⟩
  change W.map f=L.tab _
  rw [t]
  exact L.map_tab _ _

-- align amongst logical positions
set_option maxHeartbeats 45000
variable (n:ℕ)
variable {n} (h:Season n)
-- batch gives equality
include h
noncomputable abbrev Floor (n:ℕ):=primeV n × sucV n
noncomputable abbrev Psys (n:ℕ): Series (primeV n) := Track (Series.natural _) _
noncomputable abbrev Csys (n:ℕ): Series (sucV n) := Series.natural _
noncomputable abbrev Peace (n:ℕ): Series (dayV n) := Series.natural _
noncomputable abbrev Floorplan (n:ℕ):Series (Floor n):=(Psys n).cart (Csys n)
noncomputable abbrev walk (h: Season n): Series (Tri n):= ((Floorplan n).cart (Peace n)).via
  ((Equiv.prodAssoc (primeV n) (sucV n) (dayV n)).trans (prism h).symm)
end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Larch_Split
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Larch
open Param Scale Halo Strip Dims Loom Phase Echo Cap IntegerMultiplication.Fourier
variable {n:ℕ}

variable {A B:ℕ}{X:Type} {d:Series X}{P Q:Tape}

variable (h:Season n)
-- alignment of arbitrary axis. x decomposed via cult
noncomputable abbrev Quad n := (primeV n×sucV n)×dayV n
noncomputable abbrev qual (n:ℕ):Series (Quad n):= (Floorplan n).cart (Peace n)
noncomputable abbrev culture : Quad n≃Tri n:=(Equiv.prodAssoc ..).trans (prism h).symm
noncomputable abbrev cult: Adopt (Halo.walk h) (qual n):=(Adopt.turn _ (culture h)).back
@[simp] theorem cult_r (x y z): (cult h).cast (uX h x y z) = ((x,y),z):= by
  exact Equiv.symm_apply_apply (culture h) ((x,y),z)
end Larch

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
noncomputable abbrev Uni (d s:ℕ) : Bounds d:=fun _=>s
noncomputable abbrev House (d s:ℕ):=Track (Series.natural s) d
noncomputable abbrev retro (d s:ℕ):Equiv.Perm (Fin d→Fin s) where
  toFun x:=fun i=>x i.rev; invFun x:=fun i=>x i.rev
  left_inv x:=by simp
  right_inv x:=by simp
noncomputable abbrev Retreat (d s:ℕ):= (House d s).via (retro d s)
-- orientation harmony
variable {n:ℕ}(h:Season n)
include h

omit h
noncomputable abbrev Raj (n:ℕ) := dayV n × sucV n × primeV n
noncomputable abbrev gus n : Jade n≃Raj n where
  toFun :=fun ⟨x,y,z⟩=>(z,y,x); invFun:=fun ⟨z,y,x⟩=>(x,y,z)
  left_inv := fun _=>rfl;right_inv:=fun _=>rfl
noncomputable abbrev gold (h:Season n) : Raj n≃Tri n := (gus n).symm.trans (prism h).symm
noncomputable abbrev Rim (h:Season n):Series (Tri n):=
  ((Peace n).cart ((Csys n).cart (Retreat (scouts n) (wall n)))).via (gold h)

end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Braid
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
noncomputable abbrev Mbit := r + f*k
noncomputable abbrev UX (f k:ℕ):= Fin f→Fin (2^k)
noncomputable abbrev Mid (f k r:ℕ):= Fin (2^r) × UX f k
noncomputable abbrev braid : Series (Mid f k r) :=
  (Series.natural (2^r)).cart (Retreat f (2^k))
noncomputable abbrev winds : Series (Mid f k r):=
  ((House f (2^k)).cart (Series.natural (2^r))).via (Equiv.prodComm ..)
noncomputable section
noncomputable abbrev Roll (f k:ℕ): Adopt (House f (2^k)) (line 2 (f*k)):=
  (Earth.equate (noir k).back f).thenDo (atoms ..)
noncomputable abbrev Reel (f k:ℕ): Adopt (Retreat f (2^k)) (line 2 (f*k)):=
  ((Adopt.turn _ (retro f (2^k))).back).thenDo (Roll f k)
noncomputable abbrev Aseal : Adopt (braid f k r) (line 2 (Mbit f k r)):=
  (((noir r).back).split (Reel f k)).thenDo (splint ..)
noncomputable abbrev Bseal : Adopt (winds f k r) (line 2 (Mbit f k r)):=
  ((((Adopt.turn _ (Equiv.prodComm ..)).back).thenDo ((Roll f k).split ((noir r).back))).thenDo (splint ..)).thenDo
    (castN 2 _ _ (Nat.add_comm ..))

noncomputable abbrev Fiber := Fin r ⊕ (Fin f × Fin k)
noncomputable def Aspot: Fiber f k r ≃ Fin (Mbit f k r):=
  (((Equiv.refl _).sumCongr ((Fin.revPerm.prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv)
noncomputable def Bspot: Fiber f k r ≃ Fin (Mbit f k r):=
  (((Equiv.sumComm ..).trans (finProdFinEquiv.sumCongr (Equiv.refl _))).trans finSumFinEquiv).trans
    (finCongr (Nat.add_comm ..))
end
end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Edge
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
noncomputable abbrev Byte (k : ℕ) := Block 2 k
variable {k : ℕ}
variable (i j m:Fin k)

variable {I : Type} {r : Regime I} {N: I→ℕ} {z : I→Tree}
variable (L:I→ℕ) (u v : (i:I)→Fin (L i)) (guard : ∀i,u i<v i)
variable (n : ∀ i,2^L i ≤ N i)
variable (h₀ : r.Has (fun i=> tally (u i).val)) (h₁ : r.Has (fun i=> tally (v i).val))
variable (h₂ : r.Has (tally ∘ L))
-- count and bags
noncomputable def minus (p : Tally × Tally) :=
  (cutLists p.swap).2
@[fun_prop] theorem minus_easy : Easy minus :=
  Easy.exchange.compose (easy_cut Easy.identity).sndCompose
end
end Thin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Flight
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.lightning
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
variable (Hk : r.Has (tally ∘ k)) (Hn : r.Has (tally ∘ n))
-- record budget K bound length cert
variable (K:ℕ)
include Hn Hk

omit Hk Hn 
noncomputable def lever {k:ℕ} (u:Equiv.Perm (Fin k)) (x:Byte k) : Byte k :=
  (layBit k).symm ((layBit k x) ∘ u)
@[simp] theorem lever_same {k} (x:Byte k) :
    lever (Equiv.refl _) x=x := Equiv.symm_apply_apply (layBit k) x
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
-- New coordinate reps (z last field, (M=(short,b from f-gapped),a first)).
noncomputable abbrev View := Fin (2^k) × Mid f k r × Fin (2^k)
noncomputable abbrev laid : Series (View f k r) :=
  (Series.natural (2^k)).cart ((braid f k r).cart (Series.natural (2^k)))
noncomputable abbrev bent_ : Series (View f k r) :=
  (Series.natural (2^k)).cart ((winds f k r).cart (Series.natural (2^k)))
variable {d:ℕ}

variable {n:ℕ}(h:Season n)
noncomputable abbrev rest (n:ℕ):=scouts n-1
include h
theorem coverP : rest n+1= scouts n := by unfold rest; have q:=h.dim; unfold scouts; omega
noncomputable abbrev Vw := View (rest n) (ell n) (reach n)
omit h
variable {f k r}
noncomputable abbrev flipV (x:View f k r): View f k r:=(x.2.2,x.2.1,x.1)
@[simp] theorem flip_twice (x:View f k r):flipV (flipV x)=x:=rfl
-- align curtain. prefix [k], block M, no suffix; grouped by last. old & new share types.
noncomputable abbrev Veil := Fin (2^k) × Mid f k r
noncomputable abbrev dark_ (f k r:ℕ):Series (Veil (f:=f) (k:=k) (r:=r)):=
  (Series.natural _).cart (braid ..)
noncomputable abbrev light_ (f k r:ℕ):Series (Veil (f:=f) (k:=k) (r:=r)):=
  (Series.natural _).cart (winds ..)
noncomputable abbrev Acover (f k r):Adopt ((dark_ f k r).cart (Series.natural (2^k))) (laid f k r):=
  Adopt.rotate _ _ _
noncomputable abbrev Bcover (f k r):Adopt ((light_ f k r).cart (Series.natural (2^k))) (bent_ f k r):=
  Adopt.rotate _ _ _
noncomputable def CvA (f k r): Adopt (dark_ f k r) (Earth.comfort (Adic.field 2 k) [] (Mbit f k r)):=
  (noir k).back.split ((Aseal f k r).thenDo (Adopt.skip _).back)
noncomputable def CvB (f k r): Adopt (light_ f k r) (Earth.comfort (Adic.field 2 k) [] (Mbit f k r)):=
  (noir k).back.split ((Bseal f k r).thenDo (Adopt.skip _).back)
open Dusk

end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Gramme
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Strip Loom Cap Dims
variable {d : ℕ}
set_option allowUnsafeReducibility true -- for rewrite transparency
attribute [local reducible] Cap.body Atoll.top Atoll.bot
noncomputable def Widths : {d:ℕ}→Bounds d→Tape
| 0,_ => []
| _+1,r=>[r 0]++Widths (body r)
noncomputable def Shallow : {d:ℕ}→Bounds d→Tape
| 0,_=>[]
| _+1,r=>Shallow (body r)++[r 0]

variable (s:Bounds d)(i:Fin d)
structure Shade where
  p:Tape
  q:Tape
  cam:Slot (top s) p (Series.natural (s i)) q
  sees (x):cam.read x=x i
  gives (x)(v:Fin (s i)):cam.alter x v=Function.update x i v
  fee:Dims.room p=base s i
  prior :∀ x y:Vector_ s,(cam.view.cast x).1=(cam.view.cast y).1→∀ j,j < i → x j=y j
structure Shadow where
  p:Tape
  q:Tape
  cam:Slot (bot s) p (Series.natural (s i)) q
  sees (x):cam.read x=x i
  fee:Dims.room q=base s i

end Atoll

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
open Strip Cap Halo Earth Loom Adic Packed Scale Thin Phase Param Hook Net Brief Staff
variable {I:Type}(n:I→ℕ)(h:∀i,Season (n i))
noncomputable abbrev fu:= rest ∘ n
noncomputable abbrev ku:= ell ∘ n
noncomputable abbrev ru:= reach ∘ n
noncomputable abbrev Nu(i:I):= Mbit (fu n i) (ku n i) (ru n i)
noncomputable abbrev S0(i:I):=dark_ (fu n i) (ku n i) (ru n i)
noncomputable abbrev S1(i:I):=light_ (fu n i) (ku n i) (ru n i)
noncomputable abbrev sk i:= Peace (n i)
noncomputable abbrev Cu:=chunk ∘ n
noncomputable abbrev Eu(i:I):=Nu n i/Cu n i
noncomputable abbrev Du(i:I):=Nu n i%Cu n i
noncomputable abbrev Pu(i:I):Strip.Dims.Tape:=Adic.field 2 (ku n i)
noncomputable abbrev Wa:= Scale.W ∘ n
noncomputable abbrev Ju(i:I):=(Earth.spec (Pu n) (fun _=>[]) (Nu n) i).count
include h

omit h
variable {r:Regime I}(g:Guide r n)
include g
theorem statesT : Realizes r (fu n) ∧ Realizes r (ku n) ∧ Realizes r (ru n):=
  ⟨(g.positions n).minused (.fix 1),g.tensorSize n,g.reducedTensor n⟩
theorem statesN : Realizes r (Nu n) :=
  (g.reducedTensor n).plus ((statesT n g).1.times (g.tensorSize n))
include h
omit g in
theorem boundedN (i:I):
    Nu n i≤Param.facing (n i) ∧ Cu n i ≤ Nu n i := by
  have A := h i
  let t:=n i; have T:Season t:=A
  have g:=T.shortWidth
  have K:=T.scatter
  have R :1≤ rest t := by unfold rest scouts; unfold Scale.H0 at K; omega
  have X:=coverP T
  have z:Nu n i≤ (rest t+1)*(ell t) := by
    change reach t+rest t*(ell t) ≤_
    nlinarith
  refine ⟨?_,?_⟩
  · rw [X] at z; exact z
  change chunk t ≤ reach t+rest t*(ell t)
  have y:=Nat.le_mul_of_pos_left (ell t) R
  exact T.batch.1.trans (y.trans (Nat.le_add_left ..))
theorem cardB : Hook.Slice r (Nu n) (Cu n) (Eu n) (Du n) (Wa n) where
  kn:=g.generator n
  en:=(statesN n g).dividing (g.generator n)
  mn:=(statesN n g).rem (g.generator n)
  shape:=funext (fun i=>by unfold Eu Du Curtain.V; exact (by rw [Nat.mul_comm,Nat.div_add_mod]))
  pos i:=(Nat.le_div_iff_mul_le (chunk_pos (n i))).mpr (by rw [one_mul]; exact (boundedN n h i).2)
  small i:=(Nat.mod_lt _ (chunk_pos _)).le
  lock i := Phase.safe_r (Nat.div_le_div_right (c:=Cu n i) (boundedN n h i).1) (h i).safe.2.2
  range_ i := (Nat.div_le_self _ _).trans (((boundedN n h i).1.trans (face_margin _).2).trans
    (by simp only [Wa, Scale.W, Scale.P, Function.comp_apply]; omega))
  area i:= ((boundedN n h i).1.trans (face_margin _).2).trans
    (by simp only [Wa, Scale.W, Scale.P, Function.comp_apply]; omega)
end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Shuffle
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Param Scale Strip Code Dims Cap Halo Thin Loom Phase Earth Adic Packed Staff Curtain
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W]
variable (n:I→ℕ)(h:∀i,Season (n i))
noncomputable abbrev Look (i:I):=Vw (n:=n i)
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
open Strip Scale Halo Thin Loom Phase Earth Adic Packed Staff Brief Curtain
open Net Param Code Dusk
variable {I J W L : Type}
  [Fintype J]
  [DecidableEq J]
  [Fintype W]
  (R:Series W)
variable (n:I→ℕ)(h:∀i,Season (n i))
noncomputable abbrev ShadeV (i:I):=Veil (f:=fu n i) (k:=ku n i) (r:=ru n i)
variable (s t:(i:I)→Series (ShadeV n i))
noncomputable abbrev PS i:=Earth.spec (Pu n) (fun _=>[]) (Nu n) i
variable (c:(i:I)→Adopt (s i) (PS n i))(v:(i:I)→Adopt (t i) (PS n i))
variable (q:(i:I)→Equiv.Perm (Fin (Nu n i)))
variable (x:(i:I)→Look n i→ Cone.G (n i))
noncomputable section
noncomputable abbrev wordV (i:I)(a:ShadeV n i)(b:dayV (n i)):Tree:=
  send (Dusk.mark (x i (a.1,a.2,b)))
noncomputable abbrev horizonV :=
  stackRun s (fun i a=> stripe (sk n i) (wordV n x i a))

end
end Atoll

end IntegerMultiplication
end Computability
end OAI
end


