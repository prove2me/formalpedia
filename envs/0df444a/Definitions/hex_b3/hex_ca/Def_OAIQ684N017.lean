-- Prove2me | Definitions.hex_b3.hex_ca.Def_OAIQ684N017
-- name    : OAIQ684N017
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:32:28.66848+00:00
-- url     : https://prove2.me/theorems/b3ca7be8-c744-57a1-aad0-8e377b49d79b
-- title:
--   Definitions bundle OAIQ684N017 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 73 declarations of OpenAI's Lean: 9 definitions, 1 inductive type or structure and 63 theorems. The definitions and types are `OAI.Computability.IntegerMultiplication.Cap.caster`, `OAI.Computability.IntegerMultiplication.Cap.reboot`, `OAI.Computability.IntegerMultiplication.Halo.essay`, `OAI.Computability.IntegerMultiplication.Hook.rS`, `OAI.Computability.IntegerMultiplication.Moira.License`, `OAI.Computability.IntegerMultiplication.Olive.Ctx`, `OAI.Computability.IntegerMultiplication.Olive.pivot`, `OAI.Computability.IntegerMultiplication.Well.center`, `OAI.Computability.NearSquareRoot.Controlled.PositionCmd.GuardInput`, `OAI.Computability.NearSquareRoot.Controlled.PositionCmd.SomeTime`.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `IntegerMultiplication_Bureau_Alcove`, `IntegerMultiplication_Bureau_Radar`, `IntegerMultiplication_Bureau_Remark`, `IntegerMultiplication_Bureau_Tour`, `IntegerMultiplication_Cap_Convolve`, `IntegerMultiplication_Grid_Comp`, `IntegerMultiplication_Grid_Stage`, `IntegerMultiplication_Halo_Lyric`, `IntegerMultiplication_Hook_Drive`, `IntegerMultiplication_Hook_Epos`, `IntegerMultiplication_Hook_Frequency`, `IntegerMultiplication_Hook_Gather`, `IntegerMultiplication_Hook_Inlet`, `IntegerMultiplication_Hook_Plain`, `IntegerMultiplication_Hook_Pulse`, `IntegerMultiplication_Hook_Swap`, `IntegerMultiplication_Hook_Test`, `IntegerMultiplication_Moira_Crest`, `IntegerMultiplication_Moira_Cube`, `IntegerMultiplication_Moira_Equipo`, `IntegerMultiplication_Moira_Pass`, `IntegerMultiplication_Moira_Sage`, `IntegerMultiplication_Moira_Sheet`, `IntegerMultiplication_Morse_Canon`, `IntegerMultiplication_Morse_Valve`, `IntegerMultiplication_Olive_Roll`, `IntegerMultiplication_Olive_Static`, `IntegerMultiplication_Scale_Deeds`, `IntegerMultiplication_Well_Mist`, `NearSquareRoot_CRTPositionFourCommandCutoff`, `NearSquareRoot_CRTPositionFourCommandTotal`.
--
--   **Imports.** It imports the published bundles `Def_OAIQ684E000`, `Def_OAIQ684E001`, `Def_OAIQ684E002` and `Def_OAIQ684E003`; the bundles `OAIQ684N011`, `OAIQ684N012` and `OAIQ684N013` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N022` and `OAIQ684N023`; the statement `OAI_Computability_NearSquareRoot_PhaseStream_norm_tensor_entry_q684`; the proofs of `OAI_Computability_NearSquareRoot_Generator_ExpandRows_oneHot_family_q684` and `OAI_Computability_NearSquareRoot_PhaseStream_norm_tensor_entry_q684`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory at commit 3344da5

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Preorder.Finite
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_80.hex_b5.Def_OAIQ684N011
import Definitions.hex_42.hex_36.Def_OAIQ684N012
import Definitions.hex_80.hex_25.Def_OAIQ684N013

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

variable {f g k m}

theorem rowS_bit (x : row f g k m) (i : Grind f g k m) :
    layBit _ ((rowS f g k m).cast x) (packR f g k m i) = eye _ _ _ _ x i.1 (knot _ _ _ i.2) := after x i.1 (knot _ _ _ i.2)
theorem rearrange (x : col f g k m) :
    let t := gather f g k m
    let y := (rowS f g k m).cast.symm ((layBit _).symm (layBit _ ((valve ..).cast x) ∘ t))
    legend x = eye f g k m y := by
  dsimp only
  funext i j
  obtain ⟨n,rfl⟩ := (knot g k m).surjective j
  rw [show legend x i (knot _ _ _ n) = Enact x (i,n) from wears x (i,n), ← rowS_bit (f:=f) (i:=(i,n))]
  simp only [Equiv.apply_symm_apply,Function.comp_apply,gather,Equiv.trans_apply,Equiv.symm_apply_apply,renders]
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Swap
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeOp_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.nativeWord_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_bits _root_.OAI.Computability.NearSquareRoot.Controlled.PositionProgram.permuteNative_symm_bits _root_.OAI.Computability.NearSquareRoot.Controlled.flatAddress_val _root_.OAI.Computability.NearSquareRoot.Controlled.prefixBit_address _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_destKey _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.width_sourceKey _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeSpectralRequest.number_rank_symm _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ROMLagEquation.gather_none _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.ShortFourier.swapHalf_apply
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
-- orientation generic fast lifts any sparse permutation for which width & spectral meet.
omit s
variable (f g j y : I→ℕ) (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
variable (data_ : Slice r (norm f g j y) K e m w)
noncomputable abbrev rS (i:I) : Adopt (feild p t f g j y i) (spec p t (norm f g j y) i) :=
  (Adopt.same _).split ((rowS ..).split (Adopt.same _))
omit h d R₁ u
theorem attend (i : I) (z : group p t f g j y i) :
    rowMap p t f g j y i ((rS p t f g j y i).cast.symm (induce (π f g j y i)
      ((vS p t f g j y i).cast z))) = colMap p t f g j y i z := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact (Hook.rearrange z.2.1).symm
theorem sendback (i:I) (z : pos p t f g j y i) :
    colMap p t f g j y i ((vS p t f g j y i).cast.symm (induce (π f g j y i).symm
      ((rS p t f g j y i).cast z))) = rowMap p t f g j y i z := by
  rw [← attend]
  let u := π f g j y i
  let n := norm f g j y i
  have e (a : Base (p i) (t i) (Block 2 n)) :
      induce u (induce (P:=p i) (T:=t i) u.symm a)=a := by simp [induce,Function.comp_def]
  dsimp only [u,n] at e
  rw [Equiv.apply_symm_apply,e,Equiv.symm_apply_apply]

include h d R₁ u F G J₁ Y data_
theorem init
    (x : (i:I)→source p t f g j y i→A i→Grain (w i)) :
    Breeze (feeK K e) r (Globe p t f g j y) U
      (together r.header (input p t w z f g j y x))
      (output p t w z f g j y x) := by
  let r0 := rS p t f g j y
  let v0 := vS p t f g j y
  let s (i:I) := x i ∘ (rowMap p t f g j y i) ∘ (r0 i).cast.symm
  have g0 := ripple d R₁ p t _ K e m w h data_ z U u (π f g j y) (gatherMask F G J₁ Y) s
  unfold smooth orchid cloth stackRun at g0
  have A (i:I) := (r0 i).packet (fun a=>strip (z i) (Dusk.mark ∘ s i a))
  have B (i:I) :
      stripe (spec p t (norm f g j y) i) (fun a=> strip (z i) (Dusk.mark ∘ s i (induce (π f g j y i) a))) =
      stripe (zone p t f g j y i) (fun q=> strip (z i) (Dusk.mark ∘ x i (colMap p t f g j y i q))) := by
    rw [(v0 i).packet]
    apply congrArg (stripe _); funext a
    exact congrArg (fun w=> strip (z i) (Dusk.mark ∘ x i w)) (attend p t f g j y i a)
  change Breeze _ _ _ _ (together _ (fun i=>stripe _ (fun a=>strip (z i) (Dusk.mark ∘ s i a))))
    (fun i=>stripe _ (fun a=> strip (z i) (Dusk.mark ∘ s i (induce (π f g j y i) a)))) at g0
  have C (i:I): (spec p t (norm f g j y) i).count=Globe p t f g j y i := (r0 i).cost.symm
  simp_rw [A,B,s,Function.comp_def,Equiv.symm_apply_apply,C] at g0
  exact g0

theorem out
    (x : (i:I)→source p t f g j y i→A i→Grain (w i)) :
    Breeze (feeK K e) r (Globe p t f g j y) U
      (together r.header (output p t w z f g j y x))
      (input p t w z f g j y x) := by
  let r0 := rS p t f g j y; let v0 := vS p t f g j y
  let q (i:I):=(π f g j y i).symm
  let s (i:I) := x i ∘ (colMap p t f g j y i) ∘ (v0 i).cast.symm
  have g0 := ripple d R₁ p t _ K e m w h data_ z U u q (ungather F G J₁ Y) s
  unfold smooth orchid cloth stackRun at g0
  have A (i:I) := (v0 i).packet (fun a=>strip (z i) (Dusk.mark ∘ s i a))
  have B (i:I) :
      stripe (spec p t (norm f g j y) i) (fun a=> strip (z i) (Dusk.mark ∘ s i (induce (q i) a))) =
      stripe (feild p t f g j y i) (fun q=> strip (z i) (Dusk.mark ∘ x i (rowMap p t f g j y i q))) := by
    rw [(r0 i).packet]
    apply congrArg (stripe _); funext a
    exact congrArg (fun w=> strip (z i) (Dusk.mark ∘ x i w)) (sendback p t f g j y i a)
  change Breeze _ _ _ _ (together _ (fun i=>stripe _ (fun a=>strip (z i) (Dusk.mark ∘ s i a))))
    (fun i=>stripe _ (fun a=> strip (z i) (Dusk.mark ∘ s i (induce (q i) a)))) at g0
  have C (i:I): (spec p t (norm f g j y) i).count=Globe p t f g j y i := (r0 i).cost.symm
  simp_rw [A,B,s,Function.comp_def,Equiv.symm_apply_apply,C] at g0
  exact g0
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Inlet
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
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

theorem spray_fills (i:Fin k) (x : Base p t (Deck f k)) (y : Walsh.Addr (Fin f)) :
    let H := member (p:=p) (t:=t) (f:=f) (k:=k) i
    H.symm (y,(H x).2)= (x.1,freeze i x.2.1 y,x.2.2) := by
  dsimp only
  let l := connector p t f i
  obtain ⟨x,rfl⟩ := l.cast.surjective x
  change l.cast ((target p t _ _ (Fin f)).symm
    (y,(target p t _ _ _ (l.cast.symm (l.cast x))).2))=_
  rw [Equiv.symm_apply_apply,show ∀ x,l.cast x = _ from fun x=>contract i x]
  refine Prod.ext rfl (Prod.ext (funext fun j=> ?_) rfl)
  apply (layBit _).injective
  let a := x.2.1 j
  let q := pulse.symm (y j,(pulse a).2)
  change layBit _ ((letter i).cast q)= layBit _ ((layBit _).symm _)
  rw [Equiv.apply_symm_apply]
  funext t
  by_cases h:t=i
  · subst t; change layBit _ ((letter i).cast q) i=Function.update (α:=Fin k) (β:=fun _=> B) _ i (y j) i
    rw [step_q i,Function.update_self]; rfl
  change layBit _ ((letter i).cast q) t=Function.update (α:=Fin k) (β:=fun _=> B) _ i _ t
  rw [Function.update_of_ne h]
  rw [show l.cast x = _ from contract i x]
  exact step_right i t (Ne.symm h) q a rfl

-- logical vs physical. r_i spectator decomposed separately using lens onto complete universe.
variable {e : A ≃ Z × Scr (Fin f) L} {b : Fin L} {v : Fin k}
theorem verify (s' : Slot s p (useD f k) t) (M : Tensor.Mat B R)
    (h : Stream s' e b v) (x : Z × Scr (Fin f) L → R) (a : A) :
    logic (b:=b) M x (e a)=
      operate (member v (f:=f)) (mat (fun (_:Fin f)=>M))
        (x ∘ e ∘ s'.view.cast.symm) (s'.view.cast a) := by
  rw [logic,retinal b M]
  let d := s'.view.cast
  let D := member (p:=p) (t:=t) (f:=f) v
  change ∑ z,mat _ (who b (e a).2) z*x _ =
    ∑ z : Walsh.Addr (Fin f),mat _ (D (d a)).1 z * x (e (d.symm (D.symm (z,(D (d a)).2))))
  apply sum_congr rfl
  intro m _
  rw [show D.symm (m,(D (d a)).2) = _ from spray_fills v _ m]
  have z : who b (e a).2=(D (d a)).1 := by
    funext j; rw [spray_reads]; exact (h.can a j).symm
  rw [z]
  congr 2
  exact (h.report a _).symm
-- theorem giving stage. effort
section
variable {I J W N : Type} [Fintype J] [DecidableEq J] [Fintype W] (d : Guild J W N Motif.sigma)
    (R₁ : Series W)
variable {U A Z : I→Type} {K F L w B₁ : I→ℕ} {r : Regime I}
variable (P T : I→Tape) (card : ArrayCards r P T w)
    (K' : Realizes r K) (F' : Realizes r F)
    (safe' : ∀ i,Phase.safe (F i) (K i)) (small : ∀ i,F i≤w i+1)
    (pos : ∀ i,1≤F i)
variable (s : (i:I)→Series (U i)) (h : ∀ i,(s i).count*(w i+1)≤B₁ i)
variable (z:(i:I)→Series (A i)) (j : ∀ i, Slot (z i) (P i) (useD (F i) (K i)) (T i))
variable (e : (i:I)→A i≃Z i × Scr (Fin (F i)) (L i))
variable (b:(i:I)→Fin (L i)) (v:(i:I)→Fin (K i))
variable (hv:Realizes r (fun i=> (v i).val)) (u : ∀ i, Stream (j i) (e i) (b i) (v i))
include d R₁ card K' F' safe' small pos h j hv u
theorem dawn
    (x : (i:I)→Z i × Scr (Fin (F i)) (L i)→U i→ Grain (w i)) :
    Breeze (expense K F) r (fun i=>(z i).count) B₁
      (together r.header (orchid z s w fun i=> x i ∘ e i))
      (orchid z s w fun i=> (runOn (logic (b:=b i) Walsh.F) (x i)) ∘ e i) := by
  let g (i:I) := connector (P i) (T i) (F i) (v i)
  let k (i:I) := (v i).val
  let M (i:I) := K i-k i-1
  let a i := (j i).view
  let δ (i:I) := x i ∘ (e i) ∘ (a i).cast.symm ∘ (g i).cast
  have HM : Realizes r M :=
    (K'.minused hv).minused (Realizes.fix 1)
  have S (i:I) : width (k i) (M i)=K i := by unfold width k M; dsimp only [k]; have := (v i).isLt; omega
  have hs : ∀ i,Phase.safe (F i) (width (k i) (M i)) := by intro i; rw [S]; exact safe' i -- safe ambiguous
  have C :=
    Earth.hyper P T k M F w card.prefix_ card.trail hv HM F' card.digits s h d R₁ δ small card.below hs pos
  have t0 : (fun i=> width (k i) (M i))= K := funext S
  let H i := (a i).thenDo (g i).back
  change Breeze _ _ (fun i=> (plain (P i) (T i) _ _ _).count) _ _ _ at C
  have U₁ (i:I) := (H i).cost.symm
  change ∀ i,(plain (P i) (T i) (k i) (M i) (F i)).count = (z i).count at U₁
  simp_rw [U₁] at C
  rw [t0] at C
  unfold lake orchid cloth stackRun at C
  change Breeze _ _ _ _
    (together _ (fun i:I=> stripe (plain ..) (fun a=>stripe (s i) (fun y=> Code.send (Dusk.mark (δ i a y))))))
    (fun i:I=> stripe (plain (P i) (T i) _ _ _) _) at C
  have Pz (i:I) (f) := (H i).packet f
  change ∀ i f,stripe (plain (P i) (T i) (k i) (M i) (F i)) f=stripe (z i) (f ∘ (H i).cast) at Pz
  simp_rw [Pz] at C
  let D (i:I) := target (P i) (T i) (k i) (M i) (Fin (F i))
  have q (i:I) : δ i ∘ (H i).cast=x i ∘ (e i) := by
    funext t
    change x i (e i ((a i).cast.symm ((g i).cast ((g i).cast.symm ((a i).cast t)))))=_
    rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]; rfl
  have B (i:I) : runOn (operate (D i) (mat (fun _=> Walsh.F))) (δ i) ∘ (H i).cast =
                 runOn (logic (b:=b i) Walsh.F) (x i) ∘ (e i) := by
    funext v₁ z₁
    exact (verify (j i) (R:=Grain (w i)) Net.Walsh.F (u i) (fun a=> x i a z₁) v₁).symm -- RHS corresponds operate spray includes f∘cast.symm includes g? D trans, spray; defeq forward inverse understands
  convert C using 1
  · unfold orchid cloth stackRun
    congr 1
    funext i; try rw [(H i).packet]; apply congrArg (stripe _)
    funext v; apply congrArg (stripe _); funext t
    exact congrArg (Code.send ∘ Dusk.mark) (congrFun (congrFun (q i) v) t).symm
  unfold orchid cloth stackRun
  funext i; apply congrArg (stripe _)
  funext v; apply congrArg (stripe _); funext t
  exact congrArg (Code.send ∘ Dusk.mark) (congrFun (congrFun (B i) v) t).symm
end
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Drive
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.lift_congr _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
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

variable (a : (i:I)→Fin (g i))
variable (b : (i:I)→Fin (j i))
variable (Ha : Realizes r (fun i=> (a i).val)) (Hb : Realizes r (fun i=>(b i).val))
include h d R₁ F G J₁ Y u s m hn Ha Hb
theorem flare :
    Breeze (expense j f) r (listB p t f g j y) U
      (together r.header (rain p t f g j y w z x))
      (rain p t f g j y w z fun i => runOn
        (logic (b:=knot (g i) (j i) (y i) (.inl (a i,b i))) Walsh.F) (x i)) := by
  let P i := colPrefix (f:=f i) (k:=j i) (a i)
  let T₀ i := colPost (f:=f i) (m:=y i) (k:=j i) (a i)
  let sf i := spanned (f:=f i) (k:=j i) (a i)
  have a' i : (sf i).after = g i - (a i).val-1 := by
    have t := Single.size (sf i)
    have d := Single.pos (sf i)
    omega
  have hp : Told r P := by
    simp only [P,colPrefix,Single.pos]
    exact rack_f (F.times J₁) Ha
  have hb : Told r T₀ :=
    (show Told r (fun i=> Loom.Rack (st (f i) (j i)) (sf i).after) from
      rack_f (F.times J₁) (by simp_rw [a']; exact (G.minused Ha).minused (Realizes.fix 1))).append
    (Told.carrier (by decide) _ (F.times Y))
  have A : ArrayCards r (fun i=> p i++P i) (fun i=> T₀ i++t i) w :=
    ⟨h.prefix_.append hp,hb.append h.trail,fun i=> sizes (h.below i) (fun _=> rk_v) (fun _ d=> (List.mem_append.mp d).elim rk_v st_v),
      h.digits⟩
  exact dawn d R₁ _ _ A J₁ F s m hn z u _ (fun i=> notch (a i)) _ _ _ Hb (fun i=> sees _ _) x

omit Ha Hb s
variable (vb : (i:I)→Fin (y i)) (hv : Realizes r (fun i=> (vb i).val))
include q hv
theorem quark :
    Breeze (expense y f) r (listB p t f g j y) U
      (together r.header (rain p t f g j y w z x))
      (rain p t f g j y w z fun i => runOn
        (logic (b:=knot (g i) (j i) (y i) (.inr (vb i))) Walsh.F) (x i)) := by
  let P i := colStart (f i) (g i) (j i)
  have hp : Told r P := (show Told r (fun i=> Adic.field 2 ((g i)*(f i*j i))) from
    Told.carrier (by decide) _ (G.times (F.times J₁))).append Told.nil
  have A : ArrayCards r (fun i=> p i++P i) t w :=
    ⟨h.prefix_.append hp,h.trail,fun i=> sizes (E:=[]) (h.below i) (fun _ v=> (List.mem_append.mp v).elim
      (st_v (f:=g i) (n:=f i * j i)) (by simp)) (by simp),h.digits⟩
  exact dawn d R₁ _ _ A Y F q m hn z u _ (fun _=> final_) _ _ _ hv
    (fun i=> wrapUp _) x
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Plain
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.lift_congr _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.ShortFourier.swapHalf_apply _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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

omit h F G J₁ Y
variable {k v n:ℕ}

variable (a:(i:I)→Fin (Ht (g i) (j i) (y i))) (b:Realizes r (fun i=> (a i).val))

include h dl R₁ F G J₁ Y u s q m hn b
theorem plume :
    let N := listB p t f g j y
    let r_ := rain p t f g j y w z
    Breeze (stairs f j y) r N U
      (together r.header (r_ x))
      (r_ fun i=> runOn (logic (b:=a i) Walsh.F) (x i)) := by
  let P i := (a i).val < g i*j i
  obtain ⟨V,hv,e⟩ := b.below (G.times J₁)
  let High := {i : I // V i=true}; let low := {i : I // V i=false}
  let u₀ : low→I := Subtype.val; let u₁ : High→I := Subtype.val
  let N := listB p t f g j y
  let Z := rain p t f g j y w z x
  let A i := runOn (logic (b:=a i) Walsh.F) (x i)
  let B := rain p t f g j y w z A
  have M := placeR p t f g j y w h F G J₁ Y
  have D : Alive r N U Z := shelter _ z w _ M u
  apply classify_b V (Drive.small M.1 D hv) u₁ u₀
    (fun i=>⟨fun e=>⟨⟨i,e⟩,rfl⟩,fun e=> ⟨⟨i,e⟩,rfl⟩⟩)
  · have sm {A:Type} [Codec A] (l : I→A) (h : r.Has l) : (r.pull u₀).Has (l ∘ u₀) :=
      Task.BT.map h u₀
    have sS (l:I→ℕ) (h : Realizes r l) : Realizes (r.pull u₀) (l ∘ u₀) := sm _ h
    have hL : ArrayCards (r.pull u₀) (p ∘ u₀) (t ∘ u₀) (w ∘ u₀) :=
      ⟨⟨fun i=>h.prefix_.solid _, sm _ h.prefix_.shape⟩,
       ⟨fun i=>h.trail.solid _,sm _ h.trail.shape⟩,
       fun i=>h.below _, sS _ h.digits⟩
    have ex (i:low) : ¬P i.val := fun H=> (show False from Bool.noConfusion (((e _).1 H).symm.trans i.property))
    choose T hT using fun i:low=> rare (a (u₀ i)) (ex i)
    have s₁ : Realizes (r.pull u₀) (fun i=> (T i).val) := by
      have w := (sS _ b).minused (sS _ (G.times J₁))
      have o i := decl (a _) (T i) (hT i)
      simpa only [Realizes,Function.comp_def,o,Nat.add_sub_cancel_left] using w
    let x0 i := x (u₀ i)
    have X :=
      quark dl R₁ _ _ _ _ _ _ _ (U ∘ u₀) (fun i=> z (u₀ i)) hL (sS _ F) (sS _ G) (sS _ J₁) (sS _ Y)
        (fun i=>u (u₀ i)) (fun i=>q (u₀ i)) (fun i=>m (u₀ i)) (fun i=>hn (u₀ i)) x0 T s₁
    have r := X.raise (fun i=> up y (fun i=>j i+y i) f (by simp) (u₀ i))
    simp_rw [show ∀ i:low,knot ((g ∘ u₀) i) ((j ∘ u₀) i) ((y ∘ u₀) i) (.inr (T i))=a (u₀ i) from fun i=> (hT i).symm] at r -- g comp won't match
    exact r
  · have sm {A:Type} [Codec A] (l : I→A) (h : r.Has l) : (r.pull u₁).Has (l ∘ u₁) :=
      Task.BT.map h u₁
    have sS (l:I→ℕ) (h : Realizes r l) : Realizes (r.pull u₁) (l ∘ u₁) := sm _ h
    have hL : ArrayCards (r.pull u₁) (p ∘ u₁) (t ∘ u₁) (w ∘ u₁) :=
      ⟨⟨fun i=>h.prefix_.solid _,sm _ h.prefix_.shape⟩,
       ⟨fun i=>h.trail.solid _,sm _ h.trail.shape⟩,
       fun i=> h.below _,sS _ h.digits⟩
    have ex (i:High):P i.val := (e _).2 i.property
    choose T Z hT using fun i:High=> (exact_ (a (u₁ i))).1 (ex i)
    have ξ (i) := announce _ _ _ (hT i)
    have χ (i): ((T i).val*j (u₁ i)+(Z i).val)/j (u₁ i)=(T i).val := by
      rw [Nat.add_comm _ ((Z i).val), Nat.mul_comm ((T i).val),Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero ?_),Nat.div_eq_of_lt (Z i).isLt, Nat.zero_add]
      have := (Z i).isLt; omega
    have t₀ : Realizes (r.pull u₁) (fun i=>(T i).val) := by
      have w := (sS _ b).dividing (sS _ J₁)
      simpa only [Realizes,Function.comp_def,ξ,χ] using w
    have o (i): ((T i).val*j (u₁ i)+(Z i).val)%j (u₁ i)=(Z i).val := by simp [Nat.add_comm _ ((Z i).val),Nat.mod_eq_of_lt (Z i).isLt]
    have z₀ : Realizes (r.pull u₁) (fun i=>(Z i).val) := by
      have w := (sS _ b).rem (sS _ J₁)
      simpa only [Realizes,Function.comp_def,ξ,o] using w
    let x₁ i := x (u₁ i)
    have X := flare dl R₁ _ _ _ _ _ _ _ (U ∘ u₁) (fun i=> z (u₁ i)) hL (sS _ F) (sS _ G) (sS _ J₁) (sS _ Y)
        (fun i=>u (u₁ i)) (fun i=>s (u₁ i)) (fun i=>m (u₁ i)) (fun i=>hn (u₁ i)) x₁ T Z t₀ z₀
    have w := X.raise (fun i=> up j (fun i=>j i+y i) f (by simp) (u₁ i))
    simp_rw [show ∀ i:High,knot ((g ∘ u₁) i) ((j ∘ u₁) i) ((y ∘ u₁) i) (.inl (T i,Z i))=a (u₁ i) from fun i=> (hT i).symm] at w
    exact w
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Pulse
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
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

variable (P0:I→Tree) (z₀ : Drive r (listB p t f g j y) U (P0) (send ∘ X₀))
include h F G J₁ Y O d b u z₀ d₀

-- preserved table & other inputs, compose super stage
include dl R₁ s q hn lv m
theorem process (x₀:Drive r (listB p t f g j y) U P0 (rain p t f g j y w z x)) :
    let Z := rain p t f g j y w z
    Breeze (forecast f j y g₁) r (listB p t f g j y) U (together r.header P0)
      (Z fun i=> runOn (pulse_all p t f g j y w a o Y₀ L i) (x i)) := by
  let Z := rain p t f g j y w z
  let S := zone p t f g j y
  let N := listB p t f g j y; let r0 := forecast f j y g₁
  let A i := runOn (logic (b:=a i) Walsh.F) (x i)
  have v := plume dl R₁ p t f g j y w U z h F G J₁ Y (fun i=>le_trans (by nlinarith) (u i)) s q m hn x a b
  have b0 : ∀ i,1 ≤ r0 i := fun i=>by unfold r0 forecast stairs expense; have := lv i; have : (0:ℝ) ≤ ((j i+y i:ℕ)+1) * (((f i+1:ℕ):ℝ)^Net.Motif.sigma) := (by positivity)
                                                                                    ; linarith
  have r1 : Breeze r0 r N U (together r.header P0) (Z A) :=
    Spindle.Breeze.pipe (Breeze.launch x₀ b0) (v.raise (fun i=> by have := lv i; unfold r0 forecast; linarith))
      (Drive.fetch (placeR p t f g j y w h F G J₁ Y).1 x₀.used)
  let Sty i (x: Hook.group p t f g j y i) :=
    zenith f g j y a o Y₀ i (browser (p:=p i) (t:=t i) x).2
  have α := control d₀ p t f g j y w U h F G J₁ Y a b o O g₁ X₀ A₀ Y₀ L d P0 z₀
  have KL (x : (i:I)→ residue p t f g j y i→T i→Grain (w i)) : Alive r N U (Z x) :=
    Dusk.shelter S z w _ (placeR p t f g j y w h F G J₁ Y) (fun i=> (Nat.le_add_right .. |> fun e=>Nat.mul_le_mul_right (w i+1) e).trans (u i))
  have j0 := placeR p t f g j y w h F G J₁ Y
  let B := stackRun S (fun i a=> send (Sty i a))
  change Rip r N U _ B at α
  let Ω := together (Z A) B
  have G' := r1.pair (Breeze.launch α b0)
  apply G'.next
  let t₀ : Alive r N U Ω := Rip.alivePair (KL _) α.idle
  let v' (i:I) (u : Hook.group p t f g j y i) (t':T i) : Dusk.Pair :=
    Dusk.mark (A i (browser u) t')
  obtain ⟨C,t'⟩ := d.width
  -- shift: A₀ depends i, release proof consumes of result L; rewrite q assumption with released
  have M0 (i:Sigma (fun i:I=>Hook.group p t f g j y i×T i)) :
      A₀ i.1 (v' i.1 i.2.1 i.2.2, Sty i.1 i.2.1)= Dusk.mark (L i.1 (A i.1 (browser i.2.1) i.2.2,Sty i.1 i.2.1)) :=
    d.released i.1 _ _
  have D := d.consumes.slide (fun i:Sigma (fun i:I=>Hook.group p t f g j y i × T i)=>
    ⟨i.1,A i.1 (browser i.2.1) i.2.2,stampQ f g j y a o i.1 (browser i.2.1).2⟩)
  have H := Ask.paid S z v' Sty Ω (Rip.split t₀).1 (Rip.split t₀).2 A₀ C 8
    (fun i x=>t' _ _) (fun i w₀ t₀=> by unfold v'; rw [Dusk.volume]; specialize u i; omega)
    (fun i=> (u i).trans (Nat.le_succ _)) lv (by
      convert D using 1 <;> (first | rfl | funext i; exact congrArg send (M0 i))) j0.1
  have T1 := H.raise (show ∀ i,g₁ i ≤ r0 i from fun i=>by have e := v.1 i; unfold r0 forecast; linarith)
  let y' (i:I) (z : Hook.group p t f g j y i) (t:T i) := Dusk.mark (L i (A i (browser z) t,Sty i z))
  have T2 (i:I) (z : Hook.group p t f g j y i) (t0:T i) :
      A₀ i (v' i z t0,Sty i z)=y' i z t0 := M0 ⟨i,z,t0⟩
  simp_rw [T2] at T1
  exact T1
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Epos
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair _root_.OAI.Computability.NearSquareRoot.Interchange.Support.chase_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_refl _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_symm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendDomain_trans _root_.OAI.Computability.NearSquareRoot.Interchange.Support.extendLayout_perm _root_.OAI.Computability.NearSquareRoot.Interchange.Support.square_extendDomain _root_.OAI.Computability.NearSquareRoot.Interchange.Support.watcher_extendDomain _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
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
include d h F G J₁ Y u

include d₀ dl R₁ O lv s q m hn
theorem exit_r (h₀ : Realizes r (altitude g j y)) :
    Dial.HiLib (M:=listB p t f g j y) (L:=U)
      (altitude g j y) (forecast f j y g₁) (present p t f g j y w z X₀)
      (down' p t f g j y w o Y₀ L) h₀ := by
  let D := Datum p t f g j y w (T:=T)
  let n := altitude g j y
  let Q := Dial.Hi n D
  let i_ (i:Q) := i.val.whereNow
  let R := Dial.stepR (B:=D) n h₀
  have sm {A} [Codec A] (x:I→A) (v : r.Has x) : R.Has (x ∘ i_) :=
    Code.Task.BT.map (Dial.small n h₀ (send ∘ x) v) (fun x:Q=>x.val)
  have ex (x) (v:Realizes r x) : Realizes R (x ∘ i_) := sm _ v
  let N := listB p t f g j y ∘ i_
  let a (i:Q) : Fin (altitude (g ∘ i_) (j ∘ i_) (y ∘ i_) i) :=
    Fin.rev (Dial.focus n i)
  let tick (i:Q) := i.val.tick
  have b0 : Realizes R tick := Code.Task.BT.map (Dial.tick_ n h₀) (fun x:Q=> x.val)
  have b : Realizes R (fun i:Q=> (a i).val) := by
    have e (i) : (a i).val = (n ∘ i_) i - tick i := by
      unfold a Dial.focus Fin.rev
      change n (i_ i)-(tick i-1+1)=_
      have t : 0 < tick i := i.property
      dsimp only [Function.comp_apply,tick] at * -- dsimp at * massive?
      omega
    simp_rw [e]; exact (ex _ h₀).minused b0
  have dl' : Register (g ∘ i_) (j ∘ i_) (y ∘ i_) (w ∘ i_) (U ∘ i_) (X₀ ∘ i_) (A₀ ∘ i_) (Y₀ ∘ i_) (fun i=> L (i_ i)) (g₁ ∘ i_) :=
    {correct i:=d.correct _
     full i:=d.full _
     volume:= by obtain ⟨v,t⟩ := d.volume; exact ⟨v,fun _=>t _⟩
     fare := by obtain ⟨v,t⟩ := d.fare; exact ⟨v,fun _=> t _⟩
     width := by obtain ⟨v,t⟩ := d.width; exact ⟨v,fun i=> t _⟩
     released i:= d.released _
     consumes:= d.consumes.slide (fun i : Sigma (fun i=>Grain ((w ∘ i_) i) × ℕ)=>⟨i_ i.1,i.2⟩)}
  let x (i:Q) := i.val.value
  let A (i:Q) := present p t f g j y w z X₀ (i_ i) (x i)
  have sp := placeR p t f g j y w h F G J₁ Y
  have Ok := (Kit p t f g j y w U z h F G J₁ Y u g₁ X₀ A₀ Y₀ L d).pull (fun i:Q=> (show Sigma D from ⟨i_ i,x i⟩))
  have h1 := Rip.split (Drive.self (n:=N) (l:=U ∘ i_) (r:=R) (fun i=> sp.1 _) (show Alive R N (U ∘ i_) A from Ok))
  have hp : ArrayCards R (p ∘ i_) (t ∘ i_) (w ∘ i_) :=
    ⟨⟨fun i=>h.prefix_.solid _,sm _ h.prefix_.shape⟩,⟨fun i=> h.trail.solid _,sm _ h.trail.shape⟩,
      fun i=> h.below _, ex _ h.digits⟩
  have o2 := process d₀ dl R₁ _ _ _ _ _ _ _ (U ∘ i_) (fun i:Q=>z (i_ i)) hp (ex _ F) (ex _ G) (ex _ J₁) (ex _ Y)
    (fun i=> u (i_ i)) (fun i=> s (i_ i)) (fun i=> q (i_ i)) (fun i=> m (i_ i)) (fun i=>hn (i_ i))
    x a b (fun i=> o (i_ i)) (sm _ O) (g₁ ∘ i_) (X₀ ∘ i_) (A₀ ∘ i_) (Y₀ ∘ i_) (fun i=> L (i_ i))
    (fun i=>lv (i_ i)) dl' A h1.1 h1.2
  exact (Breeze.launch h1.1 o2.1).pair o2

-- List correspondence
omit s q m d h O d₀ F G J₁ Y dl R₁ hn u lv
omit [Codec X] in
theorem spent_ (i:I) {h:ℕ} (z : h ≤ altitude g j y i)
    (x:Datum p t f g j y w (T:=T) i) :
    Dial.iter (B:=Datum p t f g j y w (T:=T)) _ (down' p t f g j y w o Y₀ L)
       ⟨i,h,z,x⟩ =
      (List.ofFn (fun j:Fin h=> Fin.rev (Fin.castLE z (Fin.rev j)))).foldl
        (fun x k=> drift p t f g j y w o Y₀ L i k x) x := by
  induction h generalizing x with
  | zero =>
    rw [Dial.iter]
    dsimp only [Dial.advance]
    rw [dite_eq_right (Nat.lt_irrefl 0)]
    rfl
  | succ h ih =>
    conv_lhs => rw [Dial.iter]
    dsimp only [Dial.advance]
    rw [dite_eq_left (Nat.succ_pos h)]
    rw [List.ofFn_succ,List.foldl_cons]
    -- identify
    let h' : h ≤ altitude g j y i:= Nat.le_of_succ_le z
    let u := Fin.rev (Fin.castLE z (Fin.rev (0:Fin (h+1))))
    change Dial.iter _ _ ⟨i,h,h',drift _ _ _ _ _ _ _ _ _ _ i _ x⟩=_
    have e : Dial.focus (altitude g j y) (B:=Datum p t f g j y w (T:=T)) (show Dial.Hi (altitude g j y) (Datum p t f g j y w (T:=T)) from ⟨⟨i,h+1,z,x⟩,Nat.succ_pos _⟩)=Fin.castLE z (Fin.rev 0) := by ext; simp [Dial.focus]
    -- simpler simp for iterate parameter?
    rw [ih h']
    have hlist : (List.ofFn (fun t : Fin h => (Fin.castLE h' t.rev).rev)) =
        List.ofFn (fun t : Fin h => (Fin.castLE z t.succ.rev).rev) := by
      apply congrArg List.ofFn
      funext t
      apply Fin.ext
      simp [Fin.rev]
    rw [e, hlist]

include d h O d₀ F G J₁ Y dl R₁ hn u lv s q m
theorem epilog (x:(i:I)→ Datum p t f g j y w i (T:=T)) :
    let fee i := forecast f j y g₁ i*((altitude g j y i:ℝ)+1)
    let N := listB p t f g j y
    let A (v:(i:I)→Datum p t f g j y w i (T:=T)) := fun i=> present p t f g j y w z X₀ i (v i)
    Breeze fee r N U (together r.header (A x)) (A fun i=> gesture p t f g j y w o Y₀ L i (x i)) := by
  let n := altitude g j y
  have ω : Realizes r n := (G.times J₁).plus Y
  have sp := placeR p t f g j y w h F G J₁ Y
  let K := forecast f j y g₁
  have y0 i : 1≤K i := by
    unfold K forecast stairs expense
    have d : (0:ℝ)≤(((j i+y i:ℕ):ℝ)+1)*((f i+1:ℕ):ℝ)^Net.Motif.sigma := by positivity
    linarith [lv i]
  have T0 := Dial.cyclone n K ω (present p t f g j y w z X₀) (down' p t f g j y w o Y₀ L (T:=T)) sp.1 y0 (z:=
    Kit p t f g j y w U z h F G J₁ Y u g₁ X₀ A₀ Y₀ L d)
    (exit_r d₀ dl R₁ p t f g j y w U z h F G J₁ Y u s q m hn o O g₁ X₀ A₀ Y₀ L lv d ω)
  have motionx := T0.along_cast (fun i:I=> (show Sigma _ from ⟨i,x i⟩))
  have e (i:I) :
      gesture p t f g j y w o Y₀ L i (x i) = Dial.iter n (down' p t f g j y w o Y₀ L) (Dial.start n (show Sigma _ from ⟨i,x i⟩)) := by
    unfold gesture Dial.start
    rw [spent_]
    suffices q : (List.ofFn (fun j:Fin (n i)=>Fin.rev (Fin.castLE (show n i≤n i by rfl) (Fin.rev j)))) = layers (n i) by rw [q]
    simp [layers]; rfl
  simp_rw [e]
  exact ⟨fun i=> (motionx.1 i),motionx.2⟩
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Frequency
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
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

theorem trek (x : (i:I)→ Datum p t f g j y w i (T:=T)) :
    let C := crate p t f g j y w z
    Breeze (feeK K e) r (Globe p t f g j y) U
      (together r.header (C x)) (C fun i=> reverseR p t f g j y w i (x i)) := by
  let n i := norm f g j y i
  let C i := rS p t f g j y i
  let q (i:I) := (@refl (f i) (altitude g j y i))
  let V i := rowL p t f g j y i
  let y0 (i:I) := x i ∘ V i ∘ (C i).cast.symm
  have U1 i : (z i).count*(w i+1) ≤ U i := (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (u i)
  have e0 := ripple dl R₁ p t n K e m w h data_ z U U1 q (refl_told f g j y F G J₁ Y) y0
  change Breeze _ _ (fun i=> (spec p t n i).count) _
    (together _ (fun i=> stripe (spec p t n i) (fun a=>strip (z i) (Dusk.mark ∘ y0 i a))))
    (fun i=>stripe (spec p t n i) (fun a=>strip (z i) (Dusk.mark ∘ y0 i (Curtain.induce (q i) a)))) at e0
  have W1 i : ∀ f,stripe (spec p t n i) f=stripe (feild p t _ _ _ _ i) (f ∘ (C i).cast) := (C i).packet
  have R1 i : (spec p t n i).count=Globe p t f g j y i := (C i).cost.symm
  simp_rw [W1,R1] at e0
  simp only [Function.comp_def,y0,Equiv.symm_apply_apply] at e0
  convert e0 using 1
  · rfl
  unfold crate orchid cloth stackRun
  funext i; apply congrArg (stripe (feild p t f g j y i)); funext a
  apply congrArg (stripe (z i)); funext B
  suffices t : V i ((C i).cast.symm (Curtain.induce (q i) ((C i).cast a))) =
      ((V i a).1,reface (V i a).2) by
    change send (Dusk.mark (x i _ _)) = send (Dusk.mark (x i (V i _) _))
    rw [t]
  exact Prod.ext rfl (funext fun j=>funext fun v=>m_r a.2.1 _ _)
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Test
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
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
include d₀ dl R₁ h F G J₁ Y u s q m hn O lv d data_
/-- Simultaneous complex-residue approximate-FFT tape driver. Rounds all Done and proven against
Axon order. No conversion to true dyadic or cost parameter ledger here. -/
theorem gift (x : (i:I)→Datum p t f g j y w (T:=T) i) :
    let P := crate p t f g j y w z
    Breeze (cost_ f g j y g₁ K e) r (Globe p t f g j y) U
      (together r.header (together (send ∘ X₀) (P x)))
      (P fun i=> complete_ p t f g j y w o Y₀ L i (x i)) := by
  let B i := send (X₀ i)
  let N := Globe p t f g j y
  let V := cost_ f g j y g₁ K e
  let P := crate p t f g j y w z
  let Z := rain p t f g j y w z
  let W := Datum p t f g j y w (T:=T)
  have T' i : (z i).count * (w i+1) ≤ U i := (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (u i)
  have t1 : listB p t f g j y=N := funext fun i=> (vS p t f g j y i).cost.trans (rS p t f g j y i).cost.symm
  have M := placeR p t f g j y w h F G J₁ Y
  have m₀ i := M.1 i
  change ∀ i,1 ≤ listB p t f g j y i at m₀
  rw [t1] at m₀
  let aug (x:(i:I)→W i) (i:I) (a:source p t f g j y i) :=
    x i ((a.1,a.2.2),a.2.1)
  have l₁ (x:(i:I)→W i) : Breeze (feeK K e) r N U (together r.header (P x)) (Z x) :=
    Hook.init dl R₁ p t K e m₁ w h z U T' f g j y F G J₁ Y data_ (aug x)
  have l₂ (x:(i:I)→W i) : Breeze (feeK K e) r N U (together r.header (Z x)) (P x) :=
    Hook.out dl R₁ p t K e m₁ w h z U T' f g j y F G J₁ Y data_ (aug x)
  let rat i := forecast f j y g₁ i*((altitude g j y i:ℝ)+1)
  have σ i : feeK K e i ≤ V i := by
    unfold V cost_ forecast stairs expense; have v := lv i
    exact le_add_of_nonneg_right (by positivity)
  have β i : rat i ≤ V i := by
    unfold V cost_ rat
    have v := (l₁ x).1 i
    exact le_add_of_nonneg_left (by linarith)
  have ν i := ((l₁ x).1 i).trans (σ i)
  have E (x:(i:I)→W i) : Alive r N U (P x) := by
    have S := (realizes_n F G J₁ Y)
    have C := h.prefix_.station.product ((Adic.terminal (r:=r) (p:=2) (by decide) _ S).product h.trail.station)
    have C0 : Station r (feild p t f g j y) := by
      unfold Station; simp_rw [(rS p t f g j y _).cost]; exact C
    exact Dusk.shelter (feild p t f g j y) z w _ C0 T'
  have E'z (x:(i:I)→W i) : Alive r N U (Z x) := by
    rw [← t1]
    exact shelter (zone p t f g j y) z w _ M T'
  have D := table_alive U X₀ (r:=r) d.volume N m₀
  change Alive r N U B at D
  let A := together B (P x)
  have T₀ : Alive r N U A := Rip.alivePair D (E x)
  have spl := Rip.split (Drive.self m₀ T₀)
  have cur := Drive.fetch m₀ T₀
  have V' := Spindle.Breeze.pipe (Breeze.launch spl.2 ν) ((l₁ _).raise σ) cur
  have U₀ := epilog d₀ dl R₁ p t f g j y w U z h F G J₁ Y u s q m hn o O g₁ X₀ A₀ Y₀ L lv d x
  let τ (i:I):=gesture p t f g j y w o Y₀ L i (x i)
  change Breeze rat r (listB p t f g j y) U (together _ (together B (Z x)))
    (together B (Z τ)) at U₀
  have UM := U₀.raise β
  rw [t1] at UM
  have f₁ := Spindle.Breeze.pipe ((Breeze.launch spl.1 ν).pair V') UM cur
  have d₁ : Drive r N U (together B (Z τ)) (Z τ) :=
    (Rip.split (Drive.self m₀ (Rip.alivePair D (E'z _)))).2
  have C := Spindle.Breeze.pipe f₁
    (Spindle.Breeze.pipe (Breeze.launch d₁ ν) ((l₂ τ).raise σ)
      (Drive.fetch m₀ (Rip.alivePair D (E'z _)))) cur
  exact Spindle.Breeze.pipe C
    ((trek dl R₁ p t f g j y w U z h F G J₁ Y u K e m₁ data_ τ).raise σ) cur
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Stage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.ofFn_wordEquiv _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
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
variable (ha : ∀i,frac i≤w i+1)
    (hr : ∀i,altitude g j y i≤w i+1)
    (ho : ∀i,(2^altitude g j y i) * (w i+1) ≤ U i)
include ha hr ho
theorem machine_v :
    Register g j y w U (call g j y w frac b) (fun _=> Grid.adjust)
      (boxB w frac b) (fun _=> Grid.launch) (fun i=> (Grid.tax (w i):ℝ)) where
  correct i a v := by
    let k := altitude g j y i
    change a∈ List.ofFn _ at v
    obtain ⟨r,t⟩ := List.mem_ofFn.mp v; subst a
    change boxB w frac b i r.val=boxB w frac b i (Bits.value (Bits.phrase k r.val))
    rw [Bits.value_phrase r.isLt]
  full i n v := ⟨desk _ (frac i) (b i) ⟨n,v⟩,
    List.mem_ofFn.mpr ⟨⟨n,v⟩,rfl⟩, value_phrase v⟩
  width := by
    refine ⟨11,fun i x=>?_⟩
    rw [boxB,size_prod,size_tally,tally_length,Dusk.volume]
    specialize ha i; omega -- 4(w+1)+3+1+2f+1≤11
  released i x k := Grid.inject x _
  volume := by
    let n := altitude g j y
    have e i (t:Fin (2^n i)) : Code.size (desk _ (frac i) (b i) t) ≤ 15*(w i+1) := by
      rw [desk,size_prod,size_word,size_prod,size_tally,Dusk.volume,phrase_length,tally_length]
      have f : n i ≤ w i+1 := hr i
      specialize ha i; omega
    have S {A : Type} [Codec A] (l : List A) (n:ℕ) (g:∀ i∈l,size i≤ n) :
        size l ≤ l.length*(n+1)+1 := by
      induction l with
      | nil => simp
      | cons a m ih =>
        rw [size_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
        have t := ih (fun i v=> g i (List.mem_cons_of_mem _ v))
        have u := g a List.mem_cons_self; omega
    refine ⟨16,fun i=> ?_⟩
    refine (S _ (15*(w i+1)) (fun x (h:x∈List.ofFn _)=>?_)).trans ?_
    · obtain ⟨t,rfl⟩ := List.mem_ofFn.mp h; exact e i _
    rw [List.length_ofFn]; specialize ho i; nlinarith
  fare := by
    refine ⟨4,fun i=>?_⟩
    change (List.length (List.ofFn _)+1)*_ ≤ _
    rw [List.length_ofFn]
    have := hr i; specialize ho i
    have t := Nat.pow_pos (n:=altitude g j y i) (by decide:(0:ℕ)<2)
    nlinarith
  consumes := by
    let f : Sigma (fun i:I=>Grain (w i)×ℕ) → Orb := fun x=> boxB w frac b x.1 x.2.2
    exact Grid.ferry _ f _ 11 (fun i=> by unfold f; rw [boxB,size_prod,size_tally,tally_length,Dusk.volume]; have := ha i.1; omega)
include h dl R₁ F G J₁ Y s q m hn u O data_
theorem sheer (x:(i:I)→ Datum p t f g j y w (T:=T) i) :
    let N := Globe p t f g j y
    let C := crate p t f g j y w z
    Breeze (mercy f g j y w K e) r N U (together r.header (together (send ∘ call g j y w frac b) (C x)))
      (C fun i=> Hook.complete_ p t f g j y w o (boxB w frac b)
        (fun _=>Grid.launch) i (x i)) :=
  gift (([]:Tally),([]:Bits.Word),([]:Bits.Word)) dl R₁ p t f g j y w U z h F G J₁ Y u s q m hn o O _ _ _ _ _
    (fun i=> by exact_mod_cast tax_pos (w i)) (machine_v g j y w U frac b ha hr ho)
    K e m₁ data_ x
end
end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Scale_Deeds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Scale
open Param Staff Grid Code Brief IntegerMultiplication.Star Strip Carry Dusk
open scoped BigOperators Real
variable {I:Type} {r:Regime I} (n:I→ℕ)
variable {n}
theorem birthday (h:∀ i, Season (n i)) :
    Calendar (city n) n := by
  let v := guide_city n
  refine ⟨h,v,(v.side_long n).pay ?_⟩
  exact Dom.base (wall ∘ n)

end Scale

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
variable {n} {p q r S:I→Tree}
theorem rescue (u:close n p) (g:(Brief.city n).Small S): Wood n p S := (scoop u).chain (dispatch g)
theorem combine (g:Wood n p q) (t:Wood n q r): Wood n p r :=
  ((scoop (Volume.right g.small)).twice g).chain t

end Bureau

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Comp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Strip Dims Loom Adic Code Net Net.Walsh Haze Earth Phase Packed Axon Staff Dusk Bits Hook
open Matrix Finset
noncomputable section
variable {n f k : ℕ} (p : ℕ) (q : Fin f→Word) (b : ℕ → Grain k)
variable (n)
variable {n}
variable (odd : ∀ i, Odd (Bits.value (q i):ℕ))
include odd
-- hook input correspondence selectors
variable {I : Type}
variable (P T:I→Tape) (F G J Y k p:I→ℕ)
    (o:(i:I)→Fin (F i)→Word)
    (r:(i:I)→ ℕ →Grain (k i)) {A : I→Type}
omit odd
theorem date (i:I) (x : Hook.Datum P T F G J Y k (T:=A) i)
    (v : Pin (P i) × Pin (T i)) (y:Sat (n:=Hook.altitude G J Y i) (f:=F i)) (a) :
    Hook.complete_ P T F G J Y k o (boxB k p r) (fun _=>Grid.launch) i x (v,y) a =
    azimuth (p i) (o i) (r i) (fun y=> x (v,y) a) y := by
  let B := Hook.Datum P T F G J Y k (T:=A) i
  let W := Sat (f:=F i) (n:=Ht (G i) (J i) (Y i))
  let δ := Hook.drift P T F G J Y k o (boxB k p r) (fun _=>Grid.launch) (T:=A) i
  let e0 (k) (x:W→Grain _) := effort (p i) (o i) (r i) k x
  have e (l:List (Fin (altitude G J Y i))) (x:B) (w:W):
      l.foldl (fun x i=> δ i x) x (v,w) a = l.foldl (fun x i=>e0 i x) (fun w=> x (v,w) a) w := by
    induction l generalizing x with
    | nil=>rfl
    | cons j l ih=> exact ih (δ j x)
  exact e (layers _) _ _
end
end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cap_Convolve
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid _root_.OAI.Computability.IntegerMultiplication.Echo.dValid
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.box _root_.OAI.Computability.IntegerMultiplication.Echo.cast_eq _root_.OAI.Computability.IntegerMultiplication.Echo.erased _root_.OAI.Computability.IntegerMultiplication.Echo.unpack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Cap
open Finset IntegerMultiplication.Fourier Nat
variable {d:ℕ} {s:Bounds d} [∀ i,NeZero (s i)] (q: Fin d→ℕ)
variable (h:Nice s)
noncomputable def caster : Fin (space s) ≃ Vector_ s :=
  (rank s).symm.trans (tune h)

omit [∀ (i : Fin d), NeZero (s i)] in
theorem figureSum (x y z:Fin (space s)) :
    (∀ i,(caster h x i).val+(caster h y i).val≡(caster h z i).val [MOD s i]) ↔
      x.val+y.val≡ z.val [MOD space s] := by
  have e v : amount s ((rank s).symm v) = v.val :=
    congrArg Fin.val ((rank s).apply_symm_apply v)
  rw [← e x, ← e y, ← e z, ← turn_sum h]
  rfl

-- switch coordinates
noncomputable def reboot (x : Fin (space s) → ℂ) : Along s :=
  x ∘ (caster h).symm
theorem engine (p:∀ i,Nat.Coprime (s i) (q i)) (x y) (t:Fin (space s)):
    pulse q (reboot h x) (reboot h y) (caster h t)=combine x y t := by
  classical
  unfold pulse combine
  rw [Cap.renders s q p]
  rw [← (caster h).sum_comp (fun a=>∑ b:Vector_ s, _)]
  refine sum_congr rfl (fun i _=> ?_)
  -- inner
  have E (x:Vector_ s→ℂ):(∑ b:Fin (space s),x (caster h b))=∑ b,x b:=(caster h).sum_comp x
  change ∑ b:Vector_ s,_=_
  rw [← E _]
  refine sum_congr rfl fun j _=> ?_
  simp only [show ((∀ v,((caster h) i v).val+((caster h) j v).val ≡ ((caster h) t v).val [MOD s v])=
    (i.val+j.val≡t.val [MOD space s])) from propext (figureSum h ..)] -- rewrites proof
  -- dependent
  unfold reboot; simp

variable {M n:ℕ}

theorem engineN (p:∀ i,Nat.Coprime (s i) (q i)) (x y:Fin (space s)→ℕ) (r:Fin (space s)) (K:ℕ)
    (hx:∀ v,K≤v.val → x v=0) (hy:∀ v,K≤v.val → y v=0) (q0:2*K≤ space s) :
    pulse q (reboot h (fun i=>(x i:ℂ))) (reboot h (fun i=>(y i:ℂ))) (caster h r)= (tally (s:=s) x y r:ℂ) := by
  rw [engine q h p,tally_complex x y r K hx hy q0]

end Cap

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Bureau_Radar
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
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
-- unit closeness
omit h
variable {I:Type} (n:I→ℕ)(a:(i:I)→Season (n i))
theorem sedan (x:(i:I)→ Cone.Farm (n i)): close n (fun i=>flat (a i) (x i)) := by
  refine ⟨48000,fun i=>?_⟩
  apply le_trans (by exact_mod_cast (stripe_size (walk (a i)) (send ∘ coda (n i) (x i))
    (40000*P (n i)) (fun j=>by
      change Code.size (Dusk.mark ..) ≤_
      rw [Dusk.volume]; have q:=near_ (n i); have p:1≤P (n i):=budget_p _; omega)):
    (((flat (a i) (x i)).count:ℕ):ℝ)≤ (((walk (a i)).count*(40000*P (n i)+1)+1:ℕ):ℝ))
  unfold token ton
  norm_cast
  rw [census (a i)]
  have p:1≤P (n i):= budget_p _
  have r0:1≤load (n i):=Nat.pow_pos (by decide)
  nlinarith
end Bureau

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Bureau_Remark
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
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

variable (n)
theorem traf (h:∀i,Season (n i)):
    Carries (token n) (cell n)
      (fun i=>send (List.replicate (Floorplan (n i)).count (tally (Peace (n i)).count))) := by
  let g:=guide_city n
  let r i:= load (n i)
  let v i:= wall (n i)
  let p i:= (Floorplan (n i)).count
  have V : Figure (city n) r:=(Figure.natural 2).repeated (g.exSize n)
  have W : Figure (city n) v:= g.side_long n
  have k : (p:I→ℕ)=fun i=>r i/v i:=by
    funext i
    have t:1≤v i:=Nat.pow_pos (by decide)
    change _=load _/_
    rw [← metric (h i)]
    unfold v; rw [Nat.mul_div_cancel _ t]
  have P : Figure (city n) p:= (k ▸ (V.quotients W))
  have s i : v i≤ton n i:= by
    have b:=metric (h i)
    unfold v ton
    have c:=place (h i)
    exact le_trans (Nat.le_mul_of_pos_left _ c) (b ▸ Nat.le_mul_of_pos_right _ (budget_p _)) -- orientation?
  have t i : p i≤ton n i :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide) : 0<wall (n i))) (by
      change _*wall (n i)≤_
      rw [metric (h i)]; exact Nat.le_mul_of_pos_right _ (budget_p _))
  simp_rw [tallZ]
  exact gig p v (dispatchT p P t) (dispatchT v W s) (fun i=>by
    unfold ton v p
    have M:=metric (h i)
    have t:1≤wall (n i):=Nat.pow_pos (by decide)
    have u : load (n i) ≤ load (n i)* Scale.P (n i):= Nat.le_mul_of_pos_right _ (budget_p _)
    have b:=place (h i); nlinarith)
variable (h:∀i,Season (n i))(x:(i:I) → Cone.Farm (n i))
theorem grouping :
    Wood n (LandN n h x) (ExtN n h x) := by
  apply rows (fun i=>Floorplan (n i)) (fun i=>Peace (n i)) (facad n h x)
  have k:=sedan n h x
  have z:= ((scoop k).chain (traf n h)).twice (me k)
  unfold together at z
  simp_rw [facsim] at z -- p flat also rewritten
  simp_rw [← facsim]
  simp_rw [← facsim] at z
  exact z
theorem levee :
    Wood n (ExtN n h x) (LandN n h x) := by
  have e:= Strip.flatten (fun i=>Floorplan (n i)) (fun i=>Peace (n i)) (facad n h x) (me (ocean n h x))
  simp_rw [← facsim] at e
  exact e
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
variable (h:(i:I)→Season (n i))
variable (b:(i:I)→ℕ→Grain (hw n i))
noncomputable abbrev essay : (i:I)→ Datum Hp (Hz n) (Hf n) (Hg n) (Hj n) (Hy n) (hw n) i (T:=hab n) →
    Datum Hp (Hz n) (Hf n) (Hg n) (Hj n) (Hy n) (hw n) i (T:=hab n) :=
  Hook.complete_ Hp (Hz n) (Hf n) (Hg n) (Hj n) (Hy n) (hw n) (boat n)
    (boxB (hw n) (hv n) b) (fun _=>Grid.launch) (T:=hab n)

theorem f_az (i:I)(x:clause (n i)→dayV (n i)→ Cone.G (n i))
    (v:clause (n i)) (z:hab n i):
    essay n b i x v z=azimuth (hv n i) (boat n i) (b i) (fun j=> x (v.1,j) z) v.2 :=
  Grid.date Hp (Hz n) (Hf n) (Hg n) (Hj n) (Hy n) (hw n) (hv n) (boat n) b
    (A:=hab n) i x v.1 v.2 z

set_option maxHeartbeats 1600000 in
theorem lyric (i:I) (x:Farm (n i)):
    essay n b i (harness (h i) x)=harness (h i) (Ho (h i) (b i) x) := by
  let p:=h i
  funext (v:clause (n i))(k:hab n i)
  rw [f_az n b i]
  change _=orbit (sightA p) (color (wordA (n i)) (b i)) x (uX p ((transform p v).1) ((transform p v).2) k)
  let w : xy (ell (n i)) (Focn (n i)) := (transform p v).1
  change _=orbit (sightA p) (color (wordA (n i)) (b i)) x ((sightA p).symm (w,(transform p v).2,k))
  rw [Halo.cup]
  dsimp only [w]
  exact (castColor (breadth p) (fun z=> x (uX p z (transform p v).2 k))
    (wordA (n i)) (b i) v.2).symm
end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Morse_Valve
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Morse.twiceR _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.length_faceWord _root_.OAI.Computability.NearSquareRoot.ShortFourier.swapHalf_apply _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Morse
open Net Net.Walsh Net.Tensor Strip Loom Adic Dusk Grid Axon Finset
open Code Bits Hook Matrix
variable {k w n:ℕ} (p:ℕ) (q:Bits.Word) (b:ℕ→Grain w)

theorem identity (i:Fin k) (x : cls k w) :
    effort p (fun _:Fin 1=>q) b i (x ∘ oneE.symm)= go p q b i x ∘ oneE.symm := by
  classical
  funext t
  let v:= t 0
  change launch ((zoom i F *ᵥ (x ∘ oneE.symm)) t,_,mark (b _))= wage p (x _ +(F (v i) 1)*x _) (b ((met q i v)%2^k))
  unfold wage
  have U : θ i (value ∘ fun _:Fin 1=>q) t=met q i v :=
    congrArg (fun s=>2^i.val*s) (Finset.sum_congr (rfl : (Finset.univ:Finset (Fin 1))=_) (fun j _=>rfl) |>.trans (Fin.sum_univ_succ _ |>.trans (by simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]; rfl)))
  rw [U]
  have e : (zoom i F *ᵥ (x ∘ oneE.symm)) t=x (set i 0 v)+ F (v i) 1*x (set i 1 v) := by
    rw [Axon.retinal]
    let f (z:Addr (Fin 1)):= mat (fun _=> F) (who i t) z*(x ∘ oneE.symm) (replaceAt i t z)
    change ∑ z,f z=_
    rw [← (oneE (X:=B)).sum_comp f,bitSum]
    have h (z:B): f (oneE z)=F (v i) z*x (set i z v):= by
      unfold f
      rw [Net.Tensor.app, Fin.prod_univ_succ]
      simp only [Finset.univ_eq_empty, Finset.prod_empty,mul_one]; rfl
    rw [h,h,show (F (v i) 0:Grain w)=1 from by unfold Walsh.F; simp]
    rw [one_mul]
  rw [e]; rfl

end Morse

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Morse_Canon
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Morse
open Net Net.Walsh Net.Tensor Strip Loom Adic Dusk Grid Axon Finset
open Code Bits Hook Matrix
variable {k w:ℕ}(p:ℕ)(q:Bits.Word)(b:ℕ→Grain w)
noncomputable section

theorem media (x:cls k w):
    (layers k).foldl (fun a i=>effort p (fun _:Fin 1=>q) b i a) (x ∘ oneE.symm)=
      machine p q b x ∘ oneE.symm := by
  unfold machine
  induction layers k generalizing x with
  | nil=>rfl
  | cons i l ih=> rw [List.foldl_cons,identity,ih]; rfl

variable (x:cls (k+1) w)
-- map to Halo.color via pixel
variable {h:ℕ} (y:Halo.sucV h) (a: Fourier.Spot (2^k)→Grain w)
theorem sonic (x:cls k w)(v:Face k):
    azimuth p (fun _:Fin 1=>q) b (x ∘ oneE.symm) (solo v) = pulse p q b x v := by
  unfold azimuth
  rw [media]
  rfl

open Halo Param
theorem apex {n} {b:ℕ→ Cone.G n}(x: Fourier.Spot (2^k)→ Cone.G n) (v:Face k):
    color (fun _:Fin 1=>q) b (x ∘ lonely.symm) (Halo.unscrew (localE k v)) =
      pulse (Scale.F n) q b (x ∘ (localE k)) v := by
  unfold color
  have e (t:Axon.Scr (Fin 1) k) : lonely.symm (pixel t)=localE k (oneE.symm t):=rfl
  have f : unscrew (localE k v)=pixel (solo v):=rfl
  have d:(x ∘ ⇑lonely.symm) ∘ ⇑pixel = (x ∘ ⇑(localE k)) ∘ ⇑oneE.symm:=
    rfl
  rw [d,f,Function.comp_apply,Equiv.symm_apply_apply]; exact sonic ..
end
end Morse

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Moira_Crest
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Moira
open Net Net.Walsh Strip Loom Adic Dusk Grid Axon Finset Code Bits Staff Brief Carry
open Param Halo Morse Scale Echo
variable {I:Type} (n:I→ℕ) (h:∀ i,Season (n i))
variable (b:(i:I)→ℕ→ Cone.G (n i)) -- fix G0
variable (V:(city n).Has fun i=>Grid.telex (Scale.F (n i)) (ell (n i)) (b i))
noncomputable section
include h V
theorem q0_B :
    (city n).Has (fun i=>Morse.scroll (r2 n i) (q0 n h i) (β0 n b i) (r0 n i)) := by
  let r:=city n
  let T:= Scale.birthday h
  have P:Realizes r (r2 n):=T.fraction n
  have W:Realizes r (r1 n):=T.guide.tensorSize n
  have K:Realizes r (r0 n):=T.guide.reducedTensor n
  have Q:Realizes r (fun i=> 2^r1 n i):=T.localRoom
  have X:Realizes r (fun i=> 2^r0 n i):=cypress K (fun i=>by have e:=(h i).shortWidth; change reach _ ≤ ell _; omega) Q
  have M:Realizes r (fun i=>abbreviated (n i)):=T.guide.positions n
  have E:Realizes r (fun i=>modulus (n i) (near (h i))):=
    Scale.RoomLine.sourceSize _ (show Scale.RoomLine r n (fun i=>near (h i)) from ⟨T,M⟩)
  have L(i): value (q0 n h i)=modulus (n i) (near (h i)):=pricedN (h i) _ (near_s (h i))
  have G:Realizes r (value ∘ q0 n h):=by
    simp only [Function.comp_def,L]; exact E
  have B:r.Has (Morse.page (r1 n) (r3 n) b):=Morse.minister (r1 n) (r3 n) (r2 n) b V
  apply Morse.bib (r0 n) (r3 n) (r2 n) (q0 n h) (β0 n b) P K X G
  unfold Morse.page
  let f i:= 2^r0 n i
  apply harvest f X
  let R:=_root_.OAI.Computability.IntegerMultiplication.Staff.signal f X
  let o:= Staff.at_ f
  have U (m:I→ℕ)(z:Realizes r m):Realizes R (m ∘ o):= landing f X m z
  have A:R.Has (Morse.page ((r1 n) ∘ o) ((r3 n) ∘ o) (fun i=> b i.1)):= sendRoof f X _ B
  have Z:= T.guide.missing n
  have C:Realizes r (fun i=>2^slack (n i)):=cypress Z (fun i=>by have e:=(h i).shortWidth; change slack (n i)≤ell (n i); omega) Q
  exact Morse.position ((r1 n) ∘ o) ((r3 n) ∘ o) (fun i=>b i.1) A
    ((U _ C).times (floor_ f X))
    (by
      intro i
      let y:=n i.1
      change _ < 2^ell y
      rw [← (h i.1).shortWidth,pow_add,Nat.mul_comm (2^reach y)]
      exact Nat.mul_lt_mul_of_pos_left i.2.isLt (Nat.pow_pos (by decide:(0:ℕ)<2):0< (2:ℕ)^slack y))

theorem q1_B :
    (city n).Has (fun i=>Morse.scroll (r2 n i) (q1 n h i) (b i) (r1 n i)) := by
  let r:=city n; let T:= Scale.birthday h
  have P:Realizes r (r2 n):=T.fraction n
  have W:Realizes r (r1 n):=T.guide.tensorSize n
  have Q:Realizes r (fun i=> 2^r1 n i):=T.localRoom
  have M:Realizes r (fun i=>abbreviated (n i)+1):=(T.guide.positions n).plus (Realizes.fix 1)
  have E:Realizes r (fun i=>modulus (n i) (rear (h i))):=
    Scale.RoomLine.sourceSize _ (show Scale.RoomLine r n (fun i=>rear (h i)) from ⟨T,M⟩)
  have L(i): value (q1 n h i)=modulus (n i) (rear (h i)):=pricedN (h i) _ (rear_f (h i))
  have G:Realizes r (value ∘ q1 n h):=by simp only [Function.comp_def,L]; exact E
  have B:r.Has (Morse.page (r1 n) (r3 n) b):=Morse.minister (r1 n) (r3 n) (r2 n) b V
  exact bib (r1 n) (r3 n) (r2 n) (q1 n h) b P W Q G B
end
end Moira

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
variable {n}
variable {A B C:I→Type}(s:(i:I)→Series (A i))(t:(i:I)→Series (B i))(g:(i:I)→Series (C i))
theorem amenLand (a:amen n s)(b:amen n t):amen n (land s t):=by
  unfold amen ct land; simp_rw [Series.count_cart]; exact a.multiplied b
variable {s t}
variable (s t)
variable {s t g}
namespace Atlas
variable (v:Atlas n s t g)
include v
theorem up :
    bounded n (land s t) g := by
  have p(i):ct (land s t) i=ct s i*ct t i:=Series.count_cart ..
  exact ⟨fun i=> p i ▸ Nat.mul_pos (v.l i) (v.m i),v.p,fun i=>p i ▸ v.total i⟩
theorem pair :
    bounded n s t :=
  ⟨v.l,v.m,fun i=>(Nat.le_mul_of_pos_right _ (v.p i)).trans (v.total i)⟩
end Atlas
variable (s t g)
theorem authorize (v:(i:I)→A i→B i→C i→Tree) {x:I→Tree}(f:Wood n x (raw s t g v))
    (a:amen n s)(b:amen n t)(c:amen n g)
    (h:Atlas n s t g):Wood n x (triple s t g v) :=
  let u: Wood n x (upper s t g v):=paidG (land s t) g _ f h.up (amenLand s t a b) c
  paidG s t _ u h.pair a b

variable {k:I→ℝ} {p:I→Tree}

theorem wide (c:ℕ) (v:(i:I)→A i→B i→C i→Tree)
    (h:∀ i,ct s i*ct t i*ct g i≤load (n i))
    (p:∀ i x y z,(v i x y z).count ≤ c* Scale.P (n i)):
    close n (raw s t g v) := by
  refine ⟨c+2,fun i=>?_⟩
  let p0:= Scale.P (n i)
  have e := stripe_size ((s i).cart (t i)|>.cart (g i)) (fun x=>v i x.1.1 x.1.2 x.2) (c*p0) (fun u=>p i ..)
  rw [Series.count_cart,Series.count_cart] at e
  have z:= h i
  unfold ct at z
  change ((stripe _ _).count:ℝ) ≤ _
  unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token ton
  have pay : ((s i).count*(t i).count*(g i).count*(c*p0+1)+1) ≤ (c+2)* (load (n i)* Scale.P (n i)) := by
    have W:=Nat.mul_le_mul_right (c*p0+1) z
    have T:1≤load (n i):=Nat.pow_pos (by decide)
    have X:1≤P (n i):= budget_p _
    unfold p0 at *; nlinarith
  exact_mod_cast (e.trans pay)
end Moira

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Moira_Sheet
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Moira
open Bureau Strip Code Param Halo Scale Brief Carry
open Morse Axon Grid Dusk
variable {I:Type}{A:I→Type}
variable (n len wid:I→ℕ)(s:(i:I)→Series (A i))
structure License (n len wid:I→ℕ)(s:(i:I)→Series (A i)):Prop where
  whole i : ct s i * midN len i * wid i=load (n i)
  middle i : len i ≤ Scale.ell (n i)
  small : Figure (city n) (midN len)
  width_ : Figure (city n) wid
variable (v:License n len wid s)
include v
namespace License
-- amen
theorem begun (i):0 < ct s i:= by
  by_contra! h
  have e:=v.whole i -- tactic order
  have d:1≤load (n i):= Nat.pow_pos (by decide)
  simp [show ct s i=0 by omega] at e
  omega
-- fix
theorem final_p (i):0<wid i:= by
  have e:=v.whole i
  rcases Nat.eq_zero_or_pos (wid i) with h|h; rw [h,mul_zero] at e; have E : 0<load (n i):=Nat.pow_pos (by decide); omega
  exact h

theorem scope_ :
    Atlas n s (stepN len) (tendN wid) where
  l := v.begun n len wid s
  m i:=by unfold ct stepN; rw [phase_size]; exact Nat.pow_pos (by decide)
  p i:=by rw [ct,tendN, Series.count_natural]; exact v.final_p ..
  total i:=by
    change _ * (PhaseL _).count * (Series.natural _).count≤_
    rw [phase_size,Series.count_natural]
    exact (v.whole i).le.trans (Nat.le_mul_of_pos_right _ (budget_p _))

theorem prefix_ : amen n s := by
  have M : Figure (city n) (fun i=>load (n i)):=
    (Figure.natural 2).repeated ((guide_city n).exSize n)
  have e:= M.quotients (v.small.multiplied v.width_)
  have u (i:I): load (n i)/(midN len i * wid i)=ct s i := by
    rw [← v.whole i,Nat.mul_assoc]
    exact Nat.mul_div_cancel _ (Nat.mul_pos (Nat.pow_pos (by decide)) (v.final_p ..))
  simp only [u] at e; exact e
end License
variable (x:(i:I)→A i→ Morse.Deck (len i) (wid i) (Scale.W (n i)))(b:(i:I)→ℕ→Grain (Scale.W (n i))) (q:I→ Bits.Word)
theorem start :
    close n (raw s (stepN len) (tendN wid) (scriptv n len wid x)) := by
  apply wide s (stepN len) (tendN wid) 40000
  · intro i; rw [ct,ct,ct,stepN,tendN,phase_size,Series.count_natural]
    exact (v.whole i).le
  intro i a j k
  change Code.size (Dusk.mark _)≤_
  rw [Dusk.volume]; have e:= near_ (n i); have p:1≤P (n i):=budget_p _; omega

omit v
include v
theorem primed :
    Wood n (dust n len wid s x) (stackRun s (fun i a=>send (prim n len wid x i a))) := by
  rw [← align]
  have M:amen n (stepN len):=by unfold amen ct stepN; simp_rw [phase_size]; exact v.small
  have P:amen n (tendN wid):=by unfold amen ct tendN; simp_rw [Series.count_natural]; exact v.width_
  exact authorize s _ _ _ (me (start n len wid s v x)) (v.prefix_ ..) M P (v.scope_ ..)
end Moira

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Moira_Sage
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Moira
open Bureau Strip Code Param Halo Scale Brief Carry
open Morse Axon Grid Dusk
variable {I:Type}{A:I→Type}
variable (n len wid:I→ℕ)(s:(i:I)→Series (A i))(v:License n len wid s)
variable (x:(i:I)→A i→ Morse.Deck (len i) (wid i) (Scale.W (n i)))
variable (b:(i:I)→ℕ→Grain (Scale.W (n i))) (q:I→Bits.Word)
variable (g:(city n).Has (pub n len b q))
include v g
variable {u:I→Tree}
theorem authorized (p:close n u):
    Wood n u (stackRun s fun i _=>send (pub n len b q i)) := by
  have a:= v.scope_ n len wid s
  have v0:= (scoop p).chain (dispatchT _ (v.prefix_ ..) a.pair.first)
  have v1:= rescue p g
  apply Strip.spread s _ (v0.twice v1)
  refine ⟨32*8193*2,fun i=>?_⟩
  change _*(size _:ℝ)≤ _*_
  unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token ton
  have E: ((s i).count+1)*size (pub n len b q i)≤ (32*8193*2)*(load (n i)*P (n i)) := calc
   _ ≤ (2*(s i).count)* ((32*8193)*P (n i)*(midN len i)) :=
    Nat.mul_le_mul (by have t:=v.begun n len wid s i; unfold ct at t; omega) (price_ n len b q i)
   _ ≤ _:= by
    have M := (Nat.le_mul_of_pos_right ((s i).count*midN len i) (v.final_p n len wid s i)).trans (v.whole i).le
    calc
      _ = ((32*8193*2)*((s i).count*midN len i))*P (n i):=by ring
      _ ≤ _ := by rw [Nat.mul_assoc ((32:ℕ)*8193*2) _ (P (n i))]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ M)
  exact_mod_cast E

end Moira

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Moira_Equipo
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Moira
open Param Halo Scale Brief Carry Strip Code Cap Echo Cone
open Morse Adic Dusk Axon Earth Grid Bureau Loom
variable {I:Type} (n:I→ℕ) (h:∀ i,Season (n i))
variable (b:(i:I)→ℕ→ Cone.G (n i))
variable (V:(city n).Has fun i=>Grid.telex (Scale.F (n i)) (ell (n i)) (b i))
variable (x:(i:I)→Farm (n i))
noncomputable section

include h

theorem licenseB : License n (reach ∘ n) (wall ∘ n) (poets n) where
  whole i := by
    have p := metric (h i)
    unfold Floorplan at p
    rw [Series.count_cart] at p
    simpa only [ct,poets,Csys, sucV,midN,Function.comp_apply,room,Series.count_natural] using p
  middle i:=by have p:=(h i).shortWidth; change reach _≤_;omega
  small:= (guide_city n).side_short n
  width_:= (guide_city n).side_long n
theorem licenseC : License n (ell ∘ n) (fun _=>1) (horizon n) where
  whole i := by rw [mul_one]; exact metric (h i)
  middle i:= le_rfl
  small:=(guide_city n).side_long n
  width_:=Figure.natural 1

end
end Moira

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Moira_Pass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Moira
open Param Halo Scale Brief Carry Strip Code Cap Echo Cone
open Morse Adic Dusk Axon Earth Grid Bureau Loom
variable {I:Type} (n:I→ℕ) (h:∀ i,Season (n i))
variable (b:(i:I)→ℕ→ Cone.G (n i))
variable (V:(city n).Has fun i=>Grid.telex (Scale.F (n i)) (ell (n i)) (b i))
variable (x:(i:I)→Farm (n i))
noncomputable section
include h
set_option maxHeartbeats 750000
theorem invokeC(i:I)(p:Halo.Floor (n i)):
    certn n (ell ∘ n) (fun _=>1) (cX n h x) b (q1 n h) i p=
      cX n h (IntegerMultiplication.Moira.toC n h b x) i p := by
  funext v y
  change Morse.pulse (Scale.F _) (q1 n h i) _ _ v=Halo.orbit (sightC (h i)) _ _ (uX _ _ _ (localE _ v))
  change _=Halo.orbit _ _ _ ((sightC (h i)).symm (lonely (localE _ v),p))
  rw [Halo.cup]
  exact (Morse.apex (q:=q1 n h i) (b:=b i) (fun t=>x i (uX (h i) p.1 p.2 t)) v).symm

end
end Moira

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Bureau_Tour
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Bureau
open Param Halo Scale Brief Strip Code Cap Echo Cone
open Moira Adic Dusk Axon Grid Phase Net
variable {I:Type} (n:I→ℕ) (h:∀ i,Season (n i))
variable (b:(i:I)→ℕ→ Cone.G (n i))
variable (V:(city n).Has fun i=>Grid.telex (Scale.F (n i)) (ell (n i)) (b i))
variable (x:(i:I)→Farm (n i))
variable {J A X : Type} [Fintype J] [DecidableEq J] [Fintype A] (d:Phase.Guild J A X Motif.sigma)
variable (v:Series A)

theorem liveR (u) : Wood n (LandN n h x)
    (LandN n h fun i=> Halo.skirt u (x i)) := by
  have g:= me (sedan n h x)
  apply g.chain
  let H(x:(i:I)→Farm (n i))(i:I):= (Halo.walk (h i)).tab (coda (n i) (x i))
  have e(x:(i:I)→Farm (n i)): (fun i=>send (H x i))=LandN n h x:=
    funext fun i=> (stripe_eq' ..).symm
  have P:close n (fun i=>send (H x i)):= e x ▸ sedan n h x
  change Carries _ (LandN n h x) _
  rw [← e x,← e (fun _=>_)]
  have Q:= Carries.func (chargep n) P (List.map (lite u)) (lite_v u).mapping
  unfold H at Q
  simp only [Series.map_tab,coda,Function.comp_def] at Q
  simp_rw [lite_r] at Q
  exact Q
end Bureau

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

variable {n r}{p q a:I→Tree} (l:Origin n r)
include l
variable {f:I→ℝ}(v:∀ i,1≤f i)
theorem held : close n r.header:= (source l (r.self)).small
theorem self (h:close n p): Mix n r p p:= Carries.dropLeft (Bureau.chargep n) (held l) h
theorem start (h:close n p)(g:r.Small q): Mix n r p q:=
  (Carries.dropRight (Bureau.chargep n) (held l) h).chain (source l g)
theorem start_ (h:close n p): Mix n r p r.header:= IntegerMultiplication.Well.start l h Regime.self
include v
omit l in
theorem launch (h:Mix n r p q):Mid n r f p q:=h.larger (allow_ n v)
omit l v
include l

section sweep
-- pull arbitrary labels
variable {X:Type} (u:X→I)

open Dial
-- extension by tick
variable (k:I→ℕ)(H:Realizes r k)
variable (T:I→Type)
noncomputable abbrev center (x:PxB k T):=x.1.whereNow
omit l in
theorem smooth {a:I→Tree}(u:r.Small a):
    (S0 k H T).Small (a ∘ center k T) :=
  fetch (fun v:PxB k T=> v.1) (Dial.small k (B:=T) H a u)
end sweep
end Well

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Static
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Olive
open Well Larch Bureau Halo Moira Param Scale Strip Dims Code
open Rivulet Dusk Grid Echo Cone Cap Brief Staff
variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)(h:(i:I)→Season (n i))(a:(i:I)→Direction (n i))(A:Realizes r (fun i=> (a i).val))
variable (σ:(i:I)→Fin (axio n a i)→Fin (axio n a i))
variable (b:(i:I)→Fin (axio n a i)→ Cone.G (n i))

noncomputable section
variable (m:I→Rivulet.Menu) (f:List Morse.Seat × Rivulet.Menu→ List Morse.Seat)
variable (C:Standards n a σ b m f r)
include C
include h T A
variable {p:I→Tree}
theorem weather (p0: Bureau.close n p):
    Mix n r p (stackRun (leftG n h a) (fun i _=>send (wages n a b m i))) := by
  let Y:=leftG n h a
  have t:= (passport n h a).pair
  have z:= know n T h a A -- replace
  have E:= dispatchS T _ z t.first -- dispatchS
  apply Strip.spread Y _ (((start_ T p0).chain E).twice (IntegerMultiplication.Well.start T p0 C.permit))
  refine ⟨200000*2,fun i=>?_⟩
  change _ * (size _:ℝ)≤ _
  have u:= (passport n h a).l i
  unfold ct at u
  have v : 0 < ct (suffixL n h a) i:= (passport n h a).p i
  have Q: ((Y i).count+1)*size (wages n a b m i)≤200000*2*ton n i := by
    calc
     _ ≤ (2*(Y i).count)*(200000*P (n i)*axio n a i):=
      Nat.mul_le_mul (by unfold Y leftG; omega) (cash n a σ b m f C i)
     _ ≤ _ := by
      have A : (Y i).count*axio n a i ≤ load (n i) := (Nat.le_mul_of_pos_right _ v).trans (IntegerMultiplication.Well.volume n h a i).le
      have B:= Nat.mul_le_mul_left (2*200000*P (n i)) A
      unfold ton; nlinarith
  unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token; exact_mod_cast Q
end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Roll
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Olive
open Well Larch Bureau Halo Moira Param Scale Strip Code Rivulet Dusk Grid
open Echo Cone Cap Brief Staff IntegerMultiplication.Fourier Dial
open Finset
variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)
variable (h:∀i,Season (n i))
variable (N:I→ℕ)(a:Realizes r N) (f:I→ℝ)(hf:∀ i,1≤f i)
noncomputable section
variable (o:(i:I)→Fin (N i)→Fx n i→Fx n i)
noncomputable abbrev Ctx:= Well.PxB N (Tr n)
noncomputable abbrev pivot:=Well.center N (Tr n)
end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A named width guard for the position commands

The cutoff is emitted as a unary literal. The fixed comparison command reads
the actual table length and retains the original table and data for the
selected branch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Code NearSquareRoot.Space
open CommonRegisters GeneratorSyntax EffectiveBoundedTask Filter
open Reflections (Table table)

noncomputable section

noncomputable abbrev GuardInput := (Tally × Tally) × (Table × Tree)

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandTotal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Arithmetic correctness of four position stages at every reserve width

The only geometric condition is the number of fixed endpoints. The arbitrary
clocks in this file need not be bounded by the fast permutation rate.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip IntegerMultiplication.Adic
open IntegerMultiplication.Loom NearSquareRoot.Space GeneratorSyntax CommonRegisters KernelEffectiveFamily
open ReserveStage PositionRows
noncomputable section

noncomputable abbrev SomeTime {I : Type} (c : Cmd) (source output : I → Tree) :=
  ∃ t : I → ℕ, EffectiveTask.Runs c t source output

theorem before {I : Type} {a b : Cmd} {x y z : I → Tree}
    (h : SomeTime a x y) (g : SomeTime b y z) : SomeTime (a.join b) x z := by
  obtain ⟨_,ha⟩ := h
  obtain ⟨_,hb⟩ := g
  exact ⟨_,ha.comp hb⟩

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end


