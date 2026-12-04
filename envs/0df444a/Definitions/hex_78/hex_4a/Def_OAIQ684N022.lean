-- Prove2me | Definitions.hex_78.hex_4a.Def_OAIQ684N022
-- name    : OAIQ684N022
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:47:05.578481+00:00
-- url     : https://prove2.me/theorems/784ae60f-dbc5-56b5-a84c-16d86f531863
-- title:
--   Definitions bundle OAIQ684N022 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 28 declarations of OpenAI's Lean: 7 definitions and 21 theorems. The definitions and types are `OAI.Computability.IntegerMultiplication.Cone.contents`, `OAI.Computability.IntegerMultiplication.Cone.edition`, `OAI.Computability.NearSquareRoot.Controlled.PositionCmd.cutoffCmd`, `OAI.Computability.NearSquareRoot.Controlled.PositionCmd.positionCmd`, `OAI.Computability.NearSquareRoot.Controlled.PositionCmd.tag`, `OAI.Computability.NearSquareRoot.Controlled.PositionCmd.tagCmd`, `OAI.Computability.NearSquareRoot.Controlled.PositionRows.Window.Packets.capCoefficient`.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: [`IntegerMultiplication_Bureau_Sure`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/IntegerMultiplication/Bureau/Sure.lean), [`IntegerMultiplication_Cone_Banner`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/IntegerMultiplication/Cone/Banner.lean), [`IntegerMultiplication_Dune_Mask`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/IntegerMultiplication/Dune/Mask.lean), [`IntegerMultiplication_Olive_Roses`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/IntegerMultiplication/Olive/Roses.lean), [`IntegerMultiplication_Wave_Liner`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/IntegerMultiplication/Wave/Liner.lean), [`IntegerMultiplication_Wave_Local`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/IntegerMultiplication/Wave/Local.lean), [`IntegerMultiplication_Well_Mist`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/IntegerMultiplication/Well/Mist.lean), [`IntegerMultiplication_Well_Stretch`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/IntegerMultiplication/Well/Stretch.lean), [`NearSquareRoot_CRTPositionCommand`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/CRTPositionCommand.lean), [`NearSquareRoot_CRTPositionFourCommandCutoff`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/CRTPositionFourCommandCutoff.lean), [`NearSquareRoot_CRTPositionRowCommandLow`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/CRTPositionRowCommandLow.lean), [`NearSquareRoot_CRTPositionRowCommandPackets`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/CRTPositionRowCommandPackets.lean).
--
--   **Imports.** It imports the published bundles `Def_OAIQ684E000` and `Def_OAIQ684E003`; the bundles `OAIQ684N017` and `OAIQ684N018` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N025`, `OAIQ684N032`, `OAIQ684N033`, `OAIQ684N034` and `OAIQ684N036`; the statements `OAI_Computability_NearSquareRoot_GeneratorSyntax_Pack_digitRows_q684` and `OAI_Computability_NearSquareRoot_GeneratorSyntax_Pack_paddedRows_q684`; the proofs of `OAI_Computability_NearSquareRoot_GeneratorSyntax_Pack_digitRows_q684` and `OAI_Computability_NearSquareRoot_GeneratorSyntax_Pack_paddedRows_q684`.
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
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_b3.hex_ca.Def_OAIQ684N017
import Definitions.hex_38.hex_30.Def_OAIQ684N018

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Bureau_Sure
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Bureau
open Param Scale Halo Strip Dims Adic Phase Hook Code Brief Staff Net Loom Cone Grid
variable {I:Type} (n:I→ℕ)(h:∀i,Season (n i))
noncomputable section
variable {J A X : Type} [Fintype J] [DecidableEq J] [Fintype A] (d:Phase.Guild J A X Motif.sigma)
variable (v:Series A)
include d v
variable (b:(i:I)→ℕ→G (n i)) (x:(i:I)→Farm (n i))

include h
set_option maxHeartbeats 2200000 in
/-- transfer theorem.  Starts with telex (to be generated globally) -/
theorem prices :
    Spun n (hue n) (together (freq n b) (possession n h x)) (possession n h (tide n h b x)) := by
  let c:= guide_journals n
  have O : (journals n).Has (fun i=>List.ofFn (boat n i)):= Brief.camera n c
  have R (i:I): ((Peace (n i)).count+1)*(hw n i+1) ≤ fU n i := by rw [tallZ]; rfl
  have S i : Phase.safe (Hf n i) (Hj n i):=(h i).safe.1
  have Q i : Phase.safe (Hf n i) (Hy n i):=(h i).safe.2.1
  have T i : (Hf n i)≤hw n i+1 := (Nat.sub_le ..).trans ((Nat.le_self_pow (by decide) (_:ℕ):lanes (n i)≤P (n i)).trans
    ((digitRoom ..).trans (Nat.le_succ _)))
  have D i : 1≤ Hf n i := by change 1≤lanes (n i)-2; have v:=(h i).dim; omega
  have L i : altitude (Hg n) (Hj n) (Hy n) i≤ hw n i+1 := by
    rw [show altitude _ _ _ i=ell (n i) from breadth (h i)]
    have g:= wall_small (n i)
    exact (le_trans (Nat.le_mul_of_pos_left _ (lanes_pos (n i))) g).trans ((digitRoom ..).trans (Nat.le_succ _))
  have U i : (2^altitude (Hg n) (Hj n) (Hy n) i)*(hw n i+1) ≤ fU n i := by
    rw [show altitude _ _ _ i=ell (n i) from breadth (h i)]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have W i : hv n i ≤ hw n i+1 := by unfold hv hw Scale.F Scale.W Function.comp; change 4096*P (n i)≤8192*P (n i)+1; omega
  let p i:= harness (h i) (x i)
  have u:=Grid.sheer d v Hp (Hz n) (Hf n) (Hg n) (Hj n) (Hy n) (hw n) (fU n) (hv n) (T:=hab n)
    (fun i=> Peace (n i)) (paper n c) (c.positions n) (c.jumps n)
    (c.generator n) (c.excess n) R S Q T D (boat n) O (Hj n)
    (faces ∘ n) (trace_ ∘ n) (card_ n h c) b W L U p
  let C:=Hook.crate Hp (Hz n) (Hf n) (Hg n) (Hj n) (Hy n) (hw n) (T:=hab n) (fun i=>Peace (n i))
  let w (i:I):=essay n b i (p i)
  let r i:=send (Grid.call (Hg n) (Hj n) (Hy n) (hw n) (hv n) b i)
  have eqn : r=freq n b:=funext (fun i=> by
    change send (telex (hv n i) (altitude (Hg n) (Hj n) (Hy n) i) _)=_
    rw [show altitude _ _ _ i=ell (n i) from breadth (h i)]
    rfl)
  change Breeze (stageL n) (logs n) (dim n) (fU n)
    (together (cell n) (together r (C p))) (C w) at u
  have prodn (x:(i:I)→Farm (n i)):
      C (fun i=>harness (h i) (x i)) = possession n h x :=
    funext fun i=> plate (h i) (x i)
  have E:w=(fun i=>harness (h i) (tide n h b x i)) :=
    funext fun i=> lyric n h b i (x i)
  unfold p at u
  rw [eqn,prodn,E,prodn] at u
  exact allow_B n h u

-- generate table
variable (p:(Brief.city n).Has (fun i=>Grid.telex (Scale.F (n i)) (ell (n i)) (b i)))
include p
theorem aims :
    Spun n (hue n) (possession n h x) (possession n h (tide n h b x)) :=
  transport (inherit (((rescue (ocean n h x) p):Wood n (possession n h x) (freq n b)).twice (me (ocean n h x))) (color_p n)) (prices n h d v b x)
end
end Bureau

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cone_Banner
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Cone
open Echo Scale IntegerMultiplication.Fourier Cap Param
variable {n:ℕ} (h:Season n)
include h
/-- input coefficients tensor ordered and zero padded -/
noncomputable def edition (q:List_ n) : Land n :=
  shell (reboot (bars h) fun i=>(q i:ℂ))
noncomputable def contents (i:Fin (_root_.OAI.Computability.IntegerMultiplication.Cap.space (modulus n))):Vector_ (criterion n):=
  patch (pitch h) (caster (bars h) i)

theorem book (x y:List_ n) (a:Fin (_root_.OAI.Computability.IntegerMultiplication.Cap.space (modulus n)))
    (P:∀ i,Param.amount n ≤ i.val → x i=0) (Q:∀ i,Param.amount n ≤ i.val → y i=0):
    idealPulse n (edition h x) (edition h y) (contents h a) =
      (Cap.tally (s:=modulus n) x y a:ℂ) := by
  -- compose shell
  unfold idealPulse edition contents
  rw [exterior h, exterior h,Echo.shell_pt,exterior h,barter]
  have Z:=engineN (s:=modulus n) (criterion n) (bars h)
    (ration h) x y a (Param.amount n) P Q h.enoughBits
  simpa only [source,Bool.cond_false,div_one,Bool.cond_true,pulse] using Z

theorem chapter {x:List_ n} (p:∀ i,x i ≤ 2^P n):
    Bound (edition h x) (hi n 1) := by
  unfold edition
  apply strip_line
  intro i
  change ‖(x _:ℂ)‖≤_
  rw [Complex.norm_natCast]
  unfold hi
  rw [one_mul]
  exact_mod_cast p _

variable {I:Type} (r:I→ℕ) (z:Faculty r) (t:z.quality r) (i:I) (s:Season (r i))
variable (x:Organ (r i)) (a:Angled (r i) x)
omit h
include t a
theorem rounds (b c:List_ (r i)) (u v:Farm (r i))
    (w : array_ (r i) u=edition s b) (X :array_ (r i) v=edition s c)
    (Y:∀ k,b k≤2^P (r i)) (Z:∀ k,c k≤2^P (r i))
    (U:∀ k,Param.amount (r i) ≤ k.val → b k=0)
    (V:∀ k,Param.amount (r i) ≤ k.val → c k=0)
    (k:Fin (_root_.OAI.Computability.IntegerMultiplication.Cap.space (modulus (r i)))):
    ‖array_ (r i) (glint r z i s x u v) (contents s k) -
      (Cap.tally (s:=modulus (r i)) b c k:ℂ)‖<1/4 := by
  let n:=r i
  have P:= flash r z t i s x a u v (w.symm ▸ chapter s Y) (X.symm ▸ chapter s Z)
  rw [w,X] at P
  -- rewrites also LHS? w only inputs outside glint
  have e:= P (contents s k)
  rw [book s b c k U V] at e
  exact e.trans_lt (final_eps r i)
end Cone

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Well_Mist
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.numeralP _root_.OAI.Computability.IntegerMultiplication.Halo.numeralR _root_.OAI.Computability.IntegerMultiplication.Halo.numeralS _root_.OAI.Computability.IntegerMultiplication.Halo.originP _root_.OAI.Computability.IntegerMultiplication.Halo.originR _root_.OAI.Computability.IntegerMultiplication.Halo.originS _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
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

namespace Origin
variable {n r}
theorem cityA (h:∀i,Season (n i)) : Origin n (city n):=
  ⟨birthday h,(show Regime.ripe (r:=city n) _ from by
    obtain ⟨u,t⟩:=wealthy (n) -- wealthy
    refine ⟨Bureau.chargep n,fun i=>?_⟩
    obtain ⟨C,U⟩:= t i
    exact ⟨C,fun i=> (U i).trans (by gcongr; unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token; dsimp; exact_mod_cast (Nat.le_mul_of_pos_right (load (n i)) (budget_p _) : load (n i) ≤ ton n i))⟩)⟩
end Origin

variable {n r}{p q a:I→Tree} (l:Origin n r)
include l
variable {f:I→ℝ}(v:∀ i,1≤f i)
include v
omit l v
include l

section sweep
-- pull arbitrary labels
variable {X:Type} (u:X→I)

open Dial
-- extension by tick
variable (k:I→ℕ)(H:Realizes r k)
variable (T:I→Type)
theorem slid : Origin (n ∘ center k T) (S0 k H T):= by
  obtain ⟨⟨h,⟨E,U,Y⟩,L⟩,w,j⟩:=l
  exact ⟨⟨fun x=>h _,⟨E ∘ _,smooth k H T U,fun x=>Y _⟩,smooth k H T L⟩,
    Bureau.chargep _,fun y=>by obtain ⟨C,z⟩:=j y; exact ⟨C,fun x=>z _⟩⟩
include v
variable {s:I→ Tree}

-- convert to Mid apply to any chosen value
variable (e : (i:I)→T i→Tree) (g:(i:I)→Fin (k i)→T i→ T i) (t:(i:I)→T i)
theorem sweep
    (c:close (n ∘ (Sigma.fst:Sigma T→I)) (fun (i:Sigma T)=> e i.1 i.2))
    (a:Mid (n ∘ center k T) (S0 k H T) (f ∘ center k T) (fun v:PxB k T=>e _ v.1.value)
      (fun v:PxB k T=> e _ (g (center k T v) (focus k v) v.1.value))):
    Mid n r (fun i=>f i*((k i:ℝ)+1)) (fun i=> e i (t i))
      (fun i=>e i (Dial.iter k g (Dial.start k ⟨i,t i⟩))):= by
  have d:= Dial.cyclone k f H e g (fun _=> (le_refl 1)) v (boil (r:=r.pull (Sigma.fst:Sigma T→I)) c)
    (L:=ton n) (M:=fun _=>1) (mess (f:=f ∘ center k T) (fun i=>v _) a)
  have Y:= d.along_cast (fun i:I=>(⟨i,t i⟩:Sigma T))
  exact stackCap l (fun i=>one_le_mul_of_one_le_of_one_le (v i) (by simp)) Y

end sweep
end Well

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Well_Stretch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Well
open Halo Param Scale Brief Strip Code Dims Larch Cap Echo Loom
open Moira Bureau Staff Carry
variable {I:Type}{J K:I→Type}
open IntegerMultiplication.Fourier
variable (n:I→ℕ)
variable {r:Regime I}(T:Origin n r)
include T
theorem division (s:(i:I)→Series (J i))(t:(i:I)→Series (K i))
    (f:(i:I)→J i×K i→Tree)
    {p:I→Tree} (v:Mix n r p (stackRun (land s t) f))
    (h:Moira.bounded n s t)(a:Figure r (ct s))(b:Figure r (ct t)):
    Mix n r p (stackRun s fun i x=> stripe (t i) fun y=>f i (x,y)) := by
  have u:=gig (ct s) (ct t) (dispatchS T _ a h.first) (dispatchS T _ b h.second)
    (fun i=>by have g:=h.out i; have Q:=h.first i; have z:=h.second i; nlinarith [tonp n i])
  exact rows s t f (((start_ T (Volume.right v.small)).chain u).twice v)

variable (h:∀ i,Season (n i))(a:(i:I)→Direction (n i))(A:Realizes r (fun i=> (a i).val))
noncomputable section
include A
theorem brief (x:(i:I)→Tri (n i)→Tree) (v:close n (text n h x)):
    Mix n r (text n h x) (bearing n h a x) := by
  have D:=IntegerMultiplication.Well.self T v
  suffices e: Mix n r (Moira.raw (prefixL n h a) (mid_ n a) (suffixL n h a) (fctor n h a x)) (bearing n h a x) by rwa [faith n h a] at e
  rw [← faith n h a x] at D
  let F0:=prefixL n h a
  let V:=mid_ n a
  let Q:=suffixL n h a
  have R : Figure r (ct (land F0 V)):= by
    unfold ct land
    simp_rw [Series.count_cart]
    exact (know n T h a A).multiplied (Pt n T a A)
  exact division n T F0 V (fun i z=> stripe (Q i) (fctor n h a x i z.1 z.2)) (division n T (land F0 V) Q
    (fun i z=> fctor n h a x i z.1.1 z.1.2 z.2) D (passport n h a).up R (sure n T h a A)) (passport n h a).pair (know n T h a A)
    (Pt n T a A)

end
end Well

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Local
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Halo Strip Code Dims Adic Cap Loom Staff Brief Carry Echo Well Moira Bureau
variable {I:Type}(n:I→ℕ)(h:∀i,Season (n i))(a:(i:I)→Direction (n i))
variable {r:Regime I}(T:Origin n r)(A:Realizes r (fun i=>(a i).val))
include h
theorem symbolV (i:I):
    Bits.value (symB n a i)=Cap.coefficient (modulus (n i)) (a i):=
  Cap.angles_read n (Scale.birthday h) i (a i)

end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Liner
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Well Moira Bureau

variable {I:Type}(n:I→ℕ)(h:∀i,Season (n i))(a:(i:I)→Direction (n i))(u:Bool)
variable (x:(i:I)→Tri (n i)→Tree)

variable {r:Regime I}(T:Origin n r)(A:Realizes r (fun i=> (a i).val))
variable {p:I→Tree}{f:I→ℝ}
include h T A
theorem seal0 (x0: Mix n r p (stripeN n u x)):
    Mix n r p (beltN n a u x):= by
  rw [scoreS n a] at x0
  let Q:=chart n h a u T.guide A; let y:=name0 n a T.guide A
  let z:= X0 n a u; let v:=A0 n a; let K:=Y0 n a u; let l:=land z v
  let H:=atlas n h a u
  have R : Figure r (ct l):= by unfold l ct land; simp_rw [Series.count_cart]; exact Q.1.multiplied y
  let m:= emit n a u x
  have E:= Well.division n T (land z v) K (fun i j=>m i j.1.1 j.1.2 j.2) x0 H.up R Q.2
  exact Well.division n T z v (fun i j=>stripe (K i) (m i j.1 j.2)) E H.pair Q.1 y
omit T A
-- typed variant
variable {X:Type}[Codec X](g:(i:I)→Tri (n i)→X) -- ≥1
include A T
theorem toB (v: Mix n r p (SpeakN n u g)): Mix n r p (SpeakB n a u g):= by
  rw [mimic]
  exact seal0 n h a u (fun i c=>send (g i c)) T A v
end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dune_Mask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Dune
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Well Moira Bureau Atoll Wave

variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)(h:∀ i,Season (n i))(a:(i:I)→Direction (n i))(A:Realizes r (fun i=> (a i).val))
variable (x:(i:I)→markL n i)
include h
omit h
include h T A
theorem award :
    Mix n r (Mask n x) (Mask n (fun i=>assess n i (a i) (x i))):= by
  have M:= sizeM n h x
  have L:= Well.self T M
  have P:= _root_.OAI.Computability.IntegerMultiplication.Wave.toB n h a false T A _ L
  let R := RoomLine.sourceSize a (show RoomLine r n a from ⟨T.toCalendar,A⟩)
  let s:=X0 n a false
  let N:=ct s
  have C := Well.dispatchS T _ (chart n h a false T.guide A).1 (Moira.bounded.first ((atlas n h a false).pair))
  have D:Realizes r (sZ n a):=R
  have E:= ((IntegerMultiplication.Well.start_ T M).chain (C.twice (IntegerMultiplication.Well.source T D)))
  have V i : (s i).count*sZ n a i ≤ ton n i :=
    le_trans (Nat.mul_le_mul_left _ (Echo.pitch (h i) (a i))) (by
      have w:=(atlas n h a false).pair.out i
      change _*(Series.natural _).count ≤ _ at w; rw [Series.count_natural] at w; exact w)
  have H:= Strip.spread s (fun i=>send (Code.tally (sZ n a i))) E (by
    refine ⟨6,fun i=>?_⟩
    change (_:ℝ)*(size (Code.tally _):ℝ)≤_; rw [size_tally,tally_length]; unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token; norm_cast
    have a: 1 ≤ sZ n a i:=Nat.pos_of_neZero _
    have p:(s i).count ≥ 1:= (atlas n h _ false).l i
    specialize V i
    nlinarith)
  let ticket i (p:headS n a false i):=(Code.tally (sZ n a i), SpeakS n a false x i p)
  have U: Mix n r (Mask n x) (stackRun s (fun i p=> send (ticket i p))):= coalesce s _ _ H P
  have H₁ {X:Type}[Codec X](f:(i:I)→headS n a false i→X):
      stackRun s (fun i y=>send (f i y))=(fun i=>send ((s i).tab (f i))) := funext fun i=>stripe_eq' ..
  rw [H₁] at U
  have y:= U.chain (Carries.func U.budget U.out (List.map smother) smotherE.mapping)
  apply Wave.toN n a false _
  unfold SpeakB; rw [H₁]
  simp only [Series.map_tab,Function.comp_def,ticket,readyW n a x] at y
  exact y
end Dune

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Roses
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Olive
open Well Larch Bureau Halo Moira Param Scale Strip Code Rivulet Dusk Grid
open Echo Cone Cap Brief Staff IntegerMultiplication.Fourier
open Finset
variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)
variable (h:∀ i,Season (n i))(x y:(i:I)→Farm (n i))
noncomputable section
theorem flower :
    Carries (_root_.OAI.Computability.IntegerMultiplication.Bureau.token n) (together (ξ n h x) (ξ n h y)) (ξ n h (fun i=>x i+y i)) := by
  have s:= (sedan n h x).fork (sedan n h y) (chargep _)
  change Volume _ (together (ξ n h x) (ξ n h y)) at s
  let f:= lock Dusk.gather (([],[]):Dusk.Pair) (([],[]):Dusk.Pair)
  let p(i:I):= (pet n h x i,pet n h y i)
  have u:= Carries.func (chargep n) (y:=p) (f:=f) (show Volume (_root_.OAI.Computability.IntegerMultiplication.Bureau.token n) (send ∘ p) from by
    suffices (send ∘ p)=together (ξ n h x) (ξ n h y) from this ▸ s
    funext i; unfold together p ξ Function.comp
    rw [send_prod]; dsimp only; rw [med,med]) (easy_lock _ Dusk.gather_easy _ _)
  unfold together ξ p pet f at *
  change Carries _ _ (fun i=> LandN n h (fun j=>x j+y j) i)
  simp_rw [med]
  simp only [paired,coda,Function.comp_def,meet] at u
  exact u

end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionFourCommandCutoff
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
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

noncomputable def tag (z : GuardInput) : Bool × Table × Tree :=
  (Iter.small (z.1.1,z.2.1),z.2)

theorem tag_easy : Easy tag :=
  (((Easy.fst.compose Easy.fst).pair (Easy.snd.compose Easy.fst)).compose Iter.small_easy).pair Easy.snd

noncomputable def tagCmd : Cmd := tag_easy.choose

/-- Test whether the table has more than `K` entries and retain the input as
the payload of the resulting tagged tree. -/
noncomputable def cutoffCmd (K : ℕ) (big small : Cmd) : Cmd :=
  (PhysicalWalsh.ParamLiterals.command K 0 tagCmd).join (decodeBit small big)

theorem cutoff_effective {P : Type} [Primcodable P] {K : P → ℕ} {big small : P → Cmd}
    (hk : Computable K) (hb : Effective ltr big) (hs : Effective ltr small) :
    Effective ltr (fun p => cutoffCmd (K p) (big p) (small p)) := by
  apply (effective_test tagCmd hk).join
  apply KernelEffectiveFamily.effective_splitRoot _ (fun _ => effective_const _ _)
  apply KernelEffectiveFamily.effective_splitRoot _ _ (effective_const _ _)
  intro b
  cases b
  · exact hs
  · exact hb

theorem cutoff_within : ∀ᶠ R : ℕ in atTop, ∀ K big small, Within R big → Within R small →
    Within R (cutoffCmd K big small) := by
  filter_upwards [RegisterSelect.within_eventually tagCmd, eventually_gt_atTop (0 : ℕ)] with R cmd pos
  intro K big small hb hs
  refine ⟨PhysicalWalsh.ParamLiterals.within pos cmd _ _,RegisterWitness.splitRoot_within.mpr ?_⟩
  exact ⟨pos,trivial,trivial,RegisterWitness.splitRoot_within.mpr ⟨pos,hs,hb,trivial⟩⟩

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRowCommandLow
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed commands for low packing around a generated middle permutation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionRows.RowCommandLow
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic IntegerMultiplication.Loom
open IntegerMultiplication.Strip NearSquareRoot.Space CommonRegisters GeneratorSyntax
open PositionProgram Window

noncomputable section

theorem pre_runs_all : EffectiveBoundedTask.Runs preCmd (preClock degree) (preClock degree)
    input (together saved middleInput) := preBound.choose_spec.choose_spec

theorem saved_count (z : Window.Row) : (saved z).count ≤ 7 * rowVolume z := by
  change size (tally _) + size (tally _) + 1 ≤ _
  simp only [size_tally,tally_length,Series.count_cart,lineSize,Window.natural,Series.count_natural]
  have a : 2^z.1.mid * 2^z.1.lo ≤ rowVolume z := by
    unfold rowVolume; rw [← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ z.1.pos
  have b : z.1.w ≤ rowVolume z := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have pos := z.1.pos
  omega

end
end Controlled.PositionRows.RowCommandLow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionRowCommandPackets
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed commands for carving and collecting the high-prefix row packets -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionRows.Window.Packets

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open IntegerMultiplication.Adic IntegerMultiplication.Loom
open NearSquareRoot.Space NearSquareRoot.EffectiveBoundedTask

noncomputable section

noncomputable def capCoefficient : ℕ := program.cap

end
end Controlled.PositionRows.Window.Packets

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTPositionCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One position command for every address width

The command compares the length of the supplied permutation table with a
literal cutoff. Its small-width branch runs the elementary swaps. Its
large-width branch computes both reserve widths and runs the four-stage route.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PositionCmd

open IntegerMultiplication IntegerMultiplication.Adic IntegerMultiplication.Code
open IntegerMultiplication.Strip IntegerMultiplication.Loom PositionProgram PositionRows
open CommonRegisters EffectiveBoundedTask GeneratorSyntax Filter

noncomputable section

noncomputable def positionCmd (K a b : ℕ) (core : Cmd) : Cmd :=
  cutoffCmd K ((widthCmd a b).join (reserveCmd core)) smallCmd

theorem position_effective {P : Type} [Primcodable P] {K a b : P → ℕ} {core : P → Cmd}
    (hK : Computable K) (ha : Computable a) (hb : Computable b) (hc : Effective ltr core) :
    Effective ltr (fun j => positionCmd (K j) (a j) (b j) (core j)) :=
  cutoff_effective hK ((width_effective_on ha hb).join (reserve_effective hc)) small_effective_const

end
end Controlled.PositionCmd

end NearSquareRoot
end Computability
end OAI
end


