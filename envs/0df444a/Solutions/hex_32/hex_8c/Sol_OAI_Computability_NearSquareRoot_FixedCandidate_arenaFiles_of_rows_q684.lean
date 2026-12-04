-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedCandidate.arenaFiles_of_rows_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:01:21.996018+00:00
-- url     : https://prove2.me/submissions/fd9040b8-efc7-4dc0-9228-aedaaaa9bc21

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.Fin.Basic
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
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_3c.hex_29.Def_OAIQ684N025
import Definitions.hex_0e.hex_dc.Def_OAIQ684N026
import Theorems.hex_58.hex_c8.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_eval_output_q684
import Theorems.hex_54.hex_a1.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_readout_q684
import Theorems.hex_5c.hex_62.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_spectral_admissible_q684
import Theorems.hex_19.hex_d8.Thm_OAI_Computability_NearSquareRoot_FixedLayer_effectivePlansAt_q684

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Brief_Launch
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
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

omit q in
/-- MSB loaded are ordinary. Supply standard header orientations for large-spec task calls. -/
theorem lit :
    let f := send ∘ x
    Carries (measure n) f ((journals n).header) := by
  let z : Volume (measure n) (send ∘ x) := .left (q:=send ∘ x) (smallWords x x p p)

  have E := Carries.func (y:=x) (here n) z _ ((Easy.ruler (X:=Bool) Easy.identity).compose Carry.easy_chart)
  change Carries _ _ (fun i=> send (born (n i)))
  simpa only [id_eq,ruler_length,p,journals,messenger,Function.comp_def] using E

end Brief

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxFin
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite cyclic and padded coordinates of a valid coprime box -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

variable (box : List (ℕ × ℕ))

variable {box} {k l : ℕ}

theorem prod_modulus : (∏ i, modulus box i) = (box.map Prod.snd).prod :=
  Fin.prod_univ_fun_getElem box Prod.snd

/-- In `ZMod a ⊕ Fin b`, the left summand enumerates the valid axis coordinates and
the right summand enumerates the padding, giving exactly one slot per binary address. -/
theorem card_padded (hb : BoxShape.Valid k l box) [∀ i, NeZero (modulus box i)] :
    Fintype.card ((i : Fin box.length) → ZMod (modulus box i) ⊕ Fin (padding box i)) = 2 ^ k := by
  classical
  have h (i : Fin box.length) : modulus box i + padding box i = 2 ^ (box.get i).1 := by
    exact Nat.add_sub_of_le (hb.axisBounds _ (List.get_mem box i)).2.2.2
  rw [Fintype.card_pi]
  simp only [Fintype.card_sum, ZMod.card, Fintype.card_fin, h]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  exact (Fin.sum_univ_fun_getElem box Prod.fst).trans hb.widthSum

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTIsomorphism
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scaled residues of mixed-radix addresses

Axis zero varies fastest. The scaled Chinese remainder isomorphism is additive, and its
coordinate of a mixed-radix rank is the original digit translated by a function of
strictly earlier digits. Composite, pairwise coprime radices are allowed.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRT

open Finset
variable {d : ℕ}

variable (a : Fin d → ℕ) (h : Pairwise (fun i j => (a i).Coprime (a j)))

theorem scaled_apply (x : ZMod (∏ i, a i)) (i : Fin d) :
    scaled a h x i = weight a i * ZMod.castHom (dvd_prod_of_mem a (mem_univ i)) _ x := by
  change weight a i * (ZMod.prodEquivPi a h x i) = _
  rw [ZMod.prodEquivPi_apply]

@[simp] theorem scaled_natCast (r : ℕ) (i : Fin d) :
    scaled a h (r : ZMod (∏ j, a j)) i = weight a i * (r : ZMod (a i)) := by
  rw [scaled_apply, map_natCast]

/-- Adding a more significant digit contributes a multiple of every earlier axis length. -/
theorem dvd_prefix {i j : Fin d} (hij : i < j) : a i ∣ «prefix» a j :=
  dvd_prod_of_mem _ (mem_Iio.mpr hij)

/-- Triangular formula `yᵢ = tᵢ + μᵢ ∑_{j < i} Pⱼ tⱼ` on every address. -/
theorem scaled_rank (t : Fin d → ℕ) (i : Fin d) :
    scaled a h (rank a t : ZMod (∏ j, a j)) i =
      (t i : ZMod (a i)) + weight a i * ((∑ j ∈ Iio i, «prefix» a j * t j : ℕ) : ZMod (a i)) := by
  rw [scaled_natCast]
  unfold rank
  push_cast
  have hrestrict : (∑ j, («prefix» a j : ZMod (a i)) * (t j : ZMod (a i))) =
      ∑ j ∈ insert i (Iio i), («prefix» a j : ZMod (a i)) * (t j : ZMod (a i)) := by
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    have hij : i < j := by
      simp only [mem_insert, mem_Iio, not_or] at hj
      exact lt_of_le_of_ne (le_of_not_gt hj.2) (Ne.symm hj.1)
    rw [(ZMod.natCast_eq_zero_iff ..).mpr (dvd_prefix a hij), zero_mul]
  rw [hrestrict, sum_insert (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top), mul_add, ← mul_assoc, weight_mul_prefix a h, one_mul]

end CRT

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxRank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Mixed-radix rank of a slowest-axis-first traversal -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxRank

private theorem prefix_last {n : ℕ} (rad : Fin (n + 1) → ℕ) :
    CRT.«prefix» rad (Fin.last n) = ∏ i : Fin n, rad i.castSucc := by
  classical
  have h : (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb = Finset.Iio (Fin.last n) := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [Finset.mem_map]
    | cast i => simp [Finset.mem_map]
  rw [CRT.«prefix», ← h, Finset.prod_map]
  rfl

private theorem prefix_castSucc {n : ℕ} (rad : Fin (n + 1) → ℕ) (i : Fin n) :
    CRT.«prefix» rad i.castSucc = CRT.«prefix» (fun j : Fin n => rad j.castSucc) i := by
  unfold CRT.«prefix»
  rw [← Fin.map_castSuccEmb_Iio, Finset.prod_map]
  rfl

theorem position_ofFn_rev {d : ℕ} (rad t : Fin d → ℕ) :
    position (List.ofFn rad).reverse (List.ofFn t).reverse = CRT.rank rad t := by
  induction d with
  | zero => simp [position, CRT.rank]
  | succ n ih =>
    rw [List.ofFn_succ' rad, List.ofFn_succ' t]
    simp only [List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, position, List.prod_reverse, Fin.prod_ofFn, ih]
    conv_rhs => rw [CRT.rank, Fin.sum_univ_castSucc, prefix_last]
    simp only [prefix_castSucc, CRT.rank]
    ring

/-- Reversing the fastest-first axis list gives the scan order, with exactly the
same place values used by the scaled CRT permutation. -/
theorem position_eq_rank {α : Type*} (box : List α) (rad : α → ℕ) (t : Fin box.length → ℕ) :
    position (box.map rad).reverse (List.ofFn t).reverse =
      CRT.rank (fun i => rad (box.get i)) t := by
  simpa only [List.ofFn_comp', List.ofFn_get] using
    position_ofFn_rev (fun i => rad (box.get i)) t

end BoxRank

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxOrder
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The validity mask in tape order

The box directory lists the fastest axis first. The mask builder traverses the
axes in reverse, making a row of the faster axes for each valid digit and
inserting a row of zeros for each unused digit.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxOrder

private theorem shape_total {k l : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid k l box) :
    (shape box).map total = (box.map (fun p => 2 ^ p.1)).reverse := by
  simp only [shape, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact Nat.add_sub_of_le (hb.axisBounds p hp).2.2.2

theorem length_shape {k l : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid k l box) :
    (expand (shape box)).length = 2 ^ k := by
  rw [length_expand, shape_total hb, List.prod_reverse, ← hb.widthSum]
  clear hb
  induction box with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    congr 1

theorem count_shape (box : List (ℕ × ℕ)) :
    (expand (shape box)).count true = (box.map Prod.snd).prod := by
  simp [shape, List.map_map, Function.comp_def]

private theorem aligned (box : List (ℕ × ℕ)) (t : Fin box.length → ℕ)
    (P : ℕ → (ℕ × ℕ) → Prop) :
    List.Forall₂ P (List.ofFn t).reverse (shape box) ↔
      ∀ i, P (t i) (BoxFin.modulus box i, BoxFin.padding box i) := by
  rw [shape, List.forall₂_reverse_iff, List.forall₂_map_right_iff, List.forall₂_iff_get]
  constructor
  · intro h i
    simpa [BoxFin.modulus, BoxFin.padding] using h.2 i.val (by simp) i.isLt
  · intro h
    refine ⟨by simp, fun i _ hi => ?_⟩
    simpa [BoxFin.modulus, BoxFin.padding] using h ⟨i, hi⟩

/-- An arbitrary binary address is marked if and only if all of its digits are
valid. This includes the unused space on every partially occupied axis. -/
theorem at_rank_iff {k l : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid k l box)
    (t : Fin box.length → ℕ) (ht : ∀ i, t i < 2 ^ (box.get i).1) :
    (expand (shape box))[CRT.rank (fun i => 2 ^ (box.get i).1) t]? = some true ↔
      ∀ i, t i < BoxFin.modulus box i := by
  have hp : List.Forall₂ (fun d p => d < total p) (List.ofFn t).reverse (shape box) := by
    apply (aligned ..).2
    intro i
    simpa only [total, BoxFin.modulus, BoxFin.padding,
      Nat.add_sub_of_le (hb.axisBounds _ (List.get_mem box i)).2.2.2] using ht i
  have h := (padded_position hp).2
  rw [shape_total hb, BoxRank.position_eq_rank, aligned] at h
  exact h

end BoxOrder

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxMask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Building the dense validity mask in linear output time

The table for a slower axis repeats the mask of the faster axes. Each nontrivial
axis at least doubles the size, so summing over all intermediate tables costs
a constant times the final mask. The input directory contains unary counts of
valid and invalid slots on each axis, slowest first.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxMask
open IntegerMultiplication Code BoxOrder

theorem shape_legal {k l : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid k l box) :
    ∀ p ∈ shape box, 2 ≤ total p := by
  intro p hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
  have h := (hb.axisBounds a ha).2.2
  exact h.1.trans (Nat.le_add_right ..)

theorem of_valid {X : Type} (k l : X → ℕ) (box : X → List (ℕ × ℕ))
    (hb : ∀ x, BoxShape.Valid (k x) (l x) (box x)) :
    Task (fun x => 2 ^ k x) (fun x => send (header (shape (box x))))
      (fun x => send (expand (shape (box x)))) := by
  have h := task.on fun x : X => ⟨shape (box x), shape_legal (hb x)⟩
  exact h.conform (fun x => length_shape (hb x)) (fun _ => rfl) (fun _ => rfl)

end BoxMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxMaskHeader
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physically constructing the local validity counts in tape order

The full axes share the padded ceiling `span k`. A tally cut computes each
unused count. The optional remainder axis is fully occupied. Reversing the
result gives the slowest-first directory consumed by the mask generator.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxMaskHeader

open IntegerMultiplication.Code BoxScale BoxParameterTask CoprimeBox

private theorem full_counts : Poly (fun t : Tally => (fullAxes t.length (count t.length)).map
    fun a => (tally a, tally (span t.length - a))) := by
  let f (p : Tally × Tally) := (p.2, (cutLists p.swap).2)
  have ef : Easy f := Easy.snd.pair (easy_cut Easy.exchange).sndCompose
  have h := (span_poly.pair BoxProgram.full_poly).compose (Poly.push [] [] (f := f) ef.poly)
  simpa only [polyPush, List.map_map, Function.comp_def, f, Prod.swap_prod_mk,
    cutLists, tally_length, tally, List.length_replicate, List.drop_replicate] using h

private theorem tail_counts : Poly (fun t : Tally =>
    if t.length % width t.length = 0 then ([] : List (Tally × Tally))
    else [(tally (2 ^ (t.length % width t.length)), [])]) := by
  let empty : Tally → Bool := List.isEmpty
  have he : Easy empty := by
    have eq : empty = (fun t : Tally => List.casesOn t true (fun _ _ => false)) := by
      funext t; cases t <;> rfl
    rw [eq]; exact Easy.listCase true (Easy.const false)
  have hsing := (remainderSpan_poly.pair (IntegerMultiplication.Code.Poly.const ([] : Tally))).pair
    (IntegerMultiplication.Code.Poly.const ([] : List (Tally × Tally))) |>.compose Poly.cons
  have h := Poly.choose (remainder_poly.compose he.poly) (IntegerMultiplication.Code.Poly.const []) hsing
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  by_cases hz : t.length % width t.length = 0 <;> simp [empty, tally, hz]

theorem encoded_poly : Poly encoded := by
  convert (full_counts.app tail_counts).rev using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  simp only [encoded, BoxOrder.shape, box, BoxShape.axes, List.map_append, List.map_map,
    List.map_reverse, Function.comp_def, List.reverse_append, span]
  split <;> simp [tally]

end BoxMaskHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoxMaskProgram
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-tape linear-time generation of the entire validity mask

Starting from the unary address width, perform the polynomial gcd search for the
CRT directory and expand it into the physical array's Boolean mask. The finite
exception in the Jacobsthal proof concerns the assurance of a valid directory;
its nonconstructive threshold is absent from the command the compiler runs.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxMaskProgram

open IntegerMultiplication Code BoxScale CoprimeBox

/-- Polynomial setup in the address width is linear in the number of array cells,
with one coefficient for all `k` (including small address widths). -/
theorem tally_setup {A : Type} [Codec A] (f : Tally → A) (hf : Poly f) :
    Task (fun k : ℕ => 2 ^ k) (fun k => send (tally k)) (fun k => send (f (tally k))) := by
  have hw : Dom (fun k : ℕ => k) (fun k => size (tally k)) := by
    exact ⟨1, 2, fun k => by simp [size_tally]⟩
  obtain ⟨b, ⟨d, C, hb⟩, hprog⟩ := hf.on hw
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (eventually_polynomial_le_array_length (C : ℝ) (by positivity) d)
  apply hprog.bound (C * (K+1)^d + 1)
  intro k
  have hpool := hb k
  by_cases hk : K ≤ k
  · have hlarge : C * (1+k)^d ≤ (2:ℕ)^k := by exact_mod_cast hK k hk
    rw [Nat.add_comm 1 k] at hlarge
    calc
      _ ≤ 2^k+1 := Nat.succ_le_succ (hpool.trans hlarge)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  · have hsmall : C * (k+1)^d ≤ C * (K+1)^d := by gcongr; omega
    exact (Nat.succ_le_succ (hpool.trans hsmall)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

/-- The conditional input domain permits direct attachment of a small-input fallback. -/
theorem task {X : Type} (k : X → ℕ) (valid : ∀ x, BoxShape.Valid (k x) (width (k x)) (box (k x))) :
    Task (fun x => 2 ^ k x) (fun x => send (tally (k x))) (fun x => send (mask (k x))) := by
  have setup := (tally_setup BoxMaskHeader.encoded BoxMaskHeader.encoded_poly).on k
  have s : ∀ x, BoxMaskHeader.encoded (tally (k x)) = BoxMask.header (BoxOrder.shape (box (k x))) := by
    intro x; simp only [BoxMaskHeader.encoded, tally_length]; rfl
  simp only [s] at setup
  exact (setup.compose (BoxMask.of_valid k (width ∘ k) (box ∘ k) valid)).bound 2
    (by intro x; omega)

theorem carries {X : Type} (k : X → ℕ) (valid : ∀ x, BoxShape.Valid (k x) (width (k x)) (box (k x))) :
    Carries (fun x => ((2 ^ k x : ℕ) : ℝ)) (fun x => send (tally (k x)))
      (fun x => send (mask (k x))) := by
  have hpos (x : X) : 1 ≤ ((2 ^ k x : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_pow _ _ (by decide : 0 < 2))
  refine ⟨⟨hpos, _, task k valid, 2, fun x => ?_⟩, 2, fun x => ?_⟩
  · have := hpos x
    dsimp only
    push_cast at *
    linarith
  · change ((size (tally (k x)) : ℕ) : ℝ) ≤ 2 * ((2 ^ k x : ℕ) : ℝ)
    exact_mod_cast (show size (tally (k x)) ≤ 2 * 2 ^ k x from by
      simp only [size_tally, tally_length]; have := (k x).lt_two_pow_self; omega)

end BoxMaskProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTBalanced
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Assembly of the padded CRT routing tree -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace CRT
open CRTTree

variable {d : ℕ} {a : Fin d → ℕ} {E : Fin d → Type} [∀ i, NeZero (a i)]

theorem paddedPermutation_valid (h : Pairwise (fun i j => (a i).Coprime (a j)))
    (t : ∀ i, ZMod (a i)) : paddedPermutation a E (fun i => Sum.inl (t i)) =
      fun i => Sum.inl (scaled a h (rank a (fun j => (t j).val)) i) := by
  let p := build (a := a) (E := E) (Nat.clog 2 d) (List.finRange d) (List.sortedLT_finRange d).pairwise
    (by simpa using Nat.le_pow_clog (by decide : 1 < 2) d)
  funext i
  have h' := p.property (fun j => Sum.inl (t j)) t (fun _ _ => rfl) i (by simp)
  have fi : ((List.finRange d).toFinset.filter (· < i)) = Finset.Iio i := by ext; simp
  rw [scaled_rank a h]
  simpa only [p, paddedPermutation, partialRank, fi, ZMod.natCast_zmod_val] using h'

end CRT

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDiagonal
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Euclidean error in a streamed phase diagonal

The input is the represented vector at the beginning of the layer. Coefficient
errors scale with its Euclidean norm, whereas scalar rounding errors accrue in
quadrature over the array.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

variable {ι : Type*} [Fintype ι]

/-- Uniform per-record errors in a complex array accumulate in quadrature. -/
theorem euclidean_norm_le_of_coordinates (z : EuclideanSpace ℂ ι) {u : ℝ}
    (hu : 0 ≤ u) (h : ∀ i, ‖z i‖ ≤ u) :
    ‖z‖ ≤ Real.sqrt (Fintype.card ι) * u := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    ∑ i, ‖z i‖ ^ 2 ≤ ∑ _i : ι, u ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _
    _ = _ := by simp

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDigitBounds
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Digit array sizes for fixed-point convolution

With the parameters of the integer multiplication algorithm the packed array
has bit volume between `n` and `48*n`. These estimates include the partial
last digit, all invalid box addresses, and padding to a power of two.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace DigitPacking

/-- Any permutation or zero-padding of unsigned radix digits is an admissible
input to the forward transform's Euclidean norm estimate. -/
theorem digit_array_norm {ι : Type*} [Fintype ι] {n : ℕ} (hn : 2 ≤ n)
    (hcard : Fintype.card ι = capacity n)
    (z : EuclideanSpace ℂ ι) (hz : ∀ i, ‖z i‖ ≤ (2 : ℝ) ^ width n) :
    ‖z‖ ≤ (2 : ℝ) ^ (4*addressBits n) := by
  have hw := width_le_twice_addressBits hn
  have hcap : (Fintype.card ι : ℝ) = (2 : ℝ)^addressBits n := by
    rw [hcard, capacity, Nat.cast_pow, Nat.cast_ofNat]
  calc
    ‖z‖ ≤ Real.sqrt (Fintype.card ι) * (2 : ℝ)^width n :=
      NearSquareRoot.euclidean_norm_le_of_coordinates _ (by positivity) hz
    _ ≤ (2 : ℝ)^addressBits n * 2^width n := by
      rw [hcap]
      gcongr
      exact Real.sqrt_le_self_iff.mpr (.inr (one_le_pow₀ (by norm_num)))
    _ = (2 : ℝ)^(addressBits n + width n) := (pow_add ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

end DigitPacking

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDigitInput
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnFinite _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parsing the binary operands

One fixed stack program measures a most-significant-first operand, computes the
radix and slot count from its length, reverses it, pads its top digit with
zeros, and cuts it into the `h` little-endian digits. The shape header is
manufactured inside the time bound. The ordered digit stream is the input of
the subsequent placement into valid box addresses.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace DigitPacking

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open IntegerMultiplication.Carry IntegerMultiplication.Brief

/-- Fixed command on an encoded MSF operand, for any computable rank count
up to the full box size. The uniform
`Carries` bound includes building the shape, measuring and reversing the
input, unary header generation, padding, and segmentation. -/
theorem parse_msf_given_slots {I : Type} (x : I → Word) (hx : ∀ i, 2 ≤ (x i).length)
    (m : I → ℕ)
    (tallM : Carries (measure (fun i => (x i).length)) ((journals (fun i => (x i).length)).header)
      (fun i => send (tally (m i))))
    (hcap : ∀ i, m i ≤ capacity (x i).length) :
    Carries (measure (fun i => (x i).length)) (send ∘ x)
      (fun i => send (List.ofFn (Lea.crop (width (x i).length) (m i) (x i).reverse))) := by
  let n (i : I) := (x i).length
  let b := width ∘ n
  have hb : Figure (city n) b := Figure.of_spoken (guide_city n).amount_.short_log
  have hm' (i : I) : m i ≤ 8*n i := by
    have hh := (hcap i).trans_lt (capacity_bounds (hx i)).2
    have he := count_le (hx i)
    change m i < 8*count (n i) at hh
    change count (n i) ≤ n i at he
    omega
  have hm'' (i : I) : m i * b i ≤ 16*n i := by
    have h₁ := (hcap i).trans_lt (capacity_bounds (hx i)).2
    have h₂ := (count_mul_width (hx i)).2
    change width (n i) * count (n i) ≤ 2*n i at h₂
    have h₃ := Nat.mul_le_mul_right (b i) h₁.le
    change m i * b i ≤ 8*count (n i)*b i at h₃
    dsimp only [b,Function.comp_apply] at *
    nlinarith only [h₂,h₃]
  have tallB := unary_of_figure hb 1 (fun i => by have := width_le (n i); change width (n i) ≤ _; omega)
  let mb (i : I) := (tally (m i),tally (b i))
  have gen := (generate (X := Tally)).on mb
  simp only [mb, tally_length] at gen
  have plan : Carries (measure n) ((journals n).header) (fun i => send (List.replicate (m i) (tally (b i)))) := by
    apply (tallM.twice tallB).sequence
    refine ⟨here n,_,gen,64,fun i => ?_⟩
    rw [size_tally,tally_length]
    unfold Brief.measure
    norm_cast
    have hm₁ := hm' i
    have hm₂ := hm'' i
    have hb₁ : b i ≤ n i := width_le _
    nlinarith only [hm₁,hm₂,hb₁]
  let tallyList (i : I) := List.replicate (m i) (tally (b i))
  have flat := Carries.func (y := tallyList) (here n) plan.out _ Easy.flatten
  have header := plan.twice (plan.chain flat)
  have key : Carries (measure n) (send ∘ x) ((journals n).header) := Brief.lit x (fun _=>rfl)
  have rev := Carries.func (y := x) (here n) key.small _ Easy.reverse
  have argument := (key.chain header).twice rev
  let input (i : I) := ((tallyList i,(tallyList i).flatten),(x i).reverse)
  have cut := argument.chain (Carries.func (y := input) (here n) argument.out Lea.saw Lea.sawE)
  have tallyLen i : (tallyList i).flatten = tally (m i * b i) := by
    simp [tallyList, tally]
  have cut_eq i : Lea.saw (input i) = List.ofFn (Lea.crop (b i) (m i) (x i).reverse) := by
    unfold input
    rw [tallyLen]
    exact Lea.sawn ..
  simpa only [cut_eq, b, n, Function.comp_apply] using cut

/-- Count the occupied slots with a fixed linear-time command. -/
theorem maskCount_easy : Easy (fun mask : List Bool => tally (mask.count true)) := by
  let emit (b : Bool) : Tally := if b then [()] else []
  have prog : Easy (fun mask : List Bool => (mask.map emit).flatten) :=
    (easy_map Easy.identity (Easy.finite emit)).compose Easy.flatten
  have heq (mask : List Bool) : (mask.map emit).flatten = tally (mask.count true) := by
    induction mask with
    | nil => rfl
    | cons x xs ih =>
      cases x <;> simp [emit,ih,tally,List.replicate_succ]
  exact (funext heq) ▸ prog

/-- The validity-mask construction can supply the compact rank count directly
by a sequential count of the occupied slots. -/
theorem parse_msf_mask {I : Type} (x : I → Word) (hx : ∀ i, 2 ≤ (x i).length)
    (mask : I → List Bool)
    (hm : Carries (measure (fun i => (x i).length)) ((journals (fun i => (x i).length)).header)
      (send ∘ mask))
    (hcap : ∀ i, (mask i).length ≤ capacity (x i).length) :
    Carries (measure (fun i => (x i).length)) (send ∘ x)
      (fun i => send (List.ofFn (Lea.crop (width (x i).length) ((mask i).count true) (x i).reverse))) := by
  apply parse_msf_given_slots x hx _ (hm.chain (Carries.func (y := mask) hm.budget hm.out _ maskCount_easy))
  intro i
  exact (List.count_le_length ..).trans (hcap i)

end DigitPacking

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDigitBox
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Placement of two MSF operands into the padded coprime box -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace DigitPacking

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open IntegerMultiplication.Brief

/-- Count the raw bits, compute the box and its mask, and expand the radix
digits into precisely its occupied positions, charging every intermediate
list in the linear stack budget. -/
theorem boxed_scan {I : Type} (x : I → Word) (hx : ∀ i, 2 ≤ (x i).length)
    (hv : ∀ i, ValidShape (x i).length) :
    Carries (measure (fun i => (x i).length)) (send ∘ x) (send ∘ boxed ∘ x) := by
  let n (i : I) := (x i).length
  let k (i : I) := addressBits (n i)
  let mask (i : I) := BoxMaskProgram.mask (k i)
  have hm (i : I) : (mask i).length = capacity (n i) := BoxOrder.length_shape (hv i)
  have header := header_addressBits n hx
  have maskProg := (BoxMaskProgram.carries k hv).times (here n) 8 (fun i=>by
    have h := (capacity_bounds (hx i)).2.le
    have g := count_le (hx i)
    change (capacity (n i) : ℝ) ≤ 8*((n i:ℝ)+1)
    exact_mod_cast (show capacity (n i) ≤ 8*(n i+1) from h.trans (Nat.mul_le_mul_left _ (g.trans (Nat.le_succ _)))))
  have loadMask : Carries (measure n) ((journals n).header) (send ∘ mask) := header.chain maskProg
  have maskFromInput := (lit x (fun _=>rfl)).chain loadMask
  have digits := parse_msf_mask x hx mask loadMask (fun i => (hm i).le)
  have argument := maskFromInput.twice digits
  let arg (i : I) := (mask i,List.ofFn (Lea.crop (width (n i)) ((mask i).count true) (x i).reverse))
  exact argument.chain (Carries.func (y := arg) (here n) argument.out _ (BoxMaskedRecords.expand_easy ([] : Word)))

end DigitPacking

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridDigits
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact digit records and the phase-stream seed -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

private theorem scaled_digit_lt {k n : ℕ} (h : n ≤ 2 ^ (13 * k)) :
    n * 2 ^ fractionBits k < 2 ^ componentBits k := by
  calc
    _ ≤ 2 ^ (13 * k) * 2 ^ fractionBits k := Nat.mul_le_mul_right _ h
    _ < _ := by
      rw [← pow_add]
      apply Nat.pow_lt_pow_right (by decide)
      unfold fractionBits componentBits
      omega

theorem value_digit {k n : ℕ} (h : n ≤ 2 ^ (13 * k)) :
    value k (digitRecord k n) = (n : ℂ) := by
  let a : Grid.Cell := ⟨(n * 2 ^ fractionBits k : ℕ), 0⟩
  have ha : Grid.focus (componentBits k) a := by
    change |((n * 2 ^ fractionBits k : ℕ) : ℤ)| < (2 : ℤ) ^ _ ∧ |(0 : ℤ)| < 2 ^ _
    rw [Int.abs_natCast, abs_zero]
    exact ⟨by exact_mod_cast scaled_digit_lt h, by positivity⟩
  change Grid.toC (Grid.aspect (Grid.wrapMap _ a)) / _ = _
  rw [Grid.recovers _ ha]
  simp [a, Grid.toC]

theorem encodeDigit_eq {k : ℕ} (xs : Bits.Word) (h : Bits.value xs ≤ 2 ^ (13 * k)) :
    encodeDigit (xs, Code.tally (fractionBits k), Code.tally (componentBits k + 1)) =
      Dusk.mark (digitRecord k (Bits.value xs)) := by
  let w := componentBits k
  let p := fractionBits k
  have hwidth : (2 : ℕ)^w ≤ Dusk.period w := by
    have e := Dusk.period_s w
    rw [pow_succ] at e
    have : 0 < (2 : ℕ)^w := by positivity
    omega
  have hmod : Bits.value xs * 2^p < Dusk.period w := (scaled_digit_lt h).trans_le hwidth
  have hd : ZMod.val (digitRecord k (Bits.value xs)).re = Bits.value xs * 2^p := by
    change ZMod.val ((↑((↑(Bits.value xs * 2^p : ℕ)) : ℤ)) : Dusk.day w) = _
    simp only [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hmod]
  apply Prod.ext
  · change Bits.sized (w+1) (Code.fill false (Code.tally p) ++ xs) = Dusk.trip _
    apply Bits.word_inject
    · rw [Dusk.trip_length, Bits.sized_length]
    · rw [Bits.sized_low, Bits.value_append, Code.fill_eq, Code.tally_length,
        Bits.zeroes, List.length_replicate, zero_add, Dusk.trips, hd, mul_comm]
      exact Nat.mod_eq_of_lt <| (scaled_digit_lt h).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  change Code.fill false (Code.tally (w+1)) = Dusk.trip _
  apply Bits.word_inject
  · simp [Code.fill_eq, w]
  · simp [Code.fill_eq, digitRecord, Grid.wrapMap]

@[simp]
theorem value_seed (k : ℕ) : value k (digitRecord k 1) = 1 := by
  simpa using value_digit (k := k) (n := 1) (Nat.one_le_pow _ _ (by decide))

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPadding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Zero padding for the synchronized product of cyclic-axis transforms.
The occupied coordinates on axis `i` are the left summand of `A i ⊕ B i`.
On its complement each local transform is the identity, as in the
exact-restoration construction in the integer multiplication algorithm. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPadding

open Finset Matrix

variable {ι R : Type*} {A : ι → Type*} (B : ι → Type*)

theorem occupied_injective : Function.Injective (occupied (A := A) B) :=
  fun _ _ h ↦ funext fun i ↦ Sum.inl.inj (congrFun h i)

@[simp] theorem zeroExtend_occupied [Zero R] (f : (∀ i, A i) → R) (x : ∀ i, A i) :
    zeroExtend B f (occupied B x) = f x :=
  (occupied_injective B).extend_apply ..

theorem zeroExtend_off [Zero R] (f : (∀ i, A i) → R) {y : ∀ i, A i ⊕ B i}
    (hy : y ∉ Set.range (occupied B)) : zeroExtend B f y = 0 :=
  Function.extend_apply' _ _ _ hy

end SynchronizedPadding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRecovery
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovery on the padded product of cyclic axes

Instantiate the fixed-point error analysis with the exact padded residue-box transform.
On valid addresses, nearest-integer recovery then returns the integer cyclic convolution.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ResidueFourier

open SynchronizedPadding Matrix WithLp
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℕ) [∀ i, NeZero (a i)]

/-- The input norm bound follows from the maximum input digit and the size
of the physical (padded) array. -/
theorem paddedDigit_norm {S : ℕ} [NeZero S] {n : ℕ} (hn : 2 ≤ n)
    (e : ZMod S ≃+ Box a) (f : Fin S → ℕ) (hf : ∀ i, f i < 2^DigitPacking.width n)
    (hcard : Fintype.card (PaddedBox a b) = DigitPacking.capacity n) :
    ‖paddedArray a b (cyclicDigit f ∘ e.symm)‖ ≤ (2 : ℝ)^(4*DigitPacking.addressBits n) := by
  apply DigitPacking.digit_array_norm hn hcard
  intro x
  by_cases hx : x ∈ Set.range (occupied (A := fun i => ZMod (a i)) (fun i => Fin (b i)))
  · obtain ⟨y, rfl⟩ := hx
    simp [paddedArray, cyclicDigit, zeroExtend_occupied]
    exact_mod_cast (hf _).le
  · simp [paddedArray, zeroExtend_off _ _ hx]

end
end ResidueFourier

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAddress
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Lexicographic tape addresses for the padded residue tensor

Axis zero varies fastest. Encoding a valid coordinate places its residue before
the padded tail. The inverse extracts the coordinate's contiguous bit field by a
division and a reduction modulo the axis's power of two.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

variable {box : List (ℕ × ℕ)} {k l : ℕ} (hb : BoxShape.Valid k l box)
    [∀ i, NeZero (modulus box i)]

theorem field_inl (i : Fin box.length) (x : ZMod (modulus box i)) :
    (field hb i (.inl x)).val = ((ZMod.finEquiv _).symm x).val := rfl

theorem field_inr (i : Fin box.length) (t : Fin (padding box i)) :
    (field hb i (.inr t)).val = modulus box i + t.val := rfl

/-- The record belongs to the occupied tensor exactly when all extracted
fields are smaller than their local moduli. -/
theorem occupied_iff (t : Fin (2^k)) :
    (recordIndex hb).symm t ∈ Set.range
      (SynchronizedPadding.occupied (A := fun i => ZMod (modulus box i)) (fun i => Fin (padding box i))) ↔
    ∀ i : Fin box.length, (t.val / 2^(offset i)) % 2^(box.get i).1 < modulus box i := by
  simp_rw [← extract_field hb t]
  constructor
  · rintro ⟨x, hx⟩ i
    rw [← hx]
    exact ((ZMod.finEquiv _).symm (x i)).isLt
  · intro H
    have h (i : Fin box.length) : ∃ z, ((recordIndex hb).symm t i) = Sum.inl z := by
      cases he : (recordIndex hb).symm t i with
      | inl z => exact ⟨z, rfl⟩
      | inr z =>
        have h' := H i
        rw [he, field_inr] at h'
        omega
    exact ⟨fun i => (h i).choose, funext fun i => (h i).choose_spec.symm⟩

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedAddressOrder
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Occupied tape addresses are traversed in mixed-radix order

Widen each axis digit from its actual cyclic range to its padded dyadic range.
This preserves the ordering of the mixed-radix rank. Thus a streaming filter
testing axis validity visits the digits in their original order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

theorem widenRank_strictMono {d : ℕ} (a b : Fin d → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, a i ≤ b i) : StrictMono (widenRank d a b) := by
  induction d with
  | zero => exact fun _ _ h => h
  | succ d ih =>
    intro x y hxy
    have ih' := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha i.succ) (fun i => hb i.succ)
    simp only [widenRank]
    have hdiv := Nat.div_le_div_right (c := a 0) hxy.le
    rcases hdiv.eq_or_lt with he | he
    · rw [he]
      exact Nat.add_lt_add_right (by
        have hx := Nat.mod_add_div x (a 0)
        have hy := Nat.mod_add_div y (a 0)
        rw [he] at hx; omega) _
    · have hm := Nat.mod_lt x (ha 0)
      have ht := Nat.mul_le_mul_left (b 0) (ih' he : _ + 1 ≤ _)
      rw [Nat.mul_succ] at ht
      have h₀ := hb 0
      omega

private theorem rank_head {d : ℕ} {a : Fin (d+1) → ℕ} (x : (i : Fin (d+1)) → Fin (a i)) :
    (finPiFinEquiv x).val = (x 0).val + a 0 * (finPiFinEquiv (fun i => x i.succ)).val := by
  simp only [finPiFinEquiv_apply]
  rw [Fin.sum_univ_succ]
  apply congrArg₂ Nat.add
  · change (x 0).val * (∏ j : Fin 0, a (Fin.castLE (by omega) j)) = _
    simp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (x i.succ).val * (∏ j : Fin (i.val+1), a (Fin.castLE i.succ.isLt.le j)) = _
  rw [Fin.prod_univ_succ]
  change (x i.succ).val * (a 0 * _) = a 0 * ((x i.succ).val * _)
  rw [Nat.mul_left_comm]
  congr 1

theorem widenRank_val {d : ℕ} (a b : Fin d → ℕ) (hb : ∀ i, a i ≤ b i)
    (x : (i : Fin d) → Fin (a i)) :
    widenRank d a b (finPiFinEquiv x).val =
      (finPiFinEquiv (fun i => Fin.castLE (hb i) (x i))).val := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [widenRank, rank_head]
    have h₀ := (x 0).isLt
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₀,
      Nat.add_mul_div_left _ _ (by omega : 0 < a 0), Nat.div_eq_of_lt h₀, Nat.zero_add]
    rw [ih (fun i => a i.succ) (fun i => b i.succ) (fun i => hb i.succ) (fun i => x i.succ)]
    rfl


variable {box : List (ℕ × ℕ)} {k l : ℕ} (hb : BoxShape.Valid k l box)
    [∀ i, NeZero (modulus box i)]

theorem digitSlot_val (t : Fin (∏ i, modulus box i)) : (digitSlot hb t).val =
    widenRank box.length (modulus box) (fun i => 2^(box.get i).1) t.val := by
  let u := finPiFinEquiv.symm t
  have H (i : Fin box.length) : modulus box i ≤ 2^(box.get i).1 :=
    (hb.axisBounds _ (List.get_mem _ i)).2.2.2
  have he (i : Fin box.length) :
      field hb i (Sum.inl (ZMod.finEquiv _ (u i))) = Fin.castLE (H i) (u i) := by
    apply Fin.ext
    rw [field_inl hb i, RingEquiv.symm_apply_apply]; rfl
  have valEq := widenRank_val (modulus box) _ H u
  change (finPiFinEquiv (fun i => field hb i (Sum.inl (ZMod.finEquiv _ (u i))))).val = _
  simp_rw [he]
  simpa only [u, Equiv.apply_symm_apply] using valEq.symm

theorem digitSlot_strictMono : StrictMono (digitSlot hb) := by
  intro i j hij
  rw [Fin.lt_def, digitSlot_val, digitSlot_val]
  exact widenRank_strictMono _ _ (fun t => NeZero.pos (modulus box t))
    (fun t => (hb.axisBounds _ (List.get_mem _ t)).2.2.2) hij

/-- A left-to-right scan that emits precisely the valid slots encounters them in
mixed-radix rank order. The test is the comparison of each binary field to its modulus. -/
theorem filter_valid_slots :
    (List.finRange (2^k)).filter (fun t => decide (∀ i : Fin box.length,
      (t.val / 2^(offset i)) % 2^(box.get i).1 < modulus box i)) = List.ofFn (digitSlot hb) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact ((List.sortedLT_finRange _).pairwise).filter _
  · exact List.pairwise_ofFn.mpr (digitSlot_strictMono hb)
  intro t
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_ofFn]
  rw [← occupied_iff hb t]
  constructor
  · rintro ⟨x, hx⟩
    let u (i : Fin box.length) := (ZMod.finEquiv _).symm (x i)
    use finPiFinEquiv u
    apply (recordIndex hb).symm.injective
    simpa [digitSlot, u] using hx
  · rintro ⟨p, rfl⟩
    exact ⟨_, ((recordIndex hb).symm_apply_apply _).symm⟩

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedRecordStream
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Record streams for the padded tensor

The mask produced by the shape recursion agrees position by position with the
occupied tensor. The linear-time record expansion and compacting passes can
therefore consume and return the dense mixed-radix digit list in order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

variable {box : List (ℕ × ℕ)} {k l : ℕ} (hb : BoxShape.Valid k l box)
    [∀ i, NeZero (modulus box i)]

include hb in
theorem physical_mask :
    BoxOrder.expand (BoxOrder.shape box) = List.ofFn (validSlot (box := box) (k := k)) := by
  apply List.ext_getElem
  · simp [BoxOrder.length_shape hb]
  · intro i hi _
    let t : Fin (2^k) := ⟨i, by rwa [BoxOrder.length_shape hb] at hi⟩
    let u := (recordIndex hb).symm t
    let q (j : Fin box.length) := field hb j (u j)
    have hpos : CRT.rank (fun j => 2^(box.get j).1) (fun j => (q j).val) = i := by
      rw [CRT.rank_eq_finPiFinEquiv]
      change (recordIndex hb ((recordIndex hb).symm t)).val = i
      rw [Equiv.apply_symm_apply]
    have H := BoxOrder.at_rank_iff hb (fun j => (q j).val) (fun j => (q j).isLt)
    rw [hpos, List.getElem?_eq_getElem hi, Option.some.injEq] at H
    simp only [List.getElem_ofFn, validSlot]
    apply Bool.eq_iff_iff.mpr
    simpa only [decide_eq_true_eq, q, u, extract_field] using H

theorem validSlot_digitSlot (t : Fin (∏ i, modulus box i)) :
    validSlot (box := box) (digitSlot hb t) = true := by
  rw [validSlot, decide_eq_true_eq, ← occupied_iff hb]
  exact ⟨_, ((recordIndex hb).symm_apply_apply _).symm⟩

include hb in
private theorem tagged_mask {A : Type} (g : Fin (2^k) → A) :
    (tagged (box := box) g).map Prod.fst = BoxOrder.expand (BoxOrder.shape box) := by
  rw [physical_mask hb, tagged, List.map_map, List.ofFn_eq_map]
  rfl

theorem selected_tagged {A : Type} (g : Fin (2^k) → A) :
    BoxMaskedRecords.selected (tagged (box := box) g) = List.ofFn (g ∘ digitSlot hb) := by
  simp only [BoxMaskedRecords.selected, tagged, List.filter_map, List.map_map]
  change ((List.finRange (2^k)).filter (validSlot (box := box))).map g = _
  rw [show (List.finRange (2^k)).filter (validSlot (box := box)) = List.ofFn (digitSlot hb) from
    filter_valid_slots hb, List.map_ofFn]

theorem expand_dense {A : Type} (pad : A) (f : Fin (∏ i, modulus box i) → A) :
    BoxMaskedRecords.expand pad (BoxOrder.expand (BoxOrder.shape box), List.ofFn f) =
      List.ofFn (scatter hb pad f) := by
  let g := scatter hb pad f
  have left : g ∘ digitSlot hb = f := funext fun x =>
    (digitSlot_strictMono hb).injective.extend_apply f (fun _ => pad) x
  change BoxMaskedRecords.expand pad (_, List.ofFn f) = List.ofFn g
  conv_lhs => rw [← left]
  rw [← selected_tagged, ← tagged_mask hb g, BoxMaskedRecords.expand_tagged,
    tagged, List.map_map, List.ofFn_eq_map]
  apply List.map_congr_left
  intro x _
  by_cases hx : x ∈ Set.range (digitSlot hb)
  · obtain ⟨t,rfl⟩ := hx
    simp [validSlot_digitSlot hb]
  · have he : g x = pad := Function.extend_apply' _ _ _ hx
    change (bif validSlot (box := box) x then g x else pad) = g x
    rw [he]
    cases validSlot (box := box) x <;> rfl

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedCRTStream
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Routing dense streams into the padded Fourier array and back

The CRT permutation here is the balanced recursive construction. Conjugating by
the physical tape address equivalence relates the mask and record scans to the
tensor's residue coordinates on both the occupied and unoccupied slots.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open SynchronizedPadding ResidueFourier
noncomputable section

variable {box : List (ℕ × ℕ)} {k l : ℕ} (hb : BoxShape.Valid k l box)
    [∀ i, NeZero (modulus box i)] [NeZero (∏ i, modulus box i)]

private theorem finEquiv_val {n : ℕ} [NeZero n] (i : Fin n) : (ZMod.finEquiv _ i).val = i.val := by
  cases n <;> first | exact Fin.elim0 i | rfl

private theorem finEquiv_cast {n : ℕ} [NeZero n] (i : Fin n) :
    ZMod.finEquiv n i = (i.val : ZMod n) := by
  apply ZMod.val_injective
  rw [finEquiv_val, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]

theorem crtSlotPerm_digitSlot (t : Fin (∏ i, modulus box i)) :
    crtSlotPerm hb (digitSlot hb t) = residueSlot hb t := by
  let u := finPiFinEquiv.symm t
  change recordIndex hb (CRT.paddedPermutation _ _ ((recordIndex hb).symm ((recordIndex hb)
    (fun i => Sum.inl (ZMod.finEquiv _ (u i)))))) = _
  rw [Equiv.symm_apply_apply, CRT.paddedPermutation_valid (pairwise hb)]
  have castRank : (CRT.rank (modulus box) (fun i => (ZMod.finEquiv _ (u i)).val) : ZMod _) =
      ZMod.finEquiv (∏ i, modulus box i) t := by
    simp only [finEquiv_val]
    rw [CRT.rank_eq_finPiFinEquiv, finEquiv_cast t]
    simp [u]
  rw [castRank]
  rfl

/-- An arbitrary compact payload array becomes the exact zero-extended tensor after
the scan and the forward CRT permutation. -/
theorem scatter_after_crt {A : Type} [Zero A] (f : Fin (∏ i, modulus box i) → A) :
    scatter hb 0 f ∘ (crtSlotPerm hb).symm =
      zeroExtend (fun i => Fin (padding box i))
        (f ∘ (ZMod.finEquiv _).symm ∘ (CRT.scaled _ (pairwise hb)).symm) ∘
          (recordIndex hb).symm := by
  let E := CRT.scaled _ (pairwise hb)
  funext j
  dsimp only [Function.comp_apply]
  by_cases hj : j ∈ Set.range (residueSlot hb)
  · obtain ⟨t,rfl⟩ := hj
    have h₁ : (crtSlotPerm hb).symm (residueSlot hb t) = digitSlot hb t := by
      rw [← crtSlotPerm_digitSlot, Equiv.symm_apply_apply]
    rw [h₁, scatter, (digitSlot_strictMono hb).injective.extend_apply]
    simp [residueSlot, zeroExtend_occupied]
  · have h₁ : (crtSlotPerm hb).symm j ∉ Set.range (digitSlot hb) := by
      rintro ⟨t, ht⟩
      exact hj ⟨t, (crtSlotPerm_digitSlot hb t).symm.trans ((Equiv.eq_symm_apply _).mp ht)⟩
    have h₂ : (recordIndex hb).symm j ∉ Set.range
        (occupied (A := fun i => ZMod (modulus box i)) (fun i => Fin (padding box i))) := by
      rintro ⟨z,hz⟩
      apply hj
      use (ZMod.finEquiv _).symm (E.symm z)
      simpa only [residueSlot, RingEquiv.apply_symm_apply, E, AddEquiv.apply_symm_apply] using
        ((Equiv.eq_symm_apply _).mp hz)
    rw [scatter, Function.extend_apply' _ _ _ h₁, zeroExtend_off _ _ h₂]

end
end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDigitEncoding
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Interpretation of the input records after the balanced CRT permutation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace DigitPacking

open IntegerMultiplication IntegerMultiplication.Bits IntegerMultiplication.Code
open BoxFin SynchronizedPadding FixedPoint

noncomputable section

variable (x : Word) (hb : ValidShape x.length)
variable [∀ i, NeZero (modulus (inputBox x) i)]

private theorem boxed_words :
    boxed x = List.ofFn (BoxFin.scatter hb ([] : Word)
      (Lea.crop (width x.length) (∏ i, modulus (inputBox x) i) x.reverse)) := by
  dsimp only [boxed, BoxMaskProgram.mask]
  rw [BoxOrder.count_shape, ← BoxFin.prod_modulus]
  exact expand_dense hb _ _

private theorem scatter_word_value {a b : ℕ} {box : List (ℕ × ℕ)} (H : BoxShape.Valid a b box)
    [∀ i, NeZero (modulus box i)] (f : Fin (∏ i, modulus box i) → Word) :
    Bits.value ∘ BoxFin.scatter H [] f = BoxFin.scatter H 0 (Bits.value ∘ f) := by
  funext j
  by_cases h : j ∈ Set.range (digitSlot H)
  · obtain ⟨i,rfl⟩ := h
    simp [Function.comp_apply, BoxFin.scatter, (digitSlot_strictMono H).injective.extend_apply]
  · simp [Function.comp_apply, BoxFin.scatter, Function.extend_apply' _ _ _ h]

private theorem scatter_word_bound (hn : 2 ≤ x.length) (j : Fin (2^addressBits x.length)) :
    let crop := Lea.crop (width x.length) (∏ i, modulus (inputBox x) i) x.reverse
    Bits.value (BoxFin.scatter hb [] crop j) ≤ 2^(13*addressBits x.length) := by
  dsimp only
  by_cases h : j ∈ Set.range (digitSlot hb)
  · obtain ⟨i,rfl⟩ := h
    rw [BoxFin.scatter, (digitSlot_strictMono hb).injective.extend_apply]
    apply (value_lt _).le.trans
    rw [(Lea.crop_ ..).1 i]
    apply Nat.pow_le_pow_right (by decide)
    have hw := width_le_twice_addressBits hn
    omega
  · rw [BoxFin.scatter, Function.extend_apply' _ _ _ h]
    exact Nat.zero_le _

/-- The physical stack program emits this complete list in the router's input order. -/
theorem encoded_before_crt (hn : 2 ≤ x.length) :
    encodedBoxed x = List.ofFn (Dusk.mark ∘ boxedArray x hb) := by
  unfold encodedBoxed boxedArray
  rw [boxed_words x hb, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  dsimp only [Function.comp_apply]
  rw [encodeDigit_eq _ (scatter_word_bound x hb hn j)]
  exact congrArg (Dusk.mark ∘ digitRecord _) (congrFun (scatter_word_value hb _) j)

end
end DigitPacking

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDigitGridTask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Loading variable-width radix digits into uniform complex records

The fraction and component rulers are manufactured once from the address
width. The list ruler then controls copying this header for each physical slot;
a final lockstep scan shifts and resizes each digit and writes both components.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace DigitPacking

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits
open NearSquareRoot.FixedPoint IntegerMultiplication.Brief

private theorem affine_easy (a c : ℕ) : Easy (affineRuler a c) := by
  unfold affineRuler
  fun_prop

private theorem affine_tally (a c k : ℕ) :
    affineRuler a c (tally k) = tally (a*k+c) := by
  simp [affineRuler, tally, List.flatten_replicate_replicate, Nat.mul_comm]

private theorem prepare_rulers :
    Easy (fun t : Tally => (affineRuler 70 1 t, affineRuler 96 5 t)) :=
  (affine_easy ..).pair (affine_easy ..)

private theorem lock_const (xs : List Word) (r : Tally × Tally) :
    lock encodeDigit [] ([], []) (xs, List.replicate xs.length r) =
      xs.map (fun x => encodeDigit (x, r)) := by
  have h := fair id (fun _ : Word => r) xs ([] : Word) (([],[]) : Tally × Tally)
  simpa [lock, List.map_map, Function.comp_def] using congrArg (List.map encodeDigit) h

/-- The `N` copies of the two precision rulers and all numerical bit records
fit the linear budget. The inputs are the actual measured address width and the
boxed little-endian digits, both carried from the same query. -/
theorem encode_grid_rows {I : Type} (n : I → ℕ) (hn : ∀ i, 2 ≤ n i)
    (p : I → Tree) (xs : I → List Word)
    (run : Carries (measure n) p (send ∘ xs))
    (kRun : Carries (measure n) p (fun i => send (tally (addressBits (n i)))))
    (hlen : ∀ i, (xs i).length = capacity (n i)) :
    Carries (measure n) p (fun i => send ((xs i).map (fun w =>
      encodeDigit (w, tally (fractionBits (addressBits (n i))),
        tally (componentBits (addressBits (n i))+1))))) := by
  let k := addressBits ∘ n
  have header : Carries (measure n) p (fun i => send (rulers (k i))) := by
    have h := Carries.func (y := fun i=> tally (k i)) (here n) kRun.out _ prepare_rulers
    simpa only [affine_tally, rulers, componentBits, fractionBits, Nat.add_assoc] using kRun.chain h
  have count := run.chain (Carries.func (y := xs) (here n) run.out ruler (Easy.ruler Easy.identity))
  let args (i : I) := (ruler (xs i), rulers (k i))
  have gen := (Code.generate (X := Tally × Tally)).on args
  have copies : Carries (measure n) p (fun i => send (List.replicate (xs i).length (rulers (k i)))) := by
    apply (count.twice header).sequence
    simp only [args, ruler_length] at gen
    refine ⟨here n,_,gen,20000,fun i => ?_⟩
    rw [size_prod]
    simp only [rulers,size_tally,tally_length,componentBits,fractionBits,hlen]
    unfold Brief.measure
    norm_cast
    have vol := (packed_volume (hn i)).2
    have cap := (capacity_bounds (hn i)).2.le
    have nc := count_le (hn i)
    have kb := addressBits_le (hn i)
    have ww := width_le (n i)
    dsimp only [k, Function.comp_apply]
    nlinarith only [vol,cap,nc,kb,ww]
  have together := run.twice copies
  let packet (i : I) := (xs i, List.replicate (xs i).length (rulers (k i)))
  have finish := together.chain (Carries.func (y := packet) (here n) together.out _
    (easy_lock encodeDigit encodeDigit_easy [] ([],[])))
  simpa only [packet, lock_const, rulers, k, Function.comp_apply] using finish

/-- Read one MSF operand and write all initialized complex records, including
the canonical representation of zero in every padding slot. -/
theorem encoded_scan {I : Type} (x : I → Word) (hx : ∀ i, 2 ≤ (x i).length)
    (hv : ∀ i, ValidShape (x i).length) :
    Carries (measure (fun i => (x i).length)) (send ∘ x) (send ∘ encodedBoxed ∘ x) := by
  let n (i : I) := (x i).length
  exact encode_grid_rows n hx _ (boxed ∘ x) (boxed_scan x hx hv)
    ((lit x (fun _ => rfl)).chain (header_addressBits n hx)) (fun i => by
      dsimp only [Function.comp_apply, boxed]
      rw [BoxMaskedRecords.length_expand]
      exact BoxOrder.length_shape (hv i))

/-- Parse and initialize_ both operands of the same length on the stack. -/
theorem encoded_pair_scan {I : Type} (p : I → Interface.Pair)
    (hw : ∀ i, (p i).2.length = (p i).1.length)
    (hn : ∀ i, 2 ≤ (p i).1.length) (hv : ∀ i, ValidShape (p i).1.length) :
    Carries (measure (fun i => (p i).1.length)) (send ∘ p)
      (fun i => send (encodedBoxed (p i).1, encodedBoxed (p i).2)) := by
  have u := encoded_scan (fun i => (p i).1) hn hv
  have v := encoded_scan (fun i => (p i).2) (fun i => hw i ▸ hn i) (fun i => hw i ▸ hv i)
  simp only [hw] at v
  exact (u.first v.small).chain (v.second u.out)

end DigitPacking

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionProductZip
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Preparing a pair of operand streams for the fixed-point product

A length scan supplies a unary repeat count. The machine copies the single
fractional-width ruler once per address and two linear zip passes align the
resulting records in the original address order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductPass

open IntegerMultiplication.Code

variable {I A B : Type} [Codec A] [Codec B]

omit [Codec A] [Codec B] in
private theorem zip_ofFn {n : ℕ} (a : Fin n → A) (b : Fin n → B) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn (fun i => (a i, b i)) := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp [List.getElem_zip]

private theorem zipAt (N : I → ℕ) (a : (i : I) → Fin (N i) → A)
    (b : (i : I) → Fin (N i) → B) :
    Task (fun i => size (List.ofFn (a i), List.ofFn (b i)))
      (fun i => send (List.ofFn (a i), List.ofFn (b i)))
      (fun i => send (List.ofFn fun j => (a i j, b i j))) := by
  let arg i : {s : List A × List B // s.1.length = s.2.length} :=
    ⟨(List.ofFn (a i), List.ofFn (b i)), by simp⟩
  simpa only [arg, zip_ofFn] using (zip_spec.on arg)

/-- Pair two operand arrays with the fractional-width header supplied once
in unary. This prepares exactly the tuple order consumed by the grid command. -/
theorem prepare (N w : I → ℕ) (f : I → Tally)
    (a : (i : I) → Fin (N i) → A) (b : (i : I) → Fin (N i) → B)
    (ha : ∀ i j, size (a i j) ≤ w i) (hb : ∀ i j, size (b i j) ≤ w i)
    (hf : ∀ i, size (f i) ≤ w i) :
    Task (fun i => (N i + 1) * (w i + 1))
      (fun i => send (List.ofFn (a i), f i, List.ofFn (b i)))
      (fun i => send (List.ofFn fun j => (a i j, f i, b i j))) := by
  let xs i := List.ofFn (a i)
  let ys i := List.ofFn (b i)
  let fs i := List.ofFn (fun _ : Fin (N i) => f i)
  let bs i := List.ofFn (fun j => (f i, b i j))
  have setup : Easy (fun v : List A × Tally × List B =>
      (v.1, (ruler v.2.2, v.2.1), v.2.2)) := by fun_prop
  have copies := (((generate (X := Tally)).on (fun i => (ruler (ys i), f i))).left
    (fun i => send (ys i))).right (fun i => send (xs i))
  have hfs i : List.replicate (ruler (ys i)).length (f i) = fs i := by
    simp [ys, fs, List.ofFn_const]
  simp only [hfs] at copies
  have inner := (zipAt N (fun i _ => f i) b).right (fun i => send (xs i))
  have outer := zipAt N a (fun i j => (f i, b i j))
  have total := (((setup.on (fun i => (xs i, f i, ys i))).compose copies).compose inner).compose outer
  apply total.bound 20
  intro i
  let budget := (N i + 1) * (w i + 1)
  have hx : size (xs i) ≤ budget := streamSize _ (ha i)
  have hy : size (ys i) ≤ budget := streamSize _ (hb i)
  have hfsz : size (fs i) ≤ budget := streamSize _ (fun _ => hf i)
  have hbs : size (bs i) ≤ 2 * budget := by
    have t := streamSize (fun j => (f i, b i j)) (w := 2 * w i + 1) (by
      intro j; simp only [size_prod]; have := hf i; have := hb i j; omega)
    convert t using 1
    all_goals try with_reducible_and_instances rfl
    unfold budget
    ring
  have hw : w i ≤ budget := by unfold budget; nlinarith
  have hdup : ((ruler (ys i)).length + 1) * size (f i) ≤ budget := by
    simp only [ruler_length, ys, List.length_ofFn]
    exact Nat.mul_le_mul_left _ (Nat.le_succ_of_le (hf i))
  have hf' := hf i
  change size (xs i, f i, ys i) +
    ((send (xs i)).count + ((ruler (ys i)).length + 1) * size (f i)) +
    ((send (xs i)).count + size (fs i, ys i)) + size (xs i, bs i) + 1 ≤ 20 * (budget + 1)
  simp only [size_prod]
  change size (xs i) + (size (f i) + size (ys i) + 1) + 1 +
    (size (xs i) + ((ruler (ys i)).length + 1) * size (f i)) +
    (size (xs i) + (size (fs i) + size (ys i) + 1)) + (size (xs i) + size (bs i) + 1) + 1 ≤ _
  omega

end ProductPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionProductHeader
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnFinite _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the fractional precision from an operand stream

A stored real component has length `96*k+5`. The transducer counts in
groups of 96 bits and emits 70 unary symbols for each complete group,
then appends one symbol. Reading a single record suffices for the entire
stream, including when the right operand has the wider coefficient format.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductPass

open IntegerMultiplication Code FixedPoint

private theorem counter_length (l : Bits.Word) (s : Fin 96) :
    (machine counter (l,s)).1.length = 70*((s.val+l.length)/96) := by
  induction l generalizing s with
  | nil => simp [machine, Nat.div_eq_of_lt s.isLt]
  | cons x l ih =>
    rw [machine_cons]
    change ((if s.val = 95 then tally 70 else []) ++
      (machine counter (l, ⟨(s.val+1)%96, by omega⟩)).1).length = _
    rw [List.length_append, ih, List.length_cons]
    have := s.isLt
    split_ifs <;> simp only [tally_length, List.length_nil] <;> omega

private theorem readFraction_easy : Easy readFraction := by
  have h := (Iter.leader (X := Dusk.Pair) ([],[])).fstCompose
  have m := (h.pair (Easy.const (0 : Fin 96))).machine (step := counter)
  exact m.fstCompose.compose (by fun_prop : Easy (fun l : Tally => () :: l))

private theorem readFraction_eq {n k : ℕ} (x : Fin n → Record k) (hn : 0 < n) :
    readFraction (List.ofFn (fun j => Dusk.mark (x j))) = tally (fractionBits k) := by
  rw [← recover_tally (readFraction _)]
  congr 1
  simp only [readFraction, List.length_cons, counter_length]
  have head : (List.ofFn (fun j => Dusk.mark (x j))).headD ([],[]) = Dusk.mark (x ⟨0,hn⟩) := by
    cases n with
    | zero => omega
    | succ n => simp [List.ofFn_succ]
  rw [head]
  simp only [Dusk.mark,Dusk.trip_length, componentBits, fractionBits]
  omega

/-- Build the product's header from the first right record. The left and
right lists are separate at entry and remain in their original order. -/
theorem headerFromRight {I : Type} (N k : I → ℕ) (a : I → List Dusk.Pair)
    (b : (i : I) → Fin (N i) → Record (k i)) (hN : ∀ i, 0 < N i) :
    Task (fun i => size (a i, List.ofFn (fun j => Dusk.mark (b i j))))
      (fun i => send (a i, List.ofFn (fun j => Dusk.mark (b i j))))
      (fun i => send (a i, tally (fractionBits (k i)), List.ofFn (fun j => Dusk.mark (b i j)))) := by
  have easy : Easy (fun p : List Dusk.Pair × List Dusk.Pair => (p.1, readFraction p.2, p.2)) :=
    Easy.fst.pair ((Easy.snd.compose readFraction_easy).pair Easy.snd)
  have run := easy.on (fun i => (a i, List.ofFn (fun j => Dusk.mark (b i j))))
  simpa only [readFraction_eq (b _) (hN _)] using run

/-- Bounds for synthesizing the header from two address-ordered arrays.
The right-hand address width `q` can differ from the data width `k`. -/
theorem headerFromArrays {I : Type} (N k q : I → ℕ)
    (a : (i : I) → Fin (N i) → Dusk.Pair) (b : (i : I) → Fin (N i) → Record (q i))
    (C : ℕ) (ha : ∀ i j, size (a i j) ≤ C*(k i+1))
    (hb : ∀ i j, size (Dusk.mark (b i j)) ≤ C*(k i+1)) (hN : ∀ i, 0 < N i) :
    Space.BoundedTask (fun i => (N i+1)*(k i+1)) (fun i => (N i+1)*(k i+1))
      (fun i => send (List.ofFn (a i), List.ofFn fun j => Dusk.mark (b i j)))
      (fun i => send (List.ofFn (a i), tally (fractionBits (q i)), List.ofFn fun j => Dusk.mark (b i j))) := by
  have run := Space.BoundedTask.of_time (headerFromRight N q (fun i => List.ofFn (a i)) b hN)
  have volume i : size (List.ofFn (a i), List.ofFn fun j => Dusk.mark (b i j)) ≤
      (2*C+3)*((N i+1)*(k i+1)) := by
    have hx := streamSize _ (ha i)
    have hy := streamSize _ (hb i)
    rw [size_prod]
    ring_nf at hx hy ⊢
    omega
  apply run.bound (2*C+4) (4*C+7)
  · intro i
    have h := volume i
    ring_nf at h ⊢
    omega
  · intro i
    change size _ + size _ + 1 ≤ _
    have h := volume i
    ring_nf at h ⊢
    omega

end ProductPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionProductPass
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical pointwise multiplication of two encoded complex arrays

The inputs have separate address-ordered operand lists and one precision
ruler. Pairing, ruler replication, all signed arithmetic, both fractional
shifts, and the final output copy are charged. The bounded-space execution
reuses the work tapes for every record at a single dispatcher.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductPass

open IntegerMultiplication Code FixedPoint

section Adjustment
variable {I : Type} (N k : I → ℕ) (r : I → Tally) (a b : (i : I) → Fin (N i) → Dusk.Pair)

private theorem tupleCap (C : ℕ) (i : I) (j : Fin (N i))
    (ha : size (a i j) ≤ C*(k i+1)) (hb : size (b i j) ≤ C*(k i+1))
    (hr : size (r i) ≤ C*(k i+1)) :
    size (a i j, r i, b i j) ≤ (3*C+2)*(k i+1) := by
  change size (a i j) + (size (r i) + size (b i j) + 1) + 1 ≤ _
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

private theorem prepared (C : ℕ) (ha : ∀ i j, size (a i j) ≤ C*(k i+1))
    (hb : ∀ i j, size (b i j) ≤ C*(k i+1)) (hr : ∀ i, size (r i) ≤ C*(k i+1)) :
    Task (fun i => volume C (N i) (k i)) (fun i => send (List.ofFn (a i), r i, List.ofFn (b i)))
      (fun i => send (tuples N r a b i)) := by
  apply (prepare N (fun i => C*(k i+1)) r a b ha hb hr).mono
  intro i
  unfold volume
  ring_nf
  omega

private theorem queryCap (C : ℕ) (ha : ∀ i j, size (a i j) ≤ C*(k i+1))
    (hb : ∀ i j, size (b i j) ≤ C*(k i+1)) (hr : ∀ i, size (r i) ≤ C*(k i+1)) (i : I) :
    (send (List.ofFn (a i), r i, List.ofFn (b i))).count ≤ volume C (N i) (k i) := by
  change size (_, _, _) ≤ _
  simp only [size_prod, volume]
  have h := hr i
  have hl := streamSize (a i) (ha i)
  have hr := streamSize (b i) (hb i)
  ring_nf at h hl hr ⊢
  omega

private theorem listCap (C : ℕ) (ha : ∀ i j, size (a i j) ≤ C*(k i+1))
    (hb : ∀ i j, size (b i j) ≤ C*(k i+1)) (hr : ∀ i, size (r i) ≤ C*(k i+1)) (i : I) :
    size (tuples N r a b i) ≤ volume C (N i) (k i) := by
  apply (streamSize _ (fun j => tupleCap N k r a b C i j (ha i j) (hb i j) (hr i))).trans
  unfold volume
  ring_nf
  omega

private theorem outputCap (C : ℕ)
    (hout : ∀ i j, size (Grid.adjust (a i j, r i, b i j)) ≤ C*(k i+1)) (i : I) :
    size ((tuples N r a b i).map Grid.adjust) ≤ volume C (N i) (k i) := by
  simp only [tuples, List.map_ofFn, Function.comp_def]
  apply (streamSize _ (hout i)).trans
  unfold volume
  ring_nf
  omega

private theorem adjustmentBudget (C : ℕ) (ha : ∀ i j, size (a i j) ≤ C*(k i+1))
    (hb : ∀ i j, size (b i j) ≤ C*(k i+1)) (hr : ∀ i, size (r i) ≤ C*(k i+1))
    (hout : ∀ i j, size (Grid.adjust (a i j, r i, b i j)) ≤ C*(k i+1))
    (hN : ∀ i, N i = 2^(k i)) :
    ∃ (W : I → ℕ) (D : ℕ),
      (∀ i z, z ∈ tuples N r a b i →
        GridTask.recordCost (size z) + size (Grid.adjust z) + 1 ≤ W i) ∧
      (∀ i, volume C (N i) (k i) + N i * W i + 1 ≤ D*((N i+1)*GridTask.recordCost (k i))) ∧
      (∀ i, volume C (N i) (k i) + W i + 1 ≤ D*((N i+1)*(k i+1))) := by
  obtain ⟨d, hd⟩ := GridTask.recordCost_scale (3*C+2)
  let W i := (d+C+1)*GridTask.recordCost (k i)
  have hlocal i (z) (hz : z ∈ tuples N r a b i) :
      GridTask.recordCost (size z) + size (Grid.adjust z) + 1 ≤ W i := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
    have hc := GridTask.width_le_recordCost (k i)
    have ht := hd (k i) _ (tupleCap N k r a b C i j (ha i j) (hb i j) (hr i))
    have h := (hout i j).trans (Nat.mul_le_mul_left C hc)
    unfold W
    simp only [Nat.add_mul, one_mul]
    omega
  refine ⟨W, (4*C+6)+(d+C+1)+1, hlocal, ?_, ?_⟩
  · intro i
    let t := (N i+1)*GridTask.recordCost (k i)
    have ht : 1 ≤ t := by change 0 < (N i+1)*GridTask.recordCost (k i); unfold GridTask.recordCost; positivity
    have hV : volume C (N i) (k i) ≤ (4*C+6)*t :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (GridTask.width_le_recordCost _))
    have hW : N i * W i ≤ (d+C+1)*t := by
      change N i * ((d+C+1)*_) ≤ (d+C+1)*((N i+1)*_)
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    change _ ≤ ((4*C+6)+(d+C+1)+1)*t
    rw [show ((4*C+6)+(d+C+1)+1)*t = (4*C+6)*t + (d+C+1)*t + t by ring]
    omega
  · intro i
    let v := (N i+1)*(k i+1)
    have hv : 1 ≤ v := by change 0 < (N i+1)*(k i+1); positivity
    have hk : k i + 1 ≤ 2^(k i) := Nat.lt_two_pow_self
    have hlog : Nat.clog 2 (k i+1) ≤ k i := Nat.clog_le_of_le_pow hk
    have hc : GridTask.recordCost (k i) ≤ v := by
      unfold GridTask.recordCost v
      rw [Nat.mul_comm, hN]
      exact Nat.mul_le_mul_right _ (by omega)
    have hw : W i ≤ (d+C+1)*v := Nat.mul_le_mul_left _ hc
    change (4*C+6)*v + W i + 1 ≤ ((4*C+6)+(d+C+1)+1)*v
    rw [show ((4*C+6)+(d+C+1)+1)*v = (4*C+6)*v + (d+C+1)*v + v by ring]
    omega

/-- A single framed command for use inside longer transform executions. -/
theorem adjustBoundedTask (C : ℕ) (ha : ∀ i j, size (a i j) ≤ C*(k i+1))
    (hb : ∀ i j, size (b i j) ≤ C*(k i+1)) (hr : ∀ i, size (r i) ≤ C*(k i+1))
    (hout : ∀ i j, size (Grid.adjust (a i j, r i, b i j)) ≤ C*(k i+1))
    (hN : ∀ i, N i = 2^(k i)) :
    Space.BoundedTask (fun i => (N i+1)*GridTask.recordCost (k i))
      (fun i => (N i+1)*(k i+1)) (fun i => send (List.ofFn (a i), r i, List.ofFn (b i)))
      (fun i => send (List.ofFn fun j => Grid.adjust (a i j, r i, b i j))) := by
  obtain ⟨W,D,hlocal,ht,hs⟩ := adjustmentBudget N k r a b C ha hb hr hout hN
  let xs := tuples N r a b
  let V i := volume C (N i) (k i)
  let Z := (i : I) × Fin (xs i).length
  let arg (v : Z) := (xs v.1)[v.2.val]
  have hw i z (hz : z ∈ xs i) : GridTask.recordCost (size z) ≤ W i := by
    have := hlocal i z hz
    omega
  have call := (GridTask.adjustTask.on arg).mono (fun v => hw v.1 _ (List.getElem_mem _))
  have run := Space.BoundedTask.mapping xs Grid.adjust V W call (listCap N k r a b C ha hb hr)
    (outputCap N k r a b C hout) (fun i z hz => by
      have := GridTask.width_le_recordCost (size z)
      have := hw i z hz
      omega)
  have full := (Space.BoundedTask.of_time (prepared N k r a b C ha hb hr)).compose run
  simp only [xs, tuples, List.length_ofFn, List.map_ofFn, Function.comp_def] at full
  apply full.bound (3*D+2) (2*D+2)
  · intro i
    have h := ht i
    have hn : N i ≤ V i := by unfold V volume; ring_nf; omega
    change V i + N i*W i + 1 ≤ _ at h
    change V i + (V i + N i*(W i+1)) + 1 ≤ _
    rw [Nat.mul_add, Nat.mul_one]
    generalize (N i+1)*GridTask.recordCost (k i) = T at *
    ring_nf at h ⊢
    omega
  · intro i
    have h := hs i
    change V i + W i + 1 ≤ _ at h
    have hq := queryCap N k r a b C ha hb hr i
    change _ ≤ V i at hq
    change max (_ + V i) (V i + W i) + 1 ≤ _
    generalize (N i+1)*(k i+1) = S at h ⊢
    ring_nf at h ⊢
    omega
end Adjustment

variable {I : Type} (N k : I → ℕ) (x y : (i : I) → Fin (N i) → Record (k i))

/-- Framed multiplication from the two operand streams alone. The machine
derives its fractional header from the right operand, whose record width
can differ from that of the left data records. -/
theorem adjustSeparate (q : I → ℕ) (a : (i : I) → Fin (N i) → Dusk.Pair)
    (b : (i : I) → Fin (N i) → Record (q i)) (C : ℕ)
    (ha : ∀ i j, size (a i j) ≤ C*(k i+1))
    (hb : ∀ i j, size (Dusk.mark (b i j)) ≤ C*(k i+1))
    (hr : ∀ i, size (tally (fractionBits (q i))) ≤ C*(k i+1))
    (hout : ∀ i j, size (Grid.adjust (a i j, tally (fractionBits (q i)), Dusk.mark (b i j)))
      ≤ C*(k i+1)) (hN : ∀ i, N i = 2^(k i)) :
    Space.BoundedTask (fun i => (N i+1)*GridTask.recordCost (k i)) (fun i => (N i+1)*(k i+1))
      (fun i => send (List.ofFn (a i), List.ofFn fun j => Dusk.mark (b i j)))
      (fun i => send (List.ofFn fun j => Grid.adjust (a i j, tally (fractionBits (q i)), Dusk.mark (b i j)))) := by
  have head := headerFromArrays N k q a b C ha hb (fun i => hN i ▸ Nat.two_pow_pos _)
  have run := adjustBoundedTask N k (fun i => tally (fractionBits (q i))) a
    (fun i j => Dusk.mark (b i j)) C ha hb hr hout hN
  apply (head.compose run).bound 2 1
  · intro i
    have := Nat.mul_le_mul_left (N i+1) (GridTask.width_le_recordCost (k i))
    omega
  · simp

private theorem storedSize {k : ℕ} (x : Record k) : size (Dusk.mark x) ≤ 384*(k+1) := by
  rw [record_size]
  omega

private theorem fractionSize (k : ℕ) : size (tally (fractionBits k)) ≤ 384*(k+1) := by
  simp only [size_tally, tally_length, fractionBits]
  omega

/-- Full pointwise product command requiring only the two serialized arrays. -/
theorem pointwiseSeparate (hN : ∀ i, N i = 2^(k i)) :
    Space.BoundedTask (fun i => (N i+1)*GridTask.recordCost (k i)) (fun i => (N i+1)*(k i+1))
      (fun i => send (List.ofFn (fun j => Dusk.mark (x i j)), List.ofFn (fun j => Dusk.mark (y i j))))
      (fun i => send (List.ofFn fun j => Dusk.mark (multiply (k i) (x i j) (y i j)))) := by
  have run := adjustSeparate N k k (fun i j => Dusk.mark (x i j)) y 384
    (fun i j => storedSize (x i j)) (fun i j => storedSize (y i j)) (fun i => fractionSize _)
    (fun i j => by rw [multiply_encoding]; exact storedSize _) hN
  simpa only [multiply_encoding] using run

end ProductPass

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ProductCanonical
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniqueness of the full-width, most-significant-first product word -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductRecovery

open IntegerMultiplication

/-- The bit-level postcondition in the independent machine specification singles
out precisely the canonical padded word of the P192 multiplication interface. -/
theorem product_postcondition_iff {n : ℕ} (x y z : List Bool) (hx : x.length = n) (hy : y.length = n) :
    z.length = 2*n ∧ bitValue z = bitValue x * bitValue y ↔ z = Lea.answer (x,y) := by
  have both : x.length = y.length := hx.trans hy.symm
  have hlen := Lea.date_length (x,y)
  have hval := Lea.value_answer (j := (x,y)) both
  change (Lea.answer (x,y)).length = 2*x.length at hlen
  change bitValue (Lea.answer (x,y)) = bitValue x * bitValue y at hval
  rw [hx] at hlen
  constructor
  · rintro ⟨hl,hv⟩
    apply List.reverse_inj.mp
    apply Bits.word_inject
    · simpa only [List.length_reverse] using hl.trans hlen.symm
    · simpa only [← endianness] using hv.trans hval.symm
  · rintro rfl
    exact ⟨hlen, hval⟩

end ProductRecovery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateFrame
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Data packets and resource accounting for a fixed multiplication candidate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code Bits DigitPacking FixedPoint Space

private theorem fromLinear {I : Type} {n : I → ℕ} {p q : I → Tree}
    (h : Carries (Brief.measure n) p q) : BoundedTask n n p q := by
  have h' : Carries (fun i => ((n i+1 : ℕ):ℝ)) p q := by simpa [Brief.measure] using h
  exact (Controlled.boundedOfCarries h').bound 2 2 (fun i => by omega) (fun i => by omega)

/-- Encode both actual words and preserve the unary operand length independently
on each stream. The header is copied once, before the two transform branches. -/
theorem prepare {I : Type} (p : I → Interface.Pair)
    (hw : ∀ i, (p i).2.length = (p i).1.length) (hn : ∀ i, 2 ≤ (p i).1.length)
    (hv : ∀ i, ValidShape (p i).1.length) :
    BoundedTask (fun i => (p i).1.length) (fun i => (p i).1.length) (send ∘ p)
      (fun i => send ((tally (p i).1.length,encodedBoxed (p i).1),
        (tally (p i).1.length,encodedBoxed (p i).2))) := by
  let n i := (p i).1.length
  have pair := encoded_pair_scan p hw hn hv
  have hsmall := pair.small
  have rulerOp : Easy (fun v : Interface.Pair => ruler v.1) := Easy.ruler Easy.fst
  have head := Carries.func (y := p) (Brief.here n) hsmall _ rulerOp
  have ruler_eq (w : Word) : ruler w = tally w.length := by simp [ruler,tally,List.map_const']
  have full := head.twice pair
  let duplicate (v : Tally × List Dusk.Pair × List Dusk.Pair) := ((v.1,v.2.1),(v.1,v.2.2))
  have cheap : Easy duplicate := by unfold duplicate; fun_prop
  have finish := Carries.func (y := fun i => (ruler (p i).1, encodedBoxed (p i).1, encodedBoxed (p i).2))
    (Brief.here n) full.out duplicate cheap
  apply fromLinear
  simpa only [duplicate, ruler_eq, Function.comp_def, n] using full.chain finish

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionCarry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From recovered coefficients to the fixed-width binary product

In radix `2^b`, the carry pass needs just three layers of the P192
`harvest` algorithm when each recovered coefficient fits into `3*b`
bits. The same three-layer program handles every operand and radix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open IntegerMultiplication Code Bits Finset

theorem unpackDigits_lt (b m : ℕ) (x : Word) (i : Fin m) :
    unpackDigits b m x i < 2^b := by
  simpa [unpackDigits, (Lea.crop_ b m x.reverse).1 i] using value_lt (Lea.crop b m x.reverse i)

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionMaskPacket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the occupied coefficients from a padded result tape

The command reconstructs the validity mask from the address-width ruler,
then scans it beside the inverse-CRT output. Padding cells may contain arbitrary
rounded data. Only positions marked valid become inputs to coefficient recovery.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

/-- Number of actual coefficients never exceeds the padded tape length. -/
theorem boxVolume_le {k l : ℕ} {box : List (ℕ × ℕ)} (hv : BoxShape.Valid k l box) :
    boxVolume box ≤ 2^k := by
  rw [boxVolume, BoxFin.prod_modulus, ← BoxOrder.count_shape,
    ← BoxOrder.length_shape hv]
  exact List.count_le_length

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridQuantization
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Quantizing rational complex coefficients for the signed P192 record format

The source of a table entry is a pair of rationals, so component quantization is
executable even for a table prepared by a sequence approximation to a root of unity.
The separate comparison with the target coefficient accounts for that approximation.
For the final convolution scale, an encoded integer square-root program constructs
the signed record directly and incurs polynomial setup cost.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

theorem sqrtRecordWord_poly : Poly sqrtRecordWord := by
  exact ((show Poly (fun x : Tally × Tally × Word => x.2.1) from by fun_prop).pair
    ((show Poly (fun x : Tally × Tally × Word => (x.1,x.2.2)) from by fun_prop).compose
      sqrtNumeratorWord_poly)).compose encodeNumeratorWord_easy.poly

theorem sqrtRecordWord_spec {k : ℕ} (p w : Tally) (s : Word)
    (hs : _root_.OAI.Computability.IntegerMultiplication.Bits.value s ≤ 2 ^ k) (hw : p.length + k + 1 ≤ w.length) :
    sqrtRecordWord (p, w, s) = Dusk.mark (sqrtRecord p.length w.length (_root_.OAI.Computability.IntegerMultiplication.Bits.value s)) := by
  have fit : _root_.OAI.Computability.IntegerMultiplication.Bits.value (sqrtNumeratorWord (p, s)) < 2 ^ w.length := by
    rw [(sqrtNumeratorWord_spec p s).2]
    exact (sqrtNumerator_lt_pow _ hs).trans_le (Nat.pow_le_pow_right (by decide) hw)
  rw [sqrtRecordWord, encodeNumeratorWord_spec _ _ fit, (sqrtNumeratorWord_spec p s).2]
  simp [sqrtRecord, encodeNumerator, Grid.wrapMap]

/-- The descriptor that supplies the two widths and the binary box size can prepare
the exact encoded scale record with polynomial setup cost. -/
theorem sqrtRecord_has {I : Type} {r : Strip.Regime I} {p w S k : I → ℕ}
    (hp : Staff.Realizes r p) (hw : Staff.Realizes r w) (hS : Carry.Figure r S)
    (hs : ∀ i, S i ≤ 2 ^ k i) (hwidth : ∀ i, p i + k i + 1 ≤ w i) :
    r.Has (fun i => Dusk.mark (sqrtRecord (p i) (w i) (S i))) := by
  obtain ⟨s, hsword, hval⟩ := hS
  have pword : r.Has (fun i => tally (p i)) := hp
  have wword : r.Has (fun i => tally (w i)) := hw
  have got := (pword.pair (wword.pair hsword)).thenDo sqrtRecordWord_poly
  have spec i := sqrtRecordWord_spec (k := k i) (tally (p i)) (tally (w i)) (s i)
    ((hval i).trans_le (hs i)) (by simpa only [tally_length] using hwidth i)
  have align i : sqrtRecordWord (tally (p i), tally (w i), s i) =
      Dusk.mark (sqrtRecord (p i) (w i) (S i)) := by
    rw [spec i, tally_length, tally_length, hval]
  simpa only [align] using got

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ProductRecovery
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From input digits through rounded transform layers to output bits

The input and output of each numerical instruction are arrays of finite P192 records.
For a given forward and adjoint layer program, the per-layer Euclidean error bound
implies correctness of the whole multiplication calculation on each accepted box.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductRecovery

open IntegerMultiplication ResidueFourier SynchronizedPadding FixedPoint DigitPacking

noncomputable section
variable {d : ℕ} (a b : Fin d → ℕ) [∀ i, NeZero (a i)] [NeZero (∏ i, a i)]
variable (cop : Pairwise fun i j => (a i).Coprime (a j))

theorem decode_inputRecords {n : ℕ} (hn : 2 ≤ n) (x : Bits.Word) :
    recordArray (inputRecords a b cop n x) = residueOperand a b cop n x := by
  ext i
  change value (addressBits n) (digitRecord _ _) =
    zeroExtend (fun j => Fin (b j)) _ i
  by_cases hi : i ∈ Set.range (occupied (A := fun j => ZMod (a j)) (fun j => Fin (b j)))
  · obtain ⟨v, rfl⟩ := hi
    simp only [zeroExtend_occupied]
    apply value_digit
    apply (unpackDigits_lt _ _ x _).le.trans
    exact Nat.pow_le_pow_right (by decide) (by have := width_le_twice_addressBits hn; omega)
  · rw [zeroExtend_off _ _ hi, zeroExtend_off _ _ hi, value_digit (Nat.zero_le _)]
    simp

end
end ProductRecovery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ProductPhysicalStream
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical record arrays before and after the rounded transforms -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ProductRecovery

open IntegerMultiplication DigitPacking FixedPoint ResidueFourier

noncomputable section
variable {n L : ℕ} {box : List (ℕ × ℕ)} (hb : BoxShape.Valid (addressBits n) L box)
  [∀ i, NeZero (BoxFin.modulus box i)] [NeZero (∏ i, BoxFin.modulus box i)]

/-- The encoded stack output of the actual parser is the physical input packet. -/
theorem encoded_physicalInput (x : Bits.Word) (hx : 2 ≤ x.length) (h : ValidShape x.length)
    [∀ i, NeZero (BoxFin.modulus (inputBox x) i)] [NeZero (∏ i, BoxFin.modulus (inputBox x) i)] :
    encodedBoxed x = List.ofFn (Dusk.mark ∘ physicalInput h x) :=
  encoded_before_crt x h hx

/-- Identify the full routed record array, including unused cells, at the transform input. -/
theorem route_physicalInput (x : Bits.Word) :
    (physicalInput hb x ∘ (BoxFin.crtSlotPerm hb).symm) ∘ BoxFin.recordIndex hb =
      inputRecords _ (BoxFin.padding box) (BoxFin.pairwise hb) n x := by
  funext i
  have h := congrFun (BoxFin.scatter_after_crt hb (unpackDigits (width n) (∏ j, BoxFin.modulus box j) x))
    (BoxFin.recordIndex hb i)
  change digitRecord _ _ = digitRecord _ _
  apply congrArg (digitRecord _)
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using h

end
end ProductRecovery

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateArrays
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordered stream semantics of a fixed-exponent multiplication command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code Bits DigitPacking FixedPoint ResidueFourier
open ProductRecovery

noncomputable section
set_option maxHeartbeats 1400000

variable {n : ℕ} (h : Directory n)

theorem records_input {x : Word} (hx : x.length = n) (hn : 2 ≤ n) :
    encodedBoxed x = records (input h x) := by
  subst n
  let _ := BoxFin.modulus_neZero h
  let _ : NeZero (directoryVolume (addressBits x.length)) :=
    ⟨Finset.prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _⟩
  exact ProductRecovery.encoded_physicalInput x hn h

end
end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateAdmissible
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The admitted working domain of each physical transform call -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Bits DigitPacking FixedPoint ResidueFourier ProductRecovery
noncomputable section

variable {n : ℕ} (h : Directory n)

private theorem input_bound (hn : 2 ≤ n) (z : Word) :
    letI := BoxFin.modulus_neZero h
    letI : NeZero (directoryVolume (addressBits n)) := ⟨Finset.prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _⟩
    ‖residueOperand (BoxFin.modulus (box n)) (BoxFin.padding (box n)) (BoxFin.pairwise h) n z‖ ≤
      (2:ℝ)^(4*addressBits n) := by
  let _ := BoxFin.modulus_neZero h
  let _ : NeZero (directoryVolume (addressBits n)) := ⟨Finset.prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _⟩
  exact paddedDigit_norm _ _ hn (CRT.scaled _ (BoxFin.pairwise h)) _ (unpackDigits_lt _ _ z) (BoxFin.card_padded h)

/-- The encoded, zero-filled original operands lie inside the transform admission range. -/
theorem input_admissible (hn : 2 ≤ n) (z : Word) : Admissible h (route h (input h z)) := by
  let _ := BoxFin.modulus_neZero h
  let _ : NeZero (directoryVolume (addressBits n)) := ⟨Finset.prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _⟩
  change ‖recordArray ((physicalInput h z ∘ (BoxFin.crtSlotPerm h).symm) ∘ BoxFin.recordIndex h)‖ ≤ _
  rw [route_physicalInput, decode_inputRecords _ _ _ hn]
  exact (input_bound h hn z).trans (pow_le_pow_right₀ (by norm_num) (by omega))

end
end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateProduct
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical pointwise product between the two transform calls -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code FixedPoint DigitPacking Space

/-- One bounded command drops the redundant input-length ruler, then applies
the pointwise product pass while keeping the remaining ruler for the inverse transform. -/
theorem spectralProduct {I : Type} (n t : I → ℕ) (hn : ∀ i, 2 ≤ n i) (hnt : ∀ i, n i ≤ t i)
    (ht : ∀ i, productClock (n i) ≤ t i) (x y : (i : I) → Array (n i)) :
    BoundedTask t n (fun i => .fork (framed (x i)) (framed (y i)))
      (fun i => framed (fun j => FixedPoint.multiply (addressBits (n i)) (x i j) (y i j))) := by
  let arg i := ((tally (n i), records (x i)), (tally (n i), records (y i)))
  have align : Easy alignProduct := by unfold alignProduct; fun_prop
  have ha := BoundedTask.of_time (align.on arg)
  have sz (i : I) : size (arg i) ≤ 150001*(n i+1) := by
    change ((Tree.fork (framed (x i)) (framed (y i))).count) ≤ _
    simp only [Tree.count]
    have := framed_size (hn i) (x i)
    have := framed_size (hn i) (y i)
    omega
  have h₁ := ha.bound (time' := t) (space' := n) 150002 300003
    (fun i => by change size (arg i)+1 ≤ _; have := sz i; have := hnt i; omega)
    (fun i => by change size (arg i)+size (arg i)+1 ≤ _; have := sz i; omega)
  have pr := ProductPass.pointwiseSeparate (fun i => capacity (n i)) (fun i => addressBits (n i)) x y (fun _ => rfl)
  have h₂ := (pr.right (fun i => send (tally (n i)))).bound (time' := t) (space' := n) 4 196
    (fun i => by
      change size (tally (n i)) + productClock (n i) + 1 ≤ _
      rw [size_tally, tally_length]
      have := ht i; have := hnt i; omega)
    (fun i => by
      change (capacity (n i)+1)*(addressBits (n i)+1)+size (tally (n i))+1 ≤ _
      rw [size_tally, tally_length]
      have := array_volume (hn i); omega)
  exact sequence h₁ h₂

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionSqrtSetup
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.cast_massNat _root_.OAI.Computability.NearSquareRoot.InterchangeSpace.ceil_mass _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.binary_value _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computing the square-root normalization from the input length

The box generator writes its ordered list of axis widths and moduli. A header
program converts the moduli to binary, multiplies them, and runs the fixed-point
square-root routine on the resulting integer.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication Code Carry Staff Strip Brief DigitPacking

private theorem volumeWord_poly : Poly volumeWord := by
  have moduli : Easy (fun p : Tally × Tally => born p.2.length) := Easy.snd.compose easy_chart
  exact ((Code.Poly.const ([true] : Bits.Word)).pair moduli.mapping.poly).compose countPoly

/-- Generate the binary occupied volume from the address width. The polynomial
setup bounds the length of the binary integer even when the volume is exponential. -/
theorem directoryVolumeFigure {I : Type} {r : Regime I} {k : I → ℕ} (K : Realizes r k) :
    Figure r (fun i => directoryVolume (k i)) := by
  have ruler : r.Has (fun i => tally (k i)) := K
  have dirs := ruler.thenDo BoxProgram.encoded_poly
  refine ⟨_, dirs.thenDo volumeWord_poly, fun i => ?_⟩
  change Bits.value (volumeWord (BoxProgram.encoded (tally (k i)))) = directoryVolume (k i)
  simp [volumeWord, countVal, BoxProgram.encoded, List.map_map, Function.comp_def, birthValue,
    directoryVolume, boxVolume, BoxFin.prod_modulus]

/-- Compute the final real scale record from a single unary input length. The
cost of the box and arithmetic setup is absorbed by the binary header budget. -/
theorem directorySqrtTask {I : Type} (n : I → ℕ) (_hn : ∀ i, 2 ≤ n i)
    (hv : ∀ i, ValidDirectory (addressBits (n i))) :
    Space.BoundedTask n n (fun i => send (tally (n i)))
      (fun i => send (Dusk.mark (sqrtRecord (fractionBits (addressBits (n i)))
        (componentBits (addressBits (n i))) (directoryVolume (addressBits (n i)))))) := by
  let k := addressBits ∘ n
  have w : Figure (city n) (width ∘ n) := Figure.of_spoken (guide_city n).amount_.short_log
  have digits : Figure (city n) (DigitPacking.count ∘ n) :=
    ((((guide_city n).amount_.added w).subtracted (.natural 1)).quotients w)
  have K : Realizes (city n) k := ((Figure.natural 4).multiplied digits).short_log
  have p : Realizes (city n) (fun i => fractionBits (k i)) :=
    ((Realizes.fix 70).times K).plus (Realizes.fix 1)
  have widthRuler : Realizes (city n) (fun i => componentBits (k i)) :=
    ((Realizes.fix 96).times K).plus (Realizes.fix 4)
  have record := sqrtRecord_has (k := k) p widthRuler (directoryVolumeFigure K)
    (fun i => boxVolume_le (hv i)) (fun i => by unfold fractionBits componentBits; omega)
  have make := Regime.Small.cooked (wealthy n) record
  have binaryHeader := make.times (here n) 8 (fun i => by
    have u := Param.load_below (n i)
    have v := Param.amount_l (n i)
    change ((Param.load (n i) : ℕ) : ℝ) ≤ (8 : ℝ)*((n i : ℝ)+1)
    exact_mod_cast (by omega : Param.load (n i) ≤ 8*(n i+1)))
  have start : Volume (measure n) (fun i => send (tally (n i))) := by
    refine ⟨2, fun i => ?_⟩
    change (size (tally (n i)) : ℝ) ≤ 2 * ((n i : ℝ)+1)
    rw [size_tally, tally_length]
    push_cast
    linarith
  have load := Carries.func (y := fun i => tally (n i)) (here n) start _ easy_chart
  have pipeline := (show Carries (measure n) (fun i => send (tally (n i))) ((city n).header) from
    by
      change Carries _ _ (fun i => send (born (n i)))
      simpa only [tally_length] using load).chain binaryHeader
  have run : Task (fun i => n i + 1) (fun i => send (tally (n i)))
      (send ∘ fun i => Dusk.mark (sqrtRecord (fractionBits (k i))
        (componentBits (k i)) (directoryVolume (k i)))) := by
    simpa only [Brief.measure, ← Nat.cast_add_one, Nat.ceil_natCast] using pipeline.runs.release
  change Space.BoundedTask n n (fun i => send (tally (n i)))
    (send ∘ fun i => Dusk.mark (sqrtRecord (fractionBits (k i))
      (componentBits (k i)) (directoryVolume (k i))))
  apply (Space.BoundedTask.of_time run).bound 2 5
  · intro i; omega
  · intro i
    change size (tally (n i)) + _ + 1 ≤ _
    rw [size_tally, tally_length]
    omega

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionSqrtRescale
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Applying a physically prepared scale to an address-ordered array

The length scan over the input array determines the number of copies of the
scale word. Their order matches the left operand of the pointwise product
command. The original input-width ruler is retained for the readout.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication Code DigitPacking

private theorem markBound {k : ℕ} (x : Record k) : size (Dusk.mark x) ≤ 384 * (k+1) := by
  rw [record_size]
  omega

private theorem paddedSize {N k : ℕ} (u : Fin N → Record k) :
    size (List.ofFn fun j => Dusk.mark (u j)) ≤ 385 * ((N+1)*(k+1)) := by
  have hs := ProductPass.streamSize (fun j => Dusk.mark (u j)) (fun j => markBound (u j))
  calc
    _ ≤ (N+1) * (384*(k+1)+1) := hs
    _ ≤ (N+1) * (385*(k+1)) := by gcongr; omega
    _ = _ := by ring

private theorem scaleCopies {I : Type} (N k : I → ℕ) (a : (i : I) → Record (k i))
    (u : (i : I) → Fin (N i) → Record (k i)) :
    let V i := (N i + 1) * (k i + 1)
    Space.BoundedTask V V
      (fun i => send (Dusk.mark (a i), List.ofFn fun j => Dusk.mark (u i j)))
      (fun i => send (List.ofFn (fun _ : Fin (N i) => Dusk.mark (a i)),
        List.ofFn fun j => Dusk.mark (u i j))) := by
  let xs i := List.ofFn (fun j => Dusk.mark (u i j))
  let one i := Dusk.mark (a i)
  have prep : Easy (fun p : Dusk.Pair × List Dusk.Pair => ((ruler p.2, p.1), p.2)) := by fun_prop
  have replicateRun := ((generate (X := Dusk.Pair)).on (fun i => (ruler (xs i), one i))).left
    (fun i => send (xs i))
  have run := Space.BoundedTask.of_time ((prep.on (fun i => (one i, xs i))).compose replicateRun)
  have volume (i : I) : size (one i, xs i) ≤ 770 * ((N i+1)*(k i+1)) := by
    rw [size_prod]
    have word := markBound (a i)
    change size (one i) ≤ 384 * (k i+1) at word
    have array := paddedSize (u i)
    change size (xs i) ≤ _ at array
    have h : k i+1 ≤ (N i+1)*(k i+1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    change size (one i) + size (xs i) + 1 ≤ _
    omega
  have copies (i : I) : ((ruler (xs i)).length+1)*size (one i) ≤
      384 * ((N i+1)*(k i+1)) := by
    simp only [ruler_length, xs, List.length_ofFn]
    exact (Nat.mul_le_mul_left _ (markBound (a i))).trans_eq (by ring)
  apply (run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => by
    simp [xs, one, List.ofFn_const])).bound 2000 2000
  · intro i
    have h := volume i
    have g := copies i
    change size (one i, xs i) + ((ruler (xs i)).length+1)*size (one i) + 1 ≤ _
    omega
  · intro i
    have h := volume i
    have g := copies i
    change size (one i, xs i) + (size (one i, xs i) + ((ruler (xs i)).length+1)*size (one i)) + 1 ≤ _
    omega

private theorem arrayBudget {n : ℕ} (hn : 2 ≤ n) :
    (capacity n+1)*(addressBits n+1) ≤ 193*n := by
  obtain ⟨_, upper⟩ := packed_volume hn
  have hk : 0 < addressBits n := by
    have := width_pos hn
    have := width_le_twice_addressBits hn
    omega
  have hN : 0 < capacity n := Nat.two_pow_pos _
  have h1 := Nat.le_mul_of_pos_left (addressBits n) hN
  have h2 := Nat.le_mul_of_pos_right (capacity n) hk
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

/-- A scale prepared solely from the unary input width can be broadcast and
multiplied on the left while preserving the width and physical rank of every word. -/
theorem scaleArrayFromHeader {I : Type} (n : I → ℕ) (hn : ∀ i, 2 ≤ n i)
    (a : (i : I) → Record (addressBits (n i)))
    (u : (i : I) → Fin (capacity (n i)) → Record (addressBits (n i)))
    (setup : Space.BoundedTask n n (fun i => send (tally (n i))) (fun i => send (Dusk.mark (a i)))) :
    Space.BoundedTask (fun i => (capacity (n i)+1)*GridTask.recordCost (addressBits (n i))) n
      (fun i => send (tally (n i), List.ofFn fun j => Dusk.mark (u i j)))
      (fun i => send (tally (n i), List.ofFn fun j =>
        Dusk.mark (multiply (addressBits (n i)) (a i) (u i j)))) := by
  let k i := addressBits (n i)
  let N i := capacity (n i)
  let xs i := List.ofFn fun j => Dusk.mark (u i j)
  let head i := tally (n i)
  let V i := (N i+1)*(k i+1)
  let T i := (N i+1)*GridTask.recordCost (k i)
  have save : Easy (fun p : Tally × List Dusk.Pair => (p.1, p)) := by fun_prop
  have start := Space.BoundedTask.of_time (save.on (fun i => (head i, xs i)))
  have setupLeft := setup.left (fun i => send (xs i))
  have copies := scaleCopies N k a u
  have multiply := ProductPass.pointwiseSeparate N k (fun i _ => a i) u (fun _ => rfl)
  have inside := ((setupLeft.compose copies).compose multiply).right (fun i => send (head i))
  have run := start.compose inside
  have vol i : V i ≤ 193*n i := arrayBudget (hn i)
  have step i : V i ≤ T i := Nat.mul_le_mul_left _ (GridTask.width_le_recordCost _)
  have width i : n i ≤ T i := by
    have small := (packed_volume (hn i)).1
    have h : capacity (n i)*addressBits (n i) ≤ V i :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    exact small.trans (h.trans (step i))
  have inputSize i : size (head i, xs i) ≤ 74400*(n i+1) := by
    have hs := paddedSize (u i)
    change size (xs i) ≤ 385 * V i at hs
    have hv := vol i
    simp only [size_prod, head, size_tally, tally_length]
    omega
  apply run.bound 75000 150000
  · intro i
    have h := inputSize i
    have ht := step i
    have hn' := width i
    change size (head i, xs i) + ((send (head i)).count + (n i + V i + T i)) + 1 ≤ _
    change size (head i, xs i) + (size (head i) + (n i + V i + T i)) + 1 ≤ 75000*(T i+1)
    simp only [head, size_tally, tally_length] at h ⊢
    omega
  · intro i
    have h := inputSize i
    have hv := vol i
    have hs := paddedSize (u i)
    change size (xs i) ≤ 385*V i at hs
    change max (size (head i, xs i) + size (head i, xs i))
      (max (max (n i + size (xs i)) (V i)) (V i) + size (head i)) + 1 ≤ _
    simp only [head, size_tally, tally_length] at h ⊢
    omega

/-- Rebuild the selected coprime box from the input-width ruler, compute its
fixed-point square-root scale and apply that scale to every adjoint record. -/
theorem directorySqrtPass {I : Type} (n : I → ℕ) (hn : ∀ i, 2 ≤ n i)
    (hv : ∀ i, ValidDirectory (addressBits (n i)))
    (u : (i : I) → Fin (capacity (n i)) → Record (addressBits (n i))) :
    Space.BoundedTask (fun i => (capacity (n i)+1)*GridTask.recordCost (addressBits (n i))) n
      (fun i => send (tally (n i), List.ofFn fun j => Dusk.mark (u i j)))
      (fun i => send (tally (n i), List.ofFn fun j =>
        Dusk.mark (multiply (addressBits (n i)) (directoryScale (addressBits (n i))) (u i j)))) :=
  scaleArrayFromHeader n hn (fun i => directoryScale (addressBits (n i))) u (directorySqrtTask n hn hv)

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateGuard
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extending a large-input multiplication program to every positive width

The width comparison is one linear scan. On each of the finitely many short widths,
the ordinary exact product command has bounded time and stack height.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code Space

private theorem input_count (i : MultiplicationInput) : (send i.operands).count = 4*i.width+3 := by
  change size i.operands = _
  rw [size_prod, Bits.size_word, Bits.size_word, ← i.val.property]
  change 2*i.width+1+(2*i.width+1)+1 = _
  omega

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterConstructors
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_count _root_.OAI.Computability.IntegerMultiplication.Code.Task.forest_send _root_.OAI.Computability.IntegerMultiplication.Code.size_append_right _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common-register constructors for P192 commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterWitness
open IntegerMultiplication Code

namespace Easy
variable {X Y Z : Type*} [Codec X] [Codec Y] [Codec Z] {R : ℕ}
variable {f : X → Y} {g : Y → Z}

theorem identity : Easy R (id (α := X)) :=
  (
      Exists.intro Prog.pass
        ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R Prog.pass),
          Exists.intro 1 fun (x : X) (env : Env) (r : Deck) =>
            Fits.mono (Fits.pass (pile 0 (send x) r))
              (Eq.mpr (id (congrArg (fun (_a : ℕ) => 1 ≤ _a) (one_mul (size x + 1)))) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≤ size x + 1)))⟩)

theorem clone (hR : 3 ≤ R) : Easy R (fun x : X => (x,x)) :=
  (
      Exists.intro (Prog.join (Code.clone 0 1 2) (Prog.join (move 1 0 2) (pack 0)))
        ⟨(by open OAI.Computability.IntegerMultiplication OAI.Computability.NearSquareRoot.CommonRegisters in solve | assumption | simp [OAI.Computability.NearSquareRoot.CommonRegisters.Within, Code.move, Code.clone, Code.discard, Code.forward, Code.forwardBody, Code.flood, Code.pack, Code.give, *] <;> omega : CommonRegisters.Within R (Prog.join (Code.clone 0 1 2) (Prog.join (move 1 0 2) (pack 0)))),
          Exists.intro 100 fun (x : X) (env : Env) (r : Deck) =>
            have ha := fits_clone ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 1)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1)) (send x) env r;
            have hb := fits_move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 0)) (send x) env (pile 0 (send x) r);
            Fits.mono
              (Fits.join
                (Eq.mp
                  (congrArg (fun (_a : Deck) => Fits env (Code.clone 0 1 2) (pile 0 (send x) r) _a (45 * (send x).count))
                    (pile_comm 0 (send x) r 1 (send x) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1))))
                  ha)
                (Fits.join hb (fits_pack (send x) (send x) r 0 env)))
              (id ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 45 * (send x).count + (42 * (send x).count + 1 + 2) + 2 ≤ 100 * ((send x).count + 1))))⟩)

end Easy

end RegisterWitness

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamily
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Computable families of register-bounded linear tree commands

The command file depends effectively on its parameter. The running-time
constant may depend on that same parameter, and the occupied register
indices have a common bound across the entire family.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

variable {P Q X Y Z : Type} [Primcodable P] [Primcodable Q] [Codec X] [Codec Y] [Codec Z] {R : ℕ}

theorem Runs.comp {c d : Cmd} {f : X → Y} {g : Y → Z} (hs : Runs c f) (ht : Runs d g) :
    Runs (c.join d) (fun x => g (f x)) := by
  have fe : Code.Easy f := ⟨c,hs⟩
  obtain ⟨k,hk⟩ := fe.length
  obtain ⟨u,hu⟩ := hs
  obtain ⟨v,hv⟩ := ht
  refine ⟨u+v*(k+1)+2,fun x env r => ((hu x env r).join (hv (f x) env r)).mono ?_⟩
  have he : size (f x)+1 ≤ (k+1)*(size x+1) := by
    have h := hk x
    simp only [Nat.succ_mul, Nat.mul_succ] at *
    omega
  have hv' := Nat.mul_le_mul_left v he
  simpa only [Nat.add_mul, Nat.mul_assoc] using
    (show u*(size x+1) + v*(size (f x)+1)+2 ≤
      (u+v*(k+1)+2)*(size x+1) by
        rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
        omega)

namespace Family

theorem fixed {f : X → Y} (h : RegisterWitness.Easy R f) :
    Family R (fun _ : P => f) := by
  obtain ⟨c,hR,hc⟩ := h
  exact ⟨fun _ => c,effective_const ltr c,fun _ => ⟨hR,hc⟩⟩

theorem identity : Family R (fun _ : P => id (α := X)) := fixed RegisterWitness.Easy.identity

theorem comp {f : P → X → Y} {g : P → Y → Z} (hf : Family R f) (hg : Family R g) :
    Family R (fun p x => g p (f p x)) := by
  obtain ⟨c,ce,cs⟩ := hf
  obtain ⟨d,de,ds⟩ := hg
  refine ⟨fun p => .join (c p) (d p),ce.join de,fun p => ⟨⟨(cs p).1,(ds p).1⟩,?_⟩⟩
  exact Runs.comp (cs p).2 (ds p).2

end Family
end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyProduct
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateOption _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateProd _root_.OAI.Computability.IntegerMultiplication.Code.instFiniteStateSum _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Product constructors for effective linear commands -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

variable {P X Y Z : Type} [Primcodable P] [Codec X] [Codec Y] [Codec Z] {R : ℕ}

theorem Runs.left {c : Cmd} {f : X → Y} (h : Runs c f) :
    Runs (leftCmd c) (fun x : X × Z => (f x.1,x.2)) := by
  obtain ⟨C,hc⟩ := h
  refine ⟨C+7, fun x env r => ?_⟩
  apply (fits_pair ((hc x.1 env (pile 0 (send x.2) r)).join (fits_pack _ _ _ _ _))).mono
  rw [size_prod, Nat.add_mul]
  have hc' := Nat.mul_le_mul_left C (show size x.1+1 ≤ size x.1+size x.2+1+1 by omega)
  omega

theorem Runs.right {c : Cmd} {f : X → Y} (h : Runs c f) :
    Runs (rightCmd c) (fun x : Z × X => (x.1,f x.2)) := by
  obtain ⟨C,hc⟩ := h
  refine ⟨91+C,fun x env r => ?_⟩
  have h₁ := fits_move (i := 0) (u := 2) (j := 1) (by decide) (by decide) (send x.1) env (pile 0 (send x.2) r)
  have h₂ := hc x.2 env (pile 1 (send x.1) r)
  rw [pile_comm 1 _ r 0 _ (by decide)] at h₁
  have h₃ := fits_move (i := 1) (u := 2) (j := 0) (by decide) (by decide) (send x.1) env (pile 0 (send (f x.2)) r)
  rw [pile_comm 1 _ r 0 _ (by decide)] at h₃
  refine (fits_pair (h₁.join (h₂.join (h₃.join (fits_pack _ _ _ _ _))))).mono ?_
  rw [size_prod, Nat.add_mul]
  have hc' := Nat.mul_le_mul_left C (show size x.2+1 ≤ size x.1+size x.2+1+1 by omega)
  have hsize : (send x.1).count = size x.1 := rfl
  rw [hsize]
  omega

namespace Family

theorem left {f : P → X → Y} (hR : 1 ≤ R) (h : Family R f) :
    Family R (fun p (x : X × Z) => (f p x.1,x.2)) := by
  obtain ⟨c,he,hc⟩ := h
  exact ⟨_,effective_left he,fun p => ⟨within_left hR (hc p).1, (hc p).2.left⟩⟩

theorem right {f : P → X → Y} (hR : 3 ≤ R) (h : Family R f) :
    Family R (fun p (x : Z × X) => (x.1,f p x.2)) := by
  obtain ⟨c,he,hc⟩ := h
  exact ⟨_,effective_right he,fun p => ⟨within_right hR (hc p).1, (hc p).2.right⟩⟩

theorem pair {f : P → X → Y} {g : P → X → Z} (hR : 3 ≤ R) (h : Family R f) (h' : Family R g) :
    Family R (fun p x => (f p x,g p x)) :=
  ((fixed (RegisterWitness.Easy.clone hR)).comp (left (by omega) h)).comp (right hR h')

end Family
end KernelEffectiveFamily

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterSelect
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteFiber _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite-state selection on an absolute register bank

A parser may branch on an arbitrarily large finite state or fixed tree-depth
bound. Its only data operation uses the designated input register. A clock
majorant for its continuations can depend on the finite table.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace RegisterSelect
open IntegerMultiplication Code CommonRegisters RegisterWitness Filter

theorem checked_eventually {P : Cmd → Prop} (h : ∃ c, P c) : ∀ᶠ R in atTop, Checked R P := by
  obtain ⟨c,hc⟩ := h
  filter_upwards [within_eventually c] with R hR
  exact ⟨c,hR,hc⟩

theorem easy_eventually {X Y : Type*} [Codec X] [Codec Y] {f : X → Y}
    (h : Code.Easy f) : ∀ᶠ R in atTop, RegisterWitness.Easy R f :=
  checked_eventually h

end RegisterSelect

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateEffectiveTask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective families with simultaneous time and live-stack bounds -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveBoundedTask

open IntegerMultiplication Code CommonRegisters GeneratorSyntax Space Filter

namespace Runs

variable {I : Type} {c d : Cmd} {t s : I → ℕ} {u v w z : I → Tree}

/-! The following restate the generic bounded-task constructions for the
specific commands that they build. -/

theorem pairCalls (ht : ∀ i, s i ≤ t i) (f : Runs c t s u v) (g : Runs d t s w z)
    (room : ∀ i, (w i).count ≤ 75000*(s i+1) ∧ (v i).count ≤ 75000*(s i+1)) :
    Runs ((KernelEffectiveFamily.leftCmd c).join (KernelEffectiveFamily.rightCmd d)) t s
      (fun i => .fork (u i) (w i)) (fun i => .fork (v i) (z i)) :=
  by
  have f' : Runs (KernelEffectiveFamily.leftCmd c) t s (fun i => .fork (u i) (w i))
      (fun i => .fork (v i) (w i)) :=
    explicit_bound (explicit_left f w) 75001 75001
      (fun i => by have := (room i).1; have := ht i; omega) (fun i => by have := (room i).1; omega)
  have g' : Runs (KernelEffectiveFamily.rightCmd d) t s (fun i => .fork (v i) (w i))
      (fun i => .fork (v i) (z i)) :=
    explicit_bound (explicit_right g v) 75001 75001
      (fun i => by have := (room i).2; have := ht i; omega) (fun i => by have := (room i).2; omega)
  exact sequence f' g'

end Runs

namespace Family

variable {P : Type} [Primcodable P] {I J : P → Type} {t s : ∀ p, I p → ℕ}
  {u v w z : ∀ p, I p → Tree}

theorem pairCalls (h : ∀ p i, s p i ≤ t p i) (f : Family t s u v) (g : Family t s w z)
    (room : ∀ p i, (w p i).count ≤ 75000*(s p i+1) ∧ (v p i).count ≤ 75000*(s p i+1)) :
    Family t s (fun p i => .fork (u p i) (w p i)) (fun p i => .fork (v p i) (z p i)) := by
  obtain ⟨c,R,ce,_,hc⟩ := f
  obtain ⟨d,S,de,_,hd⟩ := g
  let W := max 3 (max R S)
  have h₃ : 3 ≤ W := le_max_left ..
  have rW : R ≤ W := (le_max_left R S).trans (le_max_right ..)
  have sW : S ≤ W := (le_max_right R S).trans (le_max_right ..)
  refine ⟨_,W,(KernelEffectiveFamily.effective_left ce).join (KernelEffectiveFamily.effective_right de),
    by omega,fun p => ⟨⟨?_,?_⟩,(hc p).2.pairCalls (h p) (hd p).2 (room p)⟩⟩
  · exact KernelEffectiveFamily.within_left (by omega) (RegisterSelect.within_mono rW _ (hc p).1)
  · exact KernelEffectiveFamily.within_right h₃ (RegisterSelect.within_mono sW _ (hd p).1)

theorem control (tag : ∀ p, I p → Bool)
    (hf : Family (fun p (i : {i // tag p i = false}) => t p i.val) (fun p i => s p i.val)
      (fun p i => u p i.val) (fun p i => v p i.val))
    (ht : Family (fun p (i : {i // tag p i = true}) => t p i.val) (fun p i => s p i.val)
      (fun p i => u p i.val) (fun p i => v p i.val)) :
    Family t (fun p i => s p i+(u p i).count) (fun p i => .fork (.atom (tag p i)) (u p i)) v := by
  obtain ⟨c,R,ce,hR,hc⟩ := hf
  obtain ⟨d,S,de,_,hd⟩ := ht
  let W := max R S
  have hp : 0 < W := hR.trans_le (le_max_left ..)
  refine ⟨fun p => decodeBit (c p) (d p),W,?_,hp,fun p => ⟨?_,(hc p).2.control (tag p) (hd p).2⟩⟩
  · apply KernelEffectiveFamily.effective_splitRoot _ (fun _ => effective_const _ _)
    apply KernelEffectiveFamily.effective_splitRoot _ _ (effective_const _ _)
    intro b
    cases b
    · exact ce
    · exact de
  · apply RegisterWitness.splitRoot_within.mpr
    refine ⟨hp,trivial,trivial,RegisterWitness.splitRoot_within.mpr ⟨hp,?_,?_,trivial⟩⟩
    · exact RegisterSelect.within_mono (le_max_left ..) _ (hc p).1
    · exact RegisterSelect.within_mono (le_max_right ..) _ (hd p).1

end Family
end EffectiveBoundedTask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateArena
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing every candidate tuple with its certified time and arena

The space budget can depend on the tuple and the input width. This admits
correct slow guesses alongside the tuples for which the arena is linear.
The bounds are proofs about one emitted command file for each tuple.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate
open IntegerMultiplication Code DigitPacking FixedPoint Space EffectiveBoundedTask

variable {P : Type} [Primcodable P] (K : P → ℕ)
variable (hv : ∀ p (i : LargeInput (K p)), Directory i.val.width)
variable (plans : ∀ p i, Plan (hv p i)) (c : P → Clocks)

noncomputable section

set_option maxHeartbeats 1800000 in
/-- Effective assembly on the large-width domain. Each constituent besides the
four transports is extracted from a single checked task spanning every candidate
index and every input, yielding a constant program file for that constituent. -/
theorem effective_largeTask_atArena (arena T : P → ℕ → ℕ)
    (hK : ∀ p, 2 ≤ K p) (hnA : ∀ p n, n ≤ arena p n) (hAT : ∀ p n, arena p n ≤ T p n)
    (hT : ∀ p n, (c p).total n ≤ T p n) (ops : EffectiveTransportsAt K hv plans c arena) :
    Family (fun p (i : LargeInput (K p)) => T p i.val.width) (fun p i => arena p i.val.width)
      (fun _ i => send i.val.operands) (fun _ i => send (Lea.answer i.val.operands)) := by
  let L p := LargeInput (K p)
  let n (p : P) (i : L p) := i.val.width
  let x (p : P) (i : L p) := i.val.operands.1
  let y (p : P) (i : L p) := i.val.operands.2
  let t (p : P) (i : L p) := T p (n p i)
  let s (p : P) (i : L p) := arena p (n p i)
  have ns (p : P) (i : L p) : n p i ≤ s p i := hnA p (n p i)
  have st (p : P) (i : L p) : s p i ≤ t p i := hAT p (n p i)
  have hn (p : P) (i : L p) : 2 ≤ n p i := (hK p).trans i.property
  have hy (p : P) (i : L p) : (y p i).length = n p i := i.val.val.property.symm
  have lin (p : P) (i : L p) : n p i ≤ t p i := by
    apply le_trans _ (hT p (n p i))
    dsimp [Clocks.total]
    omega
  have mc (p : P) (i : L p) : productClock (n p i) ≤ t p i := by
    apply le_trans _ (hT p (n p i))
    dsimp [Clocks.total]
    omega
  have rc (p : P) (i : L p) : (c p).route (n p i) ≤ t p i := by
    apply le_trans _ (hT p (n p i))
    dsimp [Clocks.total]
    omega
  have fc (p : P) (i : L p) : (c p).forward (n p i) ≤ t p i := by
    apply le_trans _ (hT p (n p i))
    dsimp [Clocks.total]
    omega
  have jc (p : P) (i : L p) : (c p).inverse (n p i) ≤ t p i := by
    apply le_trans _ (hT p (n p i))
    dsimp [Clocks.total]
    omega
  let a (p : P) (i : L p) := input (hv p i) (x p i)
  let b (p : P) (i : L p) := input (hv p i) (y p i)
  let forward (p : P) (i : L p) z := eval (hv p i) (plans p i).forward (route (hv p i) z)
  let prod (p : P) (i : L p) := pointwise (forward p i (a p i)) (forward p i (b p i))
  let adj (p : P) (i : L p) := eval (hv p i) (plans p i).inverse (prod p i)
  let scaled (p : P) (i : L p) := rescale (n p i) (adj p i)
  let hN (v : Sigma L) := hn v.1 v.2
  let hV (v : Sigma L) := hv v.1 v.2
  have start : Family t n (fun _ i => send i.val.operands)
      (fun p i => .fork (framed (a p i)) (framed (b p i))) := by
    apply Family.joint
    have prep := prepare (fun v : Sigma L => v.2.val.operands) (fun v => hy v.1 v.2) hN hV
    apply (prep.mono (fun v => lin v.1 v.2) (fun _ => le_rfl)).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    intro v
    rw [records_input (hV v) (rfl : (x v.1 v.2).length = n v.1 v.2) (hN v),
      records_input (hV v) (hy v.1 v.2) (hN v)]
    rfl
  have fw (r : ∀ p (i : L p), Array (n p i)) (hr : ∀ p i, Admissible (hv p i) (route (hv p i) (r p i))) :
      Family t s (fun p i => framed (r p i)) (fun p i => framed (forward p i (r p i))) := by
    apply Family.sequence (v := fun p i => framed (route (hv p i) (r p i)))
    · exact (ops.crt.on (fun p (i : L p) => ⟨i,r p i⟩)).mono rc (fun _ _ => le_rfl)
    · exact (ops.fourier.on (fun p (i : L p) => ⟨⟨i,route (hv p i) (r p i)⟩,hr p i⟩)).mono fc (fun _ _ => le_rfl)
  have sizeRoom (p : P) (i : L p) (r : Array (n p i)) : (framed r).count ≤ 75000*(s p i+1) :=
    (framed_size (hn p i) r).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (ns p i)))
  have both := Family.pairCalls st (fw a (fun p i => input_admissible _ (hn p i) _))
    (fw b (fun p i => input_admissible _ (hn p i) _)) (fun p i => ⟨sizeRoom p i _,sizeRoom p i _⟩)
  have mult : Family t n (fun p i => .fork (framed (forward p i (a p i))) (framed (forward p i (b p i))))
      (fun p i => framed (prod p i)) := by
    apply Family.joint
    exact spectralProduct _ _ hN (fun v => lin v.1 v.2) (fun v => mc v.1 v.2) _ _
  have inv : Family t s (fun p i => framed (prod p i)) (fun p i => framed (adj p i)) :=
    (ops.adjoint.on (fun p (i : L p) => ⟨⟨i,prod p i⟩,spectral_admissible_q684 (hv p i) (hn p i) (plans p i) _ _⟩)).mono
      jc (fun _ _ => le_rfl)
  have scale : Family t n (fun p i => framed (adj p i)) (fun p i => framed (scaled p i)) := by
    apply Family.joint
    exact (directorySqrtPass _ hN hV (fun v => adj v.1 v.2)).mono (fun v => mc v.1 v.2) (fun _ => le_rfl)
  have undo : Family t s (fun p i => framed (scaled p i)) (fun p i => framed (afterInverseCRT (hv p i) (scaled p i))) :=
    (ops.undoCRT.on (fun p (i : L p) => ⟨i,scaled p i⟩)).mono rc (fun _ _ => le_rfl)
  have finish : Family t n (fun p i => framed (afterInverseCRT (hv p i) (scaled p i))) (fun _ i => send (Lea.answer i.val.operands)) := by
    apply Family.joint
    obtain ⟨z,hz,out⟩ := readout_q684 _ hN hV (fun v => x v.1 v.2) (fun v => y v.1 v.2)
      (fun v => scaled v.1 v.2) (fun _ => rfl) (fun v => hy v.1 v.2)
      (fun v => ⟨(plans v.1 v.2).forward,(plans v.1 v.2).inverse,(plans v.1 v.2).fwd_ok,
        (plans v.1 v.2).inv_ok,eval_output_q684 (hV v) _ _ _ _⟩)
    apply (out.mono (fun v => lin v.1 v.2) (fun _ => le_rfl)).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    intro v
    exact congrArg send ((ProductRecovery.product_postcondition_iff _ _ _ rfl (hy v.1 v.2)).mp (hz v))
  have same (p : P) (i : L p) : t p i ≤ t p i := le_rfl
  exact ((((((start.mono same ns).sequence both).sequence (mult.mono same ns)).sequence inv).sequence
    (scale.mono same ns)).sequence undo).sequence (finish.mono same ns)

end
end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_ScheduleRegisterLoom
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.RegisterWitness.splitRoot_within _root_.OAI.Computability.NearSquareRoot.Schoolbook.raw_zero _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed-register selection in a P192 finite series

The selected rank changes the control sequence. Each step consumes and discards
one preceding tree, and the final step copies the selected tree across the
remaining suffix. The three registers and the linear clock are independent
of the rank, number of fields, and field shapes.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace LoomRegisters

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open CommonRegisters Space

theorem discard_within {R i : ℕ} (hi : i < R) : Within R (discard i) :=
  forward_within hi (by simp)

end LoomRegisters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelEffectiveFamilyTally
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting a parameter-dependent unary literal -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelEffectiveFamily.Family

open IntegerMultiplication Code CommonRegisters GeneratorSyntax

theorem tally {P X : Type} [Primcodable P] [Codec X] {R : ℕ} (hR : 1 ≤ R)
    (n : P → ℕ) (hn : Computable n) :
    Family R (fun p => fun _ : X => Code.tally (n p)) := by
  let ruler (p : P) := send (Code.tally (n p))
  refine ⟨fun p => (discard 0).join (Task.prepare 0 (ruler p)),
    (effective_const ltr _).join (PhysicalWalshCompile.effective_tally_prepare.comp hn),?_⟩
  intro p
  refine ⟨⟨LoomRegisters.discard_within hR, (RegisterWitness.prepare_within _).mpr hR⟩,
    20+5*(ruler p).count,fun x env r => ?_⟩
  change Fits env _ (pile 0 (send x) r) (pile 0 (ruler p) r) (_*((send x).count+1))
  apply ((fits_discard _ _ _ _).join (Task.fits_prepare 0 (ruler p) env r)).mono
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

end KernelEffectiveFamily.Family

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateEffectiveGuard
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective width tests and the common finite-input fallback -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code Space CommonRegisters GeneratorSyntax EffectiveBoundedTask Filter
open _root_.OAI.Computability.IntegerMultiplication (fastHome)
open _root_.OAI.Computability.IntegerMultiplication (capS)
open _root_.OAI.Computability.NearSquareRoot.FixedCandidate (input_count)

variable {P : Type} [Primcodable P]

/-- The threshold is computed while emitting the candidate program. The
resulting file performs a linear scan, preserving the operands under its flag. -/
private theorem effective_tag (K : P → ℕ) (hK : Computable K) :
    Family (fun _ (i : MultiplicationInput) => i.width) (fun _ i => i.width)
      (fun _ i => send i.operands) (fun p i => .fork (.atom (tags (K p) i)) (send i.operands)) := by
  let flag (p : P) (x : Interface.Pair) := (Iter.small (x.1,tally (K p)),x)
  obtain ⟨R,hR,hF,hS⟩ : ∃ R, 3 ≤ R ∧ RegisterWitness.Easy R (Prod.fst (β := Bits.Word) (α := Bits.Word)) ∧
      RegisterWitness.Easy R (Iter.small (X := Bool) (Y := Unit)) := by
    exact ((eventually_ge_atTop (3:ℕ)).and ((RegisterSelect.easy_eventually Easy.fst).and
      (RegisterSelect.easy_eventually Iter.small_easy))).exists
  have scan : KernelEffectiveFamily.Family R flag :=
    (((KernelEffectiveFamily.Family.fixed hF).pair hR (KernelEffectiveFamily.Family.tally (by omega) K hK)).comp
      (KernelEffectiveFamily.Family.fixed hS)).pair hR KernelEffectiveFamily.Family.identity
  obtain ⟨cmd,he,h⟩ := scan
  refine ⟨cmd,R,he,by omega,fun p => ⟨(h p).1,?_⟩⟩
  have rr : Runs (cmd p) (fun i : MultiplicationInput => size i.operands)
      (fun i => (send i.operands).count+size i.operands)
      (fun i => send i.operands) (fun i => send (flag p i.operands)) := by
    obtain ⟨C,hc⟩ := (h p).2
    exact Runs.of_time ⟨C,fun i => hc i.operands⟩
  have eq (i : MultiplicationInput) : flag p i.operands =
      (tags (K p) i, i.operands) := by simp [flag,Iter.small,tags,n0,v,MultiplicationInput.operands]
  simp_rw [eq] at rr
  apply rr.bound 5 9
  · intro i
    change (send i.operands).count+1 ≤ 5*(i.width+1)
    rw [input_count]
    omega
  · intro i
    change (send i.operands).count+(send i.operands).count+1 ≤ 9*(i.width+1)
    rw [input_count]
    omega

/-- The polynomial-time ordinary multiplier has one syntax file for all
thresholds. Its finite-domain clock constant may depend on the outer index. -/
private theorem effective_short (K : P → ℕ) :
    Family (fun p (_ : shortS (K p)) => 0) (fun _ i => MultiplicationInput.width i.val)
      (fun _ i => send (MultiplicationInput.operands i.val))
      (fun _ i => send (Lea.answer (MultiplicationInput.operands i.val))) := by
  obtain ⟨t,⟨degree,A,hA⟩,c,C,hc⟩ := fastHome
  apply Family.fixed_run c
  intro p
  let M := A*(8*(K p+1)+1)^degree
  have clock (i : shortS (K p)) : t (v i.val) ≤ M :=
    (hA _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (capS (K p) i)) _))
  have rr : Runs c (fun i : shortS (K p) => t (v i.val))
      (fun i => (send (v i.val)).count+t (v i.val))
      (fun i => send (v i.val)) (fun i => send (Lea.answer (v i.val))) :=
    Runs.of_time ⟨C,fun i => hc (v i.val)⟩
  apply rr.bound (M+1) (M+5)
  · intro i
    simpa using Nat.succ_le_succ (clock i)
  · intro i
    change (send (MultiplicationInput.operands i.val)).count + t (v i.val) + 1 ≤ _
    rw [input_count]
    have hh := clock i
    have room := Nat.mul_le_mul_left (M+5) (show 1 ≤ MultiplicationInput.width i.val+1 by omega)
    rw [Nat.mul_one] at room
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
    omega

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateArenaRelease
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective protected-search candidates, including slow parameter guesses -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate

open IntegerMultiplication Code Space CommonRegisters GeneratorSyntax EffectiveBoundedTask Filter
open _root_.OAI.Computability.NearSquareRoot.FixedCandidate (effective_tag)
open _root_.OAI.Computability.NearSquareRoot.FixedCandidate (effective_short)
open _root_.OAI.Computability.NearSquareRoot.FixedCandidate (input_count)

variable {P : Type} [Primcodable P]

/-- The guard and ordinary finite-prefix branch keep their fixed commands.
The fast branch can have a width-dependent arena for every outer guess. -/
theorem effective_all_widths_atArena (K : P → ℕ) (hK : Computable K) (T A : P → ℕ → ℕ)
    (ha : ∀ p n, n ≤ A p n)
    (fast : Family (fun p (i : LargeInput (K p)) => T p i.val.width) (fun p i => A p i.val.width)
      (fun _ i => send i.val.operands) (fun _ i => send (Lea.answer i.val.operands))) :
    Family (fun p (i : MultiplicationInput) => i.width+T p i.width) (fun p i => 21*i.width+A p i.width)
      (fun _ i => send i.operands) (fun _ i => send (Lea.answer i.operands)) := by
  let t (p : P) (i : MultiplicationInput) := i.width + T p i.width
  let s (p : P) (i : MultiplicationInput) := 21*i.width+A p i.width
  have large := fast.on (fun p (i : longS (K p)) =>
    (⟨i.val,Nat.le_of_not_gt (of_decide_eq_false i.property)⟩ : LargeInput (K p)))
  have act := Family.control (t := t) (s := fun p (i : MultiplicationInput) => A p i.width)
    (u := fun _ (i : MultiplicationInput) => send i.operands) (v := fun _ i => send (Lea.answer i.operands))
    (fun p (i : MultiplicationInput) => tags (K p) i)
    (large.mono (fun p i => by dsimp [t]; omega) (fun _ _ => le_rfl))
    ((effective_short K).mono (fun _ _ => Nat.zero_le _) (fun p i => ha p (MultiplicationInput.width i.val)))
  change Family t s _ _
  apply Family.sequence (v := fun p (i : MultiplicationInput) => .fork (.atom (tags (K p) i)) (send i.operands))
  · exact (effective_tag K hK).mono (fun _ _ => Nat.le_add_right ..)
      (fun p i => by change i.width ≤ 21*i.width+A p i.width; omega)
  · apply act.mono (fun _ _ => le_rfl)
    intro p i
    change A p i.width + (send i.operands).count ≤ 21*i.width+A p i.width
    rw [input_count]
    have positive : 1 ≤ i.width := i.property
    omega

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateTuples
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the physical permutation and Walsh rows on every parameter tuple -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace EffectiveBoundedTask.Family

open IntegerMultiplication Code GeneratorSyntax

/-- Reindex emitted programs through a computable enumeration. The input sets,
logical data and resource bounds are allowed to depend on the original index. -/
theorem reindex {P Q : Type} [Primcodable P] [Primcodable Q] {I : P → Type}
    {t s : ∀ p, I p → ℕ} {u v : ∀ p, I p → Tree} (h : EffectiveBoundedTask.Family t s u v)
    (e : Q → P) (he : Computable e) :
    EffectiveBoundedTask.Family (fun q => t (e q)) (fun q => s (e q))
      (fun q => u (e q)) (fun q => v (e q)) := by
  obtain ⟨c,R,hc,hR,runs⟩ := h
  exact ⟨c ∘ e,R,hc.comp he,hR,fun q => runs (e q)⟩

end EffectiveBoundedTask.Family

namespace FixedCandidate

open IntegerMultiplication Code DigitPacking FixedPoint FixedLayer EffectiveBoundedTask Filter

/-- Two running CRT commands plus directional permutation and Walsh row
commands supply the actual generated arithmetic files. Any computable
enumeration can be used, including triples of arbitrary reserve guesses. -/
theorem arenaFiles_of_rows_q684_oai {P : Type} [Primcodable P] (enum : ℕ → P) (he : Computable enum)
    (K : P → ℕ) (hK : Computable K) (hN : ∀ p, 2 ≤ K p)
    (hv : ∀ p (i : LargeInput (K p)), Directory i.val.width)
    (hd : ∀ p (i : LargeInput (K p)), 4 ≤ (box i.val.width).length)
    (hk : ∀ p (i : LargeInput (K p)), 1024 ≤ addressBits i.val.width)
    (A routeTick rowTick : P → ℕ → ℕ) (ha : ∀ p n, n ≤ A p n)
    (lin : ∀ p (i : LargeInput (K p)), A p i.val.width ≤ rowTick p i.val.width)
    (hl : ∀ p (i : LargeInput (K p)), phaseClock i.val.width ≤ rowTick p i.val.width)
    (crt : EffectiveCRTAt K A routeTick (fun p i => route (hv p i)))
    (undo : EffectiveCRTAt K A routeTick (fun p i => afterInverseCRT (hv p i)))
    (perm : ∀ dir : Bool, EffectiveImplementsAt (fun p (i : LargeInput (K p)) => i.val.width) hv
      (fun _ _ => dir) hd A rowTick .permutation)
    (walsh : ∀ dir : Bool, EffectiveImplementsAt (fun p (i : LargeInput (K p)) => i.val.width) hv
      (fun _ _ => dir) hd A rowTick .walsh) :
    Nonempty (ArenaFiles
      (fun j => clockAt (rowClocks (routeTick (enum j)) (rowTick (enum j))) (A (enum j)))
      (fun j => arenaAt (A (enum j)))) := by
  obtain ⟨plans,F,J⟩ := effectivePlansAt_q684 K hN hv hd hk A rowTick (fun p i => ha p i.val.width)
    lin hl perm walsh
  let c p := rowClocks (routeTick p) (rowTick p)
  let T p n := (c p).total n+A p n
  have ops : EffectiveTransportsAt K hv plans c A := ⟨crt,undo,F,J⟩
  have large := effective_largeTask_atArena K hv plans c A T hN ha (fun _ _ => Nat.le_add_left ..)
    (fun _ _ => Nat.le_add_right ..) ops
  have full := (effective_all_widths_atArena K hK T A ha large).reindex enum he
  obtain ⟨cmd,R,ce,hR,ok⟩ := full
  choose coeff body using fun p => (ok p).2
  exact ⟨⟨R,hR,cmd,ce,fun p => (ok p).1,coeff,body⟩⟩

end FixedCandidate

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.FixedCandidate.arenaFiles_of_rows_q684_oai := @OAI.Computability.NearSquareRoot.FixedCandidate.arenaFiles_of_rows_q684_oai
