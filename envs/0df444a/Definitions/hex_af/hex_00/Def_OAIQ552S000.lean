-- Prove2me | Definitions.hex_af.hex_00.Def_OAIQ552S000
-- name    : OAIQ552S000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T20:08:25.762161+00:00
-- url     : https://prove2.me/theorems/af0053e5-66d4-57fd-a922-2e2d21b6a662
-- title:
--   Definitions bundle OAIQ552S000 of the split of OpenAI, An exponential bound for sunflowers (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Combinatorics.Sunflower.erdosRadoSunflower`, carved from OpenAI's openai/math development (OpenAI, *An exponential bound for sunflowers (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 286 declarations of OpenAI's Lean: 103 definitions, 6 inductive types or structures, 20 instances and 157 theorems. The definitions and types are `OAI.Combinatorics.Sunflower.Admissible`, `OAI.Combinatorics.Sunflower.Binary.Direction`, `OAI.Combinatorics.Sunflower.Binary.Word`, `OAI.Combinatorics.Sunflower.Binary.alphabetEmbedding`, `OAI.Combinatorics.Sunflower.Binary.difference`, `OAI.Combinatorics.Sunflower.Binary.pairName`, `OAI.Combinatorics.Sunflower.Binary.pivot`, `OAI.Combinatorics.Sunflower.BroadcastCode`, `OAI.Combinatorics.Sunflower.BroadcastCode.dot`, `OAI.Combinatorics.Sunflower.BroadcastParameters.bits`, `OAI.Combinatorics.Sunflower.BroadcastParameters.depth`, `OAI.Combinatorics.Sunflower.BroadcastParameters.dim`, `OAI.Combinatorics.Sunflower.BroadcastParameters.modulus`, `OAI.Combinatorics.Sunflower.BroadcastParameters.side`, `OAI.Combinatorics.Sunflower.Broadcasts`, `OAI.Combinatorics.Sunflower.Comparison.Compatible`, `OAI.Combinatorics.Sunflower.Comparison.Device`, `OAI.Combinatorics.Sunflower.Comparison.Device.cost`, `OAI.Combinatorics.Sunflower.Comparison.Device.out`, `OAI.Combinatorics.Sunflower.Comparison.Device.parallel`, `OAI.Combinatorics.Sunflower.Comparison.Device.pre`, `OAI.Combinatorics.Sunflower.Comparison.Device.unit`, `OAI.Combinatorics.Sunflower.Comparison.fiber`, `OAI.Combinatorics.Sunflower.Comparison.groupTensor`, `OAI.Combinatorics.Sunflower.Control.Map`, `OAI.Combinatorics.Sunflower.Control.diffMap`, `OAI.Combinatorics.Sunflower.Control.eval`, `OAI.Combinatorics.Sunflower.Control.idMap`, `OAI.Combinatorics.Sunflower.Control.pre`, `OAI.Combinatorics.Sunflower.Control.prodMap`, `OAI.Combinatorics.Sunflower.Control.retainMap`, `OAI.Combinatorics.Sunflower.Copy.Bits`, `OAI.Combinatorics.Sunflower.Copy.input`, `OAI.Combinatorics.Sunflower.Copy.matrix`, `OAI.Combinatorics.Sunflower.Copy.returned`, `OAI.Combinatorics.Sunflower.Copy.sign`, `OAI.Combinatorics.Sunflower.CorrectionMaps`, `OAI.Combinatorics.Sunflower.EqualityMaps`, `OAI.Combinatorics.Sunflower.HasSunflower`, `OAI.Combinatorics.Sunflower.IsAnchorRule` and 69 more.
--
--   **Sources.** They come from these modules of lean/OAI/Combinatorics, lean/OAI/LinearAlgebra, in whole or in part: `SpectralBooks_Crossing`, `SpectralBooks_MaskDiagonal`, `SpectralBooks_MaskDiagonalPrice`, `SpectralBooks_RawLogPrice`, `SpectralBooks_SiteTensor_AddLaws`, `SpectralBooks_SiteTensor_Distrib`, `SpectralBooks_SiteTensor_MulLaws`, `SpectralBooks_SiteTensor_Ops`, `SpectralBooks_SiteTensor_Product`, `SpectralBooks_SiteTensor_Quotient`, `SpectralBooks_SiteTensor_Raw`, `SpectralBooks_SiteTensor_Restriction`, `SpectralBooks_SiteTensor_Sum`, `SpectralBooks_SiteTensor_SumDef`, `SpectralBooks_SiteTensor_TensorGrouping`, `SpectralBooks_SpectralSpace`, `SpectralBooks_Spectrum`, `SpectralBooks_TensorGroupRaw`, `SpectralBooks_TensorSemiring`, `SpectralBooks_Width`, `Sunflower_Alphabet`, `Sunflower_Basic`, `Sunflower_Binary`, `Sunflower_Broadcast`, `Sunflower_BroadcastCode`, `Sunflower_BroadcastParameters`, `Sunflower_ColorCount`, `Sunflower_Comparison`, `Sunflower_Control`, `Sunflower_Copy`, `Sunflower_CorrectionSpec`, `Sunflower_Filter`, `Sunflower_Fourier`, `Sunflower_Placement`, `Sunflower_Placement_RuleSites`, `Sunflower_Placement_Rules`, `Sunflower_Placement_Sites`, `Sunflower_Planar`, `Sunflower_Prices`, `Sunflower_RuleDevices`, `Sunflower_Rules`, `Sunflower_Tensor`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the statement `OAI.Combinatorics.Sunflower.exists_planar_point`; the proof of `OAI.Combinatorics.Sunflower.erdosRadoSunflower`.
-- source:
--   OpenAI, An exponential bound for sunflowers (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Combinatorics, lean/OAI/LinearAlgebra at commit 3344da5

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.Real.Lemmas

section
-- module Solutions.OAIQ552.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h

/-- Mathlib's newer `TensorProduct.inductionOn` (no `zero` case: it is the `tmul` case at
`0 ⊗ₜ 0`); ours has only `TensorProduct.induction_on`, which asks for one. Not named
`TensorProduct.inductionOn`: inside `namespace OAI` that would make `open TensorProduct` open
`OAI.TensorProduct` instead of Mathlib's. -/
@[elab_as_elim]
theorem tensorInductionOn {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {motive : TensorProduct R M N → Prop} (z : TensorProduct R M N)
    (tmul : ∀ x y, motive (TensorProduct.tmul R x y))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.induction_on z (by simpa using tmul 0 0) tmul add
/-- Mathlib's newer case names for `FreeGroup.induction_on` (`one`, where ours says `C1`). -/
@[elab_as_elim]
theorem freeGroupInductionOn {α : Type*} {C : FreeGroup α → Prop} (z : FreeGroup α) (one : C 1)
    (of : ∀ x, C (FreeGroup.of x)) (inv_of : ∀ x, C (FreeGroup.of x) → C (FreeGroup.of x)⁻¹)
    (mul : ∀ x y, C x → C y → C (x * y)) : C z :=
  FreeGroup.induction_on z one of inv_of mul
/-- The first projection of a probability measure on a product: found by instance search in d13f23b
(total `Measure.map`), here a measurable map. -/
instance isProbabilityMeasure_map_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.fst) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
instance isProbabilityMeasure_map_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : MeasureTheory.Measure (α × β)} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Prod.snd) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
instance isProbabilityMeasure_map_subtype_val {α : Type*} [MeasurableSpace α] {p : α → Prop}
    {μ : MeasureTheory.Measure {a // p a}} [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (μ.map Subtype.val) :=
  MeasureTheory.Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
/-- Mathlib d13f23b's `YoungDiagram.card_transpose`. -/
@[simp]
theorem _root_.YoungDiagram.card_transpose (μ : YoungDiagram) : μ.transpose.card = μ.card := by
  unfold YoungDiagram.card
  apply Finset.card_bij (fun c _ => c.swap)
  · intro c hc
    have : c ∈ μ.transpose := hc
    rw [YoungDiagram.mem_transpose] at this
    exact this
  · intro a _ b _ h
    simpa using h
  · intro b hb
    refine ⟨b.swap, ?_, by simp⟩
    show b.swap ∈ μ.transpose
    rw [YoungDiagram.mem_transpose]
    simpa using hb
/-- For a measurable equivalence `e`, `IsProbabilityMeasure (μ.map e)` is found by instance search
(Mathlib d13f23b finds it for every map `f`: there `Measure.map` of a non-measurable map is a Dirac
mass, here it is `0`, so only the measurable case can be shimmed). -/
instance isProbabilityMeasure_map_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure μ]
    (e : α ≃ᵐ β) : MeasureTheory.IsProbabilityMeasure (μ.map e) :=
  MeasureTheory.Measure.isProbabilityMeasure_map e.measurable.aemeasurable
/-- `simp` closes `2 ≤ ∞` in `WithTop ℕ∞` (the smoothness order) in Mathlib d13f23b; ours has the
lemma only for `1` and casts (AffineBernstein, `isSymmSndFDerivAt (by simp)`, 2026-10-26). -/
@[simp]
theorem ofNat_le_infty (n : ℕ) [n.AtLeastTwo] : (no_index (OfNat.ofNat n) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  ENat.LEInfty.out
section Y
instance closedSubmoduleNormedAddCommGroup {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedAddCommGroup K :=
  inferInstanceAs (NormedAddCommGroup K.toSubmodule)
instance closedSubmoduleNormedSpace {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : NormedSpace 𝕜 K :=
  inferInstanceAs (NormedSpace 𝕜 K.toSubmodule)
instance closedSubmoduleInner {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (K : ClosedSubmodule 𝕜 E) : InnerProductSpace 𝕜 K :=
  inferInstanceAs (InnerProductSpace 𝕜 K.toSubmodule)
end Y

/-- The underlying ⋆-subalgebra of a von Neumann algebra is norm closed, found by instance search in
d13f23b (Kadison similarity, oaiq-075). -/
instance vonNeumannToStarSubalgebraIsClosed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : VonNeumannAlgebra H) : IsClosed (P.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  have := Set.isClosed_centralizer (Set.centralizer (P.carrier))
  rw [P.centralizer_centralizer'] at this
  exact this
/-- A closed non-unital ⋆-subalgebra of a C⋆-algebra is star ordered (d13f23b's `Subtype.starOrderedRing` is an
instance for every closed non-unital ⋆-subalgebra class; OpenAI's projection corners rely on it, q360). -/
instance nonUnitalStarSubalgebraStarOrderedRing {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : NonUnitalStarSubalgebra ℂ A) [IsClosed (S : Set A)] : StarOrderedRing S := by
  refine StarOrderedRing.of_nonneg_iff' (fun {a b} h c => ?_) (fun {s} => ?_)
  · show ((c : A) + (a : A)) ≤ (c : A) + (b : A)
    exact add_le_add le_rfl (show (a : A) ≤ (b : A) from h)
  · constructor
    · intro hs
      have hs' : (0 : A) ≤ (s : A) := hs
      have hmem : CFC.sqrt (s : A) ∈ S := by
        rw [CFC.sqrt_eq_real_sqrt _ hs']
        exact cfcₙ_mem (𝕜 := ℝ) (𝕜' := ℂ) (s := S) _ s.property
      refine ⟨⟨CFC.sqrt (s : A), hmem⟩, Subtype.ext ?_⟩
      show (s : A) = star (CFC.sqrt (s : A)) * CFC.sqrt (s : A)
      rw [CFC.sqrt_nonneg _ |>.isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ hs']
    · rintro ⟨t, rfl⟩
      show (0 : A) ≤ star (t : A) * (t : A)
      exact star_mul_self_nonneg _
/-- A closed commutative ⋆-subalgebra of a C⋆-algebra is a commutative C⋆-algebra, found by instance search
in d13f23b (Kadison similarity, oaiq-075). A def, made a local instance by the port only in modules naming
`CommCStarAlgebra` or `IsMulCommutative` (`oaiport.comm_cstar_line`): as a global instance it made `whnf` time out in
FactorGeneration modules with their own `CStarAlgebra` instances on a subalgebra (oaiq-122). -/
@[reducible]
noncomputable def starSubalgebraCommCStarAlgebra {B : Type*} [CStarAlgebra B] (A : StarSubalgebra ℂ B)
    [IsClosed (A : Set B)] [IsMulCommutative A] : CommCStarAlgebra A :=
  { StarSubalgebra.cstarAlgebra A with
    mul_comm := fun a b => IsMulCommutative.is_comm.comm a b }
section OAIVecLookup
variable {α : Type _}
@[simp] theorem vecCons3_one (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
@[simp] theorem vecCons3_two (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl
@[simp] theorem vecCons4_one (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
@[simp] theorem vecCons4_two (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
@[simp] theorem vecCons4_three (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl
end OAIVecLookup
section OAIVecTail
variable {α : Type _}
@[simp] theorem vecConsTail1_1 (x : α) (f : Fin 1 → α) : (Matrix.vecCons x f : Fin 2 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail2_1 (x : α) (f : Fin 2 → α) : (Matrix.vecCons x f : Fin 3 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail2_2 (x : α) (f : Fin 2 → α) : (Matrix.vecCons x f : Fin 3 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail3_1 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail3_2 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail3_3 (x : α) (f : Fin 3 → α) : (Matrix.vecCons x f : Fin 4 → α) 3 = f 2 := rfl
@[simp] theorem vecConsTail4_1 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 1 = f 0 := rfl
@[simp] theorem vecConsTail4_2 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 2 = f 1 := rfl
@[simp] theorem vecConsTail4_3 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 3 = f 2 := rfl
@[simp] theorem vecConsTail4_4 (x : α) (f : Fin 4 → α) : (Matrix.vecCons x f : Fin 5 → α) 4 = f 3 := rfl
end OAIVecTail
@[simp] theorem fin3_mk_0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
@[simp] theorem fin3_mk_1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
@[simp] theorem fin3_mk_2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
@[simp] theorem fin4_mk_0 (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl
@[simp] theorem fin4_mk_1 (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl
@[simp] theorem fin4_mk_2 (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
@[simp] theorem fin4_mk_3 (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl
@[simp] theorem fin5_mk_0 (h : 0 < 5) : (⟨0, h⟩ : Fin 5) = 0 := rfl
@[simp] theorem fin5_mk_1 (h : 1 < 5) : (⟨1, h⟩ : Fin 5) = 1 := rfl
@[simp] theorem fin5_mk_2 (h : 2 < 5) : (⟨2, h⟩ : Fin 5) = 2 := rfl
@[simp] theorem fin5_mk_3 (h : 3 < 5) : (⟨3, h⟩ : Fin 5) = 3 := rfl
@[simp] theorem fin5_mk_4 (h : 4 < 5) : (⟨4, h⟩ : Fin 5) = 4 := rfl
/-- `norm_num` cannot decide equalities of `Fin` literals here (oaiq-091). -/
@[simp] theorem fin3_lit_0_1 : ((0 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin3_lit_0_2 : ((0 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_1_0 : ((1 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_1_2 : ((1 : Fin 3) = 2) ↔ False := by decide
@[simp] theorem fin3_lit_2_0 : ((2 : Fin 3) = 0) ↔ False := by decide
@[simp] theorem fin3_lit_2_1 : ((2 : Fin 3) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_0_1 : ((0 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_0_2 : ((0 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_0_3 : ((0 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_1_0 : ((1 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_1_2 : ((1 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin4_lit_1_3 : ((1 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_2_0 : ((2 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_2_1 : ((2 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_2_3 : ((2 : Fin 4) = 3) ↔ False := by decide
@[simp] theorem fin4_lit_3_0 : ((3 : Fin 4) = 0) ↔ False := by decide
@[simp] theorem fin4_lit_3_1 : ((3 : Fin 4) = 1) ↔ False := by decide
@[simp] theorem fin4_lit_3_2 : ((3 : Fin 4) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_1 : ((0 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_0_2 : ((0 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_0_3 : ((0 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_0_4 : ((0 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_1_0 : ((1 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_1_2 : ((1 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_1_3 : ((1 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_1_4 : ((1 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_2_0 : ((2 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_2_1 : ((2 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_2_3 : ((2 : Fin 5) = 3) ↔ False := by decide
@[simp] theorem fin5_lit_2_4 : ((2 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_3_0 : ((3 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_3_1 : ((3 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_3_2 : ((3 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_3_4 : ((3 : Fin 5) = 4) ↔ False := by decide
@[simp] theorem fin5_lit_4_0 : ((4 : Fin 5) = 0) ↔ False := by decide
@[simp] theorem fin5_lit_4_1 : ((4 : Fin 5) = 1) ↔ False := by decide
@[simp] theorem fin5_lit_4_2 : ((4 : Fin 5) = 2) ↔ False := by decide
@[simp] theorem fin5_lit_4_3 : ((4 : Fin 5) = 3) ↔ False := by decide
/-- Mathlib d13f23b's `MeasurableSpace Circle` (Mathlib.MeasureTheory.Group.Circle): the subtype structure. A def,
turned on as a local instance in the modules that use the characters `𝐞`/`fourierChar`/`probChar` (q141). -/
@[reducible] def circleMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype (· ∈ Submonoid.unitSphere ℂ)
/-- Mathlib d13f23b's `MeasurableSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean): the product structure
(InvariantIsing, q251). Explicitly named: the platform's `Def_InvariantIsing` declares an anonymous copy of the same
instance. -/
instance _root_.Matrix.compatMeasurableSpace {m n α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs <| MeasurableSpace (m → n → α)
/-- Mathlib d13f23b's `BorelSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean; InvariantIsing, q258). -/
instance _root_.Matrix.compatBorelSpace {m n α : Type*} [Countable m] [Countable n] [MeasurableSpace α]
    [TopologicalSpace α] [SecondCountableTopology α] [BorelSpace α] : BorelSpace (Matrix m n α) :=
  inferInstanceAs <| BorelSpace (m → n → α)
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_Crossing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Expanding a restriction of a power of a direct sum of wires

A wire is given by the sum of the coordinate basis tensors indexed by its possible
bit strings. Direct sum tags those basis tensors at every site, while tensor power
takes tuples of independently chosen basis tensors. We expand arbitrary local linear
images of these tensors into an ordinary sum of networks with the same output legs.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace Crossing

noncomputable section

variable {I : Type*} [Fintype I] {F : Type*} [CommSemiring F]

/-- Coefficients of a tensor presented as a finite sum of coordinate basis tensors. -/
def basisTensor {A : I → Type*} {S : Type*} [Fintype S]
    (term : S → ∀ i, A i) (x : ∀ i, A i) : F :=
  ∑ s, if x = term s then 1 else 0

/-- The matrix-coefficient definition of restriction by local linear maps. -/
def IsRestriction {A B : I → Type*} [∀ i, Fintype (A i)]
    (X : (∀ i, B i) → F) (Y : (∀ i, A i) → F) : Prop :=
  ∃ M : ∀ i, B i → A i → F, ∀ x,
    X x = ∑ a, Y a * ∏ i, M i (x i) (a i)

end
end Crossing

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_SiteTensor_SumDef
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Direct sums in coordinates

The direct sum of tensors extends their coefficient functions by zero along the
two summand inclusions at every site and adds the resulting coefficients.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

noncomputable section

variable {X Y Z K : Type*} [Fintype X]

/-- Push coefficients forward by summing on fibers. -/
def pushCoeff [AddCommMonoid K] (f : X → Y) (T : X → K) (y : Y) : K :=
  ∑ x, if f x = y then T x else 0

/-- Successive pushes sum over the fibers of the composite. -/
theorem pushCoeff_comp [AddCommMonoid K] [Fintype Y]
    (g : Y → Z) (f : X → Y) (T : X → K) :
    pushCoeff g (pushCoeff f T) = pushCoeff (g ∘ f) T := by
  funext z
  unfold pushCoeff
  have hs (y : Y) : (if g y = z then ∑ x, if f x = y then T x else 0 else 0) =
      ∑ x, if g y = z then if f x = y then T x else 0 else 0 := by
    by_cases h : g y = z <;> simp [h]
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- Fiberwise summation preserves addition. -/
theorem pushCoeff_add [AddCommMonoid K] (f : X → Y) (T U : X → K) :
    pushCoeff f (T + U) = pushCoeff f T + pushCoeff f U := by
  funext y
  simp only [pushCoeff, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp

/-- A bijection transports each coefficient to its new index. -/
theorem pushCoeff_equiv [AddCommMonoid K] (e : X ≃ Y) (T : X → K) (y : Y) :
    pushCoeff e T y = T (e.symm y) := by
  simp [pushCoeff, ← e.eq_symm_apply]

/-- Contracting a pushed tensor pulls the test coefficients back. -/
theorem sum_pushCoeff_mul [Semiring K] [Fintype Y] (f : X → Y) (T : X → K) (g : Y → K) :
    ∑ y, pushCoeff f T y * g y = ∑ x, T x * g (f x) := by
  simp only [pushCoeff, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

variable {I : Type*} [Fintype I] {A B : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [AddCommMonoid K]

/-- Block direct sum, with a copy of the summand label at every site. -/
def sumCoeff (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) (y : ∀ i, A i ⊕ B i) : K :=
  pushCoeff (fun x i => Sum.inl (x i)) T y + pushCoeff (fun x i => Sum.inr (x i)) U y

/-- The all-left block carries the first tensor. -/
theorem sumCoeff_inl [Nonempty I] (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (x : ∀ i, A i) : sumCoeff T U (fun i => Sum.inl (x i)) = T x := by
  have hl (y : ∀ i, A i) : (fun i => (Sum.inl (y i) : A i ⊕ B i)) =
      (fun i => Sum.inl (x i)) ↔ y = x := by
    simp [funext_iff]
  have hr (y : ∀ i, B i) : (fun i => (Sum.inr (y i) : A i ⊕ B i)) ≠
      (fun i => Sum.inl (x i)) := by
    intro h
    cases congrFun h (Classical.arbitrary I)
  simp [sumCoeff, pushCoeff, hl, hr]

/-- The all-right block carries the second tensor. -/
theorem sumCoeff_inr [Nonempty I] (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (x : ∀ i, B i) : sumCoeff T U (fun i => Sum.inr (x i)) = U x := by
  have hr (y : ∀ i, B i) : (fun i => (Sum.inr (y i) : A i ⊕ B i)) =
      (fun i => Sum.inr (x i)) ↔ y = x := by
    simp [funext_iff]
  have hl (y : ∀ i, A i) : (fun i => (Sum.inl (y i) : A i ⊕ B i)) ≠
      (fun i => Sum.inr (x i)) := by
    intro h
    cases congrFun h (Classical.arbitrary I)
  simp [sumCoeff, pushCoeff, hl, hr]

/-- Every mixed block has zero coefficient. -/
theorem sumCoeff_mixed (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (y : ∀ i, A i ⊕ B i)
    (hl : ∀ x : ∀ i, A i, (fun i => Sum.inl (x i)) ≠ y)
    (hr : ∀ x : ∀ i, B i, (fun i => Sum.inr (x i)) ≠ y) :
    sumCoeff T U y = 0 := by
  simp [sumCoeff, pushCoeff, hl, hr]

end

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_SiteTensor_AddLaws
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Relabeling laws for direct sums of site tensors
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

variable {I K : Type*} [Fintype I] [AddCommMonoid K]
variable {A B C : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]

theorem pushCoeff_relabel {X Y Z : Type*} [Fintype X]
    (e : Y ≃ Z) (f : X → Y) (g : X → Z) (h : ∀ x, e (f x) = g x)
    (T : X → K) (y : Y) : pushCoeff f T y = pushCoeff g T (e y) := by
  classical
  unfold pushCoeff
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← h, e.injective.eq_iff]

theorem pushCoeff_add_apply {X Y : Type*} [Fintype X]
    (f : X → Y) (T U : X → K) (y : Y) :
    pushCoeff f (fun x => T x + U x) y = pushCoeff f T y + pushCoeff f U y :=
  congrFun (pushCoeff_add f T U) y

/-- Interchanging the two summands interchanges their tags at every site. -/
theorem sumCoeff_comm (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (x : ∀ i, A i ⊕ B i) :
    sumCoeff T U x = sumCoeff U T (fun i => Equiv.sumComm _ _ (x i)) := by
  let e := Equiv.piCongrRight fun i => Equiv.sumComm (A i) (B i)
  unfold sumCoeff
  rw [add_comm]
  exact congrArg₂ (· + ·) (pushCoeff_relabel e _ _ (fun _ => rfl) U x)
    (pushCoeff_relabel e _ _ (fun _ => rfl) T x)

/-- Reassociating three direct summands reassociates their tags site by site. -/
theorem sumCoeff_assoc (T : (∀ i, A i) → K) (U : (∀ i, B i) → K) (V : (∀ i, C i) → K)
    (x : ∀ i, (A i ⊕ B i) ⊕ C i) :
    sumCoeff (sumCoeff T U) V x =
      sumCoeff T (sumCoeff U V) (fun i => Equiv.sumAssoc _ _ _ (x i)) := by
  let e := Equiv.piCongrRight fun i => Equiv.sumAssoc (A i) (B i) (C i)
  unfold sumCoeff
  simp_rw [pushCoeff_add_apply, pushCoeff_comp, add_assoc]
  exact congrArg₂ (· + ·) (pushCoeff_relabel e _ _ (fun _ => rfl) T x)
    (congrArg₂ (· + ·) (pushCoeff_relabel e _ _ (fun _ => rfl) U x)
      (pushCoeff_relabel e _ _ (fun _ => rfl) V x))

/-- Adding the tensor with empty local bases on the right preserves coefficients. -/
theorem sumCoeff_zero [∀ i, IsEmpty (B i)] (T : (∀ i, A i) → K) (x : ∀ i, A i ⊕ B i) :
    sumCoeff T (0 : (∀ i, B i) → K) x = T (fun i => Equiv.sumEmpty _ _ (x i)) := by
  let e := Equiv.piCongrRight fun i => Equiv.sumEmpty (A i) (B i)
  unfold sumCoeff
  rw [pushCoeff_relabel e _ (Equiv.refl _) (fun _ => rfl) T, pushCoeff_equiv]
  simp only [pushCoeff, Pi.zero_apply, ite_self, Finset.sum_const_zero, add_zero]
  rfl

/-- Adding the tensor with empty local bases on the left preserves coefficients. -/
theorem zero_sumCoeff [∀ i, IsEmpty (A i)] (U : (∀ i, B i) → K) (x : ∀ i, A i ⊕ B i) :
    sumCoeff (0 : (∀ i, A i) → K) U x = U (fun i => Equiv.emptySum _ _ (x i)) := by
  rw [sumCoeff_comm, sumCoeff_zero]
  rfl

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_SiteTensor_Distrib
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tensor product distributes over the direct sum

The relabeling at each site sends a paired index with a left (respectively,
right) tag to a left (respectively, right) tagged pair. All sites must choose
the same tag for a coefficient of the direct sum to contribute.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

variable {I K : Type*} [Fintype I] [Nonempty I] [CommSemiring K]
  {A B C : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]

/-- Left distributivity of the coefficient tensor product over the direct
sum, up to the canonical relabeling at each site. -/
theorem sumCoeff_product_distrib (T : (∀ i, A i) → K) (U : (∀ i, B i) → K)
    (V : (∀ i, C i) → K) (x : ∀ i, A i × (B i ⊕ C i)) :
    T (fun i => (x i).1) * sumCoeff U V (fun i => (x i).2) =
      sumCoeff (fun y : ∀ i, A i × B i => T (fun i => (y i).1) * U (fun i => (y i).2))
        (fun y : ∀ i, A i × C i => T (fun i => (y i).1) * V (fun i => (y i).2))
        (fun i => Equiv.prodSumDistrib _ _ _ (x i)) := by
  classical
  let u (i : I) := (x i).1
  let v (i : I) := (x i).2
  change T u * sumCoeff U V v = sumCoeff _ _ (fun i => Equiv.prodSumDistrib _ _ _ (u i, v i))
  generalize v = w
  by_cases hl : ∃ y : ∀ i, B i, (fun i => Sum.inl (y i)) = w
  · obtain ⟨y, rfl⟩ := hl
    simp only [Equiv.prodSumDistrib_apply_left, sumCoeff_inl]
  by_cases hr : ∃ y : ∀ i, C i, (fun i => Sum.inr (y i)) = w
  · obtain ⟨y, rfl⟩ := hr
    simp only [Equiv.prodSumDistrib_apply_right, sumCoeff_inr]
  have hleft (z : ∀ i, A i × B i) :
      (fun i => Sum.inl (z i)) ≠ (fun i => Equiv.prodSumDistrib _ _ _ (u i, w i)) := by
    intro eq
    refine hl ⟨fun i => (z i).2, funext fun i => ?_⟩
    have h := congrArg (fun t => ((Equiv.prodSumDistrib (A i) (B i) (C i)).symm t).2)
      (congrFun eq i)
    simpa using h
  have hright (z : ∀ i, A i × C i) :
      (fun i => Sum.inr (z i)) ≠ (fun i => Equiv.prodSumDistrib _ _ _ (u i, w i)) := by
    intro eq
    refine hr ⟨fun i => (z i).2, funext fun i => ?_⟩
    have h := congrArg (fun t => ((Equiv.prodSumDistrib (A i) (B i) (C i)).symm t).2)
      (congrFun eq i)
    simpa using h
  rw [sumCoeff_mixed _ _ _ (not_exists.mp hl) (not_exists.mp hr),
    sumCoeff_mixed _ _ _ hleft hright, mul_zero]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_SiteTensor_Restriction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition and reindexing of tensor restrictions
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

open Crossing

variable {I : Type*} [Fintype I] {F : Type*} [CommSemiring F]
variable {A B C : I → Type*} [∀ i, Fintype (A i)]

/-- Relabeling the coordinate basis at each site gives a restriction. -/
theorem restrict_of_equiv {X : (∀ i, B i) → F} {Y : (∀ i, A i) → F}
    (e : ∀ i, B i ≃ A i) (h : ∀ x, X x = Y (fun i => e i (x i))) :
    IsRestriction X Y := by
  classical
  refine ⟨fun i b a => if a = e i b then 1 else 0, fun x => ?_⟩
  rw [h x]
  simp_rw [Fintype.prod_boole]
  have heq (a : ∀ i, A i) : (∀ i, a i = e i (x i)) ↔ a = fun i => e i (x i) :=
    funext_iff.symm
  simp [heq, mul_ite]

/-- Identity matrices give the reflexive restriction. -/
theorem restrict_refl (X : (∀ i, A i) → F) : IsRestriction X X :=
  restrict_of_equiv (fun i => Equiv.refl (A i)) fun _ => rfl

/-- Local matrix multiplication composes two restrictions. -/
theorem restrict_trans [∀ i, Fintype (B i)] {X : (∀ i, C i) → F}
    {Y : (∀ i, B i) → F} {Z : (∀ i, A i) → F}
    (hXY : IsRestriction X Y) (hYZ : IsRestriction Y Z) : IsRestriction X Z := by
  classical
  obtain ⟨M, hM⟩ := hXY
  obtain ⟨N, hN⟩ := hYZ
  refine ⟨fun i c a => ∑ b, N i b a * M i c b, fun x => ?_⟩
  rw [hM x]
  simp_rw [hN, Finset.sum_mul, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib,
    mul_assoc]
  exact Finset.sum_comm

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_SiteTensor_Raw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite coefficient tensors and local restriction

The coordinate type at each site is arbitrary and finite. Keeping the local
types in the format lets the tensor product use pairs of basis indices and the
direct sum use disjoint unions. Mutual restriction identifies changes of basis
and redundant local dimensions.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

/-- A finite local format, together with the tensor's coefficients. -/
structure Raw (I : Type u) (K : Type w) where
  Leg : I → Type v
  finiteLeg : ∀ i, Fintype (Leg i)
  coeff : (∀ i, Leg i) → K

attribute [instance] Raw.finiteLeg

namespace Raw

variable {I : Type u} {K : Type w}

noncomputable section
open scoped Classical

/-- Restriction by one matrix at each site, expressed in the chosen bases. -/
abbrev Restricts [Fintype I] [CommSemiring K] (X Y : Raw.{v} I K) :=
  Crossing.IsRestriction X.coeff Y.coeff

/-- The equivalence relation used to form the tensor semiring. -/
def Equivalent [Fintype I] [CommSemiring K] (X Y : Raw.{v} I K) : Prop :=
  X.Restricts Y ∧ Y.Restricts X

/-- Mutual restriction is a setoid by composition of local matrices. -/
def setoid (I : Type u) (K : Type w) [Fintype I] [CommSemiring K] : Setoid (Raw.{v} I K) where
  r := Equivalent
  iseqv := ⟨fun X => ⟨restrict_refl X.coeff, restrict_refl X.coeff⟩,
    fun h => And.symm h, fun h g => ⟨restrict_trans h.1 g.1, restrict_trans g.2 h.2⟩⟩

/-- Relabeling each coordinate basis by a bijection preserves mutual restriction. -/
theorem reindex_equivalent [Fintype I] [CommSemiring K] {X Y : Raw.{v} I K}
    (e : ∀ i, X.Leg i ≃ Y.Leg i) (h : ∀ x, X.coeff x = Y.coeff (fun i => e i (x i))) :
    X.Equivalent Y := by
  refine ⟨restrict_of_equiv e h, restrict_of_equiv (fun i => (e i).symm) ?_⟩
  intro y
  simpa using (h (fun i => (e i).symm (y i))).symm

/-- The empty local format represents the additive identity. -/
def zero (I : Type u) (K : Type w) [Zero K] : Raw.{v} I K :=
  ⟨fun _ => PEmpty, fun _ => inferInstance, fun _ => 0⟩

/-- The scalar unit has one basis vector at each site. -/
def one (I : Type u) (K : Type w) [One K] : Raw.{v} I K :=
  ⟨fun _ => PUnit, fun _ => inferInstance, fun _ => 1⟩

/-- Tensor multiplication groups the two local factors at each site. -/
def mul [Mul K] (X Y : Raw.{v} I K) : Raw.{v} I K :=
  ⟨fun i => X.Leg i × Y.Leg i, fun _ => inferInstance,
    fun x => X.coeff (fun i => (x i).1) * Y.coeff (fun i => (x i).2)⟩

/-- The common-label diagonal, with one summand per label. -/
def diagonal (I : Type u) (K : Type w) (α : Type v) [Fintype α] [CommSemiring K] : Raw.{v} I K :=
  ⟨fun _ => α, fun _ => inferInstance, fun x => ∑ a : α, if x = fun _ => a then 1 else 0⟩

end
end Raw

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_SiteTensor_MulLaws
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Multiplication laws for finite tensors up to mutual restriction -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

variable {I K : Type*} [Fintype I] [CommSemiring K]

/-- The tensor product is associative after relabeling the paired bases. -/
theorem mul_assoc_equivalent (X Y Z : Raw I K) :
    ((X.mul Y).mul Z).Equivalent (X.mul (Y.mul Z)) := by
  apply reindex_equivalent (fun _ => Equiv.prodAssoc _ _ _)
  intro x
  apply mul_assoc

/-- Swapping the local product factors commutes the tensor product. -/
theorem mul_comm_equivalent (X Y : Raw I K) :
    (X.mul Y).Equivalent (Y.mul X) := by
  apply reindex_equivalent (fun _ => Equiv.prodComm _ _)
  intro x
  apply mul_comm

/-- Dropping the singleton basis index identifies a unit product with its other factor. -/
theorem one_mul_equivalent (X : Raw I K) : ((one I K).mul X).Equivalent X := by
  apply reindex_equivalent (fun _ => Equiv.punitProd _)
  intro x
  apply one_mul

/-- Tensoring with the empty tensor gives an empty basis at each site. -/
theorem zero_mul_equivalent [Nonempty I] (X : Raw I K) :
    ((zero I K).mul X).Equivalent (zero I K) := by
  apply reindex_equivalent (fun _ => Equiv.pemptyProd _)
  intro x
  exact (x (Classical.arbitrary I)).1.elim

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_SiteTensor_Product
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Products preserve tensor restriction

The site matrices for two restrictions act on paired basis indices by their
Kronecker products.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

variable {I F : Type*} [Fintype I] [CommSemiring F]
  {A B C D : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

/-- The tensor product of two local restrictions is a local restriction. -/
theorem restrict_product
    {X : (∀ i, A i) → F} {Y : (∀ i, B i) → F}
    {X' : (∀ i, C i) → F} {Y' : (∀ i, D i) → F}
    (hX : Crossing.IsRestriction X' X) (hY : Crossing.IsRestriction Y' Y) :
    Crossing.IsRestriction
      (fun a : ∀ i, C i × D i => X' (fun i => (a i).1) * Y' (fun i => (a i).2))
      (fun a : ∀ i, A i × B i => X (fun i => (a i).1) * Y (fun i => (a i).2)) := by
  classical
  obtain ⟨M, hM⟩ := hX
  obtain ⟨N, hN⟩ := hY
  refine ⟨fun i x a => M i x.1 a.1 * N i x.2 a.2, fun x => ?_⟩
  dsimp
  rw [hM, hN, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow I A B).symm _ _ fun a => ?_
  simp only [Finset.prod_mul_distrib]
  ac_rfl

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_SiteTensor_Ops
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Direct sum of finite coefficient tensors -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor.Raw

universe v u w

variable {I : Type u} {K : Type w} [Fintype I]

/-- The direct sum uses a disjoint union at every site. -/
noncomputable def add [AddCommMonoid K] (X Y : Raw.{v} I K) : Raw.{v} I K :=
  ⟨fun i => X.Leg i ⊕ Y.Leg i, fun _ => inferInstance, sumCoeff X.coeff Y.coeff⟩

/-- Tensoring the local restricting maps restricts a product. -/
theorem mul_restricts [CommSemiring K] {X Y U V : Raw.{v} I K}
    (h : X.Restricts Y) (h' : U.Restricts V) : (X.mul U).Restricts (Y.mul V) :=
  restrict_product h h'

end SiteTensor.Raw

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_SiteTensor_Quotient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tensor classes ordered by restriction

Mutual restriction identifies precisely those tensors with the same upper and lower
bounds in the local restriction preorder.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

/-- Finite site tensors up to mutual restriction. -/
def TensorClass (I : Type u) (K : Type w) [Fintype I] [CommSemiring K] :=
  Quotient (Raw.setoid.{v} I K)

variable {I : Type u} {K : Type w} [Fintype I] [CommSemiring K]

/-- Pass a coefficient tensor to its class under mutual restriction. -/
def ofRaw (X : Raw.{v} I K) : TensorClass.{v} I K :=
  Quotient.mk _ X

@[simp] theorem ofRaw_eq_iff {X Y : Raw.{v} I K} :
    ofRaw X = ofRaw Y ↔ X.Equivalent Y := Quotient.eq

instance instLETensorClass : LE (TensorClass.{v} I K) where
  le := Quotient.lift₂ Raw.Restricts fun _ _ _ _ hX hY => propext
    ⟨fun h => restrict_trans hX.2 (restrict_trans h hY.1),
     fun h => restrict_trans hX.1 (restrict_trans h hY.2)⟩

@[simp] theorem ofRaw_le_iff {X Y : Raw.{v} I K} :
    ofRaw X ≤ ofRaw Y ↔ X.Restricts Y := Iff.rfl

instance instPartialOrderTensorClass : PartialOrder (TensorClass.{v} I K) where
  le_refl X := Quotient.inductionOn X fun x => restrict_refl x.coeff
  le_trans X Y Z := Quotient.inductionOn₃ X Y Z fun _ _ _ => restrict_trans
  le_antisymm X Y := Quotient.inductionOn₂ X Y fun _ _ h g => Quotient.sound ⟨h, g⟩

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_SiteTensor_Sum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Direct sums preserve tensor restrictions -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open scoped BigOperators Classical

namespace SiteTensor

open Crossing

variable {I : Type*} [Fintype I] {K : Type*} [CommSemiring K]
variable {A B C D : I → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, Fintype (C i)] [∀ i, Fintype (D i)]

omit [∀ i, Fintype (C i)] in
/-- Pushing output indices after a restriction sums the rows of each local matrix
over the corresponding fibers. -/
theorem pushCoeff_restriction {X : (∀ i, B i) → K} {T : (∀ i, A i) → K}
    (M : ∀ i, B i → A i → K)
    (hM : ∀ x, X x = ∑ a, T a * ∏ i, M i (x i) (a i))
    (f : ∀ i, B i → C i) (y : ∀ i, C i) :
    pushCoeff (fun x i => f i (x i)) X y =
      ∑ a, T a * ∏ i, ∑ b, if f i b = y i then M i b (a i) else 0 := by
  simp only [Fintype.prod_sum, Finset.mul_sum, Fintype.prod_ite_zero, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  unfold pushCoeff
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hM x, funext_iff]
  split <;> simp [*]

/-- Apply the two given restrictions on their respective diagonal blocks. -/
theorem restrict_sum {X : (∀ i, B i) → K} {Y : (∀ i, D i) → K}
    {T : (∀ i, A i) → K} {U : (∀ i, C i) → K}
    (h : IsRestriction X T) (h' : IsRestriction Y U) :
    IsRestriction (sumCoeff X Y) (sumCoeff T U) := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨N, hN⟩ := h'
  let L (i : I) : B i ⊕ D i → A i ⊕ C i → K
    | .inl b, .inl a => M i b a
    | .inr d, .inr c => N i d c
    | _, _ => 0
  refine ⟨L, fun y => ?_⟩
  simp only [sumCoeff, add_mul, Finset.sum_add_distrib, sum_pushCoeff_mul]
  rw [pushCoeff_restriction M hM, pushCoeff_restriction N hN]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => congrArg (T a * ·) ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    cases y i <;> simp [L]
  · refine Finset.sum_congr rfl fun c _ => congrArg (U c * ·) ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    cases y i <;> simp [L]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_TensorSemiring
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The semiring of tensors up to mutual restriction

The sites, coefficient semiring, and finite coordinate spaces at each site
are arbitrary. Addition is the block direct sum and multiplication is the
tensor product grouped at each site. Both operations preserve local restriction.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

universe v u w

variable {I : Type u} {K : Type w} [Fintype I] [CommSemiring K]

noncomputable section

instance instAddTensorClass : Add (TensorClass.{v} I K) where
  add := Quotient.map₂ Raw.add fun _ _ h _ _ g =>
    ⟨restrict_sum h.1 g.1, restrict_sum h.2 g.2⟩

instance instMulTensorClass : Mul (TensorClass.{v} I K) where
  mul := Quotient.map₂ Raw.mul fun _ _ h _ _ g =>
    ⟨Raw.mul_restricts h.1 g.1, Raw.mul_restricts h.2 g.2⟩

instance instZeroTensorClass : Zero (TensorClass.{v} I K) := ⟨ofRaw (Raw.zero I K)⟩
instance instOneTensorClass : One (TensorClass.{v} I K) := ⟨ofRaw (Raw.one I K)⟩

@[simp] theorem ofRaw_add (X Y : Raw.{v} I K) : ofRaw (X.add Y) = ofRaw X + ofRaw Y := rfl

@[simp] theorem ofRaw_mul (X Y : Raw.{v} I K) : ofRaw (X.mul Y) = ofRaw X * ofRaw Y := rfl

@[simp] theorem ofRaw_zero : ofRaw (Raw.zero.{v} I K) = 0 := rfl

@[simp] theorem ofRaw_one : ofRaw (Raw.one.{v} I K) = 1 := rfl

theorem class_add_comm (X Y : TensorClass.{v} I K) : X + Y = Y + X :=
  Quotient.inductionOn₂ X Y fun x y => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.sumComm _ _) (sumCoeff_comm x.coeff y.coeff)

theorem class_zero_add (X : TensorClass.{v} I K) : 0 + X = X := by
  let (i : I) : IsEmpty ((Raw.zero.{v} I K).Leg i) := inferInstanceAs (IsEmpty PEmpty)
  exact
  Quotient.inductionOn X fun x => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.emptySum _ _) (zero_sumCoeff x.coeff)

theorem class_mul_comm (X Y : TensorClass.{v} I K) : X * Y = Y * X :=
  Quotient.inductionOn₂ X Y fun x y => Quotient.sound (x.mul_comm_equivalent y)

theorem class_one_mul (X : TensorClass.{v} I K) : 1 * X = X :=
  Quotient.inductionOn X fun x => Quotient.sound (x.one_mul_equivalent)

variable [Nonempty I]

theorem class_zero_mul (X : TensorClass.{v} I K) : 0 * X = 0 :=
  Quotient.inductionOn X fun x => Quotient.sound (x.zero_mul_equivalent)

theorem class_left_distrib (X Y Z : TensorClass.{v} I K) :
    X * (Y + Z) = X * Y + X * Z :=
  Quotient.inductionOn₃ X Y Z fun x y z => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.prodSumDistrib _ _ _)
      (sumCoeff_product_distrib x.coeff y.coeff z.coeff)

/-- The restriction classes form the tensor semiring of the manuscript. -/
instance instCommSemiringTensorClass : CommSemiring (TensorClass.{v} I K) where
  add_assoc X Y Z := Quotient.inductionOn₃ X Y Z fun x y z => Quotient.sound <|
    Raw.reindex_equivalent (fun _ => Equiv.sumAssoc _ _ _) (sumCoeff_assoc x.coeff y.coeff z.coeff)
  add_comm := class_add_comm
  zero_add := class_zero_add
  add_zero X := (class_add_comm X 0).trans (class_zero_add X)
  nsmul := nsmulRec
  mul_assoc X Y Z := Quotient.inductionOn₃ X Y Z fun x y z =>
    Quotient.sound (x.mul_assoc_equivalent y z)
  mul_comm := class_mul_comm
  one_mul := class_one_mul
  mul_one X := (class_mul_comm X 1).trans (class_one_mul X)
  zero_mul := class_zero_mul
  mul_zero X := (class_mul_comm X 0).trans (class_zero_mul X)
  left_distrib := class_left_distrib
  right_distrib X Y Z := by rw [class_mul_comm, class_left_distrib, class_mul_comm Z X, class_mul_comm Z Y]

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_MaskDiagonal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common-label diagonals in a fixed space of sites

On the support a local basis index is a label. Off the support the local
space has one basis index. The type of functions from the membership
proposition implements both cases in one coordinate format.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped Classical

variable {I : Type*} [Fintype I]

abbrev MaskLeg (S : Finset I) (α : Type) (i : I) := i ∈ S → α

/-- A partial diagonal in the ambient site set `I`. -/
noncomputable def Raw.maskDiagonal (K : Type*) [Field K] (S : Finset I) (α : Type) [Fintype α] :
    Raw.{0} I K :=
  ⟨MaskLeg S α, fun _ ↦ Fintype.ofFinite _, Crossing.basisTensor (fun (a : α) i (_ : i ∈ S) ↦ a)⟩

/-- Pairing independent terms in two basis presentations is multiplication
in the tensor semiring, up to the indicated local changes of coordinates. -/
theorem basisTensor_paired_eq_mul {K : Type*} [Field K]
    {A B C : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    {J L : Type} [Fintype J] [Fintype L] (a : J → ∀ i, A i) (b : L → ∀ i, B i)
    (c : J × L → ∀ i, C i) (e : ∀ i, C i ≃ A i × B i)
    (h : ∀ s t i, e i (c (s,t) i) = (a s i, b t i)) :
    ofRaw (I := I) (K := K) ⟨C, inferInstance, Crossing.basisTensor c⟩ =
      ofRaw (I := I) (K := K) ⟨A, inferInstance, Crossing.basisTensor a⟩ *
        ofRaw (I := I) (K := K) ⟨B, inferInstance, Crossing.basisTensor b⟩ := by
  classical
  rw [← ofRaw_mul]
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent e
  intro x
  change Crossing.basisTensor c x = Crossing.basisTensor a (fun i ↦ (e i (x i)).1) *
    Crossing.basisTensor b (fun i ↦ (e i (x i)).2)
  simp only [Crossing.basisTensor, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  have heq : x = c (s, t) ↔ ((fun i ↦ (e i (x i)).1) = a s ∧
      (fun i ↦ (e i (x i)).2) = b t) := by
    constructor
    · rintro rfl
      exact ⟨funext fun i ↦ congrArg Prod.fst (h s t i), funext fun i ↦ congrArg Prod.snd (h s t i)⟩
    · rintro ⟨ha,hb⟩
      funext i
      exact (e i).injective ((Prod.ext (congrFun ha i) (congrFun hb i)).trans (h s t i).symm)
  by_cases ha : (fun i ↦ (e i (x i)).1) = a s <;> simp [heq, ha]

end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_Spectrum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compactness of the normalized spectrum

The direct sum and tensor product of restriction classes give a semiring. It suffices here that
each class is a restriction of a natural number, represented by a diagonal tensor. We view a
point as a function into the nonnegative reals with the topology of pointwise convergence.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open Set NNReal

variable {S : Type*} [Semiring S]

/-- Normalized restriction-monotone semiring homomorphisms, as their pointwise evaluations. -/
def normalizedSpectrum (restricts : S → S → Prop) : Set (S → ℝ≥0) :=
  {f | f 0 = 0 ∧ f 1 = 1 ∧ (∀ x y, f (x + y) = f x + f y) ∧
    (∀ x y, f (x * y) = f x * f y) ∧ ∀ x y, restricts x y → f x ≤ f y}

/-- A spectral point preserves the semiring operations. -/
def normalizedSpectrum.toRingHom {restricts : S → S → Prop}
    (f : normalizedSpectrum restricts) : S →+* ℝ≥0 where
  toFun := f.1
  map_zero' := f.2.1
  map_one' := f.2.2.1
  map_add' := f.2.2.2.1
  map_mul' := f.2.2.2.2.1

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_RawLogPrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scaled logarithmic prices on finite-site tensor classes

A nonzero field tensor restricts to the scalar unit, so every normalized point takes
values in `{0} ∪ [1,∞)`. Lean's convention `log 0 = 0` therefore extends a log
price monotonically to the zero tensor.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open scoped NNReal

namespace SiteTensor

universe v
variable {I K : Type*} [Fintype I] [Nonempty I] [Field K]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{v} I K → _ → _))

/-- The price of a raw tensor at a normalized spectral point and a common scale. -/
def rawLogPrice (c : ℝ) (X : Raw.{v} I K) : ℝ :=
  c * Real.logb 2 (φ.val (ofRaw X) : ℝ)

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_MaskDiagonalPrice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prices of partial diagonals on a fixed set of sites

The same spectral point evaluates all the partial diagonals. Their positive
label dimensions form a monotone multiplicative family, so its entire
logarithmic price law is determined by the binary label.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

namespace SiteTensor

open scoped Classical NNReal

variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

/-- A partial diagonal coefficient tests consistency with any specified occupied site. -/
theorem Raw.maskDiagonal_coeff_at (S : Finset I) {i₀ : I} (hi₀ : i₀ ∈ S)
    {α : Type} [Fintype α] (x : ∀ i, MaskLeg S α i) :
    (Raw.maskDiagonal K S α).coeff x = if ∀ (i : I) (hi : i ∈ S), x i hi = x i₀ hi₀ then 1 else 0 := by
  unfold Raw.maskDiagonal Crossing.basisTensor
  dsimp only
  rw [Finset.sum_eq_single (x i₀ hi₀)]
  · simp only [funext_iff]
  · intro a _ hne
    exact ite_eq_right fun ha ↦ hne (congrFun (congrFun ha i₀) hi₀).symm
  · simp

omit [DecidableEq I] in
/-- Selecting one input coefficient at each output basis index is a local restriction. -/
theorem Raw.restrict_by_read {X Y : Raw.{0} I K} (g : ∀ i, X.Leg i → Y.Leg i)
    (hcoeff : ∀ x, X.coeff x = Y.coeff (fun i ↦ g i (x i))) : X.Restricts Y := by
  classical
  refine ⟨fun i x y ↦ if y = g i x then 1 else 0, fun x ↦ ?_⟩
  rw [hcoeff x]
  simp_rw [Fintype.prod_boole]
  have heq (y : ∀ i, Y.Leg i) : (∀ i, y i = g i (x i)) ↔ y = fun i ↦ g i (x i) :=
    funext_iff.symm
  simp [heq, mul_ite]

/-- Projecting the labels at all occupied sites realizes embeddings of label sets. -/
theorem Raw.maskDiagonal_restricts_of_embedding (S : Finset I) (hS : S.Nonempty)
    {α β : Type} [Fintype α] [Fintype β] (e : α ↪ β) :
    (Raw.maskDiagonal K S α).Restricts (Raw.maskDiagonal K S β) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hS
  let g (i : I) (x : MaskLeg S α i) : MaskLeg S β i := fun hi ↦ e (x hi)
  apply Raw.restrict_by_read (X := Raw.maskDiagonal K S α) (Y := Raw.maskDiagonal K S β) g
  intro x
  calc
    _ = _ := Raw.maskDiagonal_coeff_at (K := K) S hi₀ x
    _ = _ := ?_
    _ = _ := (Raw.maskDiagonal_coeff_at (K := K) S hi₀ (fun i ↦ g i (x i))).symm
  simp [g]


theorem ofRaw_maskDiagonal_equiv (S : Finset I) (hS : S.Nonempty)
    {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) :
    ofRaw (Raw.maskDiagonal K S α) = ofRaw (Raw.maskDiagonal K S β) :=
  ofRaw_eq_iff.mpr ⟨Raw.maskDiagonal_restricts_of_embedding S hS e.toEmbedding,
    Raw.maskDiagonal_restricts_of_embedding S hS e.symm.toEmbedding⟩

omit [DecidableEq I] in
/-- Multiplicativity in the dimension, using independent pairs of labels. -/
theorem ofRaw_maskDiagonal_prod (S : Finset I) (α β : Type) [Fintype α] [Fintype β] :
    ofRaw (Raw.maskDiagonal K S (α × β)) =
      ofRaw (Raw.maskDiagonal K S α) * ofRaw (Raw.maskDiagonal K S β) := by
  let a (x : α) (i : I) (_ : i ∈ S) := x
  let b (x : β) (i : I) (_ : i ∈ S) := x
  let c (x : α × β) (i : I) (_ : i ∈ S) := x
  let e (i : I) : MaskLeg S (α × β) i ≃ MaskLeg S α i × MaskLeg S β i :=
    { toFun := fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2)
      invFun := fun f j ↦ (f.1 j, f.2 j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let : ∀ i, Fintype (MaskLeg S α i) := (Raw.maskDiagonal K S α).finiteLeg
  let : ∀ i, Fintype (MaskLeg S β i) := (Raw.maskDiagonal K S β).finiteLeg
  let : ∀ i, Fintype (MaskLeg S (α × β) i) := (Raw.maskDiagonal K S (α × β)).finiteLeg
  exact basisTensor_paired_eq_mul (K := K) (A := MaskLeg S α) (B := MaskLeg S β)
    (C := MaskLeg S (α × β)) a b c e (fun _ _ _ ↦ rfl)

variable [Nonempty I]

/-- The natural label dimensions as a monoid homomorphism into tensor classes. -/
def maskDiagonalHom (K : Type*) [Field K] (S : Finset I) (hS : S.Nonempty) :
    ℕ →* TensorClass.{0} I K where
  toFun n := ofRaw (Raw.maskDiagonal K S (Fin n))
  map_one' := by
    obtain ⟨i, hi⟩ := hS
    apply ofRaw_eq_iff.mpr
    apply Raw.reindex_equivalent (X := Raw.maskDiagonal K S (Fin 1)) (Y := Raw.one I K)
      (fun j ↦ Equiv.ofUnique (MaskLeg S (Fin 1) j) PUnit)
    intro x
    calc
      _ = _ := Raw.maskDiagonal_coeff_at (K := K) S hi x
      _ = _ := ite_eq_left (fun _ _ ↦ Subsingleton.elim (α := Fin 1) _ _)
  map_mul' n m := (ofRaw_maskDiagonal_equiv S hS finProdFinEquiv.symm).trans
    (ofRaw_maskDiagonal_prod S (Fin n) (Fin m))

variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))

/-- The common binary label price at the chosen sites, evaluated at a single
ambient spectral point and scale. -/
def maskDiagonalPrice (c : ℝ) (S : Finset I) : ℝ := rawLogPrice φ c (Raw.maskDiagonal K S (Fin 2))

end SiteTensor

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_SpectralSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prices of tensors placed in a metric space

Each tensor has one finite-dimensional coordinate space per index. A map of the
indices groups all factors in each fiber at one site, including the scalar slot
of an empty fiber. Thus prices indexed by arbitrary lists of sites also handle
collisions, relabelings and insertion of trivial slots.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section
open scoped Classical
section

namespace SiteTensor.Raw

variable {I J K : Type*} [Fintype I]

/-- Group the local coordinates over the fibers of a placement. -/
def group (T : SiteTensor.Raw I K) (σ : I → J) : SiteTensor.Raw J K where
  Leg := fun j => (i : {i : I // σ i = j}) → T.Leg i.1
  finiteLeg := fun _ => inferInstance
  coeff := fun x => T.coeff (fun i => x (σ i) ⟨i, rfl⟩)

end SiteTensor.Raw

open SiteTensor

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_TensorGroupRaw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Grouping local indices along a placement

A matrix acting at an occupied site is the tensor product of the matrices
on its preimages. This makes grouping monotone for arbitrary placements.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

open scoped Classical

/-- Regrouping a coordinate tuple over the fibers of a placement is a bijection. -/
def groupIndexEquiv {I J : Type*} (σ : I → J) (A : I → Type*) :
    (∀ i, A i) ≃ (∀ j, (t : {i // σ i = j}) → A t.1) :=
  Equiv.piCongrFiberwise (fun _ => Equiv.refl _)

@[simp] theorem groupIndexEquiv_apply {I J : Type*} (σ : I → J) (A : I → Type*)
    (a : ∀ i, A i) (j : J) (t : {i // σ i = j}) : groupIndexEquiv σ A a j t = a t.1 := rfl

@[simp] theorem groupIndexEquiv_symm_apply {I J : Type*} (σ : I → J) (A : I → Type*)
    (a : ∀ j, (t : {i // σ i = j}) → A t.1) (i : I) :
    (groupIndexEquiv σ A).symm a i = a (σ i) ⟨i, rfl⟩ := rfl

namespace Raw

variable {I J K : Type*} [Fintype I] [Fintype J] [CommSemiring K]

/-- Grouped matrices are Kronecker products inside each fiber of the placement. -/
theorem group_restricts (σ : I → J) {X Y : Raw I K} (h : X.Restricts Y) :
    (X.group σ).Restricts (Y.group σ) := by
  classical
  obtain ⟨M, hM⟩ := h
  refine ⟨fun j b a => ∏ i : {i // σ i = j}, M i.1 (b i) (a i), fun x => ?_⟩
  change X.coeff ((groupIndexEquiv σ X.Leg).symm x) = _
  rw [hM]
  refine Fintype.sum_equiv (groupIndexEquiv σ Y.Leg) _ _ fun a => ?_
  apply congrArg (Y.coeff a * ·)
  let w (p : Σ j, {i // σ i = j}) := M p.2.1 (x p.1 p.2) (a p.2.1)
  calc
    _ = ∏ p, w p := Fintype.prod_equiv (Equiv.sigmaFiberEquiv σ).symm _ _ (fun i => rfl)
    _ = _ := Fintype.prod_sigma w

end Raw
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_SiteTensor_TensorGrouping
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Grouping placed tensors on restriction classes

Even with unoccupied sites, grouping commutes with tensor products and is
monotone for restriction. Applied to a diagonal of arbitrary label dimension,
any normalized spectral point therefore evaluates a power of that dimension.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace SiteTensor

noncomputable section
open scoped NNReal

universe v u u' w
variable {I : Type u} {J : Type u'} {K : Type w} [Fintype I] [Fintype J] [CommSemiring K]

/-- Group local indices over the fibers of a placement at the level of tensor classes. -/
def groupClass (σ : I → J) : TensorClass.{v} I K → TensorClass.{max u v} J K :=
  Quotient.map (fun X => X.group σ) fun _ _ h =>
    ⟨Raw.group_restricts σ h.1, Raw.group_restricts σ h.2⟩

@[simp] theorem groupClass_ofRaw (σ : I → J) (X : Raw.{v} I K) :
    groupClass σ (ofRaw X) = ofRaw (X.group σ) := rfl

end
end SiteTensor

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.SpectralBooks_Width
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mean width of a finite Euclidean configuration

We use the Gaussian normalization of the manuscript. The first variation when a
site leaves the origin is an integral over the directions supported at the origin.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support function of a finite nonempty set of sites. -/
def support (S : Finset E) (hS : S.Nonempty) (u : E) : ℝ :=
  S.sup' hS (fun x ↦ ⟪u, x⟫)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Gaussian mean width, normalized to give a segment its Euclidean length. -/
def meanWidth (S : Finset E) (hS : S.Nonempty) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ u, support S hS u ∂stdGaussian E

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sunflowers in set families and in word families -/

namespace OAI
namespace Combinatorics
namespace Sunflower

variable {ι I α β : Type*}

/-- Every entry of the tuple has the same value. This includes the empty tuple. -/
def IsConstant (f : ι → β) : Prop :=
  ∀ i j, f i = f j

/-- One coordinate of a sunflower has either a common symbol or pairwise distinct symbols. -/
def Admissible (f : ι → β) : Prop :=
  IsConstant f ∨ Function.Injective f

/-- Each coordinate of the tuple of words is admissible. -/
def WordAdmissible (w : ι → I → β) : Prop :=
  ∀ c, Admissible (fun i => w i c)

/-- Every admissible ordered tuple of words in the family repeats one word. -/
def WordFree (r : ℕ) (W : Finset (I → β)) : Prop :=
  ∀ w : Fin r → I → β, (∀ i, w i ∈ W) → WordAdmissible w → IsConstant w

/-- A family contains a subfamily of size `r` whose distinct members intersect in one
fixed core. The core can be empty. -/
def HasSunflower [DecidableEq α] (r : ℕ) (F : Finset (Finset α)) : Prop :=
  ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Binary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pair names for the binary equality filter

For a nonzero direction, eliminate one pivot coordinate by adding a multiple of the
direction. Deleting this coordinate then names the coset of the two-element subgroup.
-/

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Binary

abbrev Word (b : ℕ) := Fin b → ZMod 2
abbrev Direction (b : ℕ) := {p : Word b // p ≠ 0}

@[simp] theorem card_word (b : ℕ) : Fintype.card (Word b) = 2 ^ b := by
  simp [Word, ZMod.card]

@[simp] theorem card_direction (b : ℕ) : Fintype.card (Direction b) = 2 ^ b - 1 := by
  classical
  rw [show Fintype.card (Direction b) = _ from Fintype.card_subtype_compl (· = (0 : Word b))]
  simp

instance instNonemptyDirectionHAddNatOfNat {b : ℕ} : Nonempty (Direction (b + 1)) :=
  ⟨⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0)⟩⟩

theorem has_pivot {b : ℕ} (p : Direction b) : ∃ i, p.val i = 1 := by
  by_contra! h
  exact p.property (funext fun i =>
    (show ∀ a : ZMod 2, a ≠ 1 → a = 0 by decide) _ (h i))

noncomputable def pivot {b : ℕ} (p : Direction b) : Fin b :=
  Classical.choose (has_pivot p)

@[simp] theorem pivot_bit {b : ℕ} (p : Direction b) : p.val (pivot p) = 1 :=
  Classical.choose_spec (has_pivot p)

/-- The smaller alphabet names each unordered pair in direction `p`. -/
noncomputable def pairName {b : ℕ} (p : Direction (b + 1)) (x : Word (b + 1)) : Word b :=
  fun i => x ((pivot p).succAbove i) + x (pivot p) * p.val ((pivot p).succAbove i)

@[simp] theorem word_add_self {b : ℕ} (x : Word b) : x + x = 0 :=
  funext fun i => (show ∀ a : ZMod 2, a + a = 0 by decide) (x i)

/-- Adding the same binary word twice recovers the other summand. -/
@[simp] theorem word_add_cancel_right {b : ℕ} (x y : Word b) : x + y + y = x := by
  rw [add_assoc, word_add_self, add_zero]

/-- The unique direction pairing two different words. -/
def difference {b : ℕ} (x y : Word b) (h : x ≠ y) : Direction b :=
  ⟨x + y, fun hz => h (funext fun i =>
    (show ∀ a b : ZMod 2, a + b = 0 → a = b by decide) _ _ (congrFun hz i))⟩

@[simp] theorem difference_val {b : ℕ} (x y : Word b) (h : x ≠ y) :
    (difference x y h).val = x + y := rfl

end Binary
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Alphabet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transporting an arbitrary finite alphabet to binary words -/

namespace OAI
namespace Combinatorics
namespace Sunflower

variable {I α β : Type*}

/-- A one-hot encoding into `n` bits works for every cardinal, including zero. -/
def Binary.alphabetEmbedding (n : ℕ) : Fin n ↪ Binary.Word n where
  toFun x i := if x = i then 1 else 0
  inj' x y h := by
    by_contra hne
    exact hne (show y = x by simpa using congrFun h x).symm

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_BroadcastCode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite codes for broadcasting a common label -/

namespace OAI
namespace Combinatorics
namespace Sunflower

/-- A code for broadcasting a shared label. Each control point lies on the same
sphere. For a fixed control point the source indices lie on another sphere,
in a hyperplane perpendicular to that control. -/
structure BroadcastCode (m q N : ℕ) where
  H : Fin N ↪ (Fin m → Fin q)
  V : Fin N → Fin N ↪ (Fin m → Fin q)
  H_norm : ∀ x y, (∑ j, (H x j : ℕ) ^ 2) = ∑ j, (H y j : ℕ) ^ 2
  V_norm : ∀ x y z, (∑ j, (V x y j : ℕ) ^ 2) = ∑ j, (V x z j : ℕ) ^ 2
  dot_eq : ∀ x y z, (∑ j, (H x j : ℕ) * (V x y j : ℕ)) =
                      ∑ j, (H x j : ℕ) * (V x z j : ℕ)

namespace BroadcastCode

def dot {m q : ℕ} (a b : Fin m → Fin q) : ℕ :=
  ∑ j, (a j : ℕ) * (b j : ℕ)

end BroadcastCode
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_BroadcastParameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameter bounds for broadcasting a shared label

For the qualitative sunflower theorem, the broadcast slope may exceed one by
any prescribed positive amount.  Fix the box dimension `h + 6` in advance,
then increase its side length with the number of bits.  This gives slope
`1 + 6 / h` with an additive constant independent of the alphabet.
-/

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace BroadcastParameters

/-- The dimension of the integer box. Six coordinates pay for two pigeonhole losses. -/
def dim (h : ℕ) : ℕ := h + 6

/-- Bit depth of each coordinate. -/
def depth (h b : ℕ) : ℕ := b / h + dim h + 2

def side (h b : ℕ) : ℕ := 2 ^ depth h b

/-- Every coordinate of either side of the broadcast relation lies below this modulus. -/
def modulus (h b sites : ℕ) : ℕ := 2 ^ (depth h b + sites)

def bits (h b sites : ℕ) : ℕ := (depth h b + sites) * dim h

end BroadcastParameters
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Tensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coefficient calculus for simultaneous local maps

A local matrix is indexed by its output basis followed by its input basis.
The coefficient formulas retain the matrices, which allows each site to choose
its matrix as a function of a control.
-/

open scoped BigOperators Classical
open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

noncomputable section

variable {S K : Type*} [Fintype S]
variable {A B C D : S → Type*}

/-- Apply one local matrix at each site to a coefficient tensor. -/
def contract [CommSemiring K] [∀ i, Fintype (A i)]
    (M : ∀ i, B i → A i → K) (T : (∀ i, A i) → K) (x : ∀ i, B i) : K :=
  ∑ a, T a * ∏ i, M i (x i) (a i)

end

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Control
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A local matrix may be chosen by a symbol at the same site. A symbol carried
as a basis index can itself select such a matrix while being retained. -/

open scoped BigOperators Classical
open OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Control

noncomputable section

variable {I : Type*} {C D A B E : I → Type*}

/-- Local matrices indexed by classical controls, with output rows first. -/
abbrev Map (C A B : I → Type*) := ∀ i, C i → B i → A i → ℂ

/-- The coefficient obtained by applying the chosen local matrices. -/
def eval [Fintype I] [∀ i, Fintype (A i)] (M : Map C A B)
    (c : ∀ i, C i) (X : (∀ i, A i) → ℂ) (b : ∀ i, B i) : ℂ :=
  contract (fun i => M i (c i)) X b

/-- Apply a function to each control before reading it. -/
def pre (f : ∀ i, D i → C i) (M : Map C A B) : Map D A B :=
  fun i d => M i (f i d)

@[simp] theorem eval_pre [Fintype I] [∀ i, Fintype (A i)]
    (f : ∀ i, D i → C i) (M : Map C A B) (d : ∀ i, D i)
    (X : (∀ i, A i) → ℂ) (b : ∀ i, B i) :
    eval (pre f M) d X b = eval M (fun i => f i (d i)) X b := rfl

/-- The identity acts on every branch of the external control. -/
def idMap {C A : I → Type*} : Map C A A :=
  fun _ _ b a => if a = b then 1 else 0

@[simp] theorem eval_idMap [Fintype I] [∀ i, Fintype (A i)]
    (c : ∀ i, C i) (X : (∀ i, A i) → ℂ) (b : ∀ i, A i) :
    eval idMap c X b = X b := by
  simp [eval, contract, idMap, Fintype.prod_boole, ← funext_iff, mul_ite]

/-- The output control index selects a block. Within each block the auxiliary
matrix can use both the external control and the retained basis label. -/
def retainMap (M : Map (fun i => D i × C i) A B) :
    Map D (fun i => C i × A i) (fun i => C i × B i) :=
  fun i d y x => if x.1 = y.1 then M i (d, y.1) y.2 x.2 else 0

/-- Tensoring independent factors with the same controls. -/
def prodMap {A' B' : I → Type*} (M : Map C A B) (N : Map C A' B') :
    Map C (fun i => A i × A' i) (fun i => B i × B' i) :=
  fun i c y x => M i c y.1 x.1 * N i c y.2 x.2

/-- The distinguished site's sign changes the second summand to its negative. -/
def diffMap {A' : I → Type*} (j : I) (M : Map C A B) (N : Map C A' B) :
    Map C (fun i => A i ⊕ A' i) B :=
  fun i c b => Sum.elim (M i c b) (fun a => (if i = j then -1 else 1) * N i c b a)

end
end Control
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Fourier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Character matrices for a shared-label resource

A mask diagonal with the character group as labels implements a zero-sum
constraint. Each matrix can depend on a local control and a local output index.
-/

namespace OAI
namespace Combinatorics
namespace Sunflower

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped BigOperators Classical

noncomputable section

variable {I : Type*} [Fintype I]

variable {Γ : Type} [AddCommGroup Γ] [Fintype Γ] {C B : I → Type*}

/-- The matrix at each site evaluates the shared character on its local
contribution. A designated site supplies the single normalization factor. -/
def fourierMatrix (K : Finset I) (i₀ : I) (phase : ∀ i, C i → B i → Γ)
    (i : I) (c : C i) (x : B i) (a : MaskLeg K (AddChar Γ ℂ) i) : ℂ :=
  (if i = i₀ then (Fintype.card Γ : ℂ)⁻¹ else 1) *
  if h : i ∈ K then a h (phase i c x) else 1

end

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Prices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal prices and the equality-filter cost recurrence -/

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

noncomputable section

variable {I F : Type*} [Fintype I] [Nonempty I] [Field F]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I F → _ → Prop))

/-- Value of a raw tensor as a real number. -/
abbrev spectralValue (X : Raw.{0} I F) : ℝ := (φ.val (ofRaw X) : ℝ)

@[simp] theorem spectralValue_mul (X Y : Raw.{0} I F) :
    spectralValue φ (X.mul Y) = spectralValue φ X * spectralValue φ Y := by
  simp only [spectralValue, ofRaw_mul, φ.property.2.2.2.1, NNReal.coe_mul]

@[simp] theorem spectralValue_add (X Y : Raw.{0} I F) :
    spectralValue φ (X.add Y) = spectralValue φ X + spectralValue φ Y := by
  simp only [spectralValue, ofRaw_add, φ.property.2.2.1, NNReal.coe_add]

end
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Broadcast
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Controlled broadcasting by character orthogonality -/

namespace OAI
namespace Combinatorics
namespace Sunflower

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor
open scoped BigOperators Classical

noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

/-- A restriction controlled at its source sites that reproduces the common
source label at the target sites while returning a fixed resource. -/
def Broadcasts (P T : Finset I) (A : Type) (R Q : Raw.{0} I ℂ) : Prop :=
  ∃ M : Control.Map (fun _ : I => A) R.Leg (fun i => Q.Leg i × MaskLeg T A i),
    ∀ (a : A) (c : I → A), (∀ i ∈ P, c i = a) →
      ∀ y, Control.eval M c R.coeff y = Q.coeff (fun i => (y i).1) *
        (if (fun i => (y i).2) = (fun _ _ => a) then 1 else 0)

/-- The distinguished source contributes both the control and the reference
source index. Other source indices enter with negative sign. -/
def phase {Γ : Type} [AddCommGroup Γ] (P T : Finset I) (s : I)
    (H : A → Γ) (V : A → A → Γ) (i : I) (c : A)
    (y : MaskLeg P A i × MaskLeg T A i) : Γ :=
  if hp : i ∈ P then
    if i = s then (P.erase s).card • V c (y.1 hp) - T.card • H c
    else -V c (y.1 hp)
  else if ht : i ∈ T then H (y.2 ht) else 0

/-- The alphabet-independent additive cost paid for a chosen broadcast slope. -/
def broadcastOverhead (sites h : ℕ) : ℝ :=
  (BroadcastParameters.dim h : ℝ) * ((BroadcastParameters.dim h : ℝ) + 2 + sites)

end
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_ColorCount
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Counting rainbow members of uniform set families -/

open Finset

namespace OAI
namespace Combinatorics
namespace Sunflower

noncomputable def extendColor {α : Type*} {k : ℕ} (hk : 0 < k)
    (U : Finset α) (f : U → Fin k) (x : α) : Fin k := by
  classical
  exact if h : x ∈ U then f ⟨x, h⟩ else ⟨0, hk⟩

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Rules
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two-anchor implication system -/

namespace OAI
namespace Combinatorics
namespace Sunflower

variable {G I α : Type*}

/-- Equality of the symbols on the two antecedents obliges the target to agree. -/
structure Rule (G : Type*) where
  left : G
  right : G
  target : G
  deriving DecidableEq, Fintype

def Rule.Holds (q : Rule G) (f : G → α) : Prop :=
  f q.left = f q.right → f q.left = f q.target

/-- In the fourth rule each unordered pair of satellites occurs once. -/
inductive IsAnchorRule [LT G] (A B : G) : Rule G → Prop where
  | anchors (i : G) (hiA : i ≠ A) (hiB : i ≠ B) :
      IsAnchorRule A B ⟨A, B, i⟩
  | left (i : G) (hiA : i ≠ A) (hiB : i ≠ B) :
      IsAnchorRule A B ⟨A, i, B⟩
  | right (i : G) (hiA : i ≠ A) (hiB : i ≠ B) :
      IsAnchorRule A B ⟨B, i, A⟩
  | satellites (i j : G) (hiA : i ≠ A) (hiB : i ≠ B) (hjA : j ≠ A) (hjB : j ≠ B)
      (hij : i < j) : IsAnchorRule A B ⟨i, j, A⟩

noncomputable def anchorRules [Fintype G] [LT G] (A B : G) : Finset (Rule G) := by
  classical
  exact Finset.univ.filter (IsAnchorRule A B)

@[simp] theorem mem_anchorRules [Fintype G] [LT G] {A B : G} {q : Rule G} :
    q ∈ anchorRules A B ↔ IsAnchorRule A B q := by
  classical
  simp [anchorRules]

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Comparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Comparing a word family with the full diagonal

The input word indices agree inside each group of sites. Keeping these
indices while applying the local tests leaves exactly the full diagonal.
-/

noncomputable section
open scoped Classical BigOperators
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Comparison

variable {S G : Type*} [Fintype S]

/-- The sites labeled by one group. -/
def fiber (group : S → G) (j : G) : Finset S :=
  Finset.univ.filter fun s => group s = j

@[simp] theorem mem_fiber {group : S → G} {j : G} {s : S} :
    s ∈ fiber group j ↔ group s = j := by simp [fiber]

/-- Coefficient predicate for independent word indices on the selected groups. -/
def Compatible (group : S → G) (J : Finset G) {L : Type*} (x : S → L) : Prop :=
  ∀ s t, group s ∈ J → group s = group t → x s = x t

def groupTensor (group : S → G) (J : Finset G) (L : Type) [Fintype L] : Raw.{0} S ℂ :=
  ⟨fun _ => L, fun _ => inferInstance, fun x => if Compatible group J x then 1 else 0⟩


/-- A fixed resource and return tensor with a local matrix for every control value. -/
structure Device (S C : Type*) where
  R : Raw.{0} S ℂ
  Q : Raw.{0} S ℂ
  R_ne : R.coeff ≠ 0
  Q_ne : Q.coeff ≠ 0
  M : ∀ s, C → Q.Leg s → R.Leg s → ℂ

variable {C : Type*}

def Device.out (D : Device S C) (c : S → C) : (∀ s, D.Q.Leg s) → ℂ :=
  contract (fun s => D.M s (c s)) D.R.coeff

variable [Nonempty S]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} S ℂ → _ → Prop))

def Device.cost (D : Device S C) : ℝ := rawLogPrice φ 1 D.R - rawLogPrice φ 1 D.Q

omit [Fintype S] [Nonempty S] in
theorem raw_mul_nonzero (X Y : Raw.{0} S ℂ)
    (hX : X.coeff ≠ 0) (hY : Y.coeff ≠ 0) : (X.mul Y).coeff ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hX
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hY
  exact Function.ne_iff.mpr ⟨fun i => (a i, b i), mul_ne_zero ha hb⟩

def Device.parallel (D E : Device S C) : Device S C where
  R := D.R.mul E.R
  Q := D.Q.mul E.Q
  R_ne := raw_mul_nonzero _ _ D.R_ne E.R_ne
  Q_ne := raw_mul_nonzero _ _ D.Q_ne E.Q_ne
  M s c b a := D.M s c b.1 a.1 * E.M s c b.2 a.2

def Device.unit (S C : Type*) : Device S C where
  R := Raw.one S ℂ
  Q := Raw.one S ℂ
  R_ne := fun h => one_ne_zero (congrFun h (fun _ => PUnit.unit))
  Q_ne := fun h => one_ne_zero (congrFun h (fun _ => PUnit.unit))
  M _ _ _ _ := 1


/-- Read a specified function of the local word index as the control. -/
def Device.pre {B : Type*} (D : Device S C) (f : B → C) : Device S B where
  R := D.R
  Q := D.Q
  R_ne := D.R_ne
  Q_ne := D.Q_ne
  M s b := D.M s (f b)

end Comparison
end Sunflower
end Combinatorics
end OAI
end
end

section
-- module Solutions.OAIQ552.Sunflower_Copy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The single-target convex-hull copying construction. A shared binary string indexed
by the alphabet supplies a sign at each possible label. Deleting the control position
at each source leaves a shared string just one bit shorter. -/

noncomputable section
open scoped Classical BigOperators
open OAI.LinearAlgebra.SpectralBooks
open OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Copy

abbrev Bits (n : ℕ) := Fin n → Bool

def sign (b : Bool) : ℂ := if b then -1 else 1

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Input and returned resource for copying one label to site `z` from the sources `P`. -/
abbrev input (P : Finset I) (z : I) (n : ℕ) : Raw.{0} I ℂ :=
  Raw.maskDiagonal ℂ (insert z P) (Bits (n + 1))

abbrev returned (P : Finset I) (n : ℕ) : Raw.{0} I ℂ :=
  Raw.maskDiagonal ℂ P (Bits n)

/-- Each local matrix reads its own control. At the target `z`, the control is the
desired output index of the copied vector, or the symbol to compare against. -/
def matrix (P : Finset I) (z s₀ : I) (n : ℕ) (s : I) (label : Fin (n + 1))
    (x : (returned P n).Leg s) (y : (input P z n).Leg s) : ℂ :=
  let t : Bits (n+1) := if h : s ∈ insert z P then y h else fun _ ↦ false
  (if (∀ h : s ∈ P, x h = label.removeNth t) then 1 else 0) *
    (if s = s₀ then sign (t label) / 2 else 1) *
    (if s = z then sign (t label) else 1)

end Copy
end Sunflower
end Combinatorics
end OAI
end
end

section
-- module Solutions.OAIQ552.Sunflower_CorrectionSpec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local maps for correcting the binary equality test -/

open scoped Classical BigOperators
open OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

noncomputable section

open Binary Control

variable {I : Type*} [Fintype I]

/-- The correction block emits the shared difference when the promised labels disagree. -/
def CorrectionMaps (P T : Finset I) (b : ℕ) (U V : Raw.{0} I ℂ) : Prop :=
  ∃ M : Map (fun _ : I => Word (b+1)) U.Leg
      (V.mul (Raw.maskDiagonal ℂ (P ∪ T) (Direction (b+1)))).Leg,
    ∀ x y (c : I → Word (b+1)), (∀ i ∈ P, c i = x) → (∀ i ∈ T, c i = y) →
      ∀ o, eval M c U.coeff o = V.coeff (fun i => (o i).1) *
        ∑ p : Direction (b+1), if p.val = x + y then
          (if (fun i => (o i).2) = (fun _ _ => p) then 1 else 0) else 0

end

end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Filter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One recursive step of the binary equality filter

The first input block preserves a shared direction and runs the smaller filter on the
pair names in that direction. The second block removes the direction left by a mismatch.
-/

open scoped Classical BigOperators
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

noncomputable section

open Binary Control

variable {I : Type*} [Fintype I]

/-- A promised equality test need only specify its values on controls constant on
each of its two designated sets of sites. -/
def EqualityMaps (P T : Finset I) (A : Type) (R Q : Raw.{0} I ℂ) : Prop :=
  ∃ M : Map (fun _ : I => A) R.Leg Q.Leg, ∀ x y (c : I → A),
    (∀ i ∈ P, c i = x) → (∀ i ∈ T, c i = y) → ∀ o,
      eval M c R.coeff o = if x = y then Q.coeff o else 0

def readDir {K : Finset I} {b : ℕ} (i : I)
    (a : MaskLeg K (Direction (b+1)) i) : Direction (b+1) :=
  if h : i ∈ K then a h else Classical.choice inferInstance

def matchMap (K : Finset I) {b : ℕ} {R Q : Raw.{0} I ℂ}
    (V : Raw.{0} I ℂ) (M : Map (fun _ : I => Word b) R.Leg Q.Leg) :
    let D := Raw.maskDiagonal ℂ K (Direction (b+1))
    Map (fun _ : I => Word (b+1)) (R.mul (V.mul D)).Leg (Q.mul (V.mul D)).Leg :=
  fun i c o a => M i (pairName (readDir i o.2.2) c) o.1 a.1 *
    (if a.2 = o.2 then 1 else 0)

end
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Placement_Sites
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Sites, groups, and fibers for the planar sunflower placement. -/

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Placement

/-- Each anchor has an endpoint at each extreme height and one site at each satellite
height. Each satellite group consists of a single site. -/
abbrev Site (n : ℕ) := Fin (n + 2) ⊕ (Fin (n + 2) ⊕ Fin n)

variable {n : ℕ}

def a (j : Fin (n + 2)) : Site n := Sum.inl j
def b (j : Fin (n + 2)) : Site n := Sum.inr (Sum.inl j)
def z (i : Fin n) : Site n := Sum.inr (Sum.inr i)

/-- The index of the anchor site at the height of satellite `i`. -/
def interior (i : Fin n) : Fin (n + 2) := i.succ.castSucc

@[simp] theorem interior_val (i : Fin n) : (interior i).val = i.val + 1 := rfl

/-- Group 0 is the first anchor, group 1 the second, and group `i+2` a satellite. -/
def group : Site n → Fin (n + 2)
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr i) => i.succ.succ

@[simp] theorem group_a (j : Fin (n + 2)) : group (a j) = 0 := rfl
@[simp] theorem group_b (j : Fin (n + 2)) : group (b j) = 1 := rfl
@[simp] theorem group_z (i : Fin n) : group (z i) = i.succ.succ := rfl

def fiber (g : Fin (n + 2)) : Finset (Site n) := Finset.univ.filter (group · = g)

@[simp] theorem mem_fiber {s : Site n} {g : Fin (n + 2)} : s ∈ fiber g ↔ group s = g := by
  simp [fiber]

end Placement
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Planar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The finite planar configurations used for the anchor and satellite rules. -/

noncomputable section
open scoped Classical Pointwise
open OAI.LinearAlgebra.SpectralBooks

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Planar

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

@[simp] theorem xy_zero (x y : ℝ) : xy x y 0 = x := rfl
@[simp] theorem xy_one (x y : ℝ) : xy x y 1 = y := rfl

@[simp] theorem xy_eq_iff {x y x' y' : ℝ} : xy x y = xy x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    exact ⟨congrArg (fun p : Plane ↦ p 0) h, congrArg (fun p : Plane ↦ p 1) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

def rectangle (a b c d : ℝ) : Finset Plane := {xy a c, xy a d, xy b c, xy b d}

theorem rectangle_nonempty (a b c d : ℝ) : (rectangle a b c d).Nonempty :=
  Finset.insert_nonempty _ _

end Planar
end Sunflower
end Combinatorics
end OAI
end
end

section
-- module Solutions.OAIQ552.Sunflower_Placement
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The planar anchor and satellite placement

The anchor lines are one unit tall and slightly more than one unit apart.
The satellites have evenly spaced heights.  The perturbation of the right
anchor is quadratic in the distance from the left anchor to the satellites. -/

noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks OAI.Combinatorics.Sunflower.Planar

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Placement

variable {n : ℕ}

/-- Horizontal distance of the satellites from the left anchor. -/
def offset (n : ℕ) : ℝ := 1 / (4 * ((n : ℝ)+1))

/-- Distance between the two anchor lines. -/
def spanX (n : ℕ) : ℝ := 1 + (offset n)^2/8

def height (j : Fin (n+2)) : ℝ := (j.val : ℝ) / ((n : ℝ)+1)

@[simp] theorem height_zero : height (0 : Fin (n+2)) = 0 := by simp [height]

@[simp] theorem height_top : height (Fin.last (n+1)) = 1 := by
  simp [height, show (n : ℝ) + 1 ≠ 0 by positivity]

theorem height_injective : Function.Injective (@height n) := by
  intro i j h
  apply Fin.ext
  have h' := (div_left_inj' (by positivity : (n : ℝ)+1 ≠ 0)).mp h
  exact_mod_cast h'

theorem interior_injective : Function.Injective (@interior n) := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  simpa [interior] using this

theorem offset_pos (n : ℕ) : 0 < offset n := by unfold offset; positivity

theorem offset_le_quarter (n : ℕ) : offset n ≤ 1/4 := by
  rw [offset, div_le_div_iff₀ (by positivity) (by norm_num)]
  have hn : (0:ℝ) ≤ n := by positivity
  linarith

theorem one_lt_spanX (n : ℕ) : 1 < spanX n := by
  have h := sq_pos_of_pos (offset_pos n)
  unfold spanX
  linarith

theorem offset_lt_spanX (n : ℕ) : offset n < spanX n := by
  linarith [offset_le_quarter n, one_lt_spanX n]

def position : Site n → Plane
  | .inl j => xy 0 (height j)
  | .inr (.inl j) => xy (spanX n) (height j)
  | .inr (.inr i) => xy (offset n) (height (interior i))

@[simp] theorem position_a (j : Fin (n+2)) : position (a j) = xy 0 (height j) := rfl
@[simp] theorem position_b (j : Fin (n+2)) : position (b j) = xy (spanX n) (height j) := rfl
@[simp] theorem position_z (i : Fin n) : position (z i) = xy (offset n) (height (interior i)) := rfl

theorem position_injective : Function.Injective (@position n) := by
  have hs : spanX n ≠ 0 := ne_of_gt (by linarith [one_lt_spanX n])
  have ht := (offset_pos n).ne'
  have hts := (offset_lt_spanX n).ne
  rintro (j|j|i) (k|k|l) h <;>
    simp only [position, xy_eq_iff] at h <;>
    first | exact congrArg _ (height_injective h.2)
          | exact congrArg (fun i ↦ Sum.inr (Sum.inr i)) (interior_injective (height_injective h.2))
          | exact congrArg (fun j ↦ Sum.inr (Sum.inl j)) (height_injective h.2)
          | exact (hs h.1).elim | exact (hs h.1.symm).elim
          | exact (ht h.1).elim | exact (ht h.1.symm).elim
          | exact (hts h.1).elim | exact (hts h.1.symm).elim

def embedding (n : ℕ) : Site n ↪ Plane := ⟨position, position_injective⟩

@[simp] theorem coe_embedding (n : ℕ) : ⇑(embedding n) = position := rfl

/-- The unnormalized semiperimeter of a group of sites. -/
def width (S : Finset (Site n)) : ℝ :=
  if h : S.Nonempty then meanWidth (S.map (embedding n)) h.map else 0

def endsA (n : ℕ) : Finset (Site n) := {a 0, a (Fin.last (n+1))}
def endsB (n : ℕ) : Finset (Site n) := {b 0, b (Fin.last (n+1))}
def triA (i : Fin n) : Finset (Site n) := insert (z i) (endsA n)
def triB (i : Fin n) : Finset (Site n) := insert (z i) (endsB n)
def bracket (i : Fin n) : Finset (Site n) := {a (interior i), b (interior i)}
def satPair (i j : Fin n) : Finset (Site n) := {z i, z j}
def matchPair (i j : Fin n) : Finset (Site n) := {a (interior i), a (interior j)}

@[simp] theorem image_endsA (n : ℕ) : (endsA n).map (embedding n) = {xy 0 0, xy 0 1} := by
  simp [endsA]
@[simp] theorem image_endsB (n : ℕ) :
    (endsB n).map (embedding n) = {xy (spanX n) 0, xy (spanX n) 1} := by simp [endsB]

end Placement
end Sunflower
end Combinatorics
end OAI
end
end

section
-- module Solutions.OAIQ552.Sunflower_Placement_RuleSites
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Source and target sites of an anchor rule -/

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Placement

variable {n : ℕ} {q : Rule (Fin (n + 2))}

/-- The three groups of locally readable sites for one ordered rule. -/
structure RuleSites {n : ℕ} (q : Rule (Fin (n + 2))) where
  L : Finset (Site n)
  R : Finset (Site n)
  T : Finset (Site n)
  hL : L.Nonempty
  hR : R.Nonempty
  hT : T.Nonempty
  left_sub : L ⊆ fiber q.left
  right_sub : R ⊆ fiber q.right
  target_sub : T ⊆ fiber q.target

namespace RuleSites

variable (d : RuleSites q)

/-- An equality filter at positive gap or a width-preserving copy to one target. -/
def Works (w : Finset (Site n) → ℝ) : Prop :=
  0 < w (d.L ∪ d.R) + w d.T - w ((d.L ∪ d.R) ∪ d.T) ∨
    ∃ s, d.T = {s} ∧ w (insert s (d.L ∪ d.R)) = w (d.L ∪ d.R)

end RuleSites

end Placement
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_Placement_Rules
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The finite planar placement realizes the geometric condition for every anchor rule
and has a positive global comparison deficit, all in one complex spectral point. -/

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Placement

open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

variable {n : ℕ}

instance instNontrivialSiteQ552 (n : ℕ) : Nontrivial (Site n) :=
  ⟨⟨Sum.inl 0, Sum.inr (Sum.inl 0), Sum.inl_ne_inr⟩⟩

end Placement
end Sunflower
end Combinatorics
end OAI
end

section
-- module Solutions.OAIQ552.Sunflower_RuleDevices
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform controlled tests for the planar anchor rules

The local matrices read the control at their own site. Under a violated implication
the selected antecedent sites have one common symbol and the target sites another.
The same device preserves its return tensor when all controls agree.
-/

open scoped Classical
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower
namespace RuleDevices

open Comparison Placement

noncomputable section

variable {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]

variable {n : ℕ} {q : Rule (Fin (n+2))}
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} (Site n) ℂ → _ → Prop))

/-- Uniform price and behavior of a single implication test. -/
def UniformRule (q : Rule (Fin (n+2))) : Prop :=
  ∃ B : ℝ, ∀ m : ℕ, ∃ D : Comparison.Device (Site n) (Fin m), D.cost φ ≤ B ∧
    (∀ u, D.out (fun _ => u) = D.Q.coeff) ∧
    ∀ f : Fin (n+2) → Fin m, ¬ q.Holds f → D.out (f ∘ group) = 0

end

end RuleDevices
end Sunflower
end Combinatorics
end OAI
end


