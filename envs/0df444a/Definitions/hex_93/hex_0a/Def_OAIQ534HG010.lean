-- Prove2me | Definitions.hex_93.hex_0a.Def_OAIQ534HG010
-- name    : OAIQ534HG010
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T01:55:06.04693+00:00
-- url     : https://prove2.me/theorems/930acb25-6979-5792-92f7-ac95e1f24072
-- title:
--   Definitions bundle OAIQ534HG010 of the split of OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.HarmonicCounterexample.main`, carved from OpenAI's openai/math development (OpenAI, *A counterexample to integer-degree harmonic dimension comparison (result family 361)*, OpenAI Math Release, September 25, 2026, result family 361, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 118 declarations of OpenAI's Lean: 9 definitions, 9 instances and 100 theorems. The definitions and types are `OAI.HarmonicCounterexample.Control.cartesianTupleEquiv`, `OAI.HarmonicCounterexample.Control.endTupleConj`, `OAI.HarmonicCounterexample.Control.matrixTupleEquiv`, `OAI.HarmonicCounterexample.LinearODE.regularAt`, `OAI.HarmonicCounterexample.Schedule.dwellSum`, `OAI.HarmonicCounterexample.quadratic`, `OAI.HarmonicCounterexample.speed`, `OAI.circleMeasurableSpace`, `OAI.starSubalgebraCommCStarAlgebra`.
--
--   **Sources.** They come from these modules of lean/OAI/Geometry, in whole or in part: [`HarmonicGrowth_Angular`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/Angular.lean), [`HarmonicGrowth_Growth`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/Growth.lean), [`HarmonicGrowth_HopfSpectrum`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/HopfSpectrum.lean), [`HarmonicGrowth_Intrinsic`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/Intrinsic.lean), [`HarmonicGrowth_Profiles`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/Profiles.lean), [`HarmonicGrowth_StreamData`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/HarmonicGrowth/StreamData.lean).
--
--   **Imports.** It imports the published bundle `Def_HarmonicDimensionComparison`; the bundle `OAIQ534HG008` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ534HG011`.
-- source:
--   OpenAI, A counterexample to integer-degree harmonic dimension comparison (result family 361), OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 361; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-counterexample-to-integer-degree-harmonic-dimension-comparison-September-25-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Geometry at commit 3344da5

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Star
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.OpenSubgroup
import Definitions.hex_5d.hex_aa.Def_HarmonicDimensionComparison
import Definitions.hex_78.hex_9a.Def_OAIQ534HG008

section
-- module Solutions.OAIQ534_HG.Compat
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434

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
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Angular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Control
open MvPolynomial ComplexAngular

lemma ofReal_realCartesianHarmonic (l : ℕ) (P : realHarmonicSpace l) :
    MvPolynomial.map Complex.ofRealHom (realCartesianHarmonic l P).val=cartesianChange P.val.val :=
  ofReal_realCoefficients (cartesianChange_fixed P)
end HarmonicCounterexample.Control

end

noncomputable section


namespace HarmonicCounterexample.Control
open MvPolynomial ComplexAngular Berger Berger.ComplexStructure ComplexStarModule
open scoped BigOperators

lemma linearField_rename {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι ℂ) (P : MvPolynomial ι ℂ) :
    rename e (linearField M P)=linearField (M.submatrix e.symm e.symm) (rename e P) := by
  simp only [linearField_apply,map_sum,map_smul,map_mul,rename_X]
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rw [pderiv_rename e.injective]

lemma linearChange_splitField (J : ComplexStructure (Fin 8 ⊕ Fin 8))
    (P : MvPolynomial (Fin 8 ⊕ Fin 8) ℂ) :
    linearChange (splitChange 8) (linearField (splitFieldMatrix J.matrix) P)=
      linearField (J.matrix.map Complex.ofRealHom) (linearChange (splitChange 8) P) := by
  apply linearChange_linearField
  change (splitChange 8*J.matrix.map Complex.ofReal*unsplitChange 8)*splitChange 8 = _
  rw [Matrix.mul_assoc _ (unsplitChange 8),unsplit_split,Matrix.mul_one]
  rfl

lemma cartesianChange_field (J : ComplexStructure (Fin 8 ⊕ Fin 8))
    (P : MvPolynomial (Fin 8 ⊕ Fin 8) ℂ) :
    cartesianChange (linearField (splitFieldMatrix J.matrix) P)=
      linearField ((J.reindex finSumFinEquiv.symm).matrix.map Complex.ofRealHom)
        (cartesianChange P) := by
  simp only [cartesianChange,AlgHom.comp_apply,linearChange_splitField,linearField_rename]
  rfl

end HarmonicCounterexample.Control

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Profiles
attribute [-instance] _root_.OAI.HarmonicCounterexample.ComplexAngular.complexHomogeneous_finite _root_.OAI.HarmonicCounterexample.Control.piLieRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff
open Filter
open scoped BigOperators Topology

namespace HarmonicCounterexample.Schedule

def dwellSum (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, dwell i

end HarmonicCounterexample.Schedule

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff
open Filter
open scoped BigOperators Topology
open Filter
open scoped Topology

namespace HarmonicCounterexample.Pulses
open Schedule
open scoped ContDiff

lemma deriv_eqOn_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (he : Set.EqOn f g (Set.Icc a b)) :
    Set.EqOn (deriv f) (deriv g) (Set.Icc a b) := by
  intro t ht
  have hu := uniqueDiffOn_Icc hab t ht
  rw [← (hf t).derivWithin hu, ← (hg t).derivWithin hu]
  exact derivWithin_congr he (he ht)

lemma affine_composition_hasDerivAt {f : ℝ → ℝ} (hf : Differentiable ℝ f) (a b t : ℝ) :
    HasDerivAt (fun u => f ((u-a)/b)) (deriv f ((t-a)/b) / b) t := by
  simpa only [Function.comp_def, div_eq_mul_inv, one_mul, id_eq] using
    (hf _).hasDerivAt.comp t (((hasDerivAt_id t).sub_const a).div_const b)

lemma window_deriv (j : ℕ) (t : ℝ) :
    deriv (window j) t = (deriv ramp ((t-time j-pulse j)/pulse j) -
      deriv ramp ((t-time j-2*pulse j-dwell j)/pulse j)) / pulse j := by
  have hf := ramp_smooth.differentiable (by simp)
  have h1 := affine_composition_hasDerivAt hf (time j+pulse j) (pulse j) t
  have h2 := affine_composition_hasDerivAt hf (time j+2*pulse j+dwell j) (pulse j) t
  have hh : HasDerivAt (window j)
      (deriv ramp ((t-time j-pulse j)/pulse j) / pulse j -
        deriv ramp ((t-time j-2*pulse j-dwell j)/pulse j) / pulse j) t := by
    have hh := h1.sub h2
    change HasDerivAt (fun u => ramp ((u-(time j+pulse j))/pulse j) -
      ramp ((u-(time j+2*pulse j+dwell j))/pulse j)) _ _ at hh
    simp only [sub_add_eq_sub_sub] at hh
    exact hh
  rw [hh.deriv]
  ring

lemma window_deriv_two (j : ℕ) (t : ℝ) :
    deriv (deriv (window j)) t = (deriv (deriv ramp) ((t-time j-pulse j)/pulse j) -
      deriv (deriv ramp) ((t-time j-2*pulse j-dwell j)/pulse j)) / pulse j ^ 2 := by
  have hf := (contDiff_infty_iff_deriv.1 ramp_smooth).2.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have h1 := affine_composition_hasDerivAt hf (time j+pulse j) (pulse j) t
  have h2 := affine_composition_hasDerivAt hf (time j+2*pulse j+dwell j) (pulse j) t
  have he : deriv (window j) = fun u => (deriv ramp ((u-(time j+pulse j))/pulse j) -
      deriv ramp ((u-(time j+2*pulse j+dwell j))/pulse j)) / pulse j := by
    funext u
    rw [window_deriv]
    congr 2 <;> congr 1 <;> ring
  rw [he]
  have hh := ((h1.sub h2).div_const (pulse j)).deriv
  simp only [Pi.sub_apply, sub_add_eq_sub_sub] at hh
  rw [show (fun u => (deriv ramp ((u-(time j+pulse j))/pulse j) -
      deriv ramp ((u-(time j+2*pulse j+dwell j))/pulse j)) / pulse j) =
      (fun u => (deriv ramp ((u-time j-pulse j)/pulse j) -
      deriv ramp ((u-time j-2*pulse j-dwell j)/pulse j)) / pulse j) by
        simp only [sub_add_eq_sub_sub]]
  rw [hh]
  ring

lemma increment_deriv {z : ℕ → ℝ → ℝ} (hz : ∀ j, ContDiff ℝ ∞ (z j))
    (qstar : ℝ) (j : ℕ) (t : ℝ) :
    deriv (increment z qstar j) t =
      deriv (z j) ((t-time j)/pulse j) / pulse j ^ 2 +
        (qstar-1)*deriv (window j) t := by
  have h1 := affine_composition_hasDerivAt ((hz j).differentiable (by simp))
    (time j) (pulse j) t
  have h2 := ((window_smooth j).differentiable (by simp) t).hasDerivAt
  have hh := (h1.const_mul (pulse j)⁻¹).add (h2.const_mul (qstar-1))
  change HasDerivAt (increment z qstar j) _ _ at hh
  rw [hh.deriv]
  ring

lemma increment_deriv_two {z : ℕ → ℝ → ℝ} (hz : ∀ j, ContDiff ℝ ∞ (z j))
    (qstar : ℝ) (j : ℕ) (t : ℝ) :
    deriv (deriv (increment z qstar j)) t =
      deriv (deriv (z j)) ((t-time j)/pulse j) / pulse j ^ 3 +
        (qstar-1)*deriv (deriv (window j)) t := by
  have h1 := affine_composition_hasDerivAt
    ((contDiff_infty_iff_deriv.1 (hz j)).2.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
      (time j) (pulse j) t
  have h2 := ((contDiff_infty_iff_deriv.1 (window_smooth j)).2.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) t).hasDerivAt
  have he : deriv (increment z qstar j) = fun u =>
      deriv (z j) ((u-time j)/pulse j) / pulse j ^ 2 + (qstar-1)*deriv (window j) u := by
    funext u; exact increment_deriv hz qstar j u
  rw [he]
  have hh := (h1.div_const (pulse j ^ 2)).add (h2.const_mul (qstar-1))
  change HasDerivAt (fun u => deriv (z j) ((u-time j)/pulse j) / pulse j ^ 2 +
    (qstar-1)*deriv (window j) u) _ _ at hh
  rw [hh.deriv]
  ring

lemma profile_deriv_period {z : ℕ → ℝ → ℝ} (hs : ∀ j, ContDiff ℝ ∞ (z j))
    (hz0 : ∀ j u, u ≤ 0 → z j u = 0) (hz1 : ∀ j u, 1 ≤ u → z j u = 0)
    {qstar t : ℝ} {j0 j : ℕ} (hj : j0 ≤ j) (ht : t ∈ Set.Icc (time j) (time (j+1))) :
    deriv (profile z qstar j0) t = deriv (increment z qstar j) t := by
  have he : Set.EqOn (profile z qstar j0) (fun t => 1+increment z qstar j t)
      (Set.Icc (time j) (time (j+1))) := fun t ht => profile_period hz0 hz1 hj ht.1 ht.2
  have hd := deriv_eqOn_Icc (time_strictMono (Nat.lt_succ_self j))
    ((profile_smooth hs hz0 qstar j0).differentiable (by simp))
    ((contDiff_const.add (increment_smooth hs qstar j)).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) he ht
  simpa using hd

lemma profile_deriv_two_period {z : ℕ → ℝ → ℝ} (hs : ∀ j, ContDiff ℝ ∞ (z j))
    (hz0 : ∀ j u, u ≤ 0 → z j u = 0) (hz1 : ∀ j u, 1 ≤ u → z j u = 0)
    {qstar t : ℝ} {j0 j : ℕ} (hj : j0 ≤ j) (ht : t ∈ Set.Icc (time j) (time (j+1))) :
    deriv (deriv (profile z qstar j0)) t = deriv (deriv (increment z qstar j)) t := by
  have he : Set.EqOn (deriv (profile z qstar j0)) (deriv (increment z qstar j))
      (Set.Icc (time j) (time (j+1))) := fun _ ht => profile_deriv_period hs hz0 hz1 hj ht
  exact deriv_eqOn_Icc (time_strictMono (Nat.lt_succ_self j))
    ((contDiff_infty_iff_deriv.1 (profile_smooth hs hz0 qstar j0)).2.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    ((contDiff_infty_iff_deriv.1 (increment_smooth hs qstar j)).2.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) he ht

end HarmonicCounterexample.Pulses

end

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff
open Matrix
open scoped BigOperators
open Matrix
open scoped BigOperators
open Filter Matrix
open scoped BigOperators Topology ContDiff
open Filter MeasureTheory
open scoped Topology ContDiff
open Filter
open scoped BigOperators Topology
open Filter
open scoped Topology

namespace HarmonicCounterexample.Pulses
open Schedule
open scoped ContDiff

lemma ramp_locally_constant {t : ℝ} (ht : t ∉ Set.Icc (0:ℝ) 1) :
    ∃ c : ℝ, ramp =ᶠ[𝓝 t] fun _ => c := by
  by_cases h : t < 0
  · refine ⟨0, ?_⟩
    filter_upwards [eventually_lt_nhds (show t < 1/4 by linarith)] with u hu
    exact ramp_zero hu.le
  · have h' : 1 < t := by simp only [Set.mem_Icc, not_and_or, not_le] at ht; rcases ht with ht | ht <;> linarith
    refine ⟨1, ?_⟩
    filter_upwards [eventually_gt_nhds (show 3/4 < t by linarith)] with u hu
    exact ramp_one hu.le

lemma pulse_one_le (j : ℕ) : 1 ≤ pulse j := by
  unfold pulse
  apply one_le_pow₀
  have h : (0:ℝ) ≤ j := Nat.cast_nonneg _
  linarith

lemma window_deriv_bound {B : ℝ} (hB : ∀ t, |deriv ramp t| ≤ B) (j : ℕ) (t : ℝ) :
    |deriv (window j) t| ≤ 2*B/pulse j := by
  rw [window_deriv, abs_div, abs_of_pos (pulse_pos j)]
  apply div_le_div_of_nonneg_right _ (pulse_pos j).le
  exact (abs_sub _ _).trans (by
    have ha := hB ((t-time j-pulse j)/pulse j)
    have hb := hB ((t-time j-2*pulse j-dwell j)/pulse j)
    linarith)

lemma window_deriv_two_bound {B : ℝ} (hB : ∀ t, |deriv (deriv ramp) t| ≤ B)
    (j : ℕ) (t : ℝ) : |deriv (deriv (window j)) t| ≤ 2*B/pulse j^2 := by
  rw [window_deriv_two, abs_div, abs_of_nonneg (sq_nonneg (pulse j))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (abs_sub _ _).trans (by
    have ha := hB ((t-time j-pulse j)/pulse j)
    have hb := hB ((t-time j-2*pulse j-dwell j)/pulse j)
    linarith)

lemma increment_deriv_bound {z : ℕ → ℝ → ℝ} (hs : ∀ j, ContDiff ℝ ∞ (z j))
    {M B : ℝ} (hM : ∀ j t, |deriv (z j) t| ≤ M) (hB : ∀ t, |deriv ramp t| ≤ B)
    (qstar : ℝ) (j : ℕ) (t : ℝ) :
    |deriv (increment z qstar j) t| ≤ (M + 2*|qstar-1| *B) / pulse j := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hM j 0)
  have hp := pulse_pos j
  rw [increment_deriv hs]
  calc
    _ ≤ |deriv (z j) ((t-time j)/pulse j) / pulse j^2| +
        |(qstar-1)*deriv (window j) t| := abs_add_le _ _
    _ ≤ M/pulse j^2 + |qstar-1| *(2*B/pulse j) := by
      rw [abs_div, abs_of_nonneg (sq_nonneg (pulse j)), abs_mul]
      exact add_le_add (div_le_div_of_nonneg_right (hM j _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (window_deriv_bound hB j t) (abs_nonneg _))
    _ ≤ M/pulse j + |qstar-1| *(2*B/pulse j) := by
      apply add_le_add_left
      apply div_le_div_of_nonneg_left hm hp
      nlinarith [pulse_one_le j]
    _ = _ := by ring

lemma increment_deriv_two_bound {z : ℕ → ℝ → ℝ} (hs : ∀ j, ContDiff ℝ ∞ (z j))
    {M B : ℝ} (hM : ∀ j t, |deriv (deriv (z j)) t| ≤ M)
    (hB : ∀ t, |deriv (deriv ramp) t| ≤ B) (qstar : ℝ) (j : ℕ) (t : ℝ) :
    |deriv (deriv (increment z qstar j)) t| ≤ (M + 2*|qstar-1| *B) / pulse j^2 := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hM j 0)
  have hp := pulse_pos j
  rw [increment_deriv_two hs]
  calc
    _ ≤ |deriv (deriv (z j)) ((t-time j)/pulse j) / pulse j^3| +
        |(qstar-1)*deriv (deriv (window j)) t| := abs_add_le _ _
    _ ≤ M/pulse j^3 + |qstar-1| *(2*B/pulse j^2) := by
      rw [abs_div, abs_of_pos (pow_pos hp 3), abs_mul]
      exact add_le_add (div_le_div_of_nonneg_right (hM j _) (pow_nonneg hp.le _))
        (mul_le_mul_of_nonneg_left (window_deriv_two_bound hB j t) (abs_nonneg _))
    _ ≤ M/pulse j^2 + |qstar-1| *(2*B/pulse j^2) := by
      apply add_le_add_left
      apply div_le_div_of_nonneg_left hm (sq_pos_of_pos hp)
      nlinarith [pulse_one_le j, sq_nonneg (pulse j-1)]
    _ = _ := by ring

end HarmonicCounterexample.Pulses

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_StreamData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample.Control
open Module RealForm ComplexAngular Berger ComplexStarModule
attribute [local instance 100] LieRing.ofAssociativeRing

section Generic
variable {V W:Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
lemma conj_traceFree (e:V≃ₗ[ℝ]W) (A:Module.End ℝ V) :
    e.conj (traceFreeEnd A)=traceFreeEnd (e.conj A) := by
  simp only [traceFreeEnd,LinearMap.coe_mk,AddHom.coe_mk,map_sub,map_smul,
    LinearMap.trace_conj',← e.finrank_eq]
  congr 1
  exact congrArg _ (e.conj_id)
lemma conj_mul (e:V≃ₗ[ℝ]W) (A B:Module.End ℝ V) :
    e.conj (A*B)=e.conj A*e.conj B := e.conj_comp B A
end Generic

section Complexification
variable {V:Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V] [StarModule ℂ V]
lemma complexify_one : complexify (1:Module.End ℝ (selfAdjoint V))=1 := by
  ext x
  change (realPart x:V)+Complex.I • (imaginaryPart x:V)=x
  exact realPart_add_I_smul_imaginaryPart x

lemma complexify_traceFree [FiniteDimensional ℂ V] (A:Module.End ℝ (selfAdjoint V)) :
    complexify (traceFreeEnd A)=traceFreeEnd (complexify A) := by
  let : FiniteDimensional ℝ (selfAdjoint V) := FiniteDimensional.of_surjective realPart realPart_surjective
  change complexifyLinear (A-(LinearMap.trace ℝ _ A/(Module.finrank ℝ _:ℝ)) • 1)=_
  rw [map_sub,map_smul]
  change complexify A-(LinearMap.trace ℝ _ A/(Module.finrank ℝ _:ℝ)) • complexify 1=_
  rw [complexify_one]
  simp only [traceFreeEnd,LinearMap.coe_mk,AddHom.coe_mk,
    complexify_trace (Module.finBasis ℝ _),real_form_finrank,← Complex.ofReal_natCast,← Complex.ofReal_div]
  rfl
end Complexification

def endTupleConj {α:Type*} {V W:α→Type*}
    [∀i,AddCommGroup (V i)] [∀i,Module ℝ (V i)] [∀i,AddCommGroup (W i)] [∀i,Module ℝ (W i)]
    (e:∀i,V i≃ₗ[ℝ]W i) :
    (∀i,Module.End ℝ (V i)) ≃ₗ⁅ℝ⁆ (∀i,Module.End ℝ (W i)) :=
  (AlgEquiv.piCongrRight (fun i=>(e i).conjAlgEquiv ℝ)).toLieEquiv

def cartesianTupleEquiv (L:ℕ) :
    (∀l:Fin L,Module.End ℝ (realHarmonicSpace (l.val+2))) ≃ₗ⁅ℝ⁆
      (∀l:Fin L,Module.End ℝ (Angular.harmonicPolynomials 16 (l.val+2))) :=
  endTupleConj (fun l:Fin L=>realCartesianHarmonic (l.val+2))

lemma cartesianTupleEquiv_apply (L:ℕ)
    (X:∀l:Fin L,Module.End ℝ (realHarmonicSpace (l.val+2))) (l:Fin L) :
    cartesianTupleEquiv L X l=(realCartesianHarmonic (l.val+2)).conj (X l) := rfl

end HarmonicCounterexample.Control

end

noncomputable section


namespace HarmonicCounterexample.Control
open Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {α κ:Type*} {V:α→Type*} {ι:α→Type*}
  [∀i,AddCommGroup (V i)] [∀i,Module ℝ (V i)]
  [∀i,Fintype (ι i)] [∀i,DecidableEq (ι i)]

def matrixTupleEquiv (b:∀i,Basis (ι i) ℝ (V i)) :
    (∀i,End ℝ (V i)) ≃ₗ⁅ℝ⁆ (∀i,Matrix (ι i) (ι i) ℝ) :=
  (AlgEquiv.piCongrRight (fun i=>LinearMap.toMatrixAlgEquiv (b i))).toLieEquiv

lemma matrixTupleEquiv_apply (b:∀i,Basis (ι i) ℝ (V i)) (X:∀i,End ℝ (V i)) (i:α) :
    matrixTupleEquiv b X i=LinearMap.toMatrix (b i) (b i) (X i) := rfl

theorem simultaneous_toMatrix (b:∀i,Basis (ι i) ℝ (V i))
    (g:κ→∀i,End ℝ (V i))
    (hg:∀X,(∀i,LinearMap.trace ℝ (V i) (X i)=0)→
      X∈LieSubalgebra.lieSpan ℝ _ (Set.range g)) :
    ∀X:(∀i,Matrix (ι i) (ι i) ℝ),(∀i,(X i).trace=0)→
      X∈LieSubalgebra.lieSpan ℝ _ (Set.range (fun k=>matrixTupleEquiv b (g k))) := by
  intro X hX
  have ht (i:α) : LinearMap.trace ℝ (V i) ((matrixTupleEquiv b).symm X i)=0 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (b i)]
    change (matrixTupleEquiv b ((matrixTupleEquiv b).symm X) i).trace=0
    rw [LieEquiv.apply_symm_apply]
    exact hX i
  have hm : X∈(LieSubalgebra.lieSpan ℝ _ (Set.range g)).map (matrixTupleEquiv b).toLieHom :=
    (LieSubalgebra.mem_map _ _ _).mpr ⟨(matrixTupleEquiv b).symm X,hg _ ht,(matrixTupleEquiv b).apply_symm_apply X⟩
  rw [LieSubalgebra.map_lieSpan] at hm
  simpa only [← Set.range_comp,LieEquiv.coe_toLieHom,Function.comp_def] using hm
end HarmonicCounterexample.Control

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Module Berger Angular LinearODE Control ComplexAngular
open scoped InnerProductSpace

lemma dim_ge_two (l:ℕ) : 2≤Module.finrank ℝ (H l) := by
  rw [← (realCartesianHarmonic (l+2)).finrank_eq,realHarmonicSpace_finrank,
    harmonicSpace_finrank_sixteen]
  have h1 := Nat.choose_pos (show 14≤l+16 by omega)
  have h2 := Nat.choose_pos (show 14≤l+15 by omega)
  omega

end HarmonicCounterexample.Construction

end

noncomputable section


namespace HarmonicCounterexample.LinearODE
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma slow_linearMap (r B beta p theta:ℝ) (D:E→L[ℝ]E) :
    (bergerSlowGenerator r B beta p theta 1 D).toLinearMap=
      (beta/(p+2*theta)) • ((r*B) • (1:Module.End ℝ E)+D.toLinearMap) := by
  ext v
  simp only [bergerSlowGenerator,mul_one,ContinuousLinearMap.coe_coe,
    smul_apply,add_apply,one_apply_eq_self,LinearMap.smul_apply,
    LinearMap.add_apply,Module.End.one_apply,smul_smul]

lemma orthogonalMatrix_toMatrix {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {ι:Type*} [Fintype ι] [DecidableEq ι]
    (b:OrthonormalBasis ι ℝ F) (T:F→L[ℝ]F) :
    orthogonalMatrix b T=LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap := rfl
end HarmonicCounterexample.LinearODE

end

noncomputable section


namespace HarmonicCounterexample.Control
open Module
variable {α:Type*} {V:α→Type*} {ι:α→Type*}
  [∀i,AddCommGroup (V i)] [∀i,Module ℝ (V i)]
  [∀i,Fintype (ι i)] [∀i,DecidableEq (ι i)]
lemma matrixTupleEquiv_trace (b:∀i,Basis (ι i) ℝ (V i))
    (X:∀i,Module.End ℝ (V i)) (i:α) :
    (matrixTupleEquiv b X i).trace=LinearMap.trace ℝ (V i) (X i) :=
  (LinearMap.trace_eq_matrix_trace ℝ (b i) (X i)).symm
end HarmonicCounterexample.Control

end

noncomputable section


namespace HarmonicCounterexample.Construction
open Module Angular LinearODE Control Berger
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped BigOperators

lemma rank_ne (l:ℕ) : (Module.finrank ℝ (H l):ℝ)≠0 := by
  exact_mod_cast (show Module.finrank ℝ (H l)≠0 by have := dim_ge_two l;omega)

end HarmonicCounterexample.Construction

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_HopfSpectrum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section


namespace HarmonicCounterexample
lemma eigen_dimension_lower {V W:Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (f:V→ₗ[ℝ]W) (hf:Function.Injective f) (T:Module.End ℝ W) (v:ℝ)
    (h:∀x,T (f x)=v • f x) : Module.finrank ℝ V≤Module.finrank ℝ (Module.End.eigenspace T v) := by
  let F := f.codRestrict (Module.End.eigenspace T v) (fun x=>Module.End.mem_eigenspace_iff.mpr (h x))
  exact LinearMap.finrank_le_finrank_of_injective (show Function.Injective F from
    fun x y hxy=>hf (congrArg Subtype.val hxy))
end HarmonicCounterexample

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Intrinsic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology ENNReal ContDiff

namespace HarmonicCounterexample

/-- The exact coordinate quadratic form used by path length. -/
def quadratic {n : ℕ} (g : SmoothMetric n) (x v : Space n) : ℝ :=
  ∑ i, ∑ j, g.coeff x i j * v i * v j

def speed {n : ℕ} (g : SmoothMetric n) (γ : ℝ → Space n) (t : ℝ) : ℝ :=
  Real.sqrt (quadratic g (γ t) (deriv γ t))

end HarmonicCounterexample

end

end OAI
end

section
-- module Solutions.OAIQ534_HG.HarmonicGrowth_Growth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace HarmonicCounterexample.LinearODE
open Filter
open scoped Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Select the actual center-regular solution by its value at a positive late
sphere. No arbitrary two-sided ODE solution is introduced. -/
def regularAt (A : ℝ → E →L[ℝ] E) (p : ℝ → ℝ) (l a : ℝ) (x : E) (t : ℝ) : E :=
  operatorValue A p l t (Ring.inverse (operatorValue A p l a) x)

end HarmonicCounterexample.LinearODE

end

end OAI
end


