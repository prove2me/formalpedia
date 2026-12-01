-- Prove2me | Definitions.hex_16.hex_00.Def_OAIQ535FL000
-- name    : OAIQ535FL000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T00:22:22.411338+00:00
-- url     : https://prove2.me/theorems/1600801a-fed7-5088-97d7-36de889e68b0
-- title:
--   Definitions bundle OAIQ535FL000 of the split of OpenAI, Almost-everywhere Fourier convergence in L log L
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.FourierLLogL.paperMain`, carved from OpenAI's openai/math development (OpenAI, *Almost-everywhere Fourier convergence in L log L*, OpenAI Math Release, September 23, 2026, result family 75, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 914 declarations of OpenAI's Lean: 680 definitions, 45 inductive types or structures, 18 instances and 171 theorems. The definitions and types are `OAI.FourierLLogL.Compress.Arena`, `OAI.FourierLLogL.Compress.Emp`, `OAI.FourierLLogL.Compress.Labelled`, `OAI.FourierLLogL.Compress.Letters`, `OAI.FourierLLogL.Compress.Params.base`, `OAI.FourierLLogL.Compress.Params.cap`, `OAI.FourierLLogL.Compress.Params.capE`, `OAI.FourierLLogL.Compress.Params.ell`, `OAI.FourierLLogL.Compress.Params.height`, `OAI.FourierLLogL.Compress.Params.levelHigh`, `OAI.FourierLLogL.Compress.Params.levelLow`, `OAI.FourierLLogL.Compress.Params.long`, `OAI.FourierLLogL.Compress.Params.mSched`, `OAI.FourierLLogL.Compress.Params.nSched`, `OAI.FourierLLogL.Compress.Params.qSched`, `OAI.FourierLLogL.Compress.Params.sLen`, `OAI.FourierLLogL.Compress.Params.sSeg`, `OAI.FourierLLogL.Compress.Params.searchSched`, `OAI.FourierLLogL.Compress.Params.slow`, `OAI.FourierLLogL.Compress.Params.stepHigh`, `OAI.FourierLLogL.Compress.Params.stepLow`, `OAI.FourierLLogL.Compress.Params.stepRows`, `OAI.FourierLLogL.Compress.Params.wide`, `OAI.FourierLLogL.Compress.S`, `OAI.FourierLLogL.Compress.Sample`, `OAI.FourierLLogL.Compress.Schedule`, `OAI.FourierLLogL.Compress.Schedule.loss`, `OAI.FourierLLogL.Compress.Schedule.size`, `OAI.FourierLLogL.Compress.Starting`, `OAI.FourierLLogL.Compress.Ticket`, `OAI.FourierLLogL.Compress.WordSample`, `OAI.FourierLLogL.Compress.ans`, `OAI.FourierLLogL.Compress.appPerm`, `OAI.FourierLLogL.Compress.appendOne`, `OAI.FourierLLogL.Compress.bill`, `OAI.FourierLLogL.Compress.blend`, `OAI.FourierLLogL.Compress.covered`, `OAI.FourierLLogL.Compress.ctxt`, `OAI.FourierLLogL.Compress.defect`, `OAI.FourierLLogL.Compress.exch` and 685 more.
--
--   **Sources.** They come from these modules of lean/OAI/Analysis, in whole or in part: `FourierLLogL_Assembly_Cast`, `FourierLLogL_Assembly_Chill`, `FourierLLogL_Assembly_Duration`, `FourierLLogL_Assembly_Festival`, `FourierLLogL_Assembly_Gross`, `FourierLLogL_Assembly_Rail`, `FourierLLogL_Assembly_Receipt`, `FourierLLogL_Assembly_Series`, `FourierLLogL_Assembly_Slab`, `FourierLLogL_Assembly_Tokens`, `FourierLLogL_Assembly_Verdict`, `FourierLLogL_Capture_Append`, `FourierLLogL_Capture_Book`, `FourierLLogL_Capture_Criterion`, `FourierLLogL_Capture_Curve`, `FourierLLogL_Capture_Dual`, `FourierLLogL_Capture_Flex`, `FourierLLogL_Capture_Mask`, `FourierLLogL_Capture_MaskKernel`, `FourierLLogL_Compress_Blocks`, `FourierLLogL_Compress_Context`, `FourierLLogL_Compress_Cost`, `FourierLLogL_Compress_Fraction`, `FourierLLogL_Compress_Low`, `FourierLLogL_Compress_Observe`, `FourierLLogL_Compress_Params`, `FourierLLogL_Compress_Phase`, `FourierLLogL_Compress_Prefix`, `FourierLLogL_Compress_Rent`, `FourierLLogL_Compress_Schedule`, `FourierLLogL_Compress_Search`, `FourierLLogL_Compress_Select`, `FourierLLogL_Compress_ThinChoice`, `FourierLLogL_Compress_Thinning`, `FourierLLogL_Compress_Variational`, `FourierLLogL_Dyadic_Circle`, `FourierLLogL_Dyadic_Discrete`, `FourierLLogL_Dyadic_Grid`, `FourierLLogL_Dyadic_Lift`, `FourierLLogL_Dyadic_Node`, `FourierLLogL_Dyadic_Snap`, `FourierLLogL_Dyadic_Span`, `FourierLLogL_Edges_Charge`, `FourierLLogL_Edges_Extended`, `FourierLLogL_Edges_Fringe`, `FourierLLogL_Edges_Global`, `FourierLLogL_Edges_Intervals`, `FourierLLogL_Edges_Window`, `FourierLLogL_Edges_Wire`, `FourierLLogL_Finite_Comparison`, `FourierLLogL_Finite_Complex`, `FourierLLogL_Finite_Entropy`, `FourierLLogL_Finite_Independent`, `FourierLLogL_Finite_Law`, `FourierLLogL_Finite_Mixture`, `FourierLLogL_Finite_Signal`, `FourierLLogL_Fourier_Affine`, `FourierLLogL_Fourier_Coordinates`, `FourierLLogL_Fourier_Dirichlet`, `FourierLLogL_Fourier_Endpoint`, `FourierLLogL_Fourier_Haar`, `FourierLLogL_Fourier_Kappa`, `FourierLLogL_Fourier_Kernel`, `FourierLLogL_Fourier_Scale`, `FourierLLogL_Fourier_Translate`, `FourierLLogL_Paths_Checkpoint`, `FourierLLogL_Paths_Chief`, `FourierLLogL_Paths_Encore`, `FourierLLogL_Paths_Energies`, `FourierLLogL_Paths_Flash`, `FourierLLogL_Paths_Frost`, `FourierLLogL_Paths_Launch`, `FourierLLogL_Paths_Letters`, `FourierLLogL_Paths_Ray`, `FourierLLogL_Paths_Ribbon`, `FourierLLogL_Paths_Run`, `FourierLLogL_Paths_Screen`, `FourierLLogL_Paths_Ticket`, `FourierLLogL_Paths_Tilt`, `FourierLLogL_Paths_Trip`, `FourierLLogL_Paths_Troupe`, `FourierLLogL_Paths_Upkeep`, `FourierLLogL_Paths_Wager`, `FourierLLogL_Plateau_Features`, `FourierLLogL_Plateau_Local`, `FourierLLogL_Plateau_Output`, `FourierLLogL_Plateau_Thread`, `FourierLLogL_Procedure_Addition`, `FourierLLogL_Procedure_Capital`, `FourierLLogL_Procedure_Counts`, `FourierLLogL_Procedure_Deficit`, `FourierLLogL_Procedure_Fisher`, `FourierLLogL_Procedure_Fork`, `FourierLLogL_Procedure_Likelihood`, `FourierLLogL_Procedure_Memory`, `FourierLLogL_Procedure_Play`, `FourierLLogL_Procedure_Rare`, `FourierLLogL_Procedure_Rating`, `FourierLLogL_Procedure_Road`, `FourierLLogL_Procedure_Score`, `FourierLLogL_Procedure_Surprisal`, `FourierLLogL_Procedure_Tree`, `FourierLLogL_Snapshot_Activate`, `FourierLLogL_Snapshot_Difference`, `FourierLLogL_Snapshot_Display`, `FourierLLogL_Snapshot_Measure`, `FourierLLogL_Snapshot_Near`, `FourierLLogL_Snapshot_Rec`, `FourierLLogL_Snapshot_Representative`, `FourierLLogL_Thermal_Alarm`, `FourierLLogL_Thermal_Bias`, `FourierLLogL_Thermal_Form`, `FourierLLogL_Thermal_Ginibre`, `FourierLLogL_Thermal_GridFreq`, `FourierLLogL_Thermal_History`, `FourierLLogL_Thermal_Levels`, `FourierLLogL_Thermal_Obtain`, `FourierLLogL_Thermal_Order`, `FourierLLogL_Thermal_Packing`, `FourierLLogL_Thermal_Piece`, `FourierLLogL_Thermal_Positive`, `FourierLLogL_Thermal_Posterior`, `FourierLLogL_Thermal_Power`, `FourierLLogL_Thermal_Product`, `FourierLLogL_Thermal_Reference`, `FourierLLogL_Thermal_Shrink`, `FourierLLogL_Thermal_Spatial`, `FourierLLogL_Thermal_Stretch`, `FourierLLogL_Thermal_Tilted`, `FourierLLogL_Thermal_True`, `FourierLLogL_Thermal_Update`, `Fourier_HeightLayers`.
--
--   **Imports.** It imports the published bundle `Def_FourierLLogL`.
--
--   **Imported by** (directly, in this split): the statements `OAI.FourierLLogL.Compress.entropy_compression`, `OAI.FourierLLogL.Dyadic.Procedure.Paths.CastShow.grossOur` and `OAI.FourierLLogL.Dyadic.gridProof`; the proofs of `OAI.FourierLLogL.Compress.entropy_compression`, `OAI.FourierLLogL.Dyadic.Procedure.Paths.CastShow.grossOur`, `OAI.FourierLLogL.Dyadic.gridProof` and `OAI.FourierLLogL.paperMain`.
-- source:
--   OpenAI, Almost-everywhere Fourier convergence in L log L, OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 75; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Almost-everywhere-Fourier-convergence-in-L-log-L-September-23-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Analysis at commit 3344da5

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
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
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Separation.CompletelyRegular
import Definitions.hex_2a.hex_8d.Def_FourierLLogL

section
-- module Solutions.OAIQ535FL.Compat
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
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
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Law
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Finite probability tools used in the compression and the dyadic model -/

open Function Set Filter
open scoped BigOperators
noncomputable section

namespace OAI

namespace FourierLLogL
universe u v w w'

def lawSet (α : Type u) [Fintype α] : Set (α → ℝ) :=
  {f | (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1}

abbrev Law (α : Type u) [Fintype α] : Type u := lawSet α

instance instFunLikeLawReal {α : Type u} [Fintype α] : FunLike (Law α) α ℝ where
  coe P := P.val
  coe_injective := by aesop

instance instCompactSpaceLaw {α : Type u} [Fintype α] : CompactSpace (Law α) := by
  apply isCompact_iff_compactSpace.mp
  have hclosed : IsClosed (lawSet α) := by
    have heq : lawSet α =
        (⋂ x, {f : α → ℝ | 0 ≤ f x}) ∩ {f | ∑ x, f x = 1} := by
      ext f
      simp [lawSet]
    rw [heq]
    exact (isClosed_iInter (fun x =>
      isClosed_le continuous_const (continuous_apply x))).inter
      (isClosed_eq (by fun_prop) continuous_const)
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc : IsCompact (Set.Icc (0 : α → ℝ) 1)) hclosed
  intro f hf
  rcases hf with ⟨h0, hsum⟩
  constructor
  · exact fun x => h0 x
  · intro x
    change f x ≤ (1 : ℝ)
    rw [← hsum]
    exact Finset.single_le_sum (fun y _ => h0 y) (Finset.mem_univ x)

namespace Law
variable {α : Type u} {β : Type v} {γ : Type w} {η : Type w'}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype η]

protected lemma nonneg (P : Law α) (x) : 0 ≤ P x := P.property.1 x

protected lemma total (P : Law α) : ∑ x, P x = 1 := P.property.2

def Ex (P : Law α) (f : α → ℝ) : ℝ := ∑ x, P x * f x

lemma Ex_const (P : Law α) (c : ℝ) : P.Ex (fun _ => c) = c := by
  rw [Ex, ← Finset.sum_mul, P.total, one_mul]

lemma Ex_sub (P : Law α) (f g : α → ℝ) :
    P.Ex (fun x => f x - g x) = P.Ex f - P.Ex g := by
  simp_rw [Ex, mul_sub, Finset.sum_sub_distrib]

lemma Ex_mul (P : Law α) (f : α → ℝ) (c : ℝ) :
    P.Ex (fun x => f x * c) = P.Ex f * c := by
  simp_rw [Ex, ← mul_assoc, Finset.sum_mul]

lemma Ex_lmul (P : Law α) (f : α → ℝ) (c : ℝ) :
    P.Ex (fun x => c * f x) = c * P.Ex f := by
  simpa only [mul_comm c] using Ex_mul P f c

lemma Ex_finset_sum {ι : Type*} (s : Finset ι) (P : Law α) (f : ι → α → ℝ) :
    P.Ex (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, P.Ex (f i) := by
  unfold Ex
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma Ex_mono_mem (P : Law α) {f g : α → ℝ}
    (h : ∀ x, 0 < P x → f x ≤ g x) : P.Ex f ≤ P.Ex g := by
  refine Finset.sum_le_sum fun x _ => ?_
  obtain hP | hP := eq_or_lt_of_le (P.nonneg x)
  · rw [← hP, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x hP) hP.le

lemma Ex_mono (P : Law α) {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : P.Ex f ≤ P.Ex g := P.Ex_mono_mem fun x _ => h x

lemma Ex_nonneg (P : Law α) {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.Ex f := by
  simpa only [Ex_const] using P.Ex_mono h

open scoped Classical
def prob (P : Law α) (p : α → Prop) : ℝ := P.Ex (fun x => if p x then 1 else 0)

lemma prob_eq (P : Law α) (p : α → Prop) [DecidablePred p] :
    P.prob p = ∑ x, if p x then P x else 0 := by simp only [prob, Ex, mul_ite, mul_one, mul_zero]

def point (x : α) : Law α := by
  classical
  exact ⟨Pi.single x 1, (fun y => by by_cases h : y = x <;> simp [h]), by simp⟩

def uniform (α : Type u) [Fintype α] [Nonempty α] : Law α :=
  ⟨fun _ => (Fintype.card α : ℝ)⁻¹, fun _ => by positivity, by simp [Fintype.card_ne_zero]⟩

lemma uniform_apply [Nonempty α] (x : α) : uniform α x = (Fintype.card α : ℝ)⁻¹ := rfl

/-- First draw from P, then apply a channel. -/
def through (P : Law α) (k : α → Law β) : Law β :=
  ⟨fun y => P.Ex (fun x => k x y), fun _ => Ex_nonneg _ (fun x => (k x).nonneg _), by
    simp_rw [← Ex_finset_sum _ P (fun y x => k x y), Law.total, Ex_const]⟩


/-- First draw from P, then apply a channel, retaining the original. -/
def withNext (P : Law α) (k : α → Law β) : Law (α × β) :=
  ⟨fun z => P z.1 * k z.1 z.2, fun z => mul_nonneg (P.nonneg _) ((k z.1).nonneg _), by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Law.total, mul_one]⟩

def tensorP (P : Law α) (Q : Law β) := withNext P (fun _ => Q)

/-- Law of a function (random variable). -/
def send (P : Law α) (X : α → β) : Law β := P.through (fun x => point (X x))


/-- Conditional distribution on an event; returns the old law when probability is zero. -/
def condP (P : Law α) (p : α → Prop) : Law α :=
  if hp : 0 < P.prob p then
    ⟨fun x => (if p x then P x else 0) / P.prob p,
      fun x => div_nonneg (by split_ifs; exact P.nonneg _; exact le_rfl) hp.le, by
      rw [← Finset.sum_div, ← prob_eq P p, div_self hp.ne']⟩
  else P

/-- Post law after observing W=b. -/
def after (P : Law α) (W : α → β) (b : β) := P.condP (fun x => W x = b)

/-- Binary mixture; real probability t for the first option. -/
def mixture (P Q : Law α) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Law α :=
  ⟨fun a => t * P a + (1-t) * Q a, fun a => add_nonneg
    (mul_nonneg h0 (P.nonneg a)) (mul_nonneg (by linarith) (Q.nonneg a)), by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Law.total] <;> ring⟩

/-- Change density proportionally to a nonnegative function. -/
def proportional (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (ht : 0 < ∑ x, w x) : Law α :=
  ⟨fun x => w x / ∑ y, w y, fun x => div_nonneg (hw x) ht.le, by rw [← Finset.sum_div, div_self ht.ne']⟩

end Law
end FourierLLogL

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Entropy
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Finite conditional entropy -/
open Function Set Filter
open scoped BigOperators
noncomputable section

namespace OAI

namespace FourierLLogL.Law
universe u v w w'
variable {α : Type u} {β : Type v} {γ : Type w} {η : Type w'}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype η]

open Real

/-- cross entropy (only meaningful for comparison positive on support). -/
def crossE (P : Law α) (q : α → ℝ) : ℝ := P.Ex fun x => -log (q x)

def entropy (P : Law α) : ℝ := crossE P P

/-- Positivity on support condition. -/
def dominated (P Q : Law α) : Prop := ∀ x, 0 < P x → 0 < Q x

def kl (P Q : Law α) : ℝ := P.crossE Q - P.entropy

/-- Shannon entropy of an observable on the finite law P. -/
def H (P : Law α) (X : α → β) : ℝ := (P.send X).entropy

/-- Conditional entropy H(X|W). -/
def Hcond (P : Law α) (X : α → β) (W : α → γ) : ℝ :=
  P.H (fun x => (X x, W x)) - P.H W

end FourierLLogL.Law

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Comparison
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Comparison, data processing and Pinsker -/

open Function Filter Set
open scoped BigOperators
noncomputable section

namespace OAI

namespace FourierLLogL.Law
open Real
universe u v w w'
variable {α : Type u} {β : Type v} {γ : Type w} {η : Type w'}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype η]

def tv (P Q : Law α) := (∑ a, |P a - Q a|) / 2

end FourierLLogL.Law

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Mixture
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Entropy of mixtures -/
open Function Set Filter
open scoped BigOperators
noncomputable section

namespace OAI

namespace FourierLLogL.Law
open Real
universe u v w w'

variable {α : Type u} {β : Type v} {γ : Type w} {η : Type w'}
  [Fintype α] [Fintype β] [Fintype γ] [Fintype η]


def coinP (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Law Bool :=
  mixture (point true) (point false) t h0 h1

end FourierLLogL.Law

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Independent
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Product laws -/
open Set Function Filter
open scoped BigOperators
noncomputable section

namespace OAI

namespace FourierLLogL.Law
open Real
universe u u' v v' w w'
variable {ι : Type u} {τ : Type u'} {α : Type v} {β : Type v'} {γ : Type w} {η : Type w'}
  [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
  [Fintype α] [Fintype β] [Fintype γ] [Fintype η]

def pack (P : ι → Law α) : Law (ι → α) :=
  ⟨fun x => ∏ i, P i (x i), fun x => Finset.prod_nonneg (fun i _ => (P i).nonneg _), by
    rw [← Fintype.prod_sum (fun i x => P i x)]
    simp [Law.total]⟩

end FourierLLogL.Law

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Cost
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Noisy sum entropy cost -/

open Set Function Filter
open scoped BigOperators
noncomputable section

namespace OAI

namespace FourierLLogL.Compress
open Real Law

variable {ι τ κ α Ω Ω' A G : Type}
variable [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
variable [Fintype α] [Fintype Ω] [Fintype Ω'] [Fintype A] [Fintype G] [AddCommGroup G]

def tot (tag : α → G) (x : ι → α) : G := ∑ i, tag (x i)

def ans (tag : α → G) (X : Ω → ι → α) (U : Ω → G) (a : Ω) := tot tag (X a)+U a

/-- Noisy bill: cross entropy with fixed comparator law per position, entropy of
letter vector conditional on noisy sum, plus error cost. -/
def bill (tag : α → G) (c : G → ℝ) (q : Law α)
    (P : Law Ω) (X : Ω → ι → α) (U : Ω → G) :=
  (∑ i, P.Ex fun a => -log (q (X a i))) - P.Hcond X (ans tag X U) + P.Ex (fun a => c (U a))

/-- All letters have support contained in comparison law's. -/
def covered (P : Law Ω) (X : Ω → ι → α) (q : Law α) : Prop :=
  ∀ x, 0 < P x → ∀ i, 0 < q (X x i)

def keep (X : Ω → ι → α) (s : τ → ι) := fun a i => X a (s i)

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Variational
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Noisy variational construction -/

open Set Function Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {ι α G : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype G] [AddCommGroup G]

abbrev Sample (ι α G : Type) := (ι → α) × G

def Emp (P : Law (Sample ι α G)) (a : α) : ℝ :=
  ∑ i, P.send (fun x => x.1 i) a

/-- Average of exp(-c) on the sum-difference of 2T independent letters. -/
def heatMoment (ι : Type) [Fintype ι] [DecidableEq ι] (p : Law α) (tag : α → G) (c : G → ℝ) : ℝ :=
  let Q := pack (fun _ : ι => p)
  Q.Ex fun y => Q.Ex fun x => exp (-c (tot tag y - tot tag x))


variable [Nonempty α]


def appPerm (e : Equiv.Perm ι) (x : Sample ι α G) : Sample ι α G :=
  ((fun i => x.1 (e i)), x.2)

def exch (P : Law (Sample ι α G)) := ∀ e : Equiv.Perm ι, P.send (appPerm e) = P

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Blocks
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Indexed blocks of letters -/

open Function Filter Set
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real

abbrev Letters (n : ℕ) (α : Type) := Fin n → α
abbrev WordSample (n : ℕ) (α G : Type) := Sample (Fin n) α G

variable {ι τ κ n m k : ℕ} {α Ω G : Type}

def offset (j l : ℕ) (h : j+l ≤ n) (i : Fin l) : Fin n := ⟨j+i, by have := i.isLt; omega⟩

def readBlock (X : Ω → Letters n α) (j l : ℕ) (h : j+l ≤ n) :=
  keep X (offset j l h)
def prefixB (X : Ω → Letters n α) (l : ℕ) (h : l ≤ n) := readBlock X 0 l (by omega)
def readLetter (X : Ω → Letters n α) (j : ℕ) (h : j<n) := fun x => X x ⟨j,h⟩


def splitIx {n : ℕ} (l m : ℕ) (h : l+m=n) : (Fin m ⊕ Fin l) ≃ Fin n :=
  ((Equiv.sumComm _ _).trans finSumFinEquiv).trans (finCongr h)


section reindex
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]

variable [Fintype α] [Fintype G]

def subSample (g : J → I) (p : Sample I α G) : Sample J α G :=
  ((fun j => p.1 (g j)), p.2)

end reindex

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Rent
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Cost of a coupling of contextual rows -/

open Set Function Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {A B U V W G Ω Ω' E : Type} [Fintype A] [Fintype B]
  [Fintype U] [Fintype V] [Fintype W] [Fintype G] [Fintype E] [Nonempty E]
  [AddCommGroup G] [Fintype Ω] [Fintype Ω']
  {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

/-- Context part of a vector of full rows. -/
def ctxt (w : A → V) (X : Ω → I → A) (a : Ω) (i : I) := w (X a i)
def readP (X : Ω → I → A) (i : I) (a : Ω) : A := X a i

/-- Contextual cost of a coupling with tag-sum output and random error ø of alphabet E. -/
def rent (tag : A → G) (w : A → V) (u : E → G) (c : E → ℝ)
    (P : Law Ω) (X : Ω → I → A) (U : Ω → E) :=
  (∑ i, P.Hcond (readP X i) (w ∘ readP X i)) -
    P.Hcond X (fun a => (ans tag X (fun x => u (U x)) a, ctxt w X a)) +
      P.Ex (fun a => c (U a))

def hasRows (p : Law A) (P : Law Ω) (X : Ω → I → A) : Prop :=
  ∀ i, P.send (readP X i) = p

/-- Min rent uses r rows. -/
def opt (n : ℕ) (p : Law A) (tag : A → G) (w : A → V) (u : E → G) (c : E → ℝ) :=
  sInf ((fun P : Law (WordSample n A E) => rent tag w u c P Prod.fst Prod.snd) ''
    {P | hasRows p P Prod.fst})

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Prefix
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Entropy increments along a prefix -/

open Function Set Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {n m : ℕ} {α Ω G : Type} [Fintype α] [Fintype Ω] [Fintype G]

def rateH (P : Law Ω) (X : Ω → Letters n α) (j : ℕ) :=
  if h : j < n then P.Hcond (readLetter X j h) (prefixB X j h.le) else 0


abbrev S := WordSample

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Select
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Selecting conditional iid comparator -/
open Set Function Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Real Law

variable {α G Ω : Type} [Fintype α] [Fintype G] [Fintype Ω] [AddCommGroup G]


def iid (p : Law α) (n : ℕ) := pack (fun _ : Fin n => p)

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Context
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Function Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {A V W G E α β Ω Ω' : Type} [Fintype A] [Fintype G] [AddCommGroup G]
    [Fintype α] [Fintype β] [Fintype Ω] [Fintype Ω'] [Fintype V] [Fintype W]
    [Fintype E] [Nonempty E] {n : ℕ}
set_option linter.unusedSectionVars false

/-- Numerical Context State. -/
structure Labelled (A : Type) [Fintype A] where
  obs : Type
  [fObs : Fintype obs]
  law : Law (A × obs)

attribute [instance] Labelled.fObs

def initial (p : Law A) : Labelled A := {obs := Unit, law:=p.send (fun x => (x,()))}

def refines (P Q : Labelled A) : Prop :=
  ∃ u : P.obs → Q.obs, P.law.send (fun a => (a.1,u a.2)) = Q.law

def lblSum (tag : A → G) (W : Labelled A) (m : ℕ) (x : Letters m (A × W.obs)) : G :=
  tot (tag ∘ Prod.fst) x
def lblCtx (W : Labelled A) (m : ℕ) (x : Letters m (A × W.obs)) : Letters m W.obs :=
  fun i => (x i).2

/-- m-letter block of joint letter-and-context pairs, iid. -/
def lblP (W : Labelled A) (m : ℕ) := iid W.law m

/-- Conditional entropy of total sum. -/
def fundG (tag : A → G) (p : Labelled A) (m : ℕ) :=
  (lblP p m).Hcond (lblSum tag p m) (lblCtx p m)

/-- Conditional exact cost. -/
def fundI (tag : A → G) (P : Labelled A) (r : ℕ) :=
  opt r P.law (tag ∘ Prod.fst) Prod.snd (fun _ : Unit => (0:G)) (fun _ => 0)

/-- Conditional m-block noisy cost. -/
def fundK (tag : A → G) (c : G → ℝ) (P : Labelled A) (m r : ℕ) :=
  opt r (lblP P m) (lblSum tag P m) (lblCtx P m) id c

def appendOne {m : ℕ} (p : A × Letters m A) : Letters (m+1) A := Fin.cons p.1 p.2

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Observe
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The block observation -/

open Set Function Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {A V G E Ω Ω' : Type} [Fintype A] [Fintype G] [AddCommGroup G]
    [Fintype Ω] [Fintype Ω']
set_option linter.unusedSectionVars false


def sumLaw (tag : A → G) (P : Labelled A) (m : ℕ) :=
  (lblP P m).send (fun a => (lblSum tag P m a,lblCtx P m a))

def sumPlus (tag : A → G) (P : Labelled A) (m : ℕ)
    (x : (A × P.obs) × (G × Letters m P.obs)) : G × Letters (m+1) P.obs :=
  (tag x.1.1+x.2.1, appendOne (x.1.2,x.2.2))

def rowPlus (tag : A → G) (P : Labelled A) (m : ℕ)
    (x : (A × P.obs) × (G × Letters m P.obs)) := (x.1.1,sumPlus tag P m x)

abbrev observe (tag : A → G) (P : Labelled A) (m : ℕ) : Labelled A :=
  { obs := G × Letters (m+1) P.obs
    law := (P.law.tensorP (sumLaw tag P m)).send (rowPlus tag P m) }

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Fraction
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Partial refinements -/

open Set Function Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {V W Y Ω G A : Type} [Fintype A] [Fintype V] [Fintype W] [Fintype G]
    [Fintype Y] [Fintype Ω] [AddCommGroup G]

def retag (f : V → W) (x : A×V) : A×W := (x.1,f x.2)

abbrev blend (P Q : Labelled A) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Labelled A :=
  { obs := P.obs ⊕ Q.obs
    law := mixture (P.law.send (retag Sum.inl)) (Q.law.send (retag Sum.inr)) t h0 h1 }


def upRows (n : ℕ) (f : V→W) (x : WordSample n (A×V) Unit) :
    WordSample n (A×W) Unit := (ctxt (retag f) Prod.fst x, x.2)

def packedH (n : ℕ) (tag : A→G) (W : Type) [Fintype W] (x : WordSample n (A×W) Unit) :=
  (ans (tag ∘ Prod.fst) Prod.fst (fun _ => 0) x,ctxt Prod.snd Prod.fst x)

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Search
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Two-order finite refinement search -/
open Set Function Filter
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
set_option maxHeartbeats 600000
open Real
universe u
variable {S : Type u}

/-- Normalized potentials. A can only move down in time. Across indices A
moves up while the low and high potentials are margins of disjoint intervals
that move down. -/
structure Arena (S : Type u) where
  N : ℕ
  mov : S → S → Prop
  refl (s) : mov s s
  trans {s t u} : mov s t → mov t u → mov s u
  topc : S → ℝ
  pay {s t} : mov s t → topc t ≤ topc s
  A : ℕ → S → ℝ
  Alo (s i) (hi : i<N) : 0 ≤ A i s
  Ahi (s i) (hi : i<N) : A i s ≤ 1
  Am (s) {i j} (hi : i ≤ j) (hj : j<N) : A i s ≤ A j s
  As {s t} (h : mov s t) {i} (hi : i<N) : A i t ≤ A i s
  L : ℕ → S → ℝ
  H : ℕ → S → ℝ
  Llo (s i) (hi : i<N) : 0 ≤ L i s
  Hhi (s i) (hi : i<N) : H i s ≤ 1
  LH (s i) (hi : i<N) : L i s ≤ H i s
  BC (s) {i j} (hi : i < j) (hj : j<N) : H j s ≤ L i s
  Ls {s t} (h : mov s t) {i} (hi : i<N) : L i t ≤ L i s
  Hs {s t} (h : mov s t) {i} (hi : i<N) : H i t ≤ H i s
  found : S → Prop
  rate : ℝ
  r0 : 0 < rate
  offer (s) {i} (hi : i < N) (h : ¬ found s) (x : ℝ) (hp : 0 < x) (hb : x ≤ rate) :
    ∃ t, mov s t ∧ x ≤ A i s - A i t ∧
      topc s - topc t ≤ 2*(H i s-L i s)*x

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Schedule
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Using the refinement search -/

open Function Filter Set
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real

/-- Parameters of the two-order search. -/
structure Schedule where
  N : ℕ
  q : ℕ
  n : ℕ
  N0 : 0 < N
  q0 : 0 < q
  n0 : 0 < n
  u : ℝ
  a : ℝ
  δ : ℝ
  η : ℝ
  α : ℝ
  ε : ℝ
  u0 : 0 < u
  a0 : 0 < a
  d0 : 0 < δ
  heta : δ*exp (2*u/a) ≤ η
  hn : 1 < (n:ℝ)*δ
  hα : 0 < α
  hε : 0 < ε
  hβ : 2*(a/α) ≤ 1
  hc : (ε+η)*exp (2*(a/α)*q) ≤ 1
  hq : 1 < (q:ℝ)*u
  ht : 1 < (N:ℝ)*ε

namespace Schedule
def size (w : Schedule) := w.N*(w.q*w.n)
def loss (w : Schedule) := 2*w.α+w.a*(1+w.η)
end Schedule

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Params
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Choice of entropy parameters

Here j tends to infinity, d=2^j. We take h a power of two, comparable with log j. -/
open Set Function Filter
open scoped Topology BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress.Params
open Real
def ell (j : ℕ) := Nat.log 2 (Nat.log 2 j / 1000)
def slow (j : ℕ) : ℕ := 2^ell j
def wide (j : ℕ) : ℕ := 2^slow j
def height (j : ℕ) : ℝ := 2^j
def sLen (j : ℕ) := 2^(j-6*ell j)
def sSeg (j : ℕ) := 2^(j-6*ell j-2)
def long (j : ℕ) := height j * (2:ℝ)^wide j


lemma pow_pos_nat (n : ℕ) : 0 < 2^n := Nat.pow_pos (by omega)

lemma slow_pos (j : ℕ) : 0 < slow j := pow_pos_nat _


def base (j : ℕ) : ℕ := 2^(wide j ^ 2)
def capE (j : ℕ) : ℕ := 2^(64*slow j)
def cap (j : ℕ) : ℕ := 2^capE j


def nSched (j : ℕ) : ℕ := 2^(16*slow j)
def qSched (j : ℕ) : ℕ := 2*slow j^2
def mSched (j : ℕ) : ℕ := nSched j * (qSched j*nSched j)

def searchSched (j : ℕ) (hj : 4 ≤ slow j) : Schedule := by
  let h : ℝ := slow j
  have hh : 4 ≤ h := by dsimp only [h]; exact_mod_cast hj
  have h' : 0 < h := by linarith
  let N := nSched j; let q := qSched j
  have hn : exp (6*h) ≤ (N:ℝ) := by
    have hi : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
    have hN : 0 < (N:ℝ) := by exact_mod_cast pow_pos_nat (16*slow j)
    rw [← Real.exp_log hN]
    apply Real.exp_monotone
    dsimp only [N,nSched]; push_cast; rw [Real.log_pow]
    push_cast
    unfold h at *
    nlinarith
  have Hn (k : ℝ) (hk : k ≤ 4) : 1 < N * exp (-k*h) := by
    have H : 0 < 6*h+-k*h := by nlinarith
    calc
      1 < exp (6*h+-k*h) := Real.one_lt_exp_iff.mpr H
      _ = _ := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (exp_nonneg _)
  have hq : (q:ℝ)=2*h^2 := by dsimp only [q,h,qSched]; push_cast; rfl
  refine { N := N, n := N, q := q
           N0 := pow_pos_nat _, n0 := pow_pos_nat _, q0 := ?_
           u := 1/h^2, a:= 1/h^3, δ:=exp (-4*h), η:=exp (-2*h)
           α:=32/h^2, ε:=exp (-2*h)
           u0:=by positivity
           a0:=by positivity
           d0:=exp_pos _
           heta:=?_
           hn:= Hn 4 le_rfl
           hα:=by positivity
           hε:=exp_pos _
           hβ:=?_
           hc:=?_
           hq:=?_
           ht:=Hn 2 (by norm_num) }
  · have : (0:ℝ) < q := by rw [hq]; positivity
    exact_mod_cast this
  · rw [← exp_add]
    apply le_of_eq; congr 1; field_simp <;> ring
  · field_simp <;> nlinarith
  · rw [show (1/h^3)/(32/h^2) = 1/(32*h) by field_simp]
    rw [hq,add_mul,← exp_add]
    have he : -2*h+ 2*(1/(32*h))*(2*h^2) ≤ -h := by field_simp <;> nlinarith
    have hx := Real.exp_monotone he
    rw [Real.exp_neg] at hx
    have HH : (exp h)⁻¹ ≤ 1/2 := by
      have := Real.add_one_le_exp h
      rw [inv_le_comm₀ (exp_pos h) (by norm_num)]
      norm_num <;> linarith
    linarith
  · rw [hq]; field_simp <;> nlinarith


def levelLow (j i : ℕ) : ℕ := wide j ^ 2 + 4*wide j*(mSched j-i)
def levelHigh (j i : ℕ) : ℕ := levelLow j i + 3*wide j
def stepLow (j i : ℕ) : ℕ := 2^levelLow j i
def stepHigh (j i : ℕ) : ℕ := 2^levelHigh j i

def stepRows (j i : ℕ) : ℕ := 2^(j-(6*ell j+3+levelLow j i))

end FourierLLogL.Compress.Params

end OAI
end
end

section
-- module Solutions.OAIQ535FL.Fourier_HeightLayers
attribute [-instance] _root_.OAI.FourierLLogL.instFunLikeLawReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

 

noncomputable section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace FourierLLogL

abbrev Torus := AddCircle (2 * Real.pi)


def circleMeasure : Measure Torus := AddCircle.haarAddCircle

 

def MemLLogL (f : Torus → ℂ) : Prop :=
  AEStronglyMeasurable f circleMeasure ∧
    Integrable (fun x ↦ ‖f x‖ * Real.log (2 + ‖f x‖)) circleMeasure

 

def symmetricPartialSum (f : Torus → ℂ) (N : ℕ) (x : Torus) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourierCoeff f k * fourier k x

 

 

instance instIsProbabilityMeasureTorusCircleMeasure : IsProbabilityMeasure circleMeasure := by
  unfold circleMeasure
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

@[simp] theorem circleMeasure_univ : circleMeasure Set.univ = 1 :=
  measure_univ


@[simp] theorem symmetricPartialSum_zero (N : ℕ) (x : Torus) :
    symmetricPartialSum (fun _ ↦ 0) N x = 0 := by
  simp [symmetricPartialSum, fourierCoeff]

 
@[simp] theorem symmetricPartialSum_cutoff_zero (f : Torus → ℂ) (x : Torus) :
    symmetricPartialSum f 0 x = fourierCoeff f 0 := by
  simp [symmetricPartialSum]




def heightLayerSet (f : Torus → ℂ) (j : ℕ) : Set Torus :=
  {x | Real.exp ((2 : ℝ) ^ (j + 1)) ≤ ‖f x‖ ∧
    ‖f x‖ < Real.exp ((2 : ℝ) ^ (j + 2))}

 
def heightLayer (f : Torus → ℂ) (j : ℕ) : Torus → ℂ :=
  (heightLayerSet f j).indicator f

 
def heightLayerMass (f : Torus → ℂ) (j : ℕ) : ℝ :=
  ∫ x in heightLayerSet f j, ‖f x‖ ∂circleMeasure


def boundedPart (f : Torus → ℂ) : Torus → ℂ :=
  {x | ‖f x‖ < Real.exp 2}.indicator f

end FourierLLogL

end

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Endpoint
attribute [-instance] _root_.OAI.FourierLLogL.instFunLikeLawReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Deduction of the L log L theorem from a good set estimate -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology

namespace OAI

namespace FourierLLogL

def symmetricMaximal (f : Torus → ℂ) (x : Torus) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal ‖symmetricPartialSum f N x‖

/-- Good-set estimate. We state it at exponential heights exp d with d = 2^j. -/
def GoodBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∀ (f : Torus → ℂ),
    Integrable f circleMeasure → (∫ x, ‖f x‖ ∂circleMeasure) ≤ 1 →
    (∀ᵐ x ∂circleMeasure, ‖f x‖ ≤ Real.exp ((2 : ℝ)^j)) →
    ∃ G : Set Torus, MeasurableSet G ∧
      circleMeasure Gᶜ ≤ ENNReal.ofReal (C / ((j:ℝ) + 1)^2) ∧
      (∫⁻ x in G, symmetricMaximal f x ∂circleMeasure) ≤ ENNReal.ofReal (C * (2:ℝ)^j)

/-- Trigonometric polynomials, as a subspace of continuous functions. -/
def trigPolys : Submodule ℂ C(Torus, ℂ) := Submodule.span ℂ (Set.range fourier)


def pad (j : ℕ) : ℝ := ((1/4:ℝ))^j

end FourierLLogL

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Coordinates
attribute [-instance] _root_.OAI.FourierLLogL.instFunLikeLawReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Using period one in real coordinates -/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL

namespace Period

def unitInt : Set ℝ := Ico 0 1

noncomputable def μ₁ : Measure ℝ := volume.restrict unitInt

def circle (x : ℝ) : Torus := ((2 * π) * x : ℝ)

instance instIsProbabilityMeasureRealμ₁ : IsProbabilityMeasure μ₁ := by
  constructor
  simp [μ₁, unitInt]

def coord (x : Torus) : ℝ :=
  ((AddCircle.measurableEquivIco (2*π) 0 x).val) / (2*π)

/-- Character with cycles-per-unit real frequency. -/
def phase (u x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ↑(u*((2*π) * x)))

def sumReal (f : ℝ → ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), (∫ y, f y * phase (-(k:ℤ):ℤ) y ∂μ₁) * phase k x

def maxReal (f : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal ‖sumReal f N x‖

def RealGoodBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∀ (f : ℝ → ℝ),
    Measurable f → Function.Periodic f 1 → (∀ x, 0 ≤ f x) → (∫ x, f x ∂μ₁) ≤ 1 →
    (∀ x, f x ≤ Real.exp ((2 : ℝ)^j)) →
    ∃ G : Set ℝ, MeasurableSet G ∧
      μ₁ Gᶜ ≤ ENNReal.ofReal (C / ((j:ℝ) + 1)^2) ∧
      (∫⁻ x in G, maxReal (fun y => (f y : ℂ)) x ∂μ₁) ≤ ENNReal.ofReal (C * (2:ℝ)^j)

end Period

def HasMaxCost (f : Torus → ℂ) (j : ℕ) (C : ℝ) : Prop :=
    ∃ G : Set Torus, MeasurableSet G ∧
      circleMeasure Gᶜ ≤ ENNReal.ofReal (C / ((j:ℝ) + 1)^2) ∧
      (∫⁻ x in G, symmetricMaximal f x ∂circleMeasure) ≤ ENNReal.ofReal (C * (2:ℝ)^j)

end FourierLLogL

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Haar
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Delayed Haar shifts on real intervals -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

def box (a s : ℝ) := Ico a (a+s)

def haarH : ℝ → ℝ :=
  (Ico (0:ℝ) (1/2)).indicator (fun _ => 1) -
    (Ico (1/2:ℝ) 1).indicator (fun _ => 1)

def haarG (x : ℝ) := haarH (2*x) - haarH (2*x-1)

def side (n : ℕ) : ℝ := ((1:ℝ) / 2)^n

lemma side_pos (n : ℕ) : 0 < side n := by unfold side; positivity

def lft (a s : ℝ) (n k : ℕ) : ℝ := a + k*(s * side n)

def coeffH (F : ℝ → ℂ) (a r : ℝ) :=
  ∫ v, haarH v • F (a+r*v) ∂μ₁

def jump (F : ℝ → ℂ) (a r x : ℝ) :=
  haarG ((x-a)/r) • coeffH F a r

def haarLayer (F : ℝ → ℂ) (a s : ℝ) (n : ℕ) (x : ℝ) :=
    ∑ k ∈ Finset.range (2^n), jump F (lft a s n k) (s*side n) x

def shift (F : ℝ → ℂ) (a s : ℝ) (J : ℕ) (x : ℝ) :=
    ∑ n ∈ Finset.range J, haarLayer F a s n x

def modρ (ρ : ℝ → ℝ) (u : ℝ) (x : ℝ) : ℂ := (ρ x:ℂ)* phase u x

def maxShift (ρ : ℝ → ℝ) (a s : ℝ) (J : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ n : ℤ, ENNReal.ofReal ‖shift (modρ ρ n) a s J x‖

def density (ρ : ℝ → ℝ) (a s : ℝ) := ∫ y, ρ (a+s*y) ∂μ₁

def usable (ρ : ℝ → ℝ) (a s : ℝ) (J : ℕ) (B : ℝ) (x : ℝ) : Prop :=
  ∀ n, n < J → ∀ k, k < 2^n → x ∈ box (lft a s n k) (s*side n) →
    density ρ (lft a s n k) (s*side n) ≤ B

/-- A cut dyadic statement on one top. Used only at levels B polynomial in log d. -/
def UnitTreeBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∀ (ρ : ℝ → ℝ),
    Measurable ρ → (∀ x, 0 ≤ ρ x) → (∫ x, ρ x ∂μ₁) ≤ 2 →
    (∀ x, ρ x ≤ Real.exp ((2 : ℝ)^j)) →
    ∀ (J : ℕ) (G : Set ℝ), MeasurableSet G → G ⊆ unitInt →
    (∀ x ∈ G, usable ρ 0 1 J (((j:ℝ)+1)^3) x) →
    (∫⁻ x in G, maxShift ρ 0 1 J x) ≤ ENNReal.ofReal (C * (2:ℝ)^j)

end
end FourierLLogL.Period

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Affine
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Changing the size and origin of the top interval -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

def shiftD (ρ : ℝ → ℝ) (D : ℝ) (G : Set ℝ) : Prop :=
  ∀ x ∈ G, ∀ (a s : ℝ), 0 < s → s ≤ 1 → x ∈ box a s →
    (∫ y in box a s, ρ y) ≤ D*s

def AffineTreeBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∀ (ρ : ℝ → ℝ),
    Measurable ρ → Periodic ρ 1 → (∀ x, 0 ≤ ρ x) → (∫ x, ρ x ∂μ₁) ≤ 1 →
    (∀ x, ρ x ≤ Real.exp ((2 : ℝ)^j)) →
    ∀ (J : ℕ) (G : Set ℝ), MeasurableSet G → shiftD ρ (((j:ℝ)+1)^3) G →
    ∀ (a s : ℝ), 1/2 ≤ s → s ≤ 1 →
    (∫⁻ x in G, maxShift ρ a s J x) ≤ ENNReal.ofReal (C * (2:ℝ)^j)

end
end FourierLLogL.Period

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Dyadic_Grid
attribute [-instance] _root_.OAI.FourierLLogL.instFunLikeLawReal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The finite spatial model -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Dyadic
open Period
noncomputable section

abbrev Grid (M : ℕ) := ZMod (2^M)

def pos {M : ℕ} (x : Grid M) : ℝ := x.val * side M

def chi {M : ℕ} (n x : Grid M) : ℂ := ZMod.stdAddChar (n*x)

lemma norm_chi {M : ℕ} (n x : Grid M) : ‖chi n x‖ = 1 := by
  unfold chi
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- Uniform probability average. -/
def expU {E : Type*} [SMul ℝ E] [AddCommMonoid E] {M : ℕ} (f : Grid M → E) :=
  side M • ∑ y, f y

@[ext] structure Node where
  lev : ℕ
  ix : ℕ
  deriving DecidableEq

namespace Node

def root : Node := ⟨0,0⟩

def valid (p : Node) : Prop := p.ix < 2^p.lev

def len (p : Node) := side p.lev

def a (p : Node) : ℝ := p.ix * p.len

def cells (p : Node) := box p.a p.len


def L (p : Node) : Node := ⟨p.lev+1,p.ix*2⟩
def R (p : Node) : Node := ⟨p.lev+1,p.ix*2+1⟩

def block (p : Node) (M : ℕ) := (pos : Grid M → ℝ) ⁻¹' p.cells

def avg (p : Node) {M : ℕ} {E : Type*} [AddCommMonoid E] [SMul ℝ E] (f : Grid M → E) :=
  p.len⁻¹ • expU ((p.block M).indicator f)

def normarg (p : Node) (x : ℝ) : ℝ := (x-p.a) / p.len

def Hi (p : Node) (x : ℝ) : ℝ := haarH (p.normarg x)
def Gi (p : Node) (x : ℝ) : ℝ := haarG (p.normarg x)

end Node

open Node

def vertex {M : ℕ} (x : Grid M) : Node := ⟨M,x.val⟩

def atom {M : ℕ} (x : Grid M) := (vertex x).cells

def FinJump {M : ℕ} (p : Node) (F : Grid M → ℂ) (x : Grid M) :=
  p.Gi (pos x) • p.avg (fun y => p.Hi (pos y) • F y)

def FinShift {M : ℕ} (J : ℕ) (F : Grid M → ℂ) (x : Grid M) :=
  ∑ n ∈ Finset.range J, ∑ k ∈ Finset.range (2^n), FinJump ⟨n,k⟩ F x

def finMod {M : ℕ} (ρ : Grid M → ℝ) (u : Grid M) (x : Grid M) :=
  (ρ x : ℂ)*chi u x

def finGood {M : ℕ} (D : ℝ) (J : ℕ) (ρ : Grid M → ℝ) (x : Grid M) :=
  ∀ p : Node, p.valid → p.lev < J → x ∈ p.block M → p.avg ρ ≤ D

/-- Finite cut statement; asks for an L¹ majorant restricted to points where density steps stay
below threshold. There is no dependence on a frequency or depth cutoff in the constant. -/
def GridBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j : ℕ in atTop, ∀ J : ℕ, ∀ᶠ M : ℕ in atTop,
    ∀ (ρ : Grid M → ℝ), (∀ x, 0 ≤ ρ x) → expU ρ ≤ 2 →
      (∀ x, ρ x ≤ Real.exp ((2:ℝ)^j)) →
    ∃ W : Grid M → ℝ, (∀ x, 0 ≤ W x) ∧ expU W ≤ C*(2:ℝ)^j ∧
      ∀ x : Grid M, finGood (((j:ℝ)+1)^3) J ρ x →
        ∀ u : Grid M, ‖FinShift J (finMod ρ u) x‖ ≤ W x

end
end FourierLLogL.Dyadic

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Complex
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Complex moments -/
open Function Set Filter
open scoped BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Law
open Real
variable {α β γ I : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype I] [DecidableEq I]

def Cx (P : Law α) (f : α → ℂ) : ℂ := ∑ x, (P x:ℂ)*f x

lemma Cx_ofReal (P : Law α) (f : α → ℝ) : P.Cx (fun x => (f x:ℂ)) = ↑(P.Ex f) := by
  simp only [Cx,Ex, Complex.ofReal_sum, Complex.ofReal_mul]

lemma re_Cx (P : Law α) (f : α → ℂ) :
    (P.Cx f).re = P.Ex (fun x => (f x).re) := by
  simp [Cx,Ex,Complex.re_sum,Complex.mul_re]

lemma Cx_mul (P : Law α) (f : α → ℂ) (c : ℂ) : P.Cx (fun x => f x*c) = P.Cx f * c := by
  simp_rw [Cx, ← mul_assoc, Finset.sum_mul]

lemma Cx_lmul (P : Law α) (f : α → ℂ) (c : ℂ) : P.Cx (fun x => c*f x) = c*P.Cx f := by
  simpa only [mul_comm c] using P.Cx_mul f c

lemma Cx_conj (P : Law α) (f : α → ℂ) : P.Cx (fun x => conj (f x)) = conj (P.Cx f) := by
  simp only [Cx,map_sum,map_mul,Complex.conj_ofReal]

end FourierLLogL.Law

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Dyadic_Discrete
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cyclic grid, characters and averaged Fourier coefficients -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate

noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic
open Period Law

variable {M : ℕ}

lemma card_side (M : ℕ) : side M = (Fintype.card (Grid M):ℝ)⁻¹ := by
  unfold Grid
  rw [ZMod.card]
  simp [side]

lemma uniform_side (x : Grid M) : uniform (Grid M) x = side M :=
  (uniform_apply x).trans (card_side M).symm

lemma expU_ex (f : Grid M → ℝ) : expU f = (uniform _).Ex f := by
  unfold expU Ex
  simp_rw [uniform_side,← Finset.mul_sum]; rfl

lemma expU_cx (f : Grid M → ℂ) : expU f = (uniform _).Cx f := by
  unfold expU Cx
  simp_rw [uniform_side,← Finset.mul_sum]
  rw [Complex.real_smul]

lemma expU_sum {E : Type*} [AddCommMonoid E] [DistribMulAction ℝ E]
    {ι : Type*} (s : Finset ι) (f : ι → Grid M → E) :
    expU (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, expU (f i) := by
  unfold expU; rw [Finset.sum_comm, Finset.smul_sum]

lemma expU_add {E : Type*} [AddCommMonoid E] [DistribMulAction ℝ E]
    (f g : Grid M → E) :
    expU (fun x => f x+g x) = expU f+expU g := by
  unfold expU; rw [Finset.sum_add_distrib, smul_add]

lemma expU_reflect {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (f : Grid M → E) :
    expU (fun x => f (-x)) = expU f := by
  unfold expU; congr 1
  exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)

lemma expU_lmul (a : ℂ) (f : Grid M → ℂ) :
    expU (fun x => a*f x) = a*expU f := by rw [expU_cx, expU_cx, Cx_lmul]

lemma expU_real (f : Grid M → ℝ) :
    expU (fun x => (f x:ℂ)) = (expU f:ℝ) := by rw [expU_cx, expU_ex, Cx_ofReal]

/-- Wrap grid characters as an AddChar. -/
def phaseChar (u : Grid M) : AddChar (Grid M) ℂ := ZMod.stdAddChar.mulShift u

@[simp] lemma phaseChar_apply (u x : Grid M) : phaseChar u x = chi u x := rfl

lemma chi_comm (x y : Grid M) : chi x y = chi y x := by
  unfold chi; rw [mul_comm]

lemma chi_zero_right (u : Grid M) : chi u 0 = 1 := (phaseChar u).map_zero_eq_one
lemma chi_zero_left (u : Grid M) : chi 0 u = 1 := by rw [chi_comm,chi_zero_right]

lemma chi_add (u x y : Grid M) : chi u (x+y) = chi u x * chi u y :=
  (phaseChar u).map_add_eq_mul _ _

lemma chi_add' (x y u : Grid M) : chi (x+y) u = chi x u * chi y u := by
  rw [chi_comm _ u,chi_add,chi_comm u x,chi_comm u y]

lemma chi_neg (u x : Grid M) : chi u (-x) = conj (chi u x) := by
  have H1 : chi u x * chi u (-x) = 1 := by rw [← chi_add, add_neg_cancel, chi_zero_right]
  have H2 := Complex.mul_conj (chi u x)
  rw [← Complex.sq_norm,norm_chi] at H2
  simp only [one_pow,Complex.ofReal_one] at H2
  exact mul_left_cancel₀ (by rintro H; rw [H] at H1; simp at H1) (H1.trans H2.symm)

lemma chi_neg' (x u : Grid M) : chi (-x) u = conj (chi x u) := by rw [chi_comm,chi_neg,chi_comm u x]
lemma chi_sub (u x y : Grid M) : chi u (x-y) = chi u x * conj (chi u y) := by
  rw [sub_eq_add_neg,chi_add,chi_neg]

lemma expU_chi (u : Grid M) :
    expU (chi u) = if u=0 then 1 else 0 := by
  by_cases H : u=0
  · subst u
    rw [expU_cx, funext chi_zero_left]
    norm_num [Cx,← Complex.ofReal_sum, uniform_apply, ZMod.card,Grid]
  · rw [ite_eq_right H]
    unfold expU chi
    rw [show ∑ x : Grid M, ZMod.stdAddChar (u*x) = 0 from
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar _ H), smul_zero]

/-- Averages against conj character. Evaluation form instead of linear notation. -/
def fc (f : Grid M → ℂ) (u : Grid M) : ℂ := expU fun x => f x * chi (-u) x

lemma fc_lmul (f : Grid M → ℂ) (a : ℂ) (u : Grid M) :
    fc (fun x => a*f x) u = a*fc f u := by
  simp_rw [fc,mul_assoc]
  exact expU_lmul _ _

lemma fc_add (f g : Grid M → ℂ) (u : Grid M) :
    fc (fun x => f x+g x) u = fc f u+fc g u := by
  simp_rw [fc,add_mul]
  exact expU_add _ _

lemma fc_sum {ι : Type*} (s : Finset ι) (f : ι → Grid M → ℂ) (u : Grid M) :
    fc (fun x => ∑ i ∈ s, f i x) u = ∑ i ∈ s, fc (f i) u := by
  simp_rw [fc,Finset.sum_mul]
  exact expU_sum _ _

lemma fc_chi (u v : Grid M) : fc (chi v) u = if v=u then 1 else 0 := by
  simp_rw [fc,← chi_add', ← sub_eq_add_neg, expU_chi, sub_eq_zero]

lemma expU_coeff (f : Grid M → ℂ) (u : Grid M) :
    expU (fun x => f x*chi u x) = fc f (-u) := by rw [fc]; simp

lemma fc_neg_even (f : Grid M → ℂ) (h : f.Even) (u : Grid M) :
    fc f (-u) = fc f u := by
  unfold fc
  rw [← expU_reflect (fun x => f x*chi (-u) x)]
  simp_rw [neg_neg, h _, chi_neg',chi_neg, RingHomCompTriple.comp_apply]
  rfl

lemma fc_neg_real (f : Grid M → ℝ) (u : Grid M) :
    fc (fun x => (f x:ℂ)) (-u) = conj (fc (fun x => (f x:ℂ)) u) := by
  unfold fc
  simp_rw [expU_cx, ← Cx_conj, map_mul, chi_neg', Complex.conj_ofReal]

lemma real_fc_even (f : Grid M → ℝ) (h : f.Even) (u : Grid M) :
    (↑(fc (fun x => (f x:ℂ)) u).re:ℂ) = fc (fun x => (f x:ℂ)) u := by
  rw [← fc_neg_even (fun x => (f x:ℂ)) (fun x => by simp [h x]) u]
  have H := fc_neg_even (fun x => (f x:ℂ)) (fun x => by simp [h x]) u
  have he := fc_neg_real f u
  rw [H]
  have hi := congrArg Complex.im (H.symm.trans he)
  simp only [Complex.conj_im] at hi
  apply Complex.ext
  · simp
  · simp <;> linarith

lemma invert_fc (f : Grid M → ℂ) (x : Grid M) :
    ∑ u : Grid M, fc f u * chi u x = f x := by
  unfold fc expU
  simp only [Complex.real_smul, Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  have heq (y : Grid M) :
      ∑ u : Grid M, ↑(side M)*(f y*chi (-u) y)*chi u x =
        f y * expU fun u : Grid M => chi (x-y) u := by
    unfold expU; simp only [Complex.real_smul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u hu
    rw [chi_comm (x-y) u,chi_sub,chi_neg']
    ring
  simp_rw [heq,expU_chi,sub_eq_zero,mul_ite,mul_one,mul_zero]
  simp

lemma fc_mul_chi (f : Grid M → ℂ) (u v : Grid M) :
    fc (fun y => f y * chi v y) u = fc f (u-v) := by
  simp_rw [fc, mul_assoc, ← chi_add', neg_sub, ← sub_eq_add_neg]

lemma fc_prod (f g : Grid M → ℂ) (u : Grid M) :
    fc (fun y => f y * g y) u = ∑ v : Grid M, fc f v * fc g (u-v) := by
  calc
    _ = fc (fun y => ∑ v : Grid M, fc f v * (g y*chi v y)) u := by
      congr 1; funext y; rw [← invert_fc f y,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp_rw [fc_sum,fc_lmul,fc_mul_chi]

end FourierLLogL.Dyadic

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Dyadic_Circle
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Grid distance and elementary counting -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic
open Law Period Real

variable {M : ℕ}

def rad (x : Grid M) : ℝ := ↑(min x.val (-x).val)
def diam (x : Grid M) : ℝ := side M * rad x

def liftInt (x : Grid M) : ℤ := if x.val ≤ (-x).val then x.val else -↑(-x).val

lemma rad_even (x : Grid M) : rad (-x) = rad x := by simp [rad,min_comm]


def first (M m : ℕ) : Finset (Grid M) :=
  Finset.univ.filter fun x => x.val < m

def arc (M : ℕ) (r : ℝ) : Finset (Grid M) := Finset.univ.filter fun x => rad x ≤ r

end FourierLLogL.Dyadic

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Dyadic_Node
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite dyadic blocks and probabilities -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate Real

noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic
open Period Law
namespace Node

variable {M : ℕ}

def invlen (p : Node) : ℝ := 2^p.lev

lemma invlen_ge (p : Node) : 1 ≤ invlen p := one_le_pow₀ (by norm_num)

lemma invlen_pos (p : Node) : 0 < invlen p := lt_of_lt_of_le zero_lt_one p.invlen_ge

/-- First grid index in a fitting node. -/
def idx (p : Node) (M : ℕ) := p.ix * 2^(M-p.lev)
def wid (p : Node) (M : ℕ) := 2^(M-p.lev)

def start (p : Node) (M : ℕ) : Grid M := (p.idx M : Grid M)

open scoped Classical
/-- Finset of vertices. -/
def group (p : Node) (M : ℕ) := (p.block M).toFinset

def ok (p : Node) (M : ℕ) : Prop := p.valid ∧ p.lev ≤ M

open scoped Classical

/-- Uniform conditional law on a block (total default law if not fitting). -/
def dice (p : Node) (M : ℕ) : Law (Grid M) := (uniform _).condP fun x => x ∈ p.block M

/-- Called branching. -/
def below (p q : Node) : Prop := p.lev ≥ q.lev ∧ p.cells ⊆ q.cells

end Node
end FourierLLogL.Dyadic

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Dyadic_Snap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Subgrids, snapping and projecting -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate Real
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic
open Law Node Period Real

variable {M l : ℕ}

def times_step (l M : ℕ) : ℤ →+ Grid M where
  toFun x := ↑((2^(M-l):ℕ)*(x:ℤ))
  map_zero' := by simp
  map_add' x y := by push_cast <;> ring

/-- Mesh 2^(M-l) in multiples. -/
def raise (h : l ≤ M) : Grid l →+ Grid M :=
  ZMod.lift (2^l) ⟨times_step l M,by
    change (((↑(2^(M-l):ℕ):ℤ) * ↑(2^l:ℕ) : ℤ):Grid M)=0
    rw [← Nat.cast_mul,← pow_add,show M-l+l=M by omega]
    rw [Int.cast_natCast,ZMod.natCast_self]
    ⟩

def cut (h : l ≤ M) : Grid M →+* Grid l :=
  ZMod.castHom (pow_dvd_pow _ h) _

/-- A snap (rounding down). -/
def down (_h : l ≤ M) (u : Grid M) : Grid l :=
  ↑(u.val / 2^(M-l))

end FourierLLogL.Dyadic

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Form
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Thermal forms on the grid -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate NNReal
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Real Period

variable {M : ℕ}

/-- coefficient form. Throughout, nonnegativity of the coefficients means `0 ≤ A`. -/
abbrev Form (M : ℕ) := Grid M → ℝ

def wave (s y : Grid M) : ℝ := (chi s y).re
def cost (s y : Grid M) : ℝ := 1-wave s y
def form (A : Form M) : Grid M → ℝ := fun y => ∑ s, A s * cost s y

lemma wave_even (s : Grid M) : (wave s).Even := by intro x; simp [wave,chi_neg]
lemma cost_even (s : Grid M) : (cost s).Even := by intro x; unfold cost; rw [wave_even _ x]

lemma norm_phase_sq (s x : Grid M) : ‖1-chi s x‖^2 = 2*cost s x := by
  unfold cost wave
  have H := Complex.sq_norm (chi s x)
  rw [norm_chi] at H
  rw [Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re, Complex.one_im] at *
  nlinarith

lemma form_even (A : Form M) : (form A).Even := by intro x; simp [form, cost_even _ x]

def boltz (A : Form M) (y : Grid M) : ℝ := exp (-form A y)
def q (A : Form M) (u : Grid M) : ℝ := (fc (fun y => (↑(boltz A y):ℂ)) u).re

lemma boltz_even (A : Form M) : (boltz A).Even := by intro x; simp [boltz,form_even _ x]
lemma boltz_pos (A : Form M) (y : Grid M) : 0 < boltz A y := exp_pos _

lemma q_even (A : Form M) : (q A).Even := fun x => congrArg Complex.re <|
  fc_neg_even (fun y => (↑(boltz A y):ℂ)) (fun y => by simp [boltz_even _ y]) x

lemma cq (A : Form M) (x : Grid M) :
    (↑(q A x):ℂ) = fc (fun y => (↑(boltz A y):ℂ)) x := real_fc_even _ (boltz_even _) _

lemma q_origin (A : Form M) : q A 0 = expU (boltz A) := by
  apply Complex.ofReal_inj.mp
  rw [cq, ← expU_real,fc]
  simp_rw [neg_zero,chi_zero_left,mul_one]

lemma q_origin_pos (A : Form M) : 0 < q A 0 := by
  rw [q_origin]; unfold expU
  rw [smul_eq_mul]
  exact mul_pos (side_pos _) <| Finset.sum_pos (fun i _ => boltz_pos _ _) Finset.univ_nonempty

def F (A : Form M) := -log (q A 0)
def K (A : Form M) (x : Grid M) : ℝ := boltz A x / q A 0

lemma K_pos (A : Form M) (x : Grid M) : 0 < K A x := div_pos (boltz_pos _ _) (q_origin_pos _)

lemma K_total (A : Form M) : expU (K A) = 1 := by
  unfold K
  simp_rw [expU_ex,div_eq_mul_inv,Ex_mul,← expU_ex,← q_origin,mul_inv_cancel₀ (q_origin_pos _).ne']

/-- Label noise law centered at zero relative to counting measure. -/
def label (A : Form M) : Law (Grid M) :=
  ⟨fun x => side M * K A x, fun x => mul_nonneg (side_pos _).le (K_pos _ _).le, by
    rw [← Finset.mul_sum]
    exact K_total _⟩

lemma label_apply (A : Form M) (x : Grid M) : label A x = side M * K A x := rfl

lemma label_cx (A : Form M) (f : Grid M → ℂ) :
    (label A).Cx f = expU fun x => (K A x:ℂ) * f x := by
  simp_rw [expU_cx,Cx,uniform_side,label_apply,Complex.ofReal_mul,mul_assoc]

def cred (A : Form M) (u : Grid M) := q A u/q A 0

lemma cred_eq (A : Form M) (u : Grid M) : (↑(cred A u):ℂ) = (label A).Cx (chi u) := by
  rw [label_cx]
  simp_rw [K,div_eq_inv_mul,Complex.ofReal_mul,mul_assoc]
  rw [expU_lmul,expU_coeff,cred,div_eq_inv_mul,Complex.ofReal_mul,← cq,q_even _ u]

lemma cred_ex (A : Form M) (u : Grid M) : cred A u = (label A).Ex (wave u) := by
  unfold wave
  simpa only [re_Cx,Complex.ofReal_re,wave] using congrArg Complex.re (cred_eq A u)

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Positive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Positive Fourier expansions -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Real Period

variable {M : ℕ}

def ac (f : Grid M → ℝ) (x : Grid M) := (fc (fun y => (↑(f y):ℂ)) x).re
lemma ac_mul (f g : Grid M → ℝ) (hf : f.Even) (hg : g.Even) (x : Grid M) :
    ac (fun y => f y*g y) x = ∑ u : Grid M, ac f u * ac g (x-u) := by
  unfold ac
  simp_rw [Complex.ofReal_mul]; rw [fc_prod,Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [← real_fc_even f hf i,← real_fc_even g hg (x-i)]
  simp

lemma ac_scale (f : Grid M → ℝ) (a : ℝ) (x : Grid M) :
    ac (fun y => a*f y) x = a*ac f x := by
  simp_rw [ac,Complex.ofReal_mul]
  rw [fc_lmul]; simp

lemma ac_sum {ι : Type*} (s : Finset ι) (f : ι → Grid M → ℝ) (x : Grid M) :
    ac (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, ac (f i) x := by
  simp_rw [ac,Complex.ofReal_sum]; rw [fc_sum,Complex.re_sum]

lemma ac_const (x : Grid M) : ac (fun _ => 1) x =
    if x=0 then 1 else 0 := by
  unfold ac
  simp_rw [Complex.ofReal_one]
  rw [← funext chi_zero_left,fc_chi]
  split_ifs <;> simp_all

lemma ac_wave (s x : Grid M) :
    ac (wave s) x = ((if s=x then 1 else 0)+(if -s=x then 1 else 0))/2 := by
  have he (y : Grid M) : (↑(wave s y):ℂ) = 2⁻¹*(chi s y + chi (-s) y) := by
    rw [wave,chi_neg']
    rw [Complex.re_eq_add_conj]
    ring
  unfold ac; simp_rw [he]
  rw [fc_lmul,fc_add,fc_chi,fc_chi]
  split_ifs <;> norm_num

/-- cosine series Taylor argument -/
def blend (A : Form M) (y : Grid M) := ∑ i, A i * wave i y

lemma blend_even (A : Form M) : (blend A).Even := by intro i; simp [blend,wave_even _ i]
lemma blend_boltz (A : Form M) (x : Grid M) :
    boltz A x = exp (-(∑ i, A i)) * exp (blend A x) := by
  simp_rw [boltz,form,blend,cost,mul_sub,Finset.sum_sub_distrib,mul_one,← exp_add]
  congr 1; ring

lemma blend_spec (A : Form M) (x : Grid M) :
    ac (blend A) x = ∑ i, A i * ac (wave i) x := by
  unfold blend
  simp_rw [ac_sum,ac_scale]

lemma blend_ac_nonneg {A : Form M} (hA : 0 ≤ A) (x : Grid M) :
    0 ≤ ac (blend A) x := by
  rw [blend_spec]
  apply Finset.sum_nonneg; intro i _
  apply mul_nonneg (hA i)
  rw [ac_wave]; split_ifs <;> norm_num

lemma blend_pow_even (A : Form M) (n : ℕ) : (fun y => blend A y^n).Even :=
  fun y => by dsimp; rw [blend_even _ y]

lemma blend_pow_ac_nonneg {A : Form M} (hA : 0 ≤ A) (n : ℕ) (x : Grid M) :
    0 ≤ ac (fun y => blend A y^n) x := by
  induction n generalizing x with
  | zero => simp_rw [pow_zero,ac_const]; split_ifs <;> norm_num
  | succ n ih =>
    simp_rw [pow_succ]; rw [ac_mul _ _ (blend_pow_even _ _) (blend_even _)]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (ih i) (blend_ac_nonneg hA _)

/-- Exp series truncated. -/
def aprox (n : ℕ) (v : ℝ) := ∑ i ∈ Finset.range n, (i.factorial:ℝ)⁻¹*v^i

lemma aprox_lim (v : ℝ) : Tendsto (fun n : ℕ => aprox n v) atTop (𝓝 (exp v)) := by
  simpa only [aprox, Real.exp_eq_exp_ℝ,div_eq_inv_mul] using
    (NormedSpace.expSeries_div_hasSum_exp v).tendsto_sum_nat

lemma ac_lim (f : ℕ → Grid M → ℝ) (g : Grid M → ℝ) (x : Grid M)
    (h : ∀ y, Tendsto (fun n => f n y) atTop (𝓝 (g y))) :
    Tendsto (fun n => ac (f n) x) atTop (𝓝 (ac g x)) := by
  unfold ac fc expU
  apply Complex.continuous_re.continuousAt.tendsto.comp
  simp only [Complex.real_smul]
  refine Tendsto.const_mul _ <| tendsto_finsetSum _ ?_
  intro y _
  exact Tendsto.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (h y)) tendsto_const_nhds

lemma blend_part_le_exp {A : Form M} (hA : 0 ≤ A) (x : Grid M) (n : ℕ) :
    (n.factorial:ℝ)⁻¹ * ac (fun y => blend A y ^ n) x ≤
      ac (fun y => exp (blend A y)) x := by
  apply ge_of_tendsto (ac_lim (fun n y => aprox n (blend A y)) _ x
    (fun y => aprox_lim _))
  filter_upwards [eventually_ge_atTop (n+1)] with k hk
  simp_rw [aprox,ac_sum,ac_scale]
  apply Finset.single_le_sum _ (Finset.mem_range.mpr hk)
  intro i _
  exact mul_nonneg (by positivity) (blend_pow_ac_nonneg hA _ _)

lemma q_nonneg {A : Form M} (hA : 0 ≤ A) (x : Grid M) : 0 ≤ q A x := by
  change 0 ≤ ac (boltz A) x
  rw [show boltz A = _ from funext (blend_boltz A),ac_scale]
  exact mul_nonneg (exp_nonneg _) (le_trans
    (mul_nonneg (by positivity) (blend_pow_ac_nonneg hA 0 _)) (blend_part_le_exp hA x 0))

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Ginibre
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cosine covariance. On an even cyclic group the two-copy change of variables
uses two branches (one of them half-translated). -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Period Real

variable {M : ℕ}

def dblmean (f : Grid M → Grid M → ℝ) : ℝ := expU fun x => expU (f x)

def branch (f : Grid M → Grid M → ℝ) (c : Grid M) :=
  dblmean (fun i j => f (c+i+j) (i-j))

def halfWave (s c : Grid M) : ℂ :=
  phase (s.val : ℝ) (pos c/2)

def unitWave (s c i : Grid M) := halfWave s c * chi s i

def bil (f : Grid M → Grid M → ℝ) (h : Grid M → ℝ) : ℝ :=
  dblmean fun i j => h i*h j * f i j

def pairPot (A : Form M) (R : Grid M → Grid M → ℝ) (i j : Grid M) :=
  ∑ s, A s * R s i * R s j

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Order
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Comparisons in form order -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Period Real

variable {M : ℕ}

lemma cred_cost (A : Form M) (s : Grid M) : (label A).Ex (cost s) = 1 - cred A s := by
  unfold cost
  simp_rw [Ex_sub,Ex_const,cred_ex]

def delta (A : Form M) (s : Grid M) := √((label A).Ex fun i => ‖1-chi s i‖^2)

lemma delta_sq (A : Form M) (s : Grid M) : delta A s ^ 2 = 2*(1-cred A s) := by
  unfold delta
  rw [sq_sqrt ((label A).Ex_nonneg (fun i => sq_nonneg _))]
  simp_rw [norm_phase_sq,Ex_lmul,cred_cost]

lemma delta_zero (A : Form M) : delta A 0 = 0 := by
  simp_rw [delta,chi_zero_left]
  simp [Ex_const]

lemma delta_even (A : Form M) : (delta A).Even := by
  intro x
  have H := delta_sq A x
  have H' := delta_sq A (-x)
  simp_rw [cred,q_even _ _] at H H'
  exact pow_left_inj₀ (sqrt_nonneg _) (sqrt_nonneg _) (by norm_num : 2≠0) |>.mp (H'.trans H.symm)

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Spatial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The spatial form and the discrete Gaussian bounds -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate Real
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Period Real

variable {M : ℕ}

/-- Spatial form, specified by inverse width -/
def S (M : ℕ) (R : ℝ) : Form M := fun s => if s=1 then R^2 else 0

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_History
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Thermal certificates and tightening -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate Real
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Node Law Period Real

variable {M : ℕ}

def place (p : Node) (M : ℕ) := S M p.invlen

/-- A plate distributes the free energy cost over a long range of factors. -/
def flat (h err : ℝ) (A D : Form M) : Prop :=
    F (A+(h^140 : ℝ) • D)-F (A+(2⁻¹:ℝ) • D) ≤ err

/-- certificate of a main form. n is the addition count and p the latest interval. -/
structure Certified (h err : ℝ) (n : ℕ) (p : Node) (A : Form M) : Prop where
  fits : p.ok M
  nonneg : 0 ≤ A
  prev : (p=root ∧ A=0) ∨ place p M ≤ A
  tighten : F ((h^130:ℝ) • A) - F A ≤ n*(err + 1000*h)
  energy : (label A).Ex (form A) ≤ n*(2*err+100)

variable {h err : ℝ}

/-- tightening used by compression and evidence posterior bounds. -/
def tilde (h : ℝ) (A : Form M) (p : Node) : Form M :=
  h^130 • A + S M (1000*p.invlen)

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_GridFreq
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Applying compression on a subgrid -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate Real
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Period Real Compress.Params

variable {M l : ℕ}

/-- Sum of coeffs on multiples equals expectation over annihilator -/
def summesh (h : l ≤ M) (A : Form M) : ℝ := ∑ i : Grid l, q A (raise h i)

def fq (hh : l ≤ M) (A : Form M) (hA : 0 ≤ A) : Law (Grid l) :=
  proportional (fun i : Grid l => q A (raise hh i)) (fun _ => q_nonneg hA _) (by
    have H := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => q A (raise hh i))
      (fun i _ => q_nonneg hA _) (Finset.mem_univ (0:Grid l))
    rw [map_zero] at H
    exact lt_of_lt_of_le (q_origin_pos A) H)

def fq_cost (hh : l ≤ M) (A : Form M) (i : Grid l) := -log (cred A (raise hh i))

def raiseChar (hh : l ≤ M) (t : Grid M) : AddChar (Grid l) ℂ :=
    phaseChar (cut hh t)

/-- Snap parameter l associated with a node and h. -/
def snapExp (j : ℕ) (p : Node) :=
    p.lev-(40*ell j+6)
def snapGrid (j : ℕ) (p : Node) (M : ℕ) := M-snapExp j p
def sig (j : ℕ) := 1/(slow j:ℝ)^40
def sepRad (j : ℕ) := 1/(slow j:ℝ)^30

lemma snap_le (j : ℕ) (p : Node) : snapGrid j p M ≤ M := Nat.sub_le _ _

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Levels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Asymptotic scales for the dyadic bound -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period Compress.Params

def H (j : ℕ) : ℝ := slow j

def plateErr (j : ℕ) : ℝ := height j/H j^400
/-- Index depth i denotes b=2^{-i}; b₀=h^{-16}. -/
def mainIx (j : ℕ) := 16*ell j
def testIx (j : ℕ) := mainIx j+3
def beta (i : ℕ) := side i^2/100
/-- Linear growth is enough for the normalization coding sizes -/
def kappa (j : ℕ) (A0 : ℝ) (i : ℕ) := A0 * height j / H j * (1+i)
def eps : ℝ := 1/10000

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_ThinChoice
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Thinning to exact row marginals -/
open Set Function Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {A B Ω ι κ : Type} [Fintype A] [Fintype B] [DecidableEq B] [Fintype Ω] {n r : ℕ}

abbrev Ticket (r n : ℕ) := Option (Fin r ↪ Fin n)


def gain (j : Fin r) (f : Fin n → ℝ) : Ticket r n → ℝ
  | none => 0
  | some e => f (e j)

/-- A numerical tag probability. -/
def ratio (a b : ℝ) := min a b/a

lemma ratio_bounds (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ ratio a b ∧ ratio a b ≤ 1 ∧ a * ratio a b = min a b := by
  unfold ratio
  obtain hx|hx := eq_or_lt_of_le ha
  · simp [← hx,hb]
  exact ⟨div_nonneg (le_min ha hb) ha, (div_le_one hx).mpr (min_le_left _ _), by field_simp⟩

def tagChance (p q : Law A) (x : A) : Law Bool :=
  coinP (ratio (p x) (q x)) (ratio_bounds _ _ (p.nonneg _) (q.nonneg _)).1
    (ratio_bounds _ _ (p.nonneg _) (q.nonneg _)).2.1

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Thinning
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Thinned coupling -/

open Function Set Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {A G Ω I : Type} [Fintype A] [Fintype G] [Fintype Ω] [Fintype I] [DecidableEq I]
    [AddCommGroup G] [DecidableEq G]
set_option linter.unusedSectionVars false

def sums (I : Type) [Fintype I] [DecidableEq I] (tag : A → G) : Finset G :=
  Finset.univ.image (tot tag : (I→A) → G)

def lnS (I : Type) [Fintype I] [DecidableEq I] (tag : A → G) :=
  log ((sums I tag).card)

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Low
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Initial estimates for contextual costs -/
open Function Filter Set
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Law Real
variable {A Ω G : Type} [Fintype A] [Fintype Ω] [Fintype G] [AddCommGroup G]
    [DecidableEq G] {n : ℕ}
set_option linter.unusedSectionVars false


structure Starting (tag : A → G) (c : G → ℝ) (N m : ℕ) (E ε : ℝ) where
  q : Law A
  P : Law (WordSample N A G)
  sym : exch P
  marg (i : Fin N) : P.send (fun a => a.1 i) = q
  bound : bill tag c q P Prod.fst Prod.snd ≤ E
  within : m ≤ N
  near : tv (P.send (prefixB Prod.fst m within)) (iid q m) ≤ ε

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Compress_Phase
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Function Filter
open scoped BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Compress
open Real Law
variable {A G Θ I Ω : Type} [Fintype A] [Fintype G] [AddCommGroup G]
    [Fintype Θ] [Fintype I] [DecidableEq I] [Fintype Ω]
set_option linter.unusedSectionVars false

/-- Defect between two letter phases. -/
def defect (tag : A → G) (χ : Θ → AddChar G ℂ) (a b : A) (t : Θ) :=
  1 - (χ t (tag a-tag b)).re

def small_defects (tag : A → G) (χ : Θ → AddChar G ℂ) (Q : Law Θ)
    (L : ℝ) (s : Finset A) (a : A) (F : ℝ) : Prop :=
  ∀ p : Law A, (∀ x, 0 < p x → x ∈ s) →
    exp (-F) ≤ Q.Ex fun t => exp ((-L)*p.Ex (fun x => defect tag χ x a t))

end FourierLLogL.Compress

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Power
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Moment calculation on the snapped spectrum -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period

variable {M l : ℕ} {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Fintype Γ]

/-- Polynomial evaluated at points of the full grid. -/
def ply (hl : l ≤ M) (p : Law (Grid l)) (f : Grid l → ℂ) (y : Grid M) :=
    p.Cx (fun x => f x * chi (raise hl x) y)
def HeatM (hl : l ≤ M) (A : Form M) (p : Law (Grid l)) (T : ℕ) :=
    (label A).Ex fun y => ‖ply hl p 1 y‖^(2*T)
def levelCost (hl : l ≤ M) (A : Form M) (p : Law (Grid l)) (T : ℕ) :=
    -log (HeatM hl A p T)

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Shrink
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Iterated spectral compression -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period Compress.Params

variable {M l : ℕ}
open scoped Classical

def supported (s : Finset (Grid l)) (P : Law (Grid l)) := ∀ i, 0 < P i → i∈s

def evenly (s : Finset (Grid l)) (P : Law (Grid l)) :=
    ∀ i∈s, P i = (s.card:ℝ)⁻¹

/-- averaged defect form. -/
def averageCost (hl : l ≤ M) (p : Law (Grid l)) (x : Grid l) : Form M :=
    fun i => p.prob fun y => i = raise hl (y-x)

def shrinkScale (D : ℝ) (j : ℕ) :=
    300000*D^2*height j^2/(slow j:ℝ)^2

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Dyadic_Span
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Signed combination spans and Fourier support -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic
open Law Period Real
variable {M : ℕ}

def enclosed (s : Finset (Grid M)) (n : ℕ) (x : Grid M) : Prop :=
    ∃ f : Grid M → ℤ, (∀ i∈s, |f i| ≤ n) ∧ ∑ i∈s, f i • i = x

open scoped Classical

def palace (s : Finset (Grid M)) (n : ℕ) := Finset.univ.filter (enclosed s n)

/-- The Fourier coefficients are supported within a bandwidth of the signed span. This
form (arbitrary thickening of our unthickened case) will also be used for broad capture. -/
def spanned (s : Finset (Grid M)) (f : Grid M → ℂ) : Prop :=
    ∀ i, ¬enclosed s 1 i → fc f i=0

end FourierLLogL.Dyadic

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite input pieces and spectra, using counting measure for the observation coordinate -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate Real
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic
open Law Node Period Real
namespace Node
variable {M : ℕ}
def child (p : Node) : Bool → Node
| false => p.L
| true => p.R
end Node

namespace Thermal
variable {M : ℕ}
open scoped Classical

/-- Observation type-A. -/
def channel (A : Form M) (x : Grid M) : Law (Grid M) :=
  (label A).send (fun z => x+z)

/-- Local normalized subdensity (as mass weights, counting-grid). Its total is m/α. -/
def wt (p : Node) (a : Grid M → ℝ) (α : ℝ) (y : Grid M) : ℝ :=
    p.dice M y * a y / α

/-- Law of a local piece when normalization is its positive mean; used as proof-carrying
relation to any specified law. -/
def PieceLaw (p : Node) (a : Grid M → ℝ) (P : Law (Grid M)) := ∀ y, P y = wt p a (p.avg a) y

/-- Observation law weighted by the local subpiece. -/
def omegaObs (p : Node) (a : Grid M → ℝ) (α : ℝ) (A : Form M) (y z : Grid M) :=
    wt p a α y * channel A y z
def Mz (p : Node) (a : Grid M → ℝ) (α : ℝ) (A : Form M) (z : Grid M) :=
    ∑ y, omegaObs p a α A y z
def fz (p : Node) (a : Grid M → ℝ) (α : ℝ) (A : Form M) (u z : Grid M) : ℂ :=
    ∑ y, (omegaObs p a α A y z:ℂ) * chi u y
def energyZ (p : Node) (a : Grid M → ℝ) (α : ℝ) (A : Form M) (u : Grid M) :=
    ∑ z, ‖fz p a α A u z‖^2 / Mz p a α A z

def high (p : Node) (a : Grid M → ℝ) (α : ℝ) (A : Form M) (b : ℝ) (u : Grid M) :=
    ∃ B, b^2 ≤ energyZ (p.child B) a α A u


def polar (z : ℂ) := ((↑(‖z‖⁻¹:ℝ)) : ℂ) * conj z

end Thermal
end FourierLLogL.Dyadic

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Bias
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extracting the biased spectrum -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate Real
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Period Real Compress.Params

variable {M l : ℕ}
open scoped Classical

def ball (A : Form M) (r : ℝ) : Finset (Grid M) := Finset.univ.filter fun i => delta A i ≤ r

def fnear (A : Form M) (r R : ℝ) (x : Grid M) :=
    ∃ n, delta A n ≤ r ∧ rad (x-n) ≤ R

def separated {B : Type*} [DecidableEq B] (tag : B → Grid M) (A : Form M) (r R : ℝ)
    (s : Finset B) : Prop :=
    ∀ x∈s, ∀ y∈s, x≠y → ¬ fnear A r R (tag x-tag y)

def request (A : Form M) (j : ℕ) (p : Node) (a : Grid M → ℝ) (α b k : ℝ) :=
    ∃ s : Finset (Grid M), exp k ≤ (s.card:ℝ) ∧
      (∀ x∈s, high p a α A b x) ∧ separated id A (sepRad j) (sig j*p.invlen) s

/-- Bias tagged to subgroup characters χ_gx, side coordinate and the fixed child. -/
def biases (P : Law (Grid M)) (p : Node) (A : Form M) (hl : l ≤ M)
    (s : Finset (Grid l)) (B : Bool) (v : Grid l → Grid M → ℂ) (β : ℝ) :=
    (∀ i z, ‖v i z‖ ≤ 1) ∧ ∀ i∈s, β ≤ P.Ex (fun x =>
      if x ∈ (child p B).block M then
          (channel A x).Ex (fun z => (v i z * chi (raise hl i) x).re)
      else 0)

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Product
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Side-labeled greedy logarithmic sumset bound -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period

variable {M l : ℕ}
open scoped Classical

def factorQ (c : ℝ) (v : ℂ) (i x : Grid l) : ℝ :=
    1 + c*(v*chi i x).re

def Qp (s : Finset (Grid l)) (c : ℝ) (v : Grid l → Grid M → ℂ)
    (i : Grid l) (z : Grid M) := ∏ j∈s, factorQ c (v j z) j i

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Tilted
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounding a characteristic-function power -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period

variable {M l : ℕ}
open scoped Classical

/-- label cutoff by reference radius -/
def dome (p : Node) (M : ℕ) (s : ℝ) (z : Grid M) :=
    Dyadic.diam (z-start p M) ≤ s / p.invlen

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Obtain
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Obtaining the compressed set with available volume -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period Compress.Params

variable {M l : ℕ}
open scoped Classical

def reserve (C : ℝ) := C+20
def codeWeight (C : ℝ) := 100000000*reserve C

structure Press {M : ℕ} (C : ℝ) (j : ℕ) (p : Node) (A : Form M) : Prop where
  fits : p.ok M
  cap : ∃ n p', p.below p' ∧ Certified (H j) (plateErr j) n p' A ∧ (n:ℝ) ≤ C*H j ∧
    F A ≤ log p'.invlen + C*height j

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Packing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gap of a metric ball -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate Pointwise
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period

variable {M l : ℕ}
open scoped Classical

def gap (A : Form M) (r : ℝ) := F A - log ((ball A r).card)

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Stretch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The packing consequence for weighted update choices -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period Compress.Params

variable {M l : ℕ}
open scoped Classical

def stepRad (C : ℝ) (j : ℕ) := sepRad j/(10*C*H j)
def track (C : ℝ) (j n : ℕ) := sepRad j/4 + n*stepRad C j

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Update
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Update records and validity -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period Compress.Params

variable {M l j : ℕ}
open scoped Classical

/-- Data determining an update. -/
structure Update (j M : ℕ) (p : Node) where
  ix : ℕ
  V : Law (Grid (snapGrid j p M))
  x : Grid (snapGrid j p M)
  v : Grid (snapGrid j p M) → Grid M → ℂ
  scale : ℝ
  credit : ℝ
  regular : Bool

variable {p : Node}

namespace Update
def adjust (u : Update j M p) : Form M := averageCost (snap_le _ _) u.V u.x
def changeForm (u : Update j M p) : Form M :=
    u.scale • u.adjust
def next (u : Update j M p) (A : Form M) : Form M := A+place p M+u.changeForm
def app (u : Update j M p) (y z : Grid M) : ℂ :=
    ply (snap_le _ _) u.V (fun i => u.v i z) y

/-- At a regular attempt membership uses the *specified* old-channel conditional mean,
never a sample. -/
def tiltMean (u : Update j M p) (A : Form M) (y : Grid M) : ℂ :=
    (channel A y).Cx (u.app y)
def take (u : Update j M p) (A : Form M) (y : Grid M) : Prop :=
    if u.regular then beta u.ix /2 ≤ ‖u.tiltMean A y‖ else True
def chances (u : Update j M p) (P : Law (Grid M)) (A : Form M) := P.prob (u.take A)
def encoded (u : Update j M p) (C : ℝ) := kappa j (codeWeight C) u.ix
def bill (u : Update j M p) := if u.regular then u.credit else 0

structure Good (u : Update j M p) (C : ℝ) (A : Form M) (P : Law (Grid M)) : Prop where
  ix_ok : u.ix ≤ testIx j
  duration : eps * u.encoded C ≤ u.credit
  reserves : height j/H j ^2 ≤ u.credit ∧ u.credit ≤ reserve C * height j
  high : height j * H j ^200 ≤ u.scale
  unit : ∀ i z, ‖u.v i z‖ ≤ 1
  positive : 0 ≤ u.changeForm
  plate : flat (H j) (plateErr j) (A+place p M) u.changeForm
  cost : F (u.next A) - F (A+place p M) ≤ 400 * u.credit
  energy : (label (u.next A)).Ex (form u.adjust) ≤ 400 * u.credit/u.scale
  bias : beta u.ix / 2 ≤ u.chances P A
  cheap : u.regular = false → u.credit = eps * u.encoded C
  evidence : u.regular → u.credit / 4 ≤
    levelCost (snap_le _ _) (tilde (H j) A p) u.V (sLen j)
  gap_est : ∀ r : ℝ, 0 ≤ r → r ≤ sepRad j/2 → gap (u.next A) (r+stepRad C j) - gap A r ≤
    if u.regular then 402*u.credit else -(u.encoded C/2)

end Update

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Capital
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Deterministic budget state and caps -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal

def capA : ℝ := 10^16

variable {M j : ℕ}

structure Fund (M : ℕ) where
  mood : Form M
  anchor : Node
  uses : ℕ
  spend : ℝ
  bank : ℝ

namespace Fund
def initial (M : ℕ) : Fund M := ⟨0,root,0,0,0⟩
def advance (p : Node) (c : Fund M) (u : Update j M p) : Fund M :=
    ⟨u.next c.mood,p,c.uses+1,c.spend+u.credit,c.bank+u.bill⟩

def breached (j : ℕ) (c : Fund M) := 1000*height j < c.bank
def fuel (j : ℕ) := eps*(height j / Thermal.H j)

structure Ok (c : Fund M) (p : Node) (j : ℕ) : Prop where
  domain : below p c.anchor
  effects : Certified (H j) (plateErr j) c.uses c.anchor c.mood
  under : (c.uses:ℝ) ≤ capA*H j
  nonneg : 0 ≤ c.bank ∧ c.bank ≤ c.spend
  solvent : c.bank ≤ (1000+reserve capA)*height j
  floor_ok : c.uses*fuel j ≤ c.spend
  relative : F c.mood ≤ log c.anchor.invlen + 3000*c.uses+400*c.spend
  verified : gap c.mood (track capA j c.uses) ≤ 402*c.bank-5000*(c.spend-c.bank)

end Fund

end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Play
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The finite spatial and spectral play -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund
open scoped Classical
variable {M J j : ℕ}

structure Scene (M : ℕ) where
  here : Node
  wage : Grid M → ℝ
  fund : Fund M
  live : Bool
  norm : ℝ

def cutoff (j : ℕ) : ℝ := ((j:ℝ)+1)^3

namespace Scene
def mass (s : Scene M) := s.here.avg s.wage
def actor (s : Scene M) : Law (Grid M) :=
    if h : ∃ P : Law (Grid M), PieceLaw s.here s.wage P then Classical.choose h
    else uniform _
def openHere (s : Scene M) (j J : ℕ) (f : Grid M → ℝ) :=
    s.here.lev < J ∧ s.here.avg f ≤ cutoff j ∧ 0 < s.mass
def retire (s : Scene M) (j : ℕ) :=
    s.live=true ∧ (s.fund.breached j ∨ s.mass < exp (-height j))
def enter (s : Scene M) := 2*s.norm < s.mass
def work (s : Scene M) (j J : ℕ) (f : Grid M → ℝ) :=
    s.openHere j J f ∧ ¬ s.retire j ∧ ¬ s.enter
def settled (s : Scene M) (j : ℕ) :=
    s.live=true → ∀ i, i ≤ testIx j →
      ¬ request s.fund.mood j s.here s.wage s.norm (side i) (_root_.OAI.FourierLLogL.Dyadic.Thermal.kappa j (codeWeight capA) i)

def reset (s : Scene M) := {s with norm := s.mass}
def out (s : Scene M) := {s with norm := 0, live := false}
def smaller (s : Scene M) (b : Bool) := {s with here := s.here.child b}
def win (s : Scene M) (u : Update j M s.here) : Scene M :=
    {s with wage := (Set.ofPred (u.take s.fund.mood)).indicator s.wage
            norm := 0
            fund := s.fund.advance s.here u}
def lose (s : Scene M) (u : Update j M s.here) : Scene M :=
    {s with wage := (Set.ofPred fun x => ¬ u.take s.fund.mood x).indicator s.wage}



def beginPlay (f : Grid M → ℝ) (b : Bool) : Scene M :=
    { here:=root
      wage:=f
      fund:=initial M
      live:=b
      norm:=0 }

structure Safe (s : Scene M) (j J : ℕ) (f : Grid M → ℝ) : Prop where
  within : s.here.ok M
  depth_ok : s.here.lev ≤ J
  capital : s.fund.Ok s.here j
  norm_ok : 0 ≤ s.norm
  positive : 0 ≤ s.wage
  sub : s.wage ≤ f
  cut : s.here.avg f ≤ 2*cutoff j

end Scene

open Scene

inductive Play (j M : ℕ) : Scene M → Type
| rest (s : Scene M) : Play j M s
| freeze (s : Scene M) (t : Play j M s.out) : Play j M s
| ticket (s : Scene M) (t : Play j M s.reset) : Play j M s
| jump (s : Scene M)
    (l : Play j M (s.smaller false)) (r : Play j M (s.smaller true)) : Play j M s
| attempt (s : Scene M) (u : Update j M s.here)
    (l : Play j M (s.lose u)) (r : Play j M (s.win u)) : Play j M s

namespace Play
variable {s : Scene M}

def Follows (J : ℕ) (f : Grid M → ℝ) : {s : Scene M} → Play j M s → Prop
  | _, .rest s => s.Safe j J f ∧ ¬s.openHere j J f
  | _, .ticket s t => s.Safe j J f ∧ s.openHere j J f ∧ ¬s.retire j ∧
      s.enter ∧ Follows J f t
  | _, .freeze s t => s.Safe j J f ∧ s.openHere j J f ∧ s.retire j ∧ Follows J f t
  | _, .jump s l r => s.Safe j J f ∧ s.work j J f ∧ s.settled j ∧
      Follows J f l ∧ Follows J f r
  | _, .attempt s u l r => s.Safe j J f ∧ s.work j J f ∧ s.live=true ∧
      u.Good capA s.fund.mood s.actor ∧ Follows J f l ∧ Follows J f r

end Play
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Tree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene

variable {M J j : ℕ} {s : Scene M}
open scoped Classical

def bonus (s : Scene M) : ℕ :=
    (if s.live then 2 else 0)+(if s.enter then 1 else 0)
def playing (s : Scene M) :=
    Finset.univ.filter fun x => 0 < s.wage x

def totalUse (j : ℕ) := Nat.ceil (capA*H j)
def stage (j : ℕ) (s : Scene M) : ℕ :=
    ((totalUse j-s.fund.uses) * (Fintype.card (Grid M)+1)+(playing s).card)*4+bonus s

end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Fork
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene

variable {M J j : ℕ} {s : Scene M}
open scoped Classical

namespace Scene

/-- Absolute mass in the common top grid -/
def weight (s : Scene M) := s.here.len * s.mass
def insideW (s : Scene M) (x : Grid M) : ℝ :=
    if x∈s.here.block M then s.wage x else 0

end Scene

/-- Binary choices, left/right normalized. -/
structure Fork (M : ℕ) where
  src : Scene M
  dst : Bool → Scene M
  bit : Grid M → Bool

namespace Fork

def probs (s : Fork M) : Law Bool := s.src.actor.send s.bit

/-- Include balance even to a zero-mass destination. -/
structure TrueLaw (q : Fork M) : Prop where
  vertex : 0 < q.src.weight
  law : ∀ b x, (q.dst b).weight * (q.dst b).actor x =
    if q.bit x=b then q.src.weight * q.src.actor x else 0

def step (s : Scene M) : Fork M :=
  { src := s
    dst := s.smaller
    bit := fun x => decide (x ∈ s.here.R.block M) }

def toss (s : Scene M) (u : Update j M s.here) : Fork M :=
  { src := s
    dst := fun b => if b then s.win u else s.lose u
    bit := fun x => decide (u.take s.fund.mood x) }

end Fork
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Edges_Fringe
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Thin parts of a grid interval -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork
variable {M J j : ℕ} {s : Scene M}
open scoped Classical

def reach (i : ℕ) := 80+8*i
def gateWidth (main : Bool) (i : ℕ) := (if main then side i^2 else side i) / 128

/-- all b steps child -/
def extreme (p : Node) (b : Bool) : ℕ → Node
| 0 => p
| m+1 => (extreme p b m).child b

/-- strips of width 2^-l p about the two edges of both children of p; empty if the strip width
needs more bits than available. -/
def strip (p : Node) (i : ℕ) (b c : Bool) :=
    extreme (child p b) c (reach i-1)

def flanked (p : Node) (i : ℕ) (x : Grid M) :=
    ∃ b c, x ∈ (strip p i b c).block M

def lanes (p : Node) (i M : ℕ) := p.lev+reach i ≤ M

def edgeW (s : Scene M) (i : ℕ) :=
    if lanes s.here i M then (∑ x, if flanked s.here i x then wt s.here s.wage s.norm x else 0)
    else 0

def hazard (s : Scene M) (main : Bool) (i : ℕ) :=
    gateWidth main i ≤ edgeW s i
def surcharge (s : Scene M) (main : Bool) (i : ℕ) :=
    if hazard s main i then edgeW s i else 0

/-- A property measurable in depth l. Does not require l≤M. -/
def spotted (p : Grid M → Prop) (l : ℕ) :=
    ∀ v : Node, v.lev=l → ∀ x∈v.block M, ∀ y∈v.block M, p x ↔ p y

end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Finite_Signal
attribute [-instance] _root_.OAI.FourierLLogL.circlePeriod_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Entropy cost of changes of signal -/
open Function Set Filter
open scoped BigOperators
noncomputable section
namespace OAI

namespace FourierLLogL.Law
open Real
variable {α β γ η : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype η]
open scoped Classical

/-- expected entropy remaining conditional on a signal channel -/
def privateH (P : Law α) (k : α → Law β) :=
    (P.withNext k).Hcond Prod.fst Prod.snd

def triple (P : Law α) (k : α → Law β) (v : α × β → Law γ) :=
    (P.withNext k).withNext v

end FourierLLogL.Law

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Deficit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Conditional entropy on a fork with a fixed input signal -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork
variable {M J j : ℕ} {s : Scene M} {f : Grid M → ℝ}
variable {α : Type} [Fintype α]
open scoped Classical

/-- Remaining number of bits in nats -/
def levels (s : Scene M) := ((M-s.here.lev:ℕ):ℝ)*log 2
def deficit (s : Scene M) (k : Grid M → Law α) :=
    levels s - s.actor.privateH k
def sideH (v : Fork M) (k : Grid M → Law α) :=
    (v.src.actor.withNext k).Hcond (fun i => v.bit i.1) Prod.snd


/-- Observation mass relative to s.norm. -/
def hist (s : Scene M) (k : Grid M → Law α) (i : α) :=
    ∑ x : Grid M, wt s.here s.wage s.norm x*k x i
def diff (s : Scene M) (k : Grid M → Law α) (i : α) :=
    (hist (s.smaller false) k i - hist (s.smaller true) k i)/2

def fisher (s : Scene M) (k : Grid M → Law α) :=
    ∑ i : α, (diff s k i)^2 / hist s k i

end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Posterior
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Past observation profiles and posterior lower bound -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period Compress.Params

variable {M : ℕ}
open scoped Classical

abbrev Profile (M : ℕ) := List (Form M × Grid M)

/-- Energy of a history against test input. -/
def sumE (s : Profile M) (x : Grid M) : ℝ := (s.map fun t => form t.1 (t.2-x)).sum
def mixForm (s : Profile M) : Form M := (s.map Prod.fst).sum
def tune (s : Profile M) (x : Grid M) := exp (-sumE s x)

def admissible (s : Profile M) (p : Node) (r : ℝ) :=
    ∃ x, x ∈ p.block M ∧ sumE s x ≤ r

def prefixE (s : Profile M) (p : Node) (x : Grid M) := if x∈p.block M then tune s x else 0

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Addition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Cost of revealing the new main observation -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork
variable {M J j : ℕ} {s : Scene M}
open scoped Classical

def measureRate (p : Node) (A : Form M) (z v : Grid M) :=
    side M * (boltz A (z-v)* boltz (place p M) (start p M-v))

lemma weight_pos' (p : Node) (A : Form M) (z v : Grid M) :
    0 < measureRate p A z v :=
  mul_pos (side_pos _) (mul_pos (boltz_pos _ _) (boltz_pos _ _))

lemma rate_sum_pos (p : Node) (A : Form M) (z : Grid M) :
    0 < ∑ v, measureRate p A z v :=
  Finset.sum_pos (fun _ _ => weight_pos' _ _ _ _) Finset.univ_nonempty

def matchLabel (p : Node) (A : Form M) (z : Grid M) : Law (Grid M) :=
    proportional _ (fun i => (weight_pos' p A z i).le) (rate_sum_pos p A z)

end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Road
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The road seen from the input. This representation can truncate the play at transfers. -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork
variable {M J j : ℕ} {s : Scene M}
open scoped Classical

/-- Unary pace: entering the static system, or starting a new plateau -/
inductive Pace
| renew | cross deriving DecidableEq

def Scene.pace (s : Scene M) (v : Pace) :=
    match v with | .renew => s.reset | .cross => s.out

inductive Turn (j : ℕ) (s : Scene M) : Type
| ask (u : Update j M s.here) : Turn j s
| move : Turn j s

def Turn.fork (v : Turn j s) :=
    match v with | .ask u => toss s u | .move => step s

inductive Road (j M : ℕ) : Scene M → Type
| finish (s : Scene M) (transferred : Bool) : Road j M s
| push (s : Scene M) (v : Pace) (t : Road j M (s.pace v)) : Road j M s
| fork (s : Scene M) (v : Turn j s) (t : (b : Bool) → Road j M (v.fork.dst b)) : Road j M s

namespace Road

/-- `extend` means continuing into the static system. -/
def trace (throughCold : Bool) {s : Scene M} (t : Play j M s) : Road j M s :=
    match t with
    | .rest s => .finish s false
    | .freeze s t => if throughCold then .push s .cross (trace throughCold t) else .finish s true
    | .ticket s t => .push s .renew (trace throughCold t)
    | .jump s l r => .fork s .move fun b =>
        match b with | false => trace throughCold l | true => trace throughCold r
    | .attempt s u l r => .fork s (.ask u) fun b =>
        match b with | false => trace throughCold l | true => trace throughCold r

variable {f : Grid M → ℝ}

def pace_ok (s : Scene M) (v : Pace) (j : ℕ) :=
    match v with | .renew => ¬ s.retire j ∧ s.enter | .cross => s.retire j
def turn_ok {s : Scene M} (v : Turn j s) :=
    match v with
    | .ask u => s.live=true ∧ u.Good capA s.fund.mood s.actor
    | .move => s.settled j

/-- f and J ambient original data. -/
def Trusted (J : ℕ) (f : Grid M → ℝ) {s : Scene M} (r : Road j M s) : Prop :=
    match r with
    | .finish s b => s.Safe j J f ∧ (if b then s.openHere j J f ∧ s.retire j else ¬ s.openHere j J f)
    | .push s v t => s.Safe j J f ∧ s.openHere j J f ∧ pace_ok s v j ∧ Trusted J f t
    | .fork s v t => s.Safe j J f ∧ s.work j J f ∧ turn_ok v ∧ ∀ b, Trusted J f (t b)

end Road

/-- One edge actually seen. -/
inductive Event (j M : ℕ)
| march (s : Scene M) (v : Turn j s) (b : Bool) : Event j M
| pace (s : Scene M) (v : Pace) : Event j M

structure Journal (j M : ℕ) where
  done : Scene M
  froze : Bool
  events : List (Event j M)

namespace Journal
def prepend (e : Event j M) (z : Journal j M) := {z with events:=e::z.events}
def fee (z : Journal j M) (f : Event j M → ℝ) := (z.events.map f).sum

end Journal

namespace Road
open Event Journal

def hike {s : Scene M} (t : Road j M s) (x : Grid M) : Journal j M :=
    match t with
    | .finish s b => ⟨s,b,[]⟩
    | .push s v t => (t.hike x).prepend (Event.pace s v)
    | .fork s v t =>
        let b := v.fork.bit x
        ((t b).hike x).prepend (Event.march s v b)

def expHike (t : Road j M s) (f : Journal j M → Grid M → ℝ) :=
    s.actor.Ex (fun x => f (hike t x) x)

end Road
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Surprisal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Increments in the input model -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Journal Event
variable {M J j : ℕ} {s : Scene M}
open scoped Classical

namespace Event
def surprise (v : Turn j s) (b : Bool) := -log (v.fork.probs b)
def failFee (q : Event j M) : ℝ := match q with
    | .march _ (.ask u) false => surprise (.ask u) false
    | _ => 0
def winFee (q : Event j M) : ℝ := match q with
    | .march _ (.ask u) true => surprise (.ask u) true
    | _ => 0
def memFee (q : Event j M) := winFee q + failFee q
def count (q : Event j M) : ℝ := match q with
    | .march _ (.ask _) true => 1
    | _ => 0
def tried (q : Event j M) : ℝ := match q with
    | .march _ (.ask _) _ => 1
    | _ => 0
def likelihood (q : Event j M) : ℝ := match q with
    | .march s .move b => log (2*(step s).probs b)
    | _ => 0

end Event

namespace Journal
def membership (z : Journal j M) := z.fee memFee
def creditSum (z : Journal j M) := z.fee winFee
def debit (z : Journal j M) := z.fee failFee
def like (z : Journal j M) := z.fee likelihood

end Journal

end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Likelihood
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Likelihood estimates through any terminal step -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal

variable {J M j : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

namespace Road

def limitC : ℝ := 10^30

end Road
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Counts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Expected starts, entropy and attempt counts -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal
variable {M J j : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

namespace Road

def flatFee (t : Road j M s) (f : Event j M → ℝ) :=
    t.expHike (fun l _ => l.fee f)

def beginFee : Event j M → ℝ
| .pace _ .renew => 1
| _ => 0


def headroom (x : ℝ) := x+exp (-x)-1

def startup (s : Scene M) :=
    (if s.live then (1/10:ℝ) else 0)+(if s.norm=0 then (1/10:ℝ) else 0)

end Road
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Fisher
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal

variable {J M j : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

def givenD (s : Scene M) := deficit s (channel s.fund.mood)

def massInfo (s : Scene M) :=
    1/4*(s.norm/s.mass)*fisher s (channel s.fund.mood)

namespace Event
def infoFee (e : Event j M) := match e with
    | .march s .move _ => massInfo s
    | _ => 0
end Event

end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Edges_Wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Complete spatial wires reading every bit to leaf -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal

variable {J M j : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

namespace Fork
/-- dry, single-bit price -/
def pitch (q : Fork M) := log 2 - q.probs.entropy
def whistle (q : Fork M) (b : Bool) := log (2*q.probs b)

end Fork

structure Pulse (M : ℕ) where
  scene : Scene M
  active : Bool
  chosen : Bool

namespace Pulse
def signal (e : Pulse M) := (step e.scene).pitch
def realized (e : Pulse M) := (step e.scene).whistle e.chosen
end Pulse

/-- Generic membership fork, same spatial node both children. -/
structure TossUp (s : Scene M) where
  coord : Grid M → Bool
  dst : Bool → Scene M

def TossUp.snip {s : Scene M} (t : TossUp s) : Fork M := ⟨s,t.dst,t.coord⟩

inductive Wire (M : ℕ) : Scene M → Type
| term (s : Scene M) : Wire M s
| stay (s : Scene M) (v : Pace) (t : Wire M (s.pace v)) : Wire M s
| spot (s : Scene M) (t : TossUp s) (k : ∀ b : Bool, Wire M (t.dst b)) : Wire M s
| link (s : Scene M) (activeStep : Bool) (k : ∀ b : Bool, Wire M (s.smaller b)) : Wire M s

namespace Wire

def ReadyAt (s : Scene M) : Prop := s.here.ok M ∧ 0 ≤ s.wage

/-- valid with active prefix -/
def Valid {s : Scene M} (t : Wire M s) (a : Bool) : Prop :=
    match t with
    | .term s => ReadyAt s ∧ s.here.lev=M
    | .stay s _ k => ReadyAt s ∧ k.Valid a
    | .spot s u k =>
      ReadyAt s ∧ (∀ b, (u.dst b).here=s.here) ∧ (0 < s.mass → u.snip.TrueLaw) ∧
        ∀ b, (k b).Valid a
    | .link s v k =>
      ReadyAt s ∧ s.here.lev < M ∧ (v=true → a=true) ∧ ∀ b, (k b).Valid v

def read {s : Scene M} (t : Wire M s) (x : Grid M) : List (Pulse M) :=
    match t with
    | .term _ => []
    | .stay _ _ k => k.read x
    | .spot _ u k => (k (u.coord x)).read x
    | .link s v k =>
      let b := (step s).bit x
      ⟨s,v,b⟩ :: (k b).read x

def expenditure {s : Scene M} (t : Wire M s) (f : Pulse M → ℝ) :=
    s.actor.Ex fun x => ((t.read x).map f).sum


end Wire
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Edges_Window
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Cost of an observed boundary window -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal

namespace Wire
variable {M : ℕ} {s : Scene M} {t : Wire M s}
open scoped Classical

def coverL (n : ℕ) (l : List (Pulse M)) : ℝ := ((l.take n).map Pulse.realized).sum

def fairValue (q : Grid M → Prop) (n : ℕ) (l : List (Pulse M)) (x : Grid M) :=
    if q x then exp (-coverL n l) else 0

def startMark (i : ℕ) (l : List (Pulse M)) : Prop :=
    reach i * log 2/2 ≤ coverL (reach i) l

end Wire
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Edges_Intervals
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging marked intervals on the path -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Wire
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Pulse
open scoped Classical

variable {M J j : ℕ} {s : Scene M}

abbrev Policy (M : ℕ) := Scene M → ℕ

def tags (p : Policy M) (e : Pulse M) (l : List (Pulse M)) : ℕ :=
    if e.active = true ∧ startMark (p e.scene) (e::l) then 1 else 0
def labels (p : Policy M) : List (Pulse M) → ℕ
| [] => 0
| e::l => tags p e l + labels p l

/-- index budget K=0 requests the all-bit bound -/
def due (K : ℕ) (e : Pulse M) : ℝ :=
    if K=0 ∨ e.active=true then e.signal else 0

def fading : List (Pulse M) → Bool → Prop
| [], _ => True
| e::l, a => (e.active=true → a=true) ∧ fading l e.active

end FourierLLogL.Dyadic.Procedure.Wire

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Edges_Charge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The unlabelled entropy charge inequality -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Wire
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Pulse
variable {M : ℕ} {s : Scene M}
open scoped Classical

def toll (p : Policy M) (main : Bool) (e : Pulse M) :=
    if e.active = true ∧ ¬ enter e.scene then
      e.scene.norm/e.scene.mass * surcharge e.scene main (p e.scene) else 0

end FourierLLogL.Dyadic.Procedure.Wire

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Edges_Extended
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Full extensions and their bill -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Wire
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Pulse
variable {M J j : ℕ} {s : Scene M}
open scoped Classical

/-- Additional unlabelled steps after exit, continuing with a piece frozen. -/
def extra (s : Scene M) : ℕ → Wire M s
  | 0 => term s
  | n+1 => link s false fun b => extra (s.smaller b) n

/-- Total entropy cost of non-spatial branching. -/
def spotDebt {s : Scene M} (t : Wire M s) : ℝ := match t with
| .stay _ _ k => k.spotDebt
| .spot _ u k =>
    u.snip.probs.entropy + u.snip.probs.Ex (fun b => (k b).spotDebt)
| .link s _ k => (step s).probs.Ex (fun b => (k b).spotDebt)
| .term _ => 0

def Turn.up {s : Scene M} (u : Update j M s.here) : TossUp s := ⟨(toss s u).bit,(toss s u).dst⟩

/-- Every input experiment extended to full spatial resolution -/
def tape {s : Scene M} (t : Road j M s) : Wire M s := match t with
| .finish s _ => extra s (M-s.here.lev)
| .push s v k => stay s v (tape k)
| .fork s v k =>
    match v with
    | .ask u => spot s (Turn.up u) fun b => tape (k b)
    | .move => link s true fun b => tape (k b)

end FourierLLogL.Dyadic.Procedure.Wire

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Edges_Global
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The edge bounds in the global road -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse
variable {M J j : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

def Event.edgeFee (p : Policy M) (b : Bool) (e : Event j M) :=
    match e with
    | .march s .move t => toll p b ⟨s,true,t⟩
    | _ => 0

end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Plateau_Thread
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # A plateau without its restart markers -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse
variable {M J j : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

def minimumT (j : ℕ) := 1/(12800*Thermal.H j^32)

structure Less (s q : Scene M) : Prop where
  here : q.here=s.here
  fund : q.fund=s.fund
  flat : q.norm=s.norm
  mode : q.live=s.live
  coins (x) : q.wage x=s.wage x ∨ q.wage x=0

def shrink (s q : Scene M) (j : ℕ) :=
    Less s q ∧ (q.mass=s.mass ∨ q.mass ≤ (1-minimumT j)*s.mass)

inductive Thread (M : ℕ) : Scene M → Type
| blank (s : Scene M) : Thread M s
| ran (s q : Scene M) (k : ∀ b : Bool, Thread M (q.smaller b)) : Thread M s

namespace Thread
def Following (j J : ℕ) (f : Grid M → ℝ) {s : Scene M} (t : Thread M s) :=
    match t with
    | blank s => s.Safe j J f
    | ran s q k => s.Safe j J f ∧ shrink s q j ∧ q.Safe j J f ∧ q.work j J f ∧
       q.settled j ∧ ∀ b, Following j J f (k b)

def reattach {s : Scene M} (q : Scene M) (t : Thread M s) : Thread M q :=
    match t with
    | .blank _ => .blank q
    | .ran _ s k => .ran q s k

def project {s : Scene M} (r : Play j M s) : Thread M s :=
    match r with
    | .jump s l r => .ran s s fun b => match b with
      | false => project l
      | true => project r
    | .attempt s _ l r => reattach s (project l)
    | .rest s => .blank s
    | .freeze s _ => .blank s
    | .ticket s _ => .blank s

/-- Local output paths, excluding terminal removals (unnecessary for transform). -/
structure Beat (M : ℕ) where
  pre : Scene M
  post : Scene M
  bit : Bool

def stream {s : Scene M} (t : Thread M s) (x : Grid M) : List (Beat M) := match t with
| .blank _ => []
| .ran s q k =>
  let b := (step q).bit x
  ⟨s,q,b⟩::(k b).stream x

def fee (t : Thread M s) (f : Beat M → ℝ) :=
    (s.here.dice M).Ex fun x => (((t.stream x).map f).sum)

end Thread
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Capture_MaskKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Band-limited cutoffs -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Capture
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse
variable {M : ℕ}
open scoped Classical

def limit (f : Grid M → ℂ) (r : ℝ) := ∀ x, r < rad x → fc f x=0
def limitR (f : Grid M → ℝ) := limit (fun x => (f x:ℂ))

/-- Dirichlet factor normalized to one. -/
def tile (M d : ℕ) (x : Grid M) := (d:ℂ)⁻¹ * ∑ i∈Finset.range d, chi (i:Grid M) x
def slab (M d : ℕ) (x : Grid M) := ‖tile M d x‖^2

open Node

end FourierLLogL.Dyadic.Procedure.Capture

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Capture_Mask
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Capture
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse
variable {p : Node} {M : ℕ}
open scoped Classical

def inland (p : Node) (r : ℝ) (x : Grid M) := ∀ y, Dyadic.diam (x-y) < r → y∈p.block M

def band (p : Node) (i j : ℕ) : ℝ := (2:ℝ)^(p.lev+reach i+10)*(2*(j+10))

end FourierLLogL.Dyadic.Procedure.Capture

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Plateau_Output
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Thread
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse
variable {M J j : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical

def other (s q : Scene M) := {s with wage := s.wage-q.wage}
def keep (s q : Scene M) : TossUp s where
  dst := fun b => if b then q else other s q
  coord := fun x => decide (0 < q.wage x)

def splice (s q : Scene M) (k : ∀ b, Wire M (q.smaller b)) :=
    Wire.spot s (keep s q) fun b => match b with
    | false => extra (other s q) (M-s.here.lev)
    | true => link q true k

def unfoldW {s : Scene M} (t : Thread M s) : Wire M s :=
    match t with
    | blank s => extra s (M-s.here.lev)
    | ran s q k => splice s q fun b => unfoldW (k b)

/-- `massLift` true-recursion accumulator pays post costs selected at Jump nodes -/
def massLift {s : Scene M} (t : Thread M s) (f : Scene M → Scene M → ℝ) : ℝ := match t with
| .blank _ => 0
| .ran s q k =>
    (keep s q).snip.probs true*(f s q+ (step q).probs.Ex (fun b => massLift (k b) f))

end FourierLLogL.Dyadic.Procedure.Thread

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Plateau_Local
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local costs and projected edge bounds -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Thread
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse
variable {M J j : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical

def killed (b : Beat M) := (b.pre.mass-b.post.mass) / b.pre.norm

end FourierLLogL.Dyadic.Procedure.Thread

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Capture_Criterion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Criteria and their polarized tests -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Capture
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread

variable {M J j : ℕ} {s : Scene M}
open scoped Classical

def optic (s : Scene M) (b : Bool) := if b then s.fund.mood else 0
def energy (s : Scene M) (u : Grid M) := energyZ s.here s.wage s.norm s.fund.mood u
def scalar (s : Scene M) (u : Grid M) :=
    ∑ i : Grid M, (↑(wt s.here s.wage s.norm i):ℂ)*chi u i
def magnitude (main : Bool) (s : Scene M) (u : Grid M) :=
    if main then energy s u else ‖scalar s u‖

def strength (main : Bool) (b : ℝ) := if main then b^2 else b

def intense (main : Bool) (s : Scene M) (r : ℝ) (i : Grid M) :=
    ∃ b, strength main r ≤ magnitude main (s.smaller b) i

def amp (i : ℕ) (b : Bool) := strength b (side i)

def tracker (s : Scene M) (main : Bool) := s.actor.withNext (channel (optic s main))

def aim {p : Node} (b : Bool) (y : Grid M) : ℝ := if y∈(child p b).block M then 1 else 0

end FourierLLogL.Dyadic.Procedure.Capture

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Capture_Flex
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Entropy relative to the adaptive product -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Capture
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread

variable {M : ℕ} {s q : Scene M}
open scoped Classical

abbrev ProductRef (M : ℕ) := Grid M → Grid M → ℝ
def normQ (s : Scene M) (f : ProductRef M) (z : Grid M) :=
    (s.here.dice M).Ex (f z)

def flex (s : Scene M) (main : Bool) (Q : ProductRef M) :=
    deficit s (channel (optic s main)) +
      (tracker s main).Ex (fun i => log (normQ s Q i.2)-log (Q i.2 i.1))

end FourierLLogL.Dyadic.Procedure.Capture

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Capture_Book
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Capture
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread

variable {M : ℕ}
open scoped Classical

def atReach (d : Finset (Grid M)) (r : ℝ) (x : Grid M) :=
    ∃ i, enclosed d 1 i ∧ rad (x-i) ≤ r

def tinted (d : Finset (Grid M)) (r : ℝ) (f : Grid M → ℝ) :=
    ∀ i, ¬ atReach d r i → fc (fun x => (↑(f x):ℂ)) i = 0

structure Chart (M : ℕ) where
  refs : ProductRef M
  items : Finset (Grid M)
  wide : ℝ

namespace Chart
def classic (M : ℕ) : Chart M := ⟨fun _ _ => 1,∅,0⟩
def size (c : Chart M) := c.items.card
structure Sound (c : Chart M) : Prop where
  bound : 0 ≤ c.wide
  total z y : side c.size ≤ c.refs z y ∧ c.refs z y ≤ 2^c.size
  radius z : tinted c.items c.wide (c.refs z)

end Chart

end FourierLLogL.Dyadic.Procedure.Capture

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Capture_Append
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Capture
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Chart

variable {M : ℕ}
open scoped Classical

def offset (i n : ℕ) := 16+i*2+n*2

def price (b : Bool) (i : ℕ) := amp i b^2/2048

end FourierLLogL.Dyadic.Procedure.Capture

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Capture_Curve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adaptive frequency list along a plateau -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Capture
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Chart

variable {M J j : ℕ}
open scoped Classical

def speed (p : Node) (i n : ℕ) := band p i (offset i n)
def horizon (p : Node) (i n : ℕ) := (1+n:ℝ)*speed p i n
def localSize (p : Node) (i : ℕ) (c : Chart M) :=
    c.wide ≤ c.size*speed p i c.size

/-- One or several appends before a jump. -/
structure Widen (p : Scene M) (i : ℕ) (main : Bool) (c d : Chart M) : Prop where
  sonic : d.Sound
  extend : c.items ⊆ d.items
  paid : flex p main d.refs+price main i*(d.size-c.size:ℝ) ≤ flex p main c.refs
  expands : localSize p.here i c → localSize p.here i d
  mass : d.size=c.size ∨ amp i main/2 ≤ p.mass/p.norm
  awake : ¬ hazard p main i → ∀ x, intense main p (side i) x →
    atReach d.items (d.wide+speed p.here i d.size) x

def zoom (s : Scene M) (i : ℕ) (main : Bool) (q : Chart M) : Chart M :=
    if h : ∃ c, Widen s i main q c then Classical.choose h else q


def goal (i : ℕ) (main : Bool) (q : Chart M) : List (Beat M) → Chart M
  | [] => q
  | b::l => goal i main (zoom b.post i main q) l

def buildup (i : ℕ) (main : Bool) (q : Chart M) (l : List (Beat M)) :=
    ((goal i main q l).size:ℝ) - q.size

def chartDebt (s : Scene M) (j : ℕ) (q : Chart M) (b : Bool) :=
    flex s b q.refs+(minimumT j)⁻¹

end FourierLLogL.Dyadic.Procedure.Capture

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Plateau_Features
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite joint observation moments -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread
variable {M J j : ℕ} {s q : Scene M} {α β : Type} [Fintype α] [Fintype β]
open scoped Classical

def share (s : Scene M) := s.mass/s.norm
def ante (s : Scene M) (x : Grid M) := wt s.here s.wage s.norm x

def addMass (s : Scene M) (k : Grid M → Law α) (x : Grid M) (i : α) :=
    ante s x*k x i

def rung (s : Scene M) (k : Grid M → Law α) (f : Grid M → α → ℝ) :=
    ∑ x, ∑ i, addMass s k x i * f x i

end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Capture_Dual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Capture

open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread
variable {M : ℕ} {s : Scene M}
open scoped Classical

def utility (main : Bool) (k x : ℂ) :=
    if main then 2*(k*x).re-‖k‖^2 else (k*x).re

def sales (main : Bool) (s : Scene M) (c : Grid M → ℂ) (i : Grid M) :=
    rung s (channel (optic s main)) (fun x z => utility main (c z) (chi i x))

def seller (M : ℝ) (f : ℂ) : ℂ := conj f / M

end FourierLLogL.Dyadic.Procedure.Capture

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Snapshot_Measure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Snapshot
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture
variable {M : ℕ}
open scoped Classical

abbrev RingN (e M : ℕ) := Grid (min e M)
def shade (e : ℕ) (x s : Grid M) : RingN e M :=
    down (min_le_right e M) (s*x)
def shine (e M : ℕ) (z : RingN e M) : ℂ :=
    chi 1 (raise (min_le_right e M) z)

abbrev TileN (e : ℕ) (d : Finset (Grid M)) := d → RingN e M

def tiles (e : ℕ) (d : Finset (Grid M)) (x : Grid M) : TileN e d :=
    fun i => shade e x i

abbrev Dome (e : ℕ) (d : Finset (Grid M)) := Grid M × TileN e d

def sight (s : Scene M) (b : Bool) (d : Finset (Grid M)) (e : ℕ) (x : Grid M) :
    Law (Dome e d) := (channel (optic s b) x).send (fun y => (y,tiles e d x))


def switch (n : ℤ) (z : ℂ) :=
    if n=0 then 1 else if n=1 then z else conj z

end FourierLLogL.Dyadic.Procedure.Snapshot

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Snapshot_Display
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Snapshot
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture
variable {M : ℕ} {α β : Type} [Fintype α] [Fintype β]
open scoped Classical

def rangeIx (m : ℕ) := 2^m
def precision (i m : ℕ) := 25+6*i+m
def sharp (i : ℕ) := side i ^6 / 32768
def portrait (b : Bool) (s : Scene M) (d : Finset (Grid M)) (i m : ℕ) :=
    hist s (sight s b d (precision i m))

def distance (f g : α → ℝ) := ∑ x, |f x-g x|

end FourierLLogL.Dyadic.Procedure.Snapshot

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Snapshot_Difference
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # An unnormalized divergence paying for changes of portrait -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Snapshot
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture
variable {M : ℕ} {α β : Type} [Fintype α] [Fintype β]
open scoped Classical

def grain (a b : ℝ) := (a-b)^2/(a+b)
def cloud (a b : α → ℝ) := ∑ i, grain (a i) (b i)

end FourierLLogL.Dyadic.Procedure.Snapshot

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Snapshot_Representative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Snapshot
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture
variable {M J j : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

def tolerance (j i : ℕ) (main : Bool) :=
    if main then sig j else side i ^4/65536
def spotLimit (s : Scene M) (j i : ℕ) (main : Bool) :=
    tolerance j i main * s.here.invlen

lemma tolerance_pos (j i : ℕ) (b : Bool) : 0 < tolerance j i b := by
  unfold tolerance sig; have H := slow_pos j; have HH := side_pos i; split <;> positivity
lemma spotLimit_pos (s : Scene M) (j i : ℕ) (b : Bool) : 0 < spotLimit s j i b :=
    mul_pos (tolerance_pos _ _ _) s.here.invlen_pos

def adjacent (s : Scene M) (j i : ℕ) (main : Bool) (x : Grid M) :=
    if main then fnear s.fund.mood (sepRad j) (spotLimit s j i main) x else rad x ≤ spotLimit s j i main

lemma adjacent_zero (s : Scene M) (j i : ℕ) (b : Bool) :
    adjacent s j i b 0 := by
  have H := spotLimit_pos s j i b
  cases b
  · change rad _ ≤ _
    simpa [rad] using H.le
  · refine ⟨0,?_,?_⟩
    · rw [delta_zero]; unfold sepRad; positivity
    simp only [sub_self]
    simpa [rad] using H.le

lemma adjacent_neg (s : Scene M) (j i : ℕ) (b : Bool) {x : Grid M} (hx : adjacent s j i b x) :
    adjacent s j i b (-x) := by
  cases b with
  | false =>
    change rad (-_) ≤ _
    rw [rad_even]; exact hx
  | true =>
    obtain ⟨v,hv,h⟩ := (show fnear _ _ _ x from hx)
    refine ⟨-v,?_,?_⟩
    · rw [delta_even _ v]; exact hv
    rw [show -x- -v= -(x-v) by ring,rad_even]; exact h

def net_ok (s : Scene M) (j i : ℕ) (b : Bool) (d : Finset (Grid M)) :=
    (∀ x∈d, intense b s (side (i+1)) x) ∧
    (∀ x ∈ d,∀ y∈d,x≠y → ¬ adjacent s j i b (x-y)) ∧
    ∀ x, intense b s (side (i+1)) x → ∃ y∈d, adjacent s j i b (x-y)
lemma exists_net (s : Scene M) (j i : ℕ) (b : Bool) : ∃ d, net_ok s j i b d := by
  classical
  let L := intense b s (side (i+1)); let H := adjacent s j i b
  let P (d : Finset (Grid M)) := (∀ i∈d, L i) ∧ (∀ i∈d,∀ u∈d,i≠u → ¬ H (i-u))
  let F := Finset.univ.filter P
  have he : (∅:Finset (Grid M))∈F := by simp [F,P]
  obtain ⟨d,hd,hh⟩ := Finset.exists_max_image F Finset.card ⟨_,he⟩
  have hp := (Finset.mem_filter.mp hd).2
  refine ⟨d,hp.1,hp.2,?_⟩
  intro x hx
  by_contra! Hh
  have hn : x∉d := by intro he; apply Hh _ he; rw [sub_self]; exact adjacent_zero _ _ _ _
  have hh' : insert x d ∈ F := by
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    refine ⟨?_,?_⟩
    · intro w ht
      rcases Finset.mem_insert.mp ht with h|h; exact h ▸ hx; exact hp.1 _ h
    intro w hw q hq h'
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact Hh q ((Finset.mem_insert.mp hq).resolve_left (Ne.symm h'))
    rcases Finset.mem_insert.mp hq with he|he
    · subst q
      intro hc
      apply Hh w hw
      rw [show x-w= -(w-x) by ring]
      exact adjacent_neg _ _ _ _ hc
    exact hp.2 _ hw _ he h'
  have hi := hh _ hh'
  rw [Finset.card_insert_of_notMem hn] at hi; omega

def net (s : Scene M) (j i : ℕ) (b : Bool) := Classical.choose (exists_net s j i b)

end FourierLLogL.Dyadic.Procedure.Snapshot

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Snapshot_Near
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Snapshot
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture
variable {M J j : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

def scLimit (s : Scene M) (i j : ℕ) :=
    1000*(height j+max (-log s.norm) 0 + i +1)

end FourierLLogL.Dyadic.Procedure.Snapshot

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Snapshot_Rec
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Timing of snapshot replacement and local charges -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Snapshot
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart
variable {M j J : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

structure Board (M : ℕ) where
  chart : Chart M
  previous : Option (Scene M)

def vacant (M : ℕ) : Board M := ⟨classic M,none⟩

structure Plot where
  main : Bool
  ix : ℕ
  cap : ℕ
namespace Plot
def closer (a : Plot) (g : Board M) (p q : Scene M) :=
    distance (portrait a.main p g.chart.items a.ix a.cap) (portrait a.main q g.chart.items a.ix a.cap) ≤ sharp a.ix

/-- refresh test. Ignore when breaching the cap. -/
def freshAt (a : Plot) (g : Board M) (x : Scene M) : Prop :=
    match g.previous with
    | none => True
    | some q => (zoom x a.ix a.main g.chart).items ≠ g.chart.items ∨
        ∃ b, ¬ a.closer g (x.smaller b) q

def now (a : Plot) (g : Board M) (s : Scene M) :=
    zoom s a.ix a.main g.chart
def cardStep (a : Plot) (g : Board M) := g.chart.size ≤ rangeIx a.cap

def turn (a : Plot) (g : Board M) (s : Scene M) : Board M :=
    { chart:=a.now g s
      previous:=if cardStep a (⟨a.now g s,none⟩:Board M) then
          if a.freshAt g s then some s else g.previous else none }

def deltaC (a : Plot) (g : Board M) (x : Scene M) :=
    match g.previous with
    | none => 0
    | some q => cloud (portrait a.main x g.chart.items a.ix a.cap)
        (portrait a.main q g.chart.items a.ix a.cap)

def birth (a : Plot) (g : Board M) (x : Scene M) := if a.freshAt g x then (1:ℝ) else 0

def marker (a : Plot) := (sharp a.ix)^2 / 16


def soundPrev (g : Board M) :=
    ∀ s, g.previous=some s → ReadyAt s ∧ 0 ≤ s.norm ∧ share s ≤ 2

def creditsC (a : Plot) (g : Board M) : ℝ :=
    ↑(rangeIx a.cap) - (g.chart.size:ℝ)

def slotC (a : Plot) (g : Board M) :=
    a.marker * (a.creditsC g + (if g.previous=none then 1 else 0))

def kObs (a : Plot) (g : Board M) (s : Scene M) := sight s a.main g.chart.items (precision a.ix a.cap)


def coinC (p : Plot) := ((rangeIx p.cap : ℕ):ℝ)*precision p.ix p.cap

def debtC (p : Plot) (g : Board M) (x : Scene M) (j : ℕ) :=
    deficit x (p.kObs g x)+(p.creditsC g*p.coinC+(minimumT j)⁻¹)

def expenses (p : Plot) (g : Board M) (s : Scene M) (j : ℕ) :=
    p.slotC g + p.deltaC g s + 4*share s + 32*(share s*debtC p g s j)

/-- number born before cap breach; representatives from these births may be retained for
delayed estimates on further jumps -/
def minted (p : Plot) (g : Board M) : List (Beat M) → ℝ
| [] => 0
| b::l => let c := p.turn g b.post
          if p.cardStep c then birth p g b.post + minted p c l else 0

end Plot
end FourierLLogL.Dyadic.Procedure.Snapshot

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Snapshot_Activate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Snapshot
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart
variable {M j J : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

namespace Plot

structure Comes (w : Board M) (s : Scene M) (j J : ℕ) (f : Grid M → ℝ) : Prop where
  valid : w.chart.Sound
  stored :
    ∀ q, w.previous=some q →
      Safe q j J f ∧ work q j J f ∧ settled q j ∧
        q.here.lev < M ∧ below s.here q.here ∧
        q.fund=s.fund ∧ q.live=s.live ∧ q.norm=s.norm

def catches (p : Plot) (s : Scene M) (c : Board M) (j : ℕ) (x : Grid M) :=
    intense p.main s (side p.ix) x ∧ atReach (p.now c s).items (spotLimit s j p.ix p.main) x

def aligned (p : Plot) (s : Scene M) (j : ℕ) (x y : Grid M) :=
    let r := 2*spotLimit s j p.ix p.main
    if p.main then ∃ k, delta s.fund.mood k ≤ sepRad j ∧ rad (x-y-k) ≤ r else rad (x-y) ≤ r


def latency (p : Plot) (j : ℕ) :=
    1000*(1+p.cap+p.ix+ell j)

end Plot
end FourierLLogL.Dyadic.Procedure.Snapshot

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Trip
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


abbrev Path (M : ℕ) := List (Beat M)

def winds (b : Beat M) := b.post.smaller b.bit
def curl (b : Bool) : ℝ := if b=true then -1 else 1

structure Fit (s : Scene M) : Prop where
  ready : ReadyAt s
  pos : 0 < s.norm
  lift : share s ≤ 4

structure Climb (s : Scene M) : Prop where
  fit : Fit s
  deep : s.here.lev < M
  tight : share s ≤ 2

structure Ideal (pre post : Scene M) : Prop where
  fit : Fit pre
  climb : Climb post
  lower : Less pre post

/-- deterministic integrity along a plateau list. -/
def Trip (x : Grid M) (s : Scene M) : Path M → Prop
  | [] => Fit s ∧ x∈s.here.block M
  | b::l =>
    b.pre=s ∧ Ideal b.pre b.post ∧ Trip x (winds b) l

def blow (x : Grid M) (b : Beat M) := b.post.here.Gi (pos x)

def subtotal {E : Type*} [AddMonoid E] (f : Beat M→E) (l : Path M) := (l.map f).sum

def fullKills (l : Path M) := subtotal killed l


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Letters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


abbrev Vector (M : ℕ) := Grid M → ℂ

def dye (s : Scene M) := s.fund.mood
def matter (s : Scene M) := hist s (channel (dye s))
def letter (s : Scene M) (u z : Grid M) := fz s.here s.wage s.norm (dye s) u z

def shell (s : Scene M) := Procedure.diff s (channel (dye s))
def factor (s : Scene M) (u z : Grid M) :=
    (letter (s.smaller false) u z-letter (s.smaller true) u z)/2
def gain (s : Scene M) (u : Grid M) :=
    (scalar (s.smaller false) u-scalar (s.smaller true) u)/2
def fax (s : Scene M) := fisher s (channel (dye s))

def billFax (b : Beat M) := fax b.post
def fullFax (l : Path M) := subtotal billFax l

/-- Normalized scalar transform along part (plateau jumps) on path x. -/
def proceeds (x u : Grid M) (b : Beat M) :=
    (blow x b:ℂ)*gain b.post u
def duties (x u : Grid M) (b : Beat M) (z : Grid M) :=
    (blow x b:ℂ)*factor b.post u z


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Energies
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


def duet (x y : ℂ) : ℝ := (conj x*y).re

def meanV (s : Scene M) (u z : Grid M) := letter s u z / (matter s z:ℂ)
def sun (s : Scene M) (u z : Grid M) := matter s z * ‖meanV s u z‖^2
def pierce (s : Scene M) (z : Grid M) := shell s z^2 / matter s z
def nub (s : Scene M) (u z : Grid M) :=
    factor s u z-(shell s z:ℂ)*meanV s u z

def mist (u : Grid M) (s t : Scene M) (z : Grid M) :=
    matter t z * ‖meanV t u z-meanV s u z‖^2
def dew (u : Grid M) (s : Scene M) (z : Grid M) :=
    (mist u s (s.smaller false) z+mist u s (s.smaller true) z)/2
def shower (u : Grid M) (s : Scene M) := ∑ z, dew u s z
def gust (s : Scene M) (u : Grid M) := (energy (s.smaller false) u-energy (s.smaller true) u)/2


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Ray
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Beam
def content (v w : ℂ) (x : ℝ) := ‖v‖^2+‖w‖^2+x^2
def ray (v w : ℂ) (x : ℝ) := √(content v w x)

/-- Unit linearization of an output triple -/
def glow (v w : ℂ) (x : ℝ) (a b : ℂ) (t : ℝ) :=
    (duet v a+duet w b+x*t) / ray v w x


def prism (s : Scene M) (u : Grid M) (W : Paths.Vector M) (a : ℝ) (z : Grid M) :=
    ray (W z) (letter s u z) (a*matter s z)
def watt (s : Scene M) (u : Grid M) (W : Paths.Vector M) (a : ℝ) := ∑ z, prism s u W a z
def yieldW (W : Paths.Vector M) := ∑ i : Grid M, ‖W i‖

end Beam


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Flash
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Beam

/-- Camera anchored at a jumping post. -/
structure Lamp (M : ℕ) where
  u : Grid M
  width : ℝ
  W : Paths.Vector M
  site : Scene M

namespace Lamp
def glint (e : Lamp M) (z : Grid M) :=
    glow (e.W z) (letter e.site e.u z) (e.width*matter e.site z)
def first (e : Lamp M) (z : Grid M) :=
    e.glint z 0 (factor e.site e.u z) (e.width*shell e.site z)
def second (e : Lamp M) (r : Bool) (q : Scene M) (z : Grid M) :=
    e.glint z ((curl r:ℂ)*factor e.site e.u z) (factor q e.u z) (e.width*shell q z)
def start (e : Lamp M) := ∑ z, first e z
def delayed (e : Lamp M) (r : Bool) (q : Scene M) := ∑ z, second e r q z

/-- update of accumulated same-parity output. -/
def carry (e : Lamp M) (r t : Bool) (z : Grid M) :=
    e.W z + (curl t:ℂ)*((curl r:ℂ)*factor e.site e.u z)

def lit (e : Lamp M) (s : Scene M) := (energy s e.u + e.width^2)*fax s + shower e.u s

end Lamp
end Beam


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Wager
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


variable {E : Type*}

/-- A predictable linear wager driven by the revealed output bit, with quadratic cost. -/
structure Desk (M : ℕ) (E : Type*) where
  stake : E → Scene M → Scene M → ℝ
  stepAt : E → Beat M → E

namespace Desk

def single (x : ℝ) (i : Bool) := curl i*x-x^2/2
def pay (A : Desk M E) (e : E) (b : Beat M) :=
    single (A.stake e b.pre b.post) b.bit
def tally (A : Desk M E) (e : E) : Path M → ℝ
  | [] => 0
  | b::l => pay A e b + tally A (stepAt A e b) l

def peak (A : Desk M E) (e : E) (a r : ℝ) : Path M → ℝ
  | [] => r
  | b::l => let x := a+ A.pay e b; peak A (stepAt A e b) x (max r x) l

def heatW (A : Desk M E) (e : E) (l : Path M) :=
    exp (peak A e 0 0 l/2)

def purses (a r : ℝ) := exp (r/2)+exp (a-r/2)

end Desk


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Run
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Run
open Beam Lamp Desk

structure Streak (M : ℕ) where
  i : ℕ
  u : Grid M

namespace Streak
def b (e : Streak M) := side e.i
def thick (e : Streak M) := Real.sqrt e.b
def rogue (e : Streak M) (s : Scene M) := 0 < e.i ∧ hazard s true (e.i-1)
def every (e : Streak M) (s : Scene M) (L : ℝ) :=
    ∀ i, energy (s.smaller i) e.u ≤ L*e.b^2
def outer (e : Streak M) (s : Scene M) := e.rogue s ∨ e.every s 256
def innerV (e : Streak M) (s : Scene M) := e.rogue s ∨ e.every s 64
def flag (e : Streak M) (s : Scene M) := if e.rogue s then (1:ℝ) else 0
def flagged (e : Streak M) (l : Path M) := subtotal (fun b => flag e b.post) l
def showers (e : Streak M) (l : Path M) := subtotal (fun b => shower e.u b.post) l

def rain (e : Streak M) : Desk M Unit where
  stake _ _ s := if e.rogue s then 0 else -gust s e.u/(10^5 * e.b)
  stepAt _ _ := ()

def aimed (e : Streak M) (W : Paths.Vector M) (s : Scene M) : Lamp M := ⟨e.u,e.thick,W,s⟩

inductive Tray (M : ℕ) where
| sleep
| bare (W : Paths.Vector M)
| lite (e : Lamp M) (r : Bool)
open Tray

def dealer (e : Streak M) : Desk M (Tray M) where
  stake z _ q := match z with
  | sleep => 0
  | bare W => start (aimed e W q)/e.thick
  | lite s r => delayed s r q/e.thick
  stepAt z b := match z with
  | sleep => bare 0
  | bare W => lite (aimed e W b.post) b.bit
  | lite s r => bare (carry s r b.bit)

def beamRent (e : Streak M) (b : Beat M) :=
    let s := b.post
    10^6*(fax s+(killed b+flag e s+shower e.u s)/e.thick)

end Streak
end Run


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Ribbon
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Run.Streak
open Beam Lamp Tray Desk

/-- One parity of output, sum of odd-numbered positions. -/
def weave (x u : Grid M) : Path M → Paths.Vector M
  | [] => 0
  | [b] => duties x u b
  | b::_c::l => duties x u b + weave x u l

def hem (x u : Grid M) : Path M → Paths.Vector M
  | [] => 0
  | _::l => weave x u l

def bling (e : Streak M) (l : Path M) :=
    (rain e).heatW () l+(dealer e).heatW (bare 0) l+(dealer e).heatW sleep l

end Run.Streak


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Upkeep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


/-! # Expected forward sums of marked jump quantities -/
open Beam Run Run.Streak

/-- A local bit-Fisher budget -/
def caveat (s : Scene M) (j : ℕ) :=
    share s*(deficit s (channel (dye s))+(minimumT j)⁻¹)

/-- average of forward statistics under uniform output path -/
def stats {s : Scene M} (t : Thread M s) (L : Path M → ℝ) :=
    (s.here.dice M).Ex (fun x => L (t.stream x))



end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Chief
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Run.Streak

abbrev Tide := Option ℝ
structure Tick where
  alpha : Bool
  tick : Bool
  next : Tide

def idle : Tick := ⟨false,false,none⟩
def going (first meter : Bool) (x : ℝ) : Tick := ⟨first,meter,some x⟩
def rightNow (e : Streak M) (s : Scene M) : Tide → Tick
  | none => if e.innerV s then going true false (fax s) else idle
  | some x => if e.outer s then
      if 1 ≤ x then going false true (fax s) else going false false (x+fax s)
    else idle

def events (e : Streak M) (fresh : Bool) (t : Tide) : Path M → ℝ
  | [] => 0
  | b::l =>
    let k := e.rightNow b.post t
    (if (if fresh then k.alpha else k.tick) then 1 else 0) + events e fresh k.next l

def sumbling (e : Streak M) (t : Tide) : Path M → ℝ
  | [] => 1
  | b::l =>
    let k := e.rightNow b.post t
    (if k.alpha ∨ k.tick then e.bling (b::l) else 0) + sumbling e k.next l

def powerOf (t : Tide) := t.getD 0

def slackOf (e : Streak M) (s : Scene M) (t : Tide) :=
    if t.isSome then energy s e.u else 128*e.b^2
def breakFare (e : Streak M) (b : Beat M) :=
    shower e.u b.post+8*killed b+4*flag e b.post
def quota (e : Streak M) := 64*e.b^2

end Run.Streak


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Checkpoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Run.Streak
open Beam

def wave (e : Streak M) (t : Tide) : Path M → Tide
| [] => t
| b::l => wave e (e.rightNow b.post t).next l

end Run.Streak


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Tilt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


/-! At scalar levels it is convenient to analyze each of the four real projections (± real, ± imaginary). -/

abbrev Face := Bool × Bool
def part (d : Face) (x : ℂ) := curl d.2*(if d.1=true then x.im else x.re)

/-- Local Huber function on a window of length 10 b. -/
def slide (w x : ℝ) := if x < -w then -w else if w < x then w else x
def smooth (w x : ℝ) :=
    2*x*slide w x-(slide w x)^2

def tilt (b x : ℝ) := smooth (10*b) x+b*x^2

def guarded (u : Grid M) (b : ℝ) (s : Scene M) : Prop :=
    ∀ i, ‖scalar (s.smaller i) u‖ ≤ 10*b

def prize (u : Grid M) (b : ℝ) (s : Scene M) := if guarded u b s then gain s u else 0
def frosty (x u : Grid M) (b : ℝ) (B : Beat M) :=
    (blow x B:ℂ)*prize u b B.post

/-- analyzing scalar path with a chosen signed component -/
structure Lens (M : ℕ) where
  focus : Grid M
  rate : ℝ
  face : Face
namespace Lens
def dot (g : Lens M) (s : Scene M) := part g.face (scalar s g.focus)
def cash (g : Lens M) (s : Scene M) := part g.face (gain s g.focus)
def coin (g : Lens M) (s : Scene M) := part g.face (prize g.focus g.rate s)
def hero (g : Lens M) (s : Scene M) := tilt g.rate (g.dot s)
def flow (g : Lens M) (s : Scene M) :=
    (g.hero (s.smaller false)+g.hero (s.smaller true))/2-g.hero s
def swing (g : Lens M) (s : Scene M) :=
    (g.hero (s.smaller false)-g.hero (s.smaller true))/2

end Lens


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Frost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


open Desk

namespace Lens

def quest (g : Lens M) : Desk M Unit where
  stake _ _ s := -(g.swing s)/(2000*g.rate)
  stepAt _ _ := ()
def dusk (g : Lens M) (l : Path M) :=
    subtotal (fun i => (g.coin i.post)^2) l

def ease (g : Lens M) := √g.rate
def shifted (g : Lens M) : Desk M ℝ where
  stake t _ _ := t / g.ease
  stepAt _ b := curl b.bit * g.coin b.post
def enters (c : ℝ) : Path M → ℝ
| [] => 0
| b::_ => curl b.bit*c

end Lens

def coldScore (u : Grid M) (b : ℝ) (l : Path M) :=
    1 + ∑ d : Face, let g := Lens.mk u b d; g.quest.heatW () l+g.shifted.heatW 0 l


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Troupe
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe

structure Grade where
  main : Bool
  i : ℕ
def stage (g : Grade) (m : ℕ) : Plot := ⟨g.main,g.i,m⟩
def grade (p : Plot) : Grade := ⟨p.main,p.ix⟩

/-- height parameter allowing very small mass static entries. -/
def amount (s : Scene M) (j : ℕ) := height j+max (-log s.norm) 0+2
def rose (g : Grade) (u : Grid M) : Run.Streak M := ⟨g.i,u⟩
def recital (g : Grade) (u : Grid M) (l : Path M) :=
    if g.main then (rose g u).sumbling none l else coldScore u (side g.i) l

def entitled (g : Grade) (s : Scene M) (j : ℕ) :=
    g.main=true → g.i ≤ mainIx j ∧ s.live=true
def cutBook (g : Grade) (s : Scene M) (j : ℕ) :=
    if g.main then _root_.OAI.FourierLLogL.Dyadic.Thermal.kappa j (codeWeight capA) (g.i+1) else scLimit s g.i j

open Plot

def boom (p : Plot) (c : Board M) (s : Scene M) := cardStep p (p.turn c s)
def burst (p : Plot) (s : Scene M) (j : ℕ) (l : Path M) :=
    ∑ x∈ net s j p.ix p.main, recital (grade p) x l
def showScore (p : Plot) (c : Board M) (j : ℕ) : Path M → ℝ
| [] => 1
| b::l => if boom p c b.post then
    (if freshAt p c b.post then burst p b.post j (b::l) else 0)+showScore p (p.turn c b.post) j l else 1

def sticker (s : Scene M) (g : Grade) (j : ℕ) :=
    10^30*(amount s j)^3 * exp (cutBook g s j)

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Ticket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe
open Plot

def entry (s : Scene M) := s.norm=s.mass

def scaleC (i : ℕ) : ℝ := 2^i

def broadMass (l : Path M) (g : Grade) : ℕ :=
    (goal g.i g.main (Chart.classic M) l).size

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Encore
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe

def chooseCap (g : Grade) (l : Path M) := Nat.log 2 (broadMass l g)+1

def heartP (s : Scene M) (g : Grade) (j : ℕ) :=
    10^82*(scaleC g.i)^14 * (amount s j)^4 * exp (cutBook g s j)

def hush (g : Grade) (j : ℕ) (m : ℕ) (l : Path M) :=
    showScore (stage g m) (vacant M) j l / scaleC m^5

def spillScore (g : Grade) (j : ℕ) (l : Path M) :=
    1 + ∑ m∈Finset.range (M+3),hush g j m l

def timex (g : Grade) (j : ℕ) (l : Path M) :=
    let v := scaleC (chooseCap g l)
    2*(log (spillScore g j l)+5*log v)

def dBase (g : Grade) (s : Scene M) (j : ℕ) :=
    1+log (amount s j)+g.i

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Launch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe
open Plot

/-- Path additionally follows birth rules. -/
def Cast (j J : ℕ) (f : Grid M → ℝ) (s : Scene M) : Path M → Prop
| [] => s.Safe j J f
| b::l => b.pre=s ∧ (∃ k, Following j J f (ran b.pre b.post k)) ∧ Cast j J f (winds b) l

def quarrel (p : Plot) (c : Board M) : Path M → Board M
| [] => c
| b::l => quarrel p (turn p c b.post) l

def oiled (p : Plot) (c : Board M) (l : Path M) :=
    cardStep p (quarrel p c l)

def heroPlot (g : Grade) (l : Path M) := stage g (chooseCap g l)

def ringing (u : Grid M) (p : Plot) (j : ℕ) (l : Path M) (b : Beat M) :=
    p.catches b.post (quarrel p (vacant M) l) j u

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Paths_Screen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe
open Plot

def depthB (b : Beat M) := b.post.here.lev

def muted (u : Grid M) (p : Plot) (c : Board M) (j : ℕ) : Path M → Prop
| [] => True
| b::l => ¬ p.catches b.post c j u ∧ muted u p (turn p c b.post) j l

/-- snag only denotes a nonbad high depth. -/
def snag (g : Grade) (x : Grid M) (b : Beat M) :=
    intense g.main b.post (side g.i) x ∧ ¬ hazard b.post g.main g.i

def ink (s : Scene M) (g : Grade) (j : ℕ) := spotLimit s j g.i g.main

def volumeAt (p : Plot) (s : Scene M) (c : Board M) :=
    localSize s.here p.ix c.chart

def betweenS (a H : ℕ) (b : Beat M) :=
    a ≤ depthB b ∧ depthB b < a+H

def stall (u : Grid M) (g : Grade) (j : ℕ) (L : Path M) (l : Path M) :=
    muted u (heroPlot g L) (vacant M) j l
def billWait (g : Grade) (j : ℕ) (L : Path M) :=
    latency (heroPlot g L) j

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Rail
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe

def spaceRent (b : Beat M) := b.post.here.len

def aired (m : Beat M → Prop) (x u : Grid M) (b : Beat M) :=
    if m b then proceeds x u b else 0

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Slab
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe

/-- Depth of a sequence (no missing jumps within plateau) -/
def matrix (n : ℕ) : Path M → Prop
| [] => True
| b::l => depthB b=n ∧ matrix (n+1) l

/-- quality trip coupons that cover all high nonbad jumps before activation. -/
def shades (m : Grade → ℕ) (u : Grid M) (l : Path M) (j : ℕ) :=
    ∀ g : Grade, ∀ p q : Path M, l=p++q → stall u g j l p →
      ∀ b∈p, snag g u b → betweenS (m g) (billWait g j l) b

def stripe (a : Grade → ℕ) (g : Grade) (j : ℕ) (l : Path M) (b : Beat M) :=
    if betweenS (a g) (billWait g j l) b then (1:ℝ) else 0

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Duration
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe
open Plot Run Streak Beam

def tagM (i : ℕ) : Grade := ⟨true,i⟩
def tagL (i : ℕ) : Grade := ⟨false,i⟩
def depthRate (i : ℕ) := √(side i)
def mainRatio (i : ℕ) (j : ℕ) (L : Path M) :=
    let g := tagM i
    (1+fullKills L+ (rose g 0).flagged L) / depthRate i +
      depthRate i*timex g j L
def mainSticker (i : ℕ) (j : ℕ) (L : Path M) :=
    mainRatio i j L+(billWait (tagM (i-1)) j L:ℝ)
def scalarSticker (i : ℕ) (j : ℕ) (L : Path M) :=
    let g := tagL i
    depthRate i*(1+fullKills L+timex g j L)

/-- Scalar suffix exact part with mask specified by chosen representative. -/
def guardedV (i : ℕ) (v : Grid M) (b : Beat M) := guarded v (side i) b.post

def ampU (s : Scene M) (u : Grid M) :=
    max ‖scalar (s.smaller false) u‖ ‖scalar (s.smaller true) u‖

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Tokens
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe
open Run Streak

def lowI (j : ℕ) (b : Bool) := if b then mainIx j else 0
def highI (j M : ℕ) (b : Bool) := lowI j b+M+1
def playsL (j M : ℕ) (b : Bool) := Finset.Ico (lowI j b) (highI j M b)
def picks (s : Scene M) (i j : ℕ) (b : Bool) :=
    i ∈ playsL j M b ∧ hazard s false i

def priciest (s : Scene M) (j : ℕ) (b : Bool) :=
    if h : ∃ i, picks s i j b then Nat.find h else lowI j b
def mutedR (s : Scene M) (j : ℕ) (b : Bool) :=
    surcharge s false (priciest s j b)

def special (j : ℕ) (b : Beat M) := (rose (tagM (mainIx j +1)) (0:Grid M)).flag b.post

def token (a : Grade → ℕ) (L : Path M) (j : ℕ) (s : Bool) (b : Beat M) :=
    side M+512*mutedR b.post j s+
      (∑ i∈playsL j M s,4*side i*stripe a (tagL i) j L b) +
        (if s then 4*(special j b+stripe a (tagM (mainIx j)) j L b) else 0)

def tokenCost (j : ℕ) (s : Bool) (L : Path M) :=
    1 + 512*subtotal (fun b => mutedR b.post j s) L+
      (∑ i∈playsL j M s,4*side i*(billWait (tagL i) j L:ℝ))+
        (if s then 4*(subtotal (special j) L+(billWait (tagM (mainIx j)) j L:ℝ)) else 0)

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Festival
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe

def crumb (n T j : ℕ) (L : Path M) :=
    20000*∑ i∈Finset.Ico n T, scalarSticker i j L

def bigCrumb (n t j : ℕ) (L : Path M) :=
    10^20* ∑ i∈Finset.Ico n t, mainSticker i j L

def souvenir (c : Bool) (j : ℕ) (L : Path M) :=
    let t := lowI j c; let T := highI j M c
    tokenCost j c L+crumb t T j L+
      (if c then 10^20*fullFax L+bigCrumb 0 (mainIx j+1) j L else 0)

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Series
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe
open Plot

def miniStage (j i : ℕ) (L : Path M) :=
    20000*scalarSticker i j L+
      4*side i*(billWait (tagL i) j L:ℝ)
def rooms (c : Bool) (j : ℕ) (L : Path M) :=
    1+ ∑ i∈playsL j M c, miniStage j i L

def nakedStage (i j : ℕ) (L : Path M) :=
    (1+fullKills L)/depthRate i + depthRate i*timex (tagM i) j L+
      (billWait (tagM (i-1)) j L:ℝ)
def palaces (j : ℕ) (L : Path M) :=
    4*(billWait (tagM (mainIx j)) j L:ℝ)+
      10^20* ∑ i∈Finset.Ico 0 (mainIx j+1), nakedStage i j L

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Receipt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace Troupe
open Run Streak

def parody (s : Scene M) (i : ℕ) := (rose (tagM i) (0:Grid M)).flag s
def stampAux (s : Scene M) (j : ℕ) :=
    4*parody s (mainIx j+1)+10^20*(fax s+
      (∑ i∈Finset.Ico 0 (mainIx j+1), parody s i / depthRate i))

def stamp (s : Scene M) (j : ℕ) := 512*mutedR s j true + stampAux s j

def gateTax (s : Scene M) (j : ℕ) :=
    if s.live then 10^140*height j/Thermal.H j else 10^140*amount s j

end Troupe


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Cast
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace CastShow
open Troupe

def tailE (s : Scene M) (J : ℕ) (x u : Grid M) :=
  ∑ n ∈ Finset.Ico s.here.lev J, ∑ k ∈ Finset.range (2^n),
    FinJump ⟨n,k⟩ (finMod s.wage u) x

/-- Payment from the already open plateau, without its children plateaus. -/
def ordinary (u x : Grid M) (t : Play j M s) :=
    (s.norm:ℂ)*subtotal (proceeds x u) ((project t).stream x)

def summons (u x : Grid M) {s : Scene M} (t : Play j M s) : ℂ := match t with
| .rest _ => 0
| .ticket _ t => ordinary u x t + summons u x t
| .freeze _ t => summons u x t
| .attempt _ _ l r => summons u x l+summons u x r
| .jump s l r => if (step s).bit x then summons u x r else summons u x l

end CastShow


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Gross
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace CastShow
open Troupe

def jackpot (x : Grid M) {s : Scene M} (t : Play j M s) :=
    s.norm*souvenir s.live j ((project t).stream x)
def annual (x : Grid M) {s : Scene M} (t : Play j M s) : ℝ := match t with
| .rest _ => 0
| .ticket _ t => jackpot x t+annual x t
| .freeze _ t => annual x t
| .attempt _ _ l r => annual x l+annual x r
| .jump s l r => if (step s).bit x then annual x r else annual x l

/-- Prices in true history. -/
def normStamp (s : Scene M) (j : ℕ) :=
    if s.live then (s.norm/s.mass)*stamp s j else 0
def billOf : Event j M → ℝ
| .pace s .renew => gateTax s.reset j
| .march s .move _ => normStamp s j
| _ => 0

def netGross {s : Scene M} (t : Play j M s) := (trace true t).flatFee billOf
def yieldA {s : Scene M} (t : Play j M s) :=
    (s.here.dice M).Ex (fun x => annual x t)
def overdue {s : Scene M} (t : Play j M s) :=
    if s.live then s.norm*stats (project t) (subtotal (fun b => stamp b.post j)) else 0

end CastShow


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Chill
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace CastShow
open Troupe

def drought (m : ℝ) := max (-log m) 0
def chargeStatic (j : ℕ) (m : ℝ) :=
    10^150*(Thermal.H j +1+drought m)*(height j+2+drought m)

def coldLump (v : Journal j M) := if v.froze then chargeStatic j v.done.mass else 0
def coldFee {s : Scene M} (t : Road j M s) :=
    expHike t (fun l _ => coldLump l)

end CastShow


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Assembly_Verdict
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The uniform output path -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical


namespace CastShow
open Troupe

def holders (j : ℕ) := Finset.Ico 0 (mainIx j+2)
def picker (j M : ℕ) : Policy M := fun s => priciest s j true
def bouts (i _j : ℕ) (s : Scene M) := surcharge s true (i-1)
def aura (i : ℕ) (e : Event j M) := edgeFee (fun _ => i-1) true e

def upperFare (e : Event j M) :=
    10^140*(height j/Thermal.H j)*beginFee e+
      512*edgeFee (picker j M) false e+
      4*10^20*infoFee e + 10^40*Thermal.H j^40* (∑ i∈holders j, aura i e)

end CastShow


end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Dyadic_Lift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Reduction to the finite grid -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Dyadic
open Period Node
noncomputable section

section E
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cell averages from the real model. -/
def liftGrid (M : ℕ) (f : ℝ → E) (y : Grid M) : E :=
  (side M)⁻¹ • ∫ x in atom y, f x

end E

end
end FourierLLogL.Dyadic

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Kappa
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # The translation-averaged Haar kernel -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

def kappa (t : ℝ) : ℝ :=
  ∫ v, haarG v * haarH (v-t)

def Step (a b x : ℝ) : ℝ := (Ico a b).indicator (fun _ => 1) x
def P (n : ℕ) (x : ℝ) := Step ((n:ℝ)/4) ((n:ℝ)/4+1/4) x

def hatK (x : ℝ) : ℝ := max 0 (1/4 - |x|)

def constK : ℝ := -1/8

end
end FourierLLogL.Period

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Kernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Hilbert kernel comparison -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

def kernel (δ t : ℝ) : ℝ := ∫ r in Ico δ 1, kappa (t/r) / r^2

end
end FourierLLogL.Period

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Translate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Translation averaging -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

def window : Set ℝ := Ico (-1) 1
def origins : Set ℝ := Ico (-2) 2

end
end FourierLLogL.Period

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Scale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

def scales : Set ℝ := Ico (1/2) 1

def averageH (F : ℝ → ℂ) (x : ℝ) (J : ℕ) :=
  ∫ s in scales, (1/s^2) • ∫ a in origins, shift F a s J x

def convK (F : ℝ → ℂ) (x : ℝ) (J : ℕ) :=
  ∫ t in window, kernel (side J) t • F (x-t)

instance scales_fin : IsFiniteMeasure (volume.restrict scales) :=
  show IsFiniteMeasure (volume.restrict (Ico (1/2:ℝ) 1)) from inferInstance

instance origins_fin : IsFiniteMeasure (volume.restrict origins) :=
  show IsFiniteMeasure (volume.restrict (Ico (-2:ℝ) 2)) from inferInstance

instance window_fin : IsFiniteMeasure (volume.restrict window) :=
  show IsFiniteMeasure (volume.restrict (Ico (-1:ℝ) 1)) from inferInstance

def portion (a b t : ℝ) : ℝ := ∫ r in Ico a b, kappa (t/r) / r^2


def maxConvK (ρ : ℝ → ℝ) (J : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ u : ℤ, ENNReal.ofReal ‖convK (modρ ρ u) x J‖

end
end FourierLLogL.Period

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Fourier_Dirichlet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! # Comparing the Fourier projections to the averaged Haar kernel -/

open MeasureTheory Filter Set Function
open scoped ENNReal BigOperators Topology Real

namespace OAI

namespace FourierLLogL.Period
noncomputable section

def centerWin : Set ℝ := Ico (-1/2) (1/2)

def ang (u t : ℝ) : ℝ := u * (2*π*t)

def dirichlet (N : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), phase k t

def κfactor := 1 / (π * constK)

/-- Dirichlet profile minus rescaled approximate Hilbert profile modulated by sine. -/
def diffK (δ : ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  centerWin.indicator (dirichlet N) t -
    ↑(κfactor * kernel δ t * Real.sin (ang N t))

end
end FourierLLogL.Period

end OAI
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Alarm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Probability cost of clone evidence under the comparison model -/
open Set Function Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period Compress.Params

variable {M j : ℕ}
open scoped Classical

def cushion (j : ℕ) := height j/H j^100
def clones (j : ℕ) := slow j ^120

abbrev Clutch (j M : ℕ) := Grid M × (Fin (clones j) → Grid M)

def fresh (A B : Form M) (j : ℕ) (y : Grid M) : Law (Clutch j M) :=
    (channel B y).tensorP (pack (fun _ => channel A y))

namespace Update
variable {p : Node}

def consistent (_u : Update j M p) (A : Form M) (z z' : Grid M) : Prop :=
    form A (z'-z) ≤ 4*cushion j

def single (u : Update j M p) (A : Form M) (z : Grid M) (v z' : Grid M) : Prop :=
    u.consistent A z z' ∧ beta u.ix /4 ≤ ‖u.app v z'‖

def alarm (u : Update j M p) (A : Form M) (z : Grid M) (x : Clutch j M) : Prop :=
    ∃ i, u.single A z x.1 (x.2 i)


def alarmQ (u : Update j M p) (A : Form M) (z y : Grid M) :=
    (fresh A (u.next A) j y).prob (u.alarm A z)

def singleQ (u : Update j M p) (A : Form M) (z y : Grid M) :=
    (channel (u.next A) y).Ex fun v => (channel A y).prob (u.single A z v)

end Update
end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_Reference
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Asymptotic evidence in the comparison experiment -/
open Set Function Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period Compress.Params

def observationBudget (C : ℝ) (j : ℕ) := 1+C*H j*(1+clones j)

end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Thermal_True
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # True-law estimates used to supervise all attempts -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Thermal
open Law Node Real Period Compress.Params

namespace Update
variable {p : Node} {j M : ℕ}

/-- Failure of loudness only. -/
def quiet (u : Update j M p) (x : Clutch j M) :=
    ∀ i, ‖app u x.1 (x.2 i)‖ < beta u.ix/4

open scoped Classical

end Update
end FourierLLogL.Dyadic.Thermal

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Memory
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Observation records in the comparison proof -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal
variable {M J j : ℕ} {s : Scene M} {f : Grid M → ℝ}
open scoped Classical

structure Memory (M : ℕ) where
  profile : Profile M
  current : Grid M

namespace Memory
def piece (A B : Form M) (w : Clutch j M) : Profile M :=
    (B,w.1) :: List.ofFn (fun i => (A,w.2 i))

def stash (m : Memory M) (A B : Form M) (w : Clutch j M) :
    Memory M := ⟨piece A B w ++ m.profile,w.1⟩

structure Ready (m : Memory M) (j : ℕ) (c : Fund M) : Prop where
  ordered : ∀ i ∈ m.profile, 0 ≤ i.1 ∧ i.1 ≤ c.mood
  has : (c.mood, m.current)∈m.profile
  num : m.profile.length = 1+c.uses*(1+clones j)


def temp (j : ℕ) := cushion j / (capA * H j)

def loadE (A B : Form M) (w : Clutch j M) (x : Grid M) :=
    form B (w.1-x) + ∑ i, form A (w.2 i-x)

def stashRate (A B : Form M) (j : ℕ) :=
    (side M*exp (F B)) * (side M*exp (F A))^(clones j)

end Memory
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Score
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scoring surviving reference histories. We require evidence at successes only,
zeroing the score for regular successes without it. -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Memory
variable {M J j : ℕ} {s : Scene M}
open scoped Classical

def gate (m : Memory M) (s : Scene M) (u : Update j M s.here) (w : Clutch j M) :=
    if u.regular then admissible m.profile s.here (cushion j) ∧ u.alarm s.fund.mood m.current w
      else True

def sampleWinner (s : Scene M) (u : Update j M s.here) (m : Memory M) (x : Grid M)
    (f : Memory M → Grid M → ℝ) :=
    let A := s.fund.mood
    let B := u.next A
    exp (u.bill/8) * (fresh A B j x).Ex (fun w => if gate m s u w then f (m.stash A B w) x else 0)

def turnScore (s : Scene M) (v : Turn j s) (m : Memory M)
    (x : Grid M) (f : Bool → Memory M → Grid M → ℝ) :=
    match v with
    | .move => f ((step s).bit x) m x
    | .ask u =>
      if u.take s.fund.mood x then
        (toss s u).probs true * sampleWinner s u m x (f true)
      else
        (toss s u).probs false * f false m x

namespace Road
def score {s : Scene M} (t : Road j M s) (m : Memory M) (x : Grid M) :=
    match t with
    | .finish _ _ => 1
    | .push _ _ t => score t m x
    | .fork s v t => turnScore s v m x (fun b m x => score (t b) m x)

end Road
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Rating
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The score includes sizeable payments even conditional on the actual input -/

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Memory
variable {M J j : ℕ} {s : Scene M}
open scoped Classical

namespace Road

/-- Require each batch's total own-energy below temp; at success the available past
temp is expanded. -/
def tempered (m : Memory M) (j : ℕ) (s : Scene M) (x : Grid M) :=
    sumE m.profile x ≤ s.fund.uses* temp j

def rating (s : Scene M) (l : Journal j M) : ℝ :=
    (l.done.fund.bank-s.fund.bank)/8 - l.membership - l.fee count

end Road
end FourierLLogL.Dyadic.Procedure

end OAI
end
end

section
-- module Solutions.OAIQ535FL.FourierLLogL_Procedure_Rare
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Weight of transfers to static processing -/
open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section
namespace OAI

namespace FourierLLogL.Dyadic.Procedure
open Law Real Node Period Compress.Params Thermal Fund Scene Fork Road Event Journal Memory

variable {M J j : ℕ} {s : Scene M}
open scoped Classical

namespace Road
def prior (M : ℕ) : Memory M := ⟨[(0,0)],0⟩

end Road
end FourierLLogL.Dyadic.Procedure

end OAI
end
end


